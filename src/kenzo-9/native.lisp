;;;  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE
;;;  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE
;;;  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE  NATIVE

(IN-PACKAGE #:cat-9)

(PROVIDE "native")

;;;
;;; Optional evaluation of morphisms by the native core (directory native/,
;;; written in Rust).
;;;
;;; The ORGN slots of chain complexes and morphisms tell how they were
;;; constructed.  NATIVE-MRPH follows them and constructs the same graph of
;;; morphisms in the native core.  If some constructor is unknown there, the
;;; morphism is computed as usual in Lisp: no result ever depends on the
;;; native core being present.
;;;
;;; At present the constructors used by the effective homology of (iterated)
;;; loop spaces are known, over any simplicial set with an effective basis, and
;;; those of the K(Z,n), K(Z/2,n) and K(Z/m,n) (K-ZM) and of the total spaces
;;; of the fibrations HOPF-FIBRATION, Z-WHITEHEAD, Z2-WHITEHEAD and ZM-WHITEHEAD.
;;;

(DEFVAR *NATIVE* :auto)
;; NIL   = never use the native core
;; :AUTO = use it if the library can be loaded and knows the constructors, when
;;         the computation is long enough, see *NATIVE-THRESHOLD*
;; T     = use it from the beginning, and signal an error if it is not possible

(DEFVAR *NATIVE-THRESHOLD* 1000)
(DECLAIM (type fixnum *native-threshold*))
;; The boundary matrices of a chain complex are computed in Lisp until this
;; number of new results has been needed: to start the native core costs more
;; than the whole computation for the small ones.

(DEFVAR *NATIVE-VERBOSE* nil)

(DEFVAR *NATIVE-THREADS* nil)
;; the number of threads of the native core, NIL = according to the processor

(DEFVAR *NATIVE-SMITH-THRESHOLD* 2000)
(DECLAIM (type fixnum *native-smith-threshold*))
;; the boundary matrices with fewer terms are reduced in Lisp, see BNDR-DIVISORS

(DEFVAR *NATIVE-SMITH-CHECK* nil)
;; T = the matrices reduced by the library are reduced in Lisp too, and an error
;; is signalled if the results are not the same (slow)

(DEFVAR *NATIVE-LIBRARY* nil)
;; NIL = not yet tried, :MISSING, or the pathname of the loaded library

(DEFVAR *NATIVE-MEMORY* :auto)
;; The memory the native cores may use together, in bytes.  When it is exceeded,
;; between two boundaries, the cores used least recently are released, then the
;; current one is compacted, see *NATIVE-COMPACT*, or starts again, empty, and
;; computes again what it needs.  NIL = no limit, :AUTO = 40% of the physical
;; memory.

(DEFVAR *NATIVE-COMPACT* '(2 1/3))
;; (r s): when the current core exceeds *NATIVE-MEMORY*, it keeps the results of
;; the morphisms whose results were asked for again r times each at least, on
;; average, the best first, with the generators they need, until they use the
;; fraction s of the memory allowed (of its own memory if there is no limit),
;; and forgets everything else.  If what is kept still uses more than half of
;; the memory allowed, the core starts again empty.  NIL = it always starts
;; again empty.

(DEFVAR *NATIVE-BOUND* nil)
;; The memory, in bytes, a native core of a Whitehead tower may use inside one
;; boundary: when it is exceeded the core is compacted there, as between two
;; boundaries with *NATIVE-COMPACT*, and the computation goes on with the
;; combinations it was working on.  The next compaction comes when the memory
;; exceeds the bound again, and half the bound above what was kept.  NIL = no
;; bound, T = *NATIVE-MEMORY*.  Without towers the cores are not bounded this
;; way.

(DEFVAR *NATIVE-BOUND-INTERVAL* 256)
;; the generators computed between two checks of *NATIVE-BOUND*

(DEFUN NATIVE-LIBRARY-PATHNAME ()
  (merge-pathnames
   #+darwin "native/target/release/libkenzo_native.dylib"
   #+win32 "native/target/release/kenzo_native.dll"
   #-(or darwin win32) "native/target/release/libkenzo_native.so"
   (asdf:system-source-directory :kenzo)))

(DEFUN NATIVE-AVAILABLE-P ()
  #-(and sbcl 64-bit) nil
  #+(and sbcl 64-bit)
  (progn
    (unless *native-library*
      (let ((path (native-library-pathname)))
        (setf *native-library*
          (or (and (probe-file path)
                   (handler-case (progn (sb-alien:load-shared-object path) path)
                     (error () nil)))
              :missing))))
    (not (eq *native-library* :missing))))

(DEFINE-CONDITION NATIVE-UNKNOWN (error)
  ((what :initarg :what :reader native-unknown-what))
  (:report (lambda (condition stream)
             (format stream "The native core cannot compute this: ~A"
               (native-unknown-what condition)))))

(DEFUN NATIVE-UNKNOWN (what)
  (error 'native-unknown :what what))

(DEFVAR *NATIVE-CORES* (make-hash-table :test 'eq))
;; chain complex -> how its boundaries are computed:
;;   a native core,
;;   :LISP, the native core is not able to do it,
;;   or an integer: in Lisp, for this number of results at most.

(DEFUN NATIVE-RELEASE (&optional chcm)
  ;; gives back the memory used by the native core for chcm, or for every chain
  ;; complex, with the boundaries kept by MAP-BNDR.  Nothing is lost but time if
  ;; they are needed again.
  (unless chcm
    (setf *bndr-memo* nil))
  (loop for key in (if chcm
                       (list chcm)
                     (loop for key being the hash-keys of *native-cores* collect key))
      for core = (gethash key *native-cores*)
      do (remhash key *native-cores*)
         #+(and sbcl 64-bit)
         (when (typep core 'native-core) (free-native core)))
  (values))

(DEFVAR *NATIVE-PHYSICAL-MEMORY* nil)
;; NIL = not yet read, :UNKNOWN, or the number of bytes

(DEFUN NATIVE-MEMORY-LIMIT ()
  ;; *NATIVE-MEMORY* in bytes, or NIL
  (let ((limit *native-memory*))
    (if (eq limit :auto)
        (let ((physical
               (or *native-physical-memory*
                   (setf *native-physical-memory*
                     (or (ignore-errors
                          (with-open-file (stream "/proc/meminfo" :if-does-not-exist nil)
                            (when stream
                              (loop for line = (read-line stream nil)
                                    while line
                                    when (and (> (length line) 9)
                                              (string= "MemTotal:" line :end2 9))
                                      return (* 1024 (parse-integer line :start 9
                                                                    :junk-allowed t))))))
                         :unknown)))))
          (and (integerp physical) (floor (* 2 physical) 5)))
      limit)))

;; the algebra CIRCLE and the chain complex Z-CHCM are not simplicial sets, but
;; their generators are written as simplices of these spaces, see towers.rs.
(EVAL-WHEN (:compile-toplevel :load-toplevel :execute)
  (DEFCONSTANT +NATIVE-CIRCLE+ 1000000)
  (DEFCONSTANT +NATIVE-Z-CHCM+ 1000001)
  (DEFCONSTANT +NATIVE-PERIODIC+ 1000002))

(DEFUN NATIVE-KZM1-P (chcm)
  ;; K(Z/m,1) of k-g-n.lisp: m, or NIL
  (and (eq 'k-g-1 (first (orgn chcm)))
       (cyclic-group-order (second (orgn chcm)))))

#+(and sbcl 64-bit)
(progn

(DEFSTRUCT (NATIVE-CORE (:conc-name nc-))
  (handle nil)
  ;; tables of simplicial sets and morphisms -> native numbers
  (spaces (make-hash-table :test 'eq))
  (mrphs (make-hash-table :test 'eq))
  ;; native number of a leaf -> vector, per dimension, of vectors of simplices
  (leaves (make-hash-table))
  ;; the highest dimension of the tables of simplices
  (dmns 0 :type fixnum)
  ;; when it was used last, see NATIVE-LIMIT-MEMORY
  (used 0 :type fixnum)
  ;; the bound given to the library, see NATIVE-SET-BOUND
  (bound nil))

(DEFMACRO NATIVE-CALL (name type &rest args)
  ;; args = list of (type value)
  ;; the library is loaded at run time, hence the search by name
  `(sb-alien:alien-funcall
    (sb-alien:sap-alien
     (sb-sys:int-sap (sb-sys:find-foreign-symbol-address ,name))
     (function ,type ,@(mapcar #'first args)))
    ,@(mapcar #'second args)))

(DEFUN NATIVE-ERROR (core)
  (let ((buffer (make-array 500 :element-type '(unsigned-byte 8))))
    (sb-sys:with-pinned-objects (buffer)
      (let ((length (native-call "kz_error" sb-alien:long
                                 (sb-sys:system-area-pointer (nc-handle core))
                                 (sb-sys:system-area-pointer (sb-sys:vector-sap buffer))
                                 (sb-alien:long 500))))
        (native-unknown (sb-ext:octets-to-string buffer :end length
                                                 :external-format :utf-8))))))

(DEFUN NATIVE-SEND (core name list)
  ;; calls a function (handle, integers, number of integers) -> number
  (let ((data (coerce list '(simple-array (signed-byte 64) (*)))))
    (sb-sys:with-pinned-objects (data)
      (let ((rslt (native-call name sb-alien:long
                               (sb-sys:system-area-pointer (nc-handle core))
                               (sb-sys:system-area-pointer (sb-sys:vector-sap data))
                               (sb-alien:long (length data)))))
        (declare (type fixnum rslt))
        (when (minusp rslt)
          (native-error core))
        rslt))))

(DEFUN MAKE-NATIVE (dmns)
  (unless (native-available-p)
    (native-unknown "the library is not available"))
  (let* ((core (make-native-core
                :handle (native-call "kz_new" sb-sys:system-area-pointer)
                :dmns dmns))
         (handle (nc-handle core)))
    (native-call "kz_threads" sb-alien:long
                 (sb-sys:system-area-pointer handle)
                 (sb-alien:long (or *native-threads* 0)))
    (sb-ext:finalize core
      #'(lambda ()
          (native-call "kz_free" sb-alien:void
                       (sb-sys:system-area-pointer handle)))
      :dont-save t)
    core))

(DEFUN FREE-NATIVE (core)
  (when (nc-handle core)
    (sb-ext:cancel-finalization core)
    (native-call "kz_free" sb-alien:void
                 (sb-sys:system-area-pointer (shiftf (nc-handle core) nil)))))

;;;
;;; Generators -> integers.  The translation is directed by the chain complex.
;;;

(DEFUN NATIVE-RP-INFINITY-P (chcm)
  ;; the infinite projective space is also K(Z/2,1)
  (equal '(r-proj-space 1 :infinity) (orgn chcm)))

(DEFUN NATIVE-LEAF-P (chcm)
  (and (typep chcm 'simplicial-set)
       (not (member (first (orgn chcm))
                    '(loop-space crts-prdc twisted-crts-prdc
                      k-z-1 classifying-space fibration-total)))
       (not (native-rp-infinity-p chcm))
       (not (native-kzm1-p chcm))
       (functionp (basis chcm))))

(DEFUN NATIVE-LEAF-INDEX (core chcm dmns gmsm)
  (let* ((simplices (gethash (native-space core chcm) (nc-leaves core)))
         (index (and (< -1 dmns (length simplices))
                     (position gmsm (svref simplices dmns)
                       :test #'(lambda (gmsm1 gmsm2)
                                 (eq :equal (cmpr chcm gmsm1 gmsm2)))))))
    (or index
        (native-unknown (list 'simplex gmsm 'of 'dimension dmns 'in chcm)))))

(DEFUN NATIVE-GNRT (core chcm degr gnrt rslt)
  ;; pushes the code of the generator on the list rslt, in the reverse order
  (declare (type chain-complex chcm) (type fixnum degr) (type gnrt gnrt)
           (type list rslt))
  (flet ((put (item) (push item rslt))
         (sub (chcm degr gnrt)
           (setf rslt (native-gnrt core chcm degr gnrt rslt))))
    (destructuring-bind (&optional maker arg1 arg2 &rest rest) (orgn chcm)
      (declare (ignore rest))
      (case maker
        ((add chcm-vf-reduction-new-bcc)
         (sub arg1 degr gnrt))
        (tnsr-prdc
         (with-tnpr (degr1 gnrt1 degr2 gnrt2) gnrt
           (put 3)
           (put degr1) (sub arg1 degr1 gnrt1)
           (put degr2) (sub arg2 degr2 gnrt2)))
        (vrtc-cobar
         (put 4) (put (length (allp-list gnrt)))
         (dolist (cbgn (allp-list gnrt))
           (put (cdegr cbgn))
           (sub arg1 (1+ (cdegr cbgn)) (cgnrt cbgn))))
        (loop-space
         (put 1) (put (length (loop-list gnrt)))
         (dolist (apowr (loop-list gnrt))
           (with-apowr (dgop gmsm expn) apowr
             (put dgop)
             (sub arg1 (- (1+ degr) (logcount dgop)) gmsm)
             (put expn))))
        ((crts-prdc twisted-crts-prdc)
         (when (eq maker 'twisted-crts-prdc)
           (setf arg2 (loop-space arg1)))
         (with-crpr (dgop1 gmsm1 dgop2 gmsm2) gnrt
           (put 2)
           (put dgop1) (sub arg1 (- degr (logcount dgop1)) gmsm1)
           (put dgop2) (sub arg2 (- degr (logcount dgop2)) gmsm2)))
        (fibration-total
         (with-crpr (dgop1 gmsm1 dgop2 gmsm2) gnrt
           (put 2)
           (put dgop1) (sub (sorc arg1) (- degr (logcount dgop1)) gmsm1)
           (put dgop2) (sub (trgt arg1) (- degr (logcount dgop2)) gmsm2)))
        ((k-z-1 k-g-1)
         (unless (or (eq maker 'k-z-1) (native-kzm1-p chcm))
           (native-unknown (list 'generator 'of chcm (orgn chcm))))
         (put 5) (put (length gnrt))
         (dolist (item gnrt)
           (unless (typep item 'fixnum)
             (native-unknown (list 'large 'integer 'in gnrt)))
           (put item)))
        (classifying-space
         (put 6) (put (length (gbar-list gnrt)))
         (let ((dmns degr))
           (declare (type fixnum dmns))
           (dolist (absm (gbar-list gnrt))
             (decf dmns)
             (with-absm (dgop gmsm) absm
               (put dgop)
               (sub arg1 (- dmns (logcount dgop)) gmsm)))))
        (vrtc-bar
         (put 7) (put 0) (put (length (abar-list gnrt)))
         (dolist (brgn (abar-list gnrt))
           (with-brgn (degr gnrt) brgn
             (put degr)
             (sub arg1 (1- degr) gnrt))))
        (bicone
         (with-bicn (bcnx ibicn) gnrt
           (put 7)
           (ecase bcnx
             (:bcnb (put 1) (sub (tcc arg1) degr ibicn))
             (:bcnc (put 2) (sub (bcc arg1) (1+ degr) ibicn))
             (:bcnd (put 3) (sub (tcc arg2) degr ibicn)))))
        (circle
         (put 0) (put +native-circle+) (put degr) (put 0))
        (z-chcm
         (put 0) (put +native-z-chcm+) (put 0) (put 0))
        (zm-periodic
         (put 0) (put +native-periodic+) (put degr) (put 0))
        (t
         (when (native-rp-infinity-p chcm)
           (put 0) (put (native-space core chcm)) (put gnrt) (put 0)
           (return-from native-gnrt rslt))
         (unless (native-leaf-p chcm)
           (native-unknown (list 'generator 'of chcm (orgn chcm))))
         (put 0) (put (native-space core chcm)) (put degr)
         (put (native-leaf-index core chcm degr gnrt))))))
  rslt)

(DEFUN NATIVE-BSPN (core smst)
  ;; the code of the base point
  (nreverse
    (cond ((native-leaf-p smst)
           ;; the base point of some simplicial sets is not defined
           (unless (= 1 (length (svref (gethash (native-space core smst)
                                                (nc-leaves core)) 0)))
             (native-unknown (list 'base 'point 'of smst)))
           (list 0 0 (native-space core smst) 0))
          (t (native-gnrt core smst 0 (bspn smst) +empty-list+)))))

(DEFUN NATIVE-CMBN (core chcm cmbn)
  (with-cmbn (degr list) cmbn
    (let ((rslt (list (length list))))
      (dolist (term list)
        (push (cffc term) rslt)
        (setf rslt (native-gnrt core chcm degr (gnrt term) rslt)))
      (nreverse rslt))))

;;;
;;; Integers -> generators.
;;;

(DEFUN NATIVE-READ-CMBN (core degr cmpr)
  ;; the last result computed by the native core
  (let ((sap (native-call "kz_out" sb-sys:system-area-pointer
                          (sb-sys:system-area-pointer (nc-handle core))))
        (at 0)
        (terms +empty-list+))
    (declare (type fixnum at) (type list terms))
    (labels ((next ()
               (prog1 (the fixnum (sb-sys:signed-sap-ref-64 sap at))
                 (incf at 8)))
             (gnrt ()
               (ecase (next)
                 (0 (let* ((space (next)) (dmns (next)) (index (next)))
                      (case space
                        (#.+native-circle+ (if (zerop dmns) '* 's1))
                        (#.+native-z-chcm+ :z-gnrt)
                        (#.+native-periodic+ 'em)
                        (t (let ((simplices (gethash space (nc-leaves core))))
                             (if (eq simplices :rp-infinity)
                                 dmns
                               (svref (svref simplices dmns) index)))))))
                 (1 (make-loop
                     :list (loop repeat (next)
                             collect (let* ((dgop (next)) (gmsm (gnrt)) (expn (next)))
                                       (apowr dgop gmsm expn)))))
                 (2 (let* ((dgop1 (next)) (gmsm1 (gnrt)) (dgop2 (next)) (gmsm2 (gnrt)))
                      (crpr dgop1 gmsm1 dgop2 gmsm2)))
                 (3 (let* ((degr1 (next)) (gnrt1 (gnrt)) (degr2 (next)) (gnrt2 (gnrt)))
                      (tnpr degr1 gnrt1 degr2 gnrt2)))
                 (4 (make-allp
                     :list (loop repeat (next)
                             collect (let* ((degr (next)) (gnrt (gnrt)))
                                       (cbgn degr gnrt)))))
                 (5 (loop repeat (next) collect (next)))
                 (6 (let ((list (loop repeat (next)
                                    collect (let* ((dgop (next)) (gmsm (gnrt)))
                                              (absm dgop gmsm)))))
                      (make-gbar :dmns (length list) :list list)))
                 (7 (ecase (next)
                      (0 (make-abar
                          :list (loop repeat (next)
                                    collect (let* ((degr (next)) (gnrt (gnrt)))
                                              (brgn degr gnrt)))))
                      (1 (bcnb (gnrt)))
                      (2 (bcnc (gnrt)))
                      (3 (bcnd (gnrt))))))))
      (dotimes (i (next))
        (let ((cffc (next)))
          (push (term cffc (gnrt)) terms))))
    (dstr-terms-cmbn cmpr degr terms)))

;;;
;;; The graph of simplicial sets and morphisms.
;;;

(DEFUN NATIVE-SPACE (core smst)
  (declare (type simplicial-set smst))
  (or (gethash smst (nc-spaces core))
      (setf (gethash smst (nc-spaces core))
        (destructuring-bind (&optional maker arg1 arg2 &rest rest) (orgn smst)
          (declare (ignore rest))
          (case maker
            (loop-space
             (native-send core "kz_space" (list 1 (native-space core arg1))))
            (crts-prdc
             (native-send core "kz_space"
               (list 2 (native-space core arg1) (native-space core arg2))))
            (twisted-crts-prdc
             (native-send core "kz_space"
               (list 3 (native-space core arg1)
                     (native-space core (loop-space arg1)))))
            (k-z-1 (native-send core "kz_space" (list 4)))
            (k-g-1
             (let ((m (native-kzm1-p smst)))
               (unless m
                 (native-unknown (list 'simplicial-set smst (orgn smst))))
               (native-send core "kz_space" (list 8 m))))
            (classifying-space
             (native-send core "kz_space" (list 6 (native-space core arg1))))
            (fibration-total
             (native-send core "kz_space"
               (list* 7 (native-space core (sorc arg1)) (native-space core (trgt arg1))
                      (native-twist core arg1))))
            (t
             (if (native-rp-infinity-p smst)
                 (let ((number (native-send core "kz_space" (list 5))))
                   (setf (gethash number (nc-leaves core)) :rp-infinity)
                   number)
               (native-leaf core smst))))))))

(DEFUN NATIVE-TWIST (core fibration)
  ;; the code of a twisting operator
  (destructuring-bind (&optional maker arg1 arg2 &rest rest) (orgn fibration)
    (case maker
      (hopf-fibration (list 0 arg1))
      (z-whitehead (list 1 (- (degr arg2)) (native-mrph core arg2)))
      (z2-whitehead (list 2 (- (degr arg2)) (native-mrph core arg2)))
      ;; (zm-whitehead m smst chml-clss)
      (zm-whitehead (list 3 arg1 (- (degr (first rest)))
                          (native-mrph core (first rest))))
      (t (native-unknown (list 'fibration fibration (orgn fibration)))))))

(DEFUN NATIVE-LEAF (core smst)
  ;; a simplicial set with an effective basis is described by tables
  (unless (native-leaf-p smst)
    (native-unknown (list 'simplicial-set smst (orgn smst))))
  (let* ((number (hash-table-count (nc-spaces core)))
         (size (1+ (nc-dmns core)))
         (simplices (make-array size))
         (rslt (list size 0)))
    (dotimes (dmns size)
      (setf (svref simplices dmns) (coerce (basis smst dmns) 'simple-vector))
      (when (> (length (svref simplices dmns)) 100000)
        (native-unknown (list 'too 'many 'simplices 'in smst))))
    ;; this number is the one which the core will give, see the assertion
    (setf (gethash smst (nc-spaces core)) number
          (gethash number (nc-leaves core)) simplices)
    (dotimes (dmns size)
      (push (length (svref simplices dmns)) rslt)
      (map nil
        #'(lambda (gmsm)
            (when (plusp dmns)
              (dotimes (i (1+ dmns))
                (with-absm (dgop gmsm2) (face smst i dmns gmsm)
                  (push dgop rslt)
                  (setf rslt (native-gnrt core smst (- dmns 1 (logcount dgop))
                                          gmsm2 rslt)))))
            (setf rslt
              (revappend
               (if (zerop dmns)
                   (list 0)
                 (native-cmbn core smst (gnrt-? (bndr smst) dmns gmsm)))
               rslt)))
        (svref simplices dmns)))
    (let ((rslt (native-send core "kz_space" (nreverse rslt))))
      (assert (= number rslt))
      rslt)))

(DEFUN NATIVE-MRPH (core mrph)
  (declare (type morphism mrph))
  (or (gethash mrph (nc-mrphs core))
      (setf (gethash mrph (nc-mrphs core))
        (native-send core "kz_mrph"
          (cons (if (eq :cmbn (strt mrph)) 0 1)
                (native-mrph-code core mrph))))))

(DEFUN NATIVE-MRPH-CODE (core mrph)
  (flet ((m (mrph) (native-mrph core mrph))
         (s (smst) (native-space core smst))
         (dgnl (smst)
           (unless (eq 'diagonal (first (orgn (dgnl smst))))
             (native-unknown (list 'coproduct (dgnl smst))))
           (native-mrph core (dgnl smst))))
    (destructuring-bind (&optional maker arg1 arg2 &rest rest) (orgn mrph)
      (case maker
        (zero-mrph (list 0))
        (idnt-mrph (list 1))
        (opps (list 2 1 -1 (m arg1)))
        (n-mrph (list 2 1 arg1 (m arg2)))
        (2mrph-add (list 2 2 1 (m arg1) 1 (m arg2)))
        (2mrph-sbtr (list 2 2 1 (m arg1) -1 (m arg2)))
        (2mrph-cmps (list 3 (m arg1) (m arg2)))
        (change-sorc-trgt (list 2 1 1 (m arg1)))
        (bpl-*-sigma (list 4 (m arg1) (m arg2)))
        (dffr (native-dffr-code core arg1))
        (diagonal (list 6 (s arg1)))
        (aw (list 7 (s arg1) (s arg2)))
        (eml (list 8))
        ((chcm-vf-reduction-f chcm-vf-reduction-g)
         ;; the target must be the bar construction of the same group
         (unless (and (eq 'classifying-space (first (orgn arg1)))
                      (eq 'add (first (orgn (first rest))))
                      (equal (list 'vrtc-bar (second (orgn arg1)))
                             (orgn (second (orgn (first rest))))))
           (native-unknown (orgn mrph)))
         (list (if (eq maker 'chcm-vf-reduction-f) 26 27)
               (s arg1) (m (dffr arg1)) (m (chcm-vf-reduction-h arg1 arg2))))
        (chcm-vf-reduction-h
         (when (eq 'classifying-space (first (orgn arg1)))
           ;; the only vector field used here is the one of CS-VF
           (return-from native-mrph-code (list 28 (s arg1) (m (dffr arg1)))))
         (unless (and (eq arg2 #'ez-vf)
                      (eq 'crts-prdc (first (orgn arg1))))
           (native-unknown (orgn mrph)))
         (list 9 (m (dffr arg1))))
        (dtau-d (list 10 (s arg1) (s (loop-space arg1))))
        (crts-contraction
         (list* 11 (s arg1) (native-bspn core arg1)))
        (tnsr-prdc
         (list 13 (m arg1) (m arg2) (if (oddp (degr arg2)) 1 0)))
        (cobar-hrzn-dffr
         (unless (eq 'diagonal (first (orgn (cprd arg1))))
           (native-unknown (list 'coproduct (cprd arg1))))
         (list 15 (m (cprd arg1))))
        (vrtc-cobar (list 16 (m arg1)))
        (hmtp-vrtc-cobar (list 17 (m arg1) (m arg2)))
        (ls-hat-left-perturbation (list 18 (dgnl arg1)))
        (ls-pre-left-hmeq-left-reduction-f (list 19))
        (ls-left-hmeq-left-reduction-g (list* 20 (native-bspn core arg1)))
        (ls-pre-left-hmeq-left-reduction-h (list 21))
        (ls-pre-left-hmeq-right-reduction-f (list 22))
        (ls-pre-left-hmeq-right-reduction-g (list* 23 (native-bspn core arg1)))
        (chml-clss (native-class-code core mrph arg2))
        (fibration-dtau-d (list 25 (s (fibration-total arg1))))
        (bar-hrzn-dffr (list 30 (m (aprd arg1))))
        ((vrtc-bar bar) (list 31 (m arg1)))
        (hmtp-vrtc-bar (list 32 (m arg1) (m arg2)))
        (bar-aprd (list 33))
        (algebra-product
         (unless (eq 'circle (first (orgn arg1)))
           (native-unknown (list 'product 'of arg1 (orgn arg1))))
         (list 34))
        (group-multiplication (list 35 (s arg1)))
        ((k-z-1-grml k-z2-1-grml) (list 35 (s (trgt mrph))))
        (kz1-rdct-f (list 36))
        (kz1-rdct-g (list 37))
        (kz1-rdct-h (list 38))
        (zm1-rdct-f (list 41 arg1))
        (zm1-rdct-g (list 42 arg1))
        (zm1-rdct-h (list 43 arg1))
        (cmps (native-cmps-code core arg1 arg2 (first rest)))
        (t (native-unknown (list* 'morphism maker arg1 arg2 rest)))))))

(DEFUN NATIVE-CLASS-CODE (core mrph first)
  ;; a cohomology class is given by its values on the basis
  (let ((chcm (sorc mrph)) (values +empty-list+) (zeros +empty-list+)
        (nvalues 0) (nzeros 0))
    (dolist (gnrt (basis chcm first))
      (let ((list (cmbn-list (gnrt-? mrph first gnrt))))
        (cond (list
               (incf nvalues)
               (push (cffc (first list)) values)
               (setf values (native-gnrt core chcm first gnrt values)))
              (t
               (incf nzeros)
               (setf zeros (native-gnrt core chcm first gnrt zeros))))))
    (append (list 24 first nvalues) (nreverse values)
            (list nzeros) (nreverse zeros))))

(DEFUN NATIVE-BLOCKS (degr &rest blocks)
  ;; blocks = list of (source part, target part, sign, morphism number), the
  ;; parts B, C, D of a bicone are 1, 2, 3, and 0 is for another chain complex.
  (list* 39 degr (length blocks) (apply #'append blocks)))

(DEFUN NATIVE-CMPS-CODE (core hmeq1 hmeq2 component)
  ;; see (METHOD CMPS EQUIVALENCE EQUIVALENCE)
  (flet ((m (&rest mrphs)
           (reduce #'(lambda (m1 m2) (native-send core "kz_mrph" (list 0 3 m1 m2)))
                   (mapcar #'(lambda (mrph) (native-mrph core mrph)) mrphs)
                   :from-end t)))
    (with-slots ((f1 lf) (g1 lg) (h1 lh) (f2 rf) (g2 rg) (h2 rh)) hmeq1
    (with-slots ((f3 lf) (g3 lg) (h3 lh) (f4 rf) (g4 rg) (h4 rh)) hmeq2
      (ecase component
        (lf (native-blocks 0 (list 1 0 1 (m f1))))
        (rf (native-blocks 0 (list 3 0 1 (m f4))))
        (lg (native-blocks 0 (list 0 1 1 (m g1)) (list 0 3 -1 (m g3 f2 g1))))
        (rg (native-blocks 0 (list 0 3 1 (m g4)) (list 0 1 -1 (m g2 f3 g4))))
        (lh (native-blocks 1 (list 1 1 1 (m h1)) (list 1 3 -1 (m g3 f2 h1))
                           (list 2 3 1 (m g3)) (list 3 3 1 (m h3))))
        (rh (native-blocks 1 (list 3 3 1 (m h4)) (list 3 1 -1 (m g2 f3 h4))
                           (list 2 1 1 (m g2)) (list 1 1 1 (m h2)))))))))

(DEFUN NATIVE-DFFR-CODE (core chcm)
  (destructuring-bind (&optional maker arg1 arg2 &rest rest) (orgn chcm)
    (declare (ignore rest))
    (cond ((typep chcm 'simplicial-set)
           (list 5 (native-space core chcm)))
          (t
           (case maker
             (add (list 2 2 1 (native-mrph core (dffr arg1))
                        1 (native-mrph core arg2)))
             (tnsr-prdc (list 12 (native-mrph core (dffr arg1))
                              (native-mrph core (dffr arg2))))
             (vrtc-cobar (list 14 (native-mrph core (dffr arg1))))
             (circle (list 0))
             (zm-periodic (list 40 arg1))
             (vrtc-bar (list 29 (native-mrph core (dffr arg1))))
             (bicone
              (flet ((m (mrph) (native-mrph core mrph)))
                (native-blocks -1
                  (list 1 1 1 (m (dffr (tcc arg1)))) (list 1 2 1 (m (f arg1)))
                  (list 2 2 -1 (m (dffr (bcc arg1))))
                  (list 3 2 1 (m (f arg2))) (list 3 3 1 (m (dffr (tcc arg2)))))))
             (t (native-unknown (list 'differential 'of chcm (orgn chcm)))))))))

(DEFUN NATIVE-? (core mrph cmbn)
  ;; the image of a combination, computed by the native core
  (declare (type native-core core) (type morphism mrph) (type cmbn cmbn))
  (the cmbn
    (let* ((number (native-mrph core mrph))
           (degr (cmbn-degr cmbn))
           (data (coerce (native-cmbn core (sorc mrph) cmbn)
                         '(simple-array (signed-byte 64) (*)))))
      (sb-sys:with-pinned-objects (data)
        (when (minusp (native-call "kz_eval" sb-alien:long
                        (sb-sys:system-area-pointer (nc-handle core))
                        (sb-alien:long number)
                        (sb-alien:long degr)
                        (sb-sys:system-area-pointer (sb-sys:vector-sap data))
                        (sb-alien:long (length data))))
          (native-error core)))
      (native-read-cmbn core (+ degr (degr mrph)) (cmpr (trgt mrph))))))

(DEFUN NATIVE-STATISTICS (core)
  ;; :BYTES = the memory of the results and of the generators,
  ;; :MEMORY = the memory of all the tables of the core
  (let ((data (make-array 4 :element-type '(signed-byte 64) :initial-element 0)))
    (sb-sys:with-pinned-objects (data)
      (native-call "kz_statistics" sb-alien:long
                   (sb-sys:system-area-pointer (nc-handle core))
                   (sb-sys:system-area-pointer (sb-sys:vector-sap data))))
    (list :results (aref data 0) :generators (aref data 1) :bytes (aref data 2)
          :memory (aref data 3))))

(DEFVAR *NATIVE-CLOCK* 0)
(DECLAIM (type fixnum *native-clock*))
;; for the order of use of the cores

(DEFVAR *NATIVE-MEMORY-CHECKED* 0)
;; the internal real time of the last check of NATIVE-LIMIT-MEMORY

(DEFVAR *NATIVE-MEMORY-INTERVAL* 1/2)
;; the seconds between two checks of NATIVE-LIMIT-MEMORY at least

(DEFUN NATIVE-LIMIT-MEMORY (chcm)
  ;; before a boundary of chcm: the cores used least recently are released while
  ;; the memory of the cores exceeds *NATIVE-MEMORY*, the core of chcm at last.
  ;; Twice a second at most, see *NATIVE-MEMORY-INTERVAL*: a boundary of a small
  ;; complex is much faster than the statistics of the cores.
  (let ((limit (native-memory-limit))
        (now (get-internal-real-time)))
    (when (and limit
               (>= (- now *native-memory-checked*)
                   (* *native-memory-interval* internal-time-units-per-second)))
      (setf *native-memory-checked* now)
      (let* ((cores (loop for key being the hash-keys of *native-cores*
                            using (hash-value core)
                          when (typep core 'native-core)
                            collect (list (if (eq key chcm) most-positive-fixnum (nc-used core))
                                          key
                                          (getf (native-statistics core) :memory))))
             (total (reduce #'+ cores :key #'third)))
        (when (> total limit)
          (dolist (entry (sort cores #'< :key #'first))
            (when (<= total limit)
              (return))
            (destructuring-bind (used key memory) entry
              (declare (ignore used))
              (let ((after (and (eq key chcm) *native-compact*
                                (native-compact (gethash key *native-cores*)))))
                (when (and after (> after (floor limit 2)))
                  (setf after nil))
                (when *native-verbose*
                  (format t "~&;; The native cores use ~,1F GB: ~:[a core of ~,1F GB is released~;~
                             the current one (~,1F GB) ~:[starts again~;keeps ~,1F GB~]~].~%"
                    (/ total (expt 2.0 30)) (eq key chcm) (/ memory (expt 2.0 30))
                    after (and after (/ after (expt 2.0 30))))
                  (finish-output))
                (decf total (- memory (or after 0)))
                (unless after
                  (native-release key))))))))))

(DEFUN NATIVE-SET-BOUND (core)
  ;; see *NATIVE-BOUND*; the library is called only if the bound changes
  (let ((bound (if (eq *native-bound* t) (native-memory-limit) *native-bound*)))
    (unless (eql bound (nc-bound core))
      (destructuring-bind (ratio share) (or *native-compact* '(0 0))
        (native-call "kz_bound" sb-alien:long
                     (sb-sys:system-area-pointer (nc-handle core))
                     (sb-alien:long (or bound 0))
                     (sb-alien:long (round (* 100 ratio)))
                     (sb-alien:long (floor (* share (or bound 0))))
                     (sb-alien:long *native-bound-interval*)))
      (setf (nc-bound core) bound))))

(DEFUN NATIVE-COMPACTIONS (core)
  ;; the compactions of the core inside a boundary, see *NATIVE-BOUND*
  (native-call "kz_compactions" sb-alien:long
               (sb-sys:system-area-pointer (nc-handle core))))

(DEFUN NATIVE-COMPACT (core)
  ;; see *NATIVE-COMPACT*: -> the memory of the core afterwards, or NIL if the
  ;; library could not do it
  (destructuring-bind (ratio share) *native-compact*
    (and (>= (native-call "kz_compact" sb-alien:long
                          (sb-sys:system-area-pointer (nc-handle core))
                          (sb-alien:long (round (* 100 ratio)))
                          (sb-alien:long (floor (* share (or (native-memory-limit)
                                                             (getf (native-statistics core) :memory))))))
             0)
         (getf (native-statistics core) :memory))))

;;;
;;; The interface with CHCM-MAT.
;;;

(DEFUN NATIVE-CORE (chcm degr)
  ;; the same core is used again for the next degrees, its results too
  (native-limit-memory chcm)
  (let ((core (gethash chcm *native-cores*)))
    (unless (and (typep core 'native-core)
                 (<= (+ degr 4) (nc-dmns core)))
      (native-release chcm)
      (setf core (make-native (+ degr 8)))
      (native-mrph core (dffr chcm))
      (setf (gethash chcm *native-cores*) core)
      (when *native-verbose*
        (format t "~&;; Using the native core.~%")))
    (setf (nc-used core) (incf *native-clock*))
    (native-set-bound core)
    core))

;;;
;;; Elementary divisors, for BNDR-DIVISORS.
;;;

(DEFUN NATIVE-SMITH-RESULT (out nlig ncol)
  (declare (type (simple-array (signed-byte 64) (*)) out) (type fixnum nlig ncol))
  (let ((k 0) (powers nil)
        (unit-rows (make-array (1+ nlig) :element-type 'bit :initial-element 0))
        (unit-cols (make-array (1+ ncol) :element-type 'bit :initial-element 0)))
    (declare (type fixnum k))
    (flet ((next () (prog1 (aref out k) (incf k))))
      (let ((rank (next)))
        (dotimes (j (next))
          (let* ((p (next))
                 (exponents (loop repeat (next) collect (next))))
            (push (cons p exponents) powers)))
        (dotimes (j (next)) (setf (sbit unit-rows (next)) 1))
        (dotimes (j (next)) (setf (sbit unit-cols (next)) 1))
        ;; the exponents are increasing: the largest go to the last divisors,
        ;; each divisor divides the next one
        (let ((n (reduce #'max powers :key #'(lambda (pe) (length (cdr pe)))
                         :initial-value 0)))
          (values
           (loop for j below n
                 collect (let ((d 1))
                           (dolist (pe powers d)
                             (let ((i (- j (- n (length (cdr pe))))))
                               (when (>= i 0)
                                 (setf d (* d (expt (car pe) (nth i (cdr pe))))))))))
           rank unit-rows unit-cols))))))

(DEFUN NATIVE-SMITH-INTR (rows ncol)
  (declare (type simple-vector rows) (type fixnum ncol))
  (let ((nlig (1- (length rows))) (nterms 0))
    (declare (type fixnum nlig nterms))
    (do ((i 1 (1+ i)))
        ((> i nlig))
      (dolist (term (svref rows i))
        (unless (typep (cdr term) '(signed-byte 62))
          (return-from native-smith-intr nil))
        (incf nterms)))
    (when (< nterms *native-smith-threshold*)
      (return-from native-smith-intr nil))
    (let ((data (make-array (+ 2 nlig (* 2 nterms)) :element-type '(signed-byte 64)))
          (k 2)
          (cap (+ 16 (* 3 (+ nlig ncol)))))
      (declare (type fixnum k cap))
      (setf (aref data 0) nlig (aref data 1) ncol)
      (do ((i 1 (1+ i)))
          ((> i nlig))
        (let ((row (svref rows i)))
          (setf (aref data k) (length row))
          (incf k)
          (dolist (term row)
            (setf (aref data k) (car term)
                  (aref data (1+ k)) (cdr term))
            (incf k 2))))
      (loop
        (let* ((out (make-array cap :element-type '(signed-byte 64)))
               (n (sb-sys:with-pinned-objects (data out)
                    (native-call "kz_smith" sb-alien:long
                                 (sb-sys:system-area-pointer (sb-sys:vector-sap data))
                                 (sb-alien:long (length data))
                                 (sb-alien:long (or *native-threads* 0))
                                 (sb-sys:system-area-pointer (sb-sys:vector-sap out))
                                 (sb-alien:long cap)))))
          (declare (type fixnum n))
          (cond ((= n -1)
                 (when *native-verbose*
                   (format t "~&;; The library cannot reduce this matrix.~%"))
                 (return nil))
                ((< n -1) (setf cap (- -2 n)))
                (t (return (native-smith-result out nlig ncol)))))))))

) ;; #+sbcl

(DEFUN NATIVE-SMITH (rows ncol)
  ;; ROWS: a vector, from 1, of the rows of a matrix, lists of (column . value),
  ;; the columns increasing.  -> as SPRS-DIVISORS, or NIL if the library is not
  ;; used.  The vector is not modified.
  (declare (type simple-vector rows) (type fixnum ncol) (ignorable rows ncol))
  (when (and *native* (native-available-p))
    #+(and sbcl 64-bit)
    (native-smith-intr rows ncol)))

(DEFUN NATIVE-BNDR (chcm degr gnrt)
  ;; the boundary of a generator computed by the native core, or NIL
  (declare (type chain-complex chcm) (type fixnum degr) (type gnrt gnrt)
           (ignorable degr gnrt))
  (the (or null cmbn)
    (handler-bind
        ((native-unknown
          #'(lambda (condition)
              (when *native-verbose*
                (format t "~&;; ~A~%" condition))
              (unless (eq *native* t)
                (native-release chcm)
                (setf (gethash chcm *native-cores*) :lisp)
                (return-from native-bndr nil)))))
      #+(and sbcl 64-bit)
      (native-? (native-core chcm degr) (dffr chcm) (term-cmbn degr 1 gnrt))
      #-(and sbcl 64-bit)
      (native-unknown "there is no native core for this Lisp"))))

(DEFUN MAT-BNDR (chcm degr gnrt)
  ;; the boundary of a generator, for CHCM-MAT: in Lisp at first, then by the
  ;; native core if many results are needed and if it is possible.
  (declare (type chain-complex chcm) (type fixnum degr) (type gnrt gnrt))
  (the cmbn
    (let ((state (cond ((null *native*) :lisp)
                       ((eq *native* t) :native)
                       (t (gethash chcm *native-cores* *native-threshold*)))))
      (when (typep state 'fixnum)
        (catch 'native-needed
          (let ((*native-countdown* state)
                ;; its contents would be wrong after a THROW
                (*start-stack* *start-stack*))
            (let ((rslt (? chcm degr gnrt)))
              (setf (gethash chcm *native-cores*) *native-countdown*)
              (return-from mat-bndr rslt))))
        (unless (native-available-p)
          (setf state :lisp
                (gethash chcm *native-cores*) :lisp)))
      ;; no countdown here, even inside the computation of another matrix
      (let ((*native-countdown* nil))
        (or (and (not (eq state :lisp))
                 (native-bndr chcm degr gnrt))
            (? chcm degr gnrt))))))
