;;;  CHAIN-COMPLEXES  CHAIN-COMPLEXES  CHAIN-COMPLEXES  CHAIN-COMPLEXES
;;;  CHAIN-COMPLEXES  CHAIN-COMPLEXES  CHAIN-COMPLEXES  CHAIN-COMPLEXES
;;;  CHAIN-COMPLEXES  CHAIN-COMPLEXES  CHAIN-COMPLEXES  CHAIN-COMPLEXES

(IN-PACKAGE #:cat-9)

(PROVIDE "chain-complexes")

(DEFVAR *LIST-LIST* +empty-list+)

(DEFUN CAT-INIT ()
  (declare (special *idnm-counter* *results-n* *results-cmlt-tm*))
  (setf *idnm-counter* 0 *results-n* 0 *results-cmlt-tm* 0.0)
  (map nil #'(lambda (listname)
               (declare (symbol listname))
               (setf (symbol-value listname) +empty-list+))
    *list-list*)
  (native-release)
  (done))

(DEFUN HOW-MANY-OBJECTS ()
   (mapc #'(lambda (symbol)
              (declare (type (or string symbol) symbol))
              (let ((length (length (eval symbol))))
                 (declare (type fixnum length))
                 (setf symbol (symbol-name symbol))
                 (setf symbol (subseq symbol 1 (- (length symbol) 6)))
                 (format t "~%~6D ~As" length symbol)))
      *list-list*)
   (done))

(DEFUN ALL-OBJECTS ()
  (let ((object-list
	 (sort (delete-duplicates
		  (mapcan #'(lambda (symbol)
			      (copy-list (eval symbol)))
			  *list-list*)
		  :test #'eq)
	       #'< :key #'idnm)))
    (declare (list object-list))
    (dolist (item object-list)
      (format t "~%~A = ~A" item (orgn item))))
  (done))

(DEFUN KD (idnm)
  (declare (type fixnum idnm))
  (dolist (list *list-list*)
    (let ((found (find idnm (eval list) :key #'idnm)))
      (when found
	(format t "~%Object: ~A
~3TOrigin: ~A~2%" found (orgn found))
	(return-from kd (values))))))

(DEFUN K (idnm)
  (declare (type fixnum idnm))
  (dolist (list *list-list*)
    (let ((found (find idnm (eval list) :key #'idnm)))
      (when found
	(return-from k found)))))

(DEFUN KD2 (idnm)
  (declare (type fixnum idnm))
  (let ((k-list (k idnm)))
    (declare (list k-list))
    (unless k-list
      (return-from kd2 nil))
    (setf k-list (list k-list))
    (do ((idnm (1- idnm) (1- idnm)))
	((zerop idnm))
      (declare (type fixnum idnm))
      (let ((found (find-if
		     #'(lambda (item)
			 (declare (type (or chain-complex morphism) item))
			 (member (k idnm) (orgn item)))
		     k-list)))
	(declare (type (or null chain-complex morphism) found))
	(when found
	  (push (k idnm) k-list))))
    (mapc #'kd (nreverse (mapcar #'idnm k-list)))))


(DEFVAR *CHCM-LIST*)
(SETF *CHCM-LIST* +empty-list+)
(PUSHNEW '*CHCM-LIST* *list-list*)

(DEFMETHOD PRINT-OBJECT ((chcm chain-complex) stream)
 (the chain-complex
   (progn
      (format stream "[K~D Chain-Complex]" (idnm chcm))
      chcm)))

(DEFUN CHCM (idnm)
   (declare (type fixnum idnm))
   (the (or chain-complex null)
      (find idnm *chcm-list* :key #'idnm)))

(DEFPARAMETER +MAXIMAL-DIMENSION+ 22)
;; only the initial size of the tables, see MRPH-RSLT-STORE

(DEFVAR *MRPH-LIST*)
(SETF *MRPH-LIST* +empty-list+)
(PUSHNEW '*MRPH-LIST* *list-list*)

(DEFGENERIC ?2 (arg1 arg2))

(DEFMETHOD ?2 ((mrph morphism) cmbn)
   (declare (type cmbn cmbn))
   (the cmbn
      (cmbn-? mrph cmbn)))

(DEFMETHOD ?2 ((chcm chain-complex) cmbn)
   (declare
      (type cmbn cmbn))
   (the cmbn
      (cmbn-? (dffr1 chcm) cmbn)))

(DEFGENERIC ?3 (arg1 arg2 arg3))

(DEFMETHOD ?3 ((mrph morphism) degr gnrt)
   (declare
      (type fixnum degr)
      (type gnrt gnrt))
   (the cmbn
      (gnrt-? mrph degr gnrt)))

(DEFMETHOD ?3 ((chcm chain-complex) degr gnrt)
   (declare
      (type fixnum degr)
      (type gnrt gnrt))
   (gnrt-? (dffr1 chcm) degr gnrt))

(DEFMETHOD PRINT-OBJECT ((mrph morphism) stream)
   (the morphism
      (progn
	(if (eq (first (orgn (trgt mrph))) 'z-chcm)
	    (format stream "[K~D Cohomology-Class on K~D of degree ~D]"
		    (idnm mrph) (idnm (sorc mrph)) (- (degr mrph)))
	  (format stream "[K~D Morphism (degree ~D): K~D -> K~D]"
		  (idnm mrph) (degr mrph)
		  (idnm (sorc mrph)) (idnm (trgt mrph))))
         mrph)))

(DEFUN MRPH (n)
   (declare (type fixnum n))
   (the (or morphism null)
      (find n *mrph-list* :key #'idnm)))

(DEFUN BUILD-CHCM (&key cmpr basis bsgn intr-dffr strt orgn)
   (declare
      (type cmprf cmpr)
      (type basis basis)
      (type gnrt bsgn)
      (type intr-mrph intr-dffr)
      (type strt strt)
      (type list orgn))
   (the chain-complex
      (progn
         (let ((already (find orgn *chcm-list* :test #'equal :key #'orgn)))
            (declare (type (or chain-complex null) already))
            (when already
               (return-from build-chcm already)))
         (unless basis
            (setf basis :locally-effective))
         (let ((chcm (make-instance 'chain-complex
                        :cmpr cmpr
                        :basis basis
                        :bsgn bsgn
                        :orgn orgn)))
            (declare (type chain-complex chcm))
            (setf (slot-value chcm 'dffr)
                  (build-mrph
                     :sorc chcm :trgt chcm :degr -1
                     :intr intr-dffr :strt strt
                     :orgn `(dffr ,chcm)))
            (setf (slot-value chcm 'grmd) chcm)
            (development-check-hook chcm)
            (push chcm *chcm-list*)
            chcm))))

(DEFUN BASIS2 (object n)         ;;;
   (declare
      (type t object)
      (type fixnum n))
   (the list
      (with-slots (basis) object
         (declare (type basis basis))
         (when (eq :locally-effective basis)
            (error "The object ~A is locally-effective." object))
         (funcall basis n))))

(DEFUN BUILD-MRPH (&key sorc trgt degr intr strt orgn)
   (declare
      (type chain-complex sorc)
      ;; Sometimes the trgt is temporarily nil.
      (type (or null chain-complex) trgt)
      (type fixnum degr)
      (type (or intr-mrph null) intr)
      (type strt strt)
      (list orgn))
   (the morphism
      (progn
         (let ((already (find orgn *mrph-list* :test #'equal :key #'orgn)))
            (declare (type (or morphism null) already))
            (when already
               (return-from build-mrph already)))
         (let ((mrph (make-instance 'morphism
                       :sorc sorc :trgt trgt :degr degr
                       :intr intr :strt strt
                       :orgn orgn)))
           (declare (type morphism mrph))
           (setf (slot-value mrph 'rslts)
             (ecase strt
               ((:gnrt :rcrs) (make-rslts sorc))
               (:cmbn nil)))
           (unless trgt
             (slot-makunbound mrph 'trgt))
           (push mrph *mrph-list*)
           mrph))))

;;; FUNCTIONS

;; The *start-stack* variable maintains a stack used to compute
;; the time *locally* used to compute some image

(DEFVAR *START-STACK* +empty-list+)
;; The clock measuring the computing time of each result (used to choose which
;; results CLEAN-RESULTS forgets), in internal time units.  It is read twice per
;; computed result, so it must be cheap: with SBCL, GET-INTERNAL-RUN-TIME costs
;; ~700 ns, and GET-INTERNAL-REAL-TIME is cheap but has a 1 ms resolution, too
;; coarse here.  The monotonic clock is cheap and precise; it measures elapsed
;; time, not CPU time.

(DECLAIM (INLINE RESULT-CLOCK))
(DEFUN RESULT-CLOCK ()
  #+sbcl
  (multiple-value-bind (seconds nanoseconds)
      (sb-unix:clock-gettime sb-unix:clock-monotonic)
    (declare (type (unsigned-byte 32) seconds nanoseconds))
    (the fixnum
      (+ (* seconds internal-time-units-per-second)
         (truncate nanoseconds
                   (truncate 1000000000 internal-time-units-per-second)))))
  #-sbcl
  (get-internal-run-time))

(DEFPARAMETER +TOO-MUCH-TIME+ -1)

(DEFVAR *RESULTS-MAX* (expt 10 7))

(DEFVAR *RESULTS-COEF* 0.5)
(DEFVAR *RESULTS-CMLT-TM* 0.0)
(DEFVAR *RESULTS-N* 0)

(DEFVAR *RESULTS-VERBOSE* t)

;;;
;;; GENERATOR NUMBERING
;;;
;;; In each degree, a chain complex numbers the generators its morphisms are
;;; applied to: 0, 1, 2...  The memoized results of a morphism are then a plain
;;; vector indexed by these numbers.  The numbering is shared by every morphism
;;; with the same source, so a generator is stored and hashed once, not once
;;; per morphism.
;;;
;;; A number is found by hashing the structure of the generator, but equality
;;; is always decided by the comparison function of the chain complex.  If two
;;; equal generators had different hashes, they would only get two numbers
;;; (a result computed twice), never a wrong result.
;;;
;;; Numbers say nothing about the *order* of generators: combinations are
;;; still sorted by the comparison function.
;;;

(DEFTYPE GNRT-HASH () '(unsigned-byte 32))

(DEFMACRO MIX-HASH (hash item)
  `(let ((x (logand (+ (* (the gnrt-hash ,hash) 16777619)
                       (the gnrt-hash ,item))
                    #xFFFFFFFF)))
     (declare (type gnrt-hash x))
     (logxor x (ash x -15))))

(DEFGENERIC OTHER-GNRT-HASH (gnrt)
  ;; for the generator types unknown here; any constant is correct, only slow.
  (:method ((gnrt t)) 1)
  (:method ((gnrt number)) (logand (sxhash gnrt) #xFFFFFFFF))
  (:method ((gnrt character)) (logand (sxhash gnrt) #xFFFFFFFF))
  (:method ((gnrt string)) (logand (sxhash gnrt) #xFFFFFFFF)))

(DEFUN GNRT-HASH (gnrt)
  (declare (type gnrt gnrt))
  (the gnrt-hash
    (macrolet ((fields (seed &rest items)
                 (let ((form seed))
                   (dolist (item items form)
                     (setf form `(mix-hash ,form (gnrt-hash ,item)))))))
      (typecase gnrt
        (fixnum (logand (logxor gnrt (ash gnrt -32)) #xFFFFFFFF))
        (symbol (logand (sxhash gnrt) #xFFFFFFFF))
        (cons (let ((hash 3))
                (declare (type gnrt-hash hash))
                (loop
                  (setf hash (mix-hash hash (gnrt-hash (car gnrt))))
                  (setf gnrt (cdr gnrt))
                  (unless (consp gnrt)
                    (return (if gnrt (mix-hash hash (gnrt-hash gnrt)) hash))))))
        (absm (fields 5 (dgop gnrt) (gmsm gnrt)))
        (crpr (fields 7 (dgop1 gnrt) (gmsm1 gnrt) (dgop2 gnrt) (gmsm2 gnrt)))
        (tnpr (fields 11 (degr1 gnrt) (gnrt1 gnrt) (degr2 gnrt) (gnrt2 gnrt)))
        (loop (fields 13 (loop-list gnrt)))
        (allp (fields 17 (allp-list gnrt)))
        (gbar (fields 19 (gbar-dmns gnrt) (gbar-list gnrt)))
        (abar (fields 23 (abar-list gnrt)))
        (cone (fields 29 (conx gnrt) (icon gnrt)))
        (bicn (fields 31 (bcnx gnrt) (ibicn gnrt)))
        (t (other-gnrt-hash gnrt))))))

(DEFSTRUCT (GNRT-TABLE (:constructor make-gnrt-table ()))
  ;; number -> generator, number -> hash
  (gnrts (make-array 0) :type simple-vector)
  (hashes (make-array 0 :element-type 'gnrt-hash)
          :type (simple-array gnrt-hash (*)))
  ;; open addressing hash index: 1 + number, or 0 if free; the size is a
  ;; power of 2, at most half used
  (index (make-array 0 :element-type 'gnrt-hash)
         :type (simple-array gnrt-hash (*)))
  (count 0 :type fixnum)
  ;; incremented when the generators are renumbered
  (version 0 :type fixnum)
  ;; every result store using this numbering
  (stores +empty-list+ :type list))

(DEFSTRUCT (RSLT-STORE (:constructor make-rslt-store (table)))
  (table nil :type gnrt-table)
  ;; number -> result (nil = not stored), number -> computing time
  (cmbns (make-array 0) :type simple-vector)
  (rntms (make-array 0 :element-type 'single-float)
         :type (simple-array single-float (*)))
  (count 0 :type fixnum))

(DEFUN MAKE-RSLTS (chcm)
  ;; the (empty) result stores of a new morphism of source chcm
  (declare (type chain-complex chcm))
  (the simple-vector
    (let ((tables (or (gnrt-tables chcm)
                      (setf (gnrt-tables chcm)
                        (map-into (make-array +maximal-dimension+)
                                  #'make-gnrt-table)))))
      (declare (type simple-vector tables))
      (map 'simple-vector
        #'(lambda (table)
            (declare (type gnrt-table table))
            (let ((store (make-rslt-store table)))
              (push store (gnrt-table-stores table))
              store))
        tables))))

(DEFUN MRPH-RSLT-STORE (mrph degr)
  ;; the result store of a morphism for a degree; the vectors are extended for
  ;; the degrees which are greater than foreseen
  (declare (type morphism mrph) (type fixnum degr))
  (the rslt-store
    (let ((stores (rslts mrph)))
      (declare (type simple-vector stores))
      (unless (< degr (length stores))
        (let* ((size (max (1+ degr) (+ 10 (length stores))))
               (sorc (sorc mrph))
               (tables (gnrt-tables sorc))
               (old (length stores)))
          (declare (type simple-vector tables) (type fixnum size old))
          (when (< (length tables) size)
            (let ((new (make-array size)))
              (replace new tables)
              (loop for i from (length tables) below size
                    do (setf (svref new i) (make-gnrt-table)))
              (setf tables new
                (slot-value sorc 'gnrt-tables) new)))
          (setf stores (replace (make-array size) stores))
          (loop for i from old below size
                do (let ((store (make-rslt-store (svref tables i))))
                     (push store (gnrt-table-stores (svref tables i)))
                     (setf (svref stores i) store)))
          (setf (slot-value mrph 'rslts) stores)))
      (svref stores degr))))

(DEFUN GNRT-TABLE-REINDEX (table size)
  (declare (type gnrt-table table) (type fixnum size))
  (let ((index (make-array size :element-type 'gnrt-hash :initial-element 0))
        (hashes (gnrt-table-hashes table))
        (mask (1- size)))
    (declare (type fixnum mask))
    (dotimes (number (gnrt-table-count table))
      (declare (type fixnum number))
      (let ((i (logand (aref hashes number) mask)))
        (declare (type fixnum i))
        (loop (when (zerop (aref index i)) (return))
              (setf i (logand (1+ i) mask)))
        (setf (aref index i) (1+ number))))
    (setf (gnrt-table-index table) index)))

(DEFUN GNRT-NUMBER (cmpr gnrt table)
  ;; the number of gnrt, a new one if necessary
  (declare (type cmprf cmpr) (type gnrt gnrt) (type gnrt-table table))
  (the fixnum
    (let ((hash (gnrt-hash gnrt))
          (count (gnrt-table-count table)))
      (declare (type gnrt-hash hash) (type fixnum count))
      (when (>= (* 2 (1+ count)) (length (gnrt-table-index table)))
        (gnrt-table-reindex table (max 16 (* 2 (length (gnrt-table-index table))))))
      (let* ((index (gnrt-table-index table))
             (mask (1- (length index)))
             (i (logand hash mask)))
        (declare (type fixnum mask i))
        (loop
          (let ((number (1- (aref index i))))
            (declare (type fixnum number))
            (when (minusp number)
              (return))
            (when (= hash (aref (gnrt-table-hashes table) number))
              (let ((other (svref (gnrt-table-gnrts table) number)))
                (when (or (eq gnrt other)
                          (eq :equal (funcall cmpr gnrt other)))
                  (return-from gnrt-number number)))))
          (setf i (logand (1+ i) mask)))
        (when (= count (length (gnrt-table-gnrts table)))
          (let ((size (max 8 (* 2 count))))
            (setf (gnrt-table-gnrts table)
              (replace (make-array size :initial-element nil)
                       (gnrt-table-gnrts table))
              (gnrt-table-hashes table)
              (replace (make-array size :element-type 'gnrt-hash :initial-element 0)
                       (gnrt-table-hashes table)))))
        (setf (svref (gnrt-table-gnrts table) count) gnrt
          (aref (gnrt-table-hashes table) count) hash
          (aref index i) (1+ count)
          (gnrt-table-count table) (1+ count))
        count))))

(DEFUN RSLT-STORE-GET (store number)
  (declare (type rslt-store store) (type fixnum number))
  (let ((cmbns (rslt-store-cmbns store)))
    (if (< number (length cmbns))
        (svref cmbns number)
      nil)))

(DEFUN RSLT-STORE-PUT (store number cmbn rntm)
  (declare (type rslt-store store) (type fixnum number)
           (type cmbn cmbn) (type single-float rntm))
  (unless (< number (length (rslt-store-cmbns store)))
    (let ((size (length (gnrt-table-gnrts (rslt-store-table store)))))
      (setf (rslt-store-cmbns store)
        (replace (make-array size :initial-element nil)
                 (rslt-store-cmbns store))
        (rslt-store-rntms store)
        (replace (make-array size :element-type 'single-float :initial-element 0.0)
                 (rslt-store-rntms store)))))
  (incf (rslt-store-count store))
  (setf (aref (rslt-store-rntms store) number) rntm
    (svref (rslt-store-cmbns store) number) cmbn))

(DEFUN GNRT-TABLE-PURGE (table)
  ;; Forgets the generators without any stored result, renumbers the others.
  (declare (type gnrt-table table))
  (let* ((count (gnrt-table-count table))
         (stores (gnrt-table-stores table))
         (old-numbers (make-array count :element-type 'fixnum))
         (new-count 0))
    (declare (type fixnum count new-count) (type list stores))
    (dotimes (number count)
      (declare (type fixnum number))
      (when (some #'(lambda (store) (rslt-store-get store number)) stores)
        (setf (aref old-numbers new-count) number)
        (incf new-count)))
    (unless (= new-count count)
      (let ((size (max 8 (ash 1 (integer-length new-count)))))
        (declare (type fixnum size))
        (let ((gnrts (make-array size :initial-element nil))
              (hashes (make-array size :element-type 'gnrt-hash :initial-element 0)))
          (dotimes (new new-count)
            (let ((old (aref old-numbers new)))
              (setf (svref gnrts new) (svref (gnrt-table-gnrts table) old)
                (aref hashes new) (aref (gnrt-table-hashes table) old))))
          (setf (gnrt-table-gnrts table) gnrts
            (gnrt-table-hashes table) hashes
            (gnrt-table-count table) new-count))
        (gnrt-table-reindex table (* 4 size))
        (dolist (store stores)
          (declare (type rslt-store store))
          (if (zerop (rslt-store-count store))
              (setf (rslt-store-cmbns store) (make-array 0)
                (rslt-store-rntms store) (make-array 0 :element-type 'single-float))
            (let ((cmbns (make-array size :initial-element nil))
                  (rntms (make-array size :element-type 'single-float
                                     :initial-element 0.0)))
              (dotimes (new new-count)
                (let* ((old (aref old-numbers new))
                       (cmbn (rslt-store-get store old)))
                  (when cmbn
                    (setf (svref cmbns new) cmbn
                      (aref rntms new) (aref (rslt-store-rntms store) old)))))
              (setf (rslt-store-cmbns store) cmbns
                (rslt-store-rntms store) rntms)))))
      (incf (gnrt-table-version table))))
  (values))

(DEFUN NRESULTS ()
  (the fixnum
    (let ((nrslts 0))
      (declare (type fixnum nrslts))
      (dolist (item *mrph-list*)
        (declare (type morphism item))
        (when (eq :gnrt (strt item))
          (map nil
            #'(lambda (store)
                (declare (type rslt-store store))
                (incf nrslts (rslt-store-count store)))
            (rslts item))))
      nrslts)))

(DEFUN TIME-LIST ()
  (the list
    (let ((time-list +empty-list+))
      (declare (list time-list))
      (dolist (item *mrph-list*)
        (declare (type morphism item))
        (when (eq :gnrt (strt item))
          (map nil #'(lambda (store)
                       (declare (type rslt-store store))
                       (map nil #'(lambda (rntm)
                                    (declare (type single-float rntm))
                                    (when (plusp rntm)
                                      (push rntm time-list)))
                         (rslt-store-rntms store)))
            (rslts item))))
      (sort time-list #'>))))

(DEFUN CLEAN-RESULTS (&optional (results-coef *results-coef*))
  (declare
   (single-float results-coef)
   (special *results-coef* *results-cmlt-tm* *results-n* *results-verbose*))
  (the (values )
    (let ((cut (* results-coef (/ *results-cmlt-tm* *results-n*)))
          (tables +empty-list+))
      (declare (single-float cut) (type list tables))
      (setf *results-n* 0 *results-cmlt-tm* 0.0)
      (dolist (item *mrph-list*)
        (declare (type morphism item))
        (when (eq :gnrt (strt item))
          (map nil
            #'(lambda (store)
                (declare (type rslt-store store))
                (let ((cmbns (rslt-store-cmbns store))
                      (rntms (rslt-store-rntms store)))
                  (when (plusp (rslt-store-count store))
                    (pushnew (rslt-store-table store) tables :test #'eq))
                  (dotimes (number (length cmbns))
                    (when (svref cmbns number)
                      (let ((rntm (aref rntms number)))
                        (cond ((> rntm cut)
                               (incf *results-n*)
                               (incf *results-cmlt-tm* rntm))
                              (t
                               (setf (svref cmbns number) nil
                                 (aref rntms number) 0.0)
                               (decf (rslt-store-count store)))))))))
            (rslts item))))
      (mapc #'gnrt-table-purge tables)
      (when *results-verbose*
        (format t "~%*CR* -- Cut = ~A -- N = ~A" cut *results-n*)))))

(DEFVAR *NATIVE-COUNTDOWN* nil)
(DECLAIM (type (or null fixnum) *native-countdown*))
;; NIL, or how many more results can be computed before the computation of a
;; boundary matrix goes to the native core, see native.lisp.

(DEFUN MRPH-GNRT (cmpr2 intr degr gnrt store)
  (declare
   (type intr-mrph intr)
   ;; (function (type fixnum gnrt) cmbn)
   (type cmprf cmpr2)
   (type fixnum degr)
   (type gnrt gnrt)
   (type rslt-store store)
   (special *results-n*)
   (type fixnum *results-n*))
  (the cmbn
    ;;; cmbn = image of the generator
    (let* ((table (rslt-store-table store))
           (version (gnrt-table-version table))
           (number (gnrt-number cmpr2 gnrt table))
           (found (rslt-store-get store number)))
      (declare (type gnrt-table table) (type fixnum version number)
               (type (or null cmbn) found))
      (when found
        (return-from mrph-gnrt found))
      (push (result-clock) *start-stack*)
      (let ((value (funcall intr degr gnrt))
            (runtime (- (result-clock) (pop *start-stack*))))
        (declare
         (type cmbn value)
         (integer runtime))
        (when (> runtime +too-much-time+)
            ;;; the condition deciding whether
            ;;;   storing must happen
          (unless (= version (gnrt-table-version table))
            ;; a cleaning happened during the computation
            (setf number (gnrt-number cmpr2 gnrt table)))
          (when (rslt-store-get store number)
            ;; already stored by a recursive call
            (return-from mrph-gnrt value))
          (let ((rntm (float (/ runtime internal-time-units-per-second))))
            (declare (single-float rntm))
            (incf *results-cmlt-tm* rntm)
            (rslt-store-put store number value rntm))
          (mapl #'(lambda (mark)
                    (declare (cons mark))
                    (incf (car mark) runtime))
            *start-stack*)
          (when (> (incf *results-n*) *results-max*)
            (clean-results)))
        (when (and *native-countdown*
                   (minusp (decf *native-countdown*)))
          ;; worth the native core, see native.lisp; what is stored remains valid
          (throw 'native-needed nil))
        value))))


(DEFUN MRPH-CMBN (scmpr2 tcmpr2 intr cmbn store)
  ;;; called only in case of :gnrt or :rcrs strategy.
  (declare (type intr-mrph intr)
           ;; (function (type fixnum gnrt) cmbn)
           (type cmprf scmpr2 tcmpr2)
           (type cmbn cmbn)                    ;;; cmbn is a non-zero one
           (type rslt-store store))
  (the cmbn
    (with-cmbn (degr list) cmbn
      (let ((n-cmbn-list +empty-list+))
        (declare (list n-cmbn-list))
        (do ((mark list (cdr mark)))
            ((endp mark))
          (declare (list mark))
          (push (cons (-cffc mark)
                      (mrph-gnrt scmpr2 intr degr (-gnrt mark) store))
                n-cmbn-list))
        (cmbn-cmbn tcmpr2 n-cmbn-list)))))

(DEFUN DO-CONTROL (cmpr cmbn)
   (declare
      (type cmprf cmpr)
      (type cmbn cmbn))
   (when *cmbn-control*
     (let ((list (cmbn-list cmbn)))
       (declare (list list))
       (do ((mark1 (rest list) (cdr mark1))
            (mark2 list mark1))
           ((endp mark1))
         (declare (list mark1 mark2))
         (unless (eq :less (funcall cmpr (-gnrt mark2) (-gnrt mark1)))
           (setf *wrong-cmbn* cmbn)
           (error "In the combination located by *WRONG-CMBN*, the generators:~@
                    ~A and ~A are in a wrong order." (cdar mark2)
                    (cdar mark1))))))
   cmbn)

#|
   #'s-cmpr (cmbn 0 1 'a 1 'b -1 'c))
  (do-control #'s-cmpr (cmbn 0 1 'b 1 'b -1 'c))
  (do-control #'s-cmpr (cmbn 0 1 'a 1 'b -1 'b))
  (setf *cmbn-control* nil)
  (control #'s-cmpr (cmbn 0 1 'a 1 'b -1 'b))
  (setf *cmbn-control* t)
  (control #'s-cmpr (cmbn 0 1 'a 1 'b -1 'b))
|#

#|
(DEFVAR *PROFILER-STACK*)
(SETF *PROFILER-STACK* +empty-list+)

(DEFUN PROFILER-INIT ()
   (mapc #'(lambda (mrph)
              (declare (type morphism mrph))
              (setf (wrtm mrph) 0))
      *mrph-list*))

(DEFUN PROFILER-ON ()
   (push (get-internal-run-time) *profiler-stack*))

(DEFUN PROFILER-OFF (mrph)
   (declare (type morphism mrph))
   (let ((time-spent
          (- (get-internal-run-time) (pop *profiler-stack*))))
      (declare (integer time-spent))
      (mapl #'(lambda (mark)
                 (declare (cons mark))
                 (incf (car mark) time-spent))
         *profiler-stack*)
      (incf (wrtm mrph) time-spent)))
|#

(DEFVAR *FUTURE-DISPLAY* nil)

(DEFVAR *TIME-INTERVAL* 60000)

(DEFUN GNRT-? (mrph degr gnrt)
   (declare
      (type morphism mrph)
      (type fixnum degr)
      (type gnrt gnrt))
   (the cmbn
      (progn
;;         (profiler-on)
         (when (and *future-display*
                    (> (get-internal-run-time) *future-display*))
            (format t "~%GNRT-?
~3T~A  ORGN = ~A
~3TDEGR = ~D
~3TGNRT = ~A"
               mrph (orgn mrph) degr gnrt)
            (setf *future-display* (+ (get-internal-run-time) *time-interval*)))
         (with-slots (sorc (mdegr degr) intr strt ?-clnm) mrph
            (declare
               (type chain-complex sorc)
               (type fixnum mdegr ?-clnm)
               (type intr-mrph intr)
               (type strt strt))
         (with-slots ((scmpr cmpr)) sorc
            (declare (type cmprf scmpr))
            (control (slot-value (slot-value mrph 'trgt) 'cmpr)
               (progn
                  (incf ?-clnm)
                  (prog1
                     (ecase strt
                        ((:gnrt :rcrs)
                         (mrph-gnrt scmpr intr
                            degr gnrt (mrph-rslt-store mrph degr)))
                        (:cmbn
                         (funcall intr (term-cmbn degr 1 gnrt))))
;;                     (profiler-off mrph)
                     ))))))))

#|
()
(cat-init)
(setf cc (build-chcm :cmpr #'f-cmpr
                     :basis :locally-effective
                     :bsgn 0
                     :intr-dffr #'(lambda (cmbn)
                                    (cmbn (1- (cmbn-degr cmbn))))
                     :strt :cmbn
                     :orgn '(Z of Z)))
(setf cc (build-chcm :cmpr #'f-cmpr
                     :basis :locally-effective
                     :bsgn 0
                     :intr-dffr #'(lambda (cmbn)
                                    (cmbn (1- (cmbn-degr cmbn))))
                     :strt :cmbn
                     :orgn '(Z of Z)))
(setf ff (build-mrph :sorc cc :trgt cc :degr 0
                     :intr #'(lambda (degr n) (cmbn degr 1 n))
                     :strt :gnrt :orgn '(test)))
(setf ff (build-mrph :sorc cc :trgt cc :degr 0
                     :intr #'(lambda (degr n) (cmbn degr 1 n))
                     :strt :gnrt :orgn '(test)))
(dotimes (i 20)
  (let ((n (- (random 50) 50)))
    (format t "~%~D   ~D" n (gnrt-? ff 0 n))))
(setf +too-much-time+ -1)
(dotimes (i 20)
  (let ((n (- (random 50) 50)))
    (format t "~%~D   ~D" n (gnrt-? ff 0 n))))
(setf +too-much-time+ 50)
|#

(DEFUN CMBN-? (mrph cmbn)
  (declare
   (type morphism mrph)
   (type cmbn cmbn))
  (the cmbn
    (progn
      ;;         (profiler-on)
      (when (and *future-display*
                 (> (get-internal-run-time) *future-display*))
        (format t "~%CMBN-?
~3T~A  ORGN = ~A
~3TCMBN = ~A"
          mrph (orgn mrph) cmbn)
        (setf *future-display* (+ (get-internal-run-time) *time-interval*)))
      (with-slots (sorc trgt degr intr strt ???-clnm) mrph
        (declare
         (type chain-complex sorc trgt)
         (type fixnum degr ???-clnm)
         (type intr-mrph intr)
         (type strt strt))
        (with-slots ((scmpr cmpr)) sorc
          (declare (type cmprf scmpr))
        (with-slots ((tcmpr cmpr)) trgt
          (declare (type cmprf tcmpr))
          (control tcmpr
                   (progn
                     (controln scmpr cmbn)
                     (incf ???-clnm)
                     (when (eq strt :cmbn)
                       (return-from cmbn-? (funcall intr cmbn)))
                     (prog1
                         (if (cmbn-zero-p cmbn)
                             (zero-cmbn (+ (cmbn-degr cmbn) degr))
                           (mrph-cmbn scmpr tcmpr intr
                                      cmbn (mrph-rslt-store mrph (cmbn-degr cmbn))))
                       ;;                     (profiler-off mrph)
                       )))))))))

#|
()
(cat-init)
(setf cc (build-chcm :cmpr #'f-cmpr
                     :basis :locally-effective
                     :bsgn 0
                     :intr-dffr #'(lambda (cmbn)
                                    (cmbn (1- (cmbn-degr cmbn))))
                     :strt :cmbn
                     :orgn '(Z of Z)))
(setf *n* 10)
(defun ff (degr i)
  (do ((*2n* (ash *n* 1))
       (rslt +empty-list+
             (cons (cons (let ((cffc (- (random *2n*) *n*)))
                           (if (minusp cffc) cffc (1+ cffc)))
                         (decf gnrt (1+ (random *n*))))
                   rslt))
       (gnrt i)
       (k 0 (1+ k)))
      ((= k *n*)
       (make-cmbn
        :degr 0
        :list rslt))))
(ff 0 20)
(compile 'ff)
(setf mrph (build-mrph :sorc cc :trgt cc :degr 0
                       :intr #'ff :strt :gnrt :orgn '(test)))
(cmbn-? mrph (cmbn 0 1 100))
(cmbn-? mrph *)
(cmbn-? mrph *)
(cmbn-? mrph *)
(cmbn-? mrph *)
(cmbn-? mrph *)
(time (cmbn-? mrph *))
(inspect mrph)
|#
