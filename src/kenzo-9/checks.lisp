;;;; -*- Mode: Lisp; Syntax: ANSI-Common-Lisp; Base: 10 -*

;;;; checks.lisp
;;;;
;;;; Development checks.  When *DEVELOPMENT-CHECKS* is true, every new chain
;;;; complex, simplicial set, reduction and homotopy equivalence, every new
;;;; effective homology, and every class given to a Whitehead stage is checked
;;;; on a sample of generators, as soon as it is built:
;;;;
;;;;   - every combination is well formed: right degree, non-zero integer
;;;;     coefficients, generators in strictly increasing order;
;;;;   - d d = 0;
;;;;   - simplicial sets: the face relations d_i d_j = d_(j-1) d_i for i < j,
;;;;     the differential is the alternating sum of the non-degenerate faces,
;;;;     and the base point is a vertex (the vertex, if there is only one);
;;;;   - reductions: f g = 1, g f + d h + h d = 1, d f = f d, d g = g d,
;;;;     h h = 0, f h = 0, h g = 0;
;;;;   - equivalences: both reductions, and the complexes they join;
;;;;   - Whitehead classes: defined on the space, of the right degree, with
;;;;     integer values, and a cocycle (modulo m for a Z/m stage).
;;;;
;;;; *DEVELOPMENT-CHECKS* is NIL by default, so that production runs pay one
;;;; test of a variable per object built; the environment variable
;;;; KENZO_CHECKS=1 sets it when Kenzo is loaded.  The checks use the
;;;; generators of degrees 0 to *CHECK-DEGREE* (and the two degrees a Whitehead
;;;; class needs), at most *CHECK-SAMPLE* of them in each degree, spread over
;;;; the basis.  A locally effective complex has no list of generators: it is
;;;; checked on the generators its effective homology reaches, the terms of
;;;; rg(y), and of lf of those, for y a generator of the effective complex.
;;;; A failure signals the continuable error DEVELOPMENT-CHECK-FAILURE.  So
;;;; does an error of Kenzo's own functions on a generator they list, except
;;;; the error of a value asked in degree -1, which Kenzo cannot give: such a
;;;; generator is skipped, and counted in *CHECKS-SKIPPED*.
;;;; DEVELOPMENT-CHECK checks an object on demand, switch or not.

(IN-PACKAGE #:cat-9)

(DEFVAR *CHECKS-DONE* 0
  "Number of generators checked so far.")

(DEFVAR *CHECK-FAILURES* 0
  "Number of failed checks so far.")

(DEFINE-CONDITION DEVELOPMENT-CHECK-FAILURE (error)
  ((check :initarg :check :reader failure-check)
   (object :initarg :object :reader failure-object)
   (degree :initarg :degree :initform nil :reader failure-degree)
   ;; A list of the generator, so that a generator NIL can be told apart.
   (gnrt :initarg :gnrt :initform nil :reader failure-gnrt)
   (detail :initarg :detail :initform nil :reader failure-detail))
  (:report
   (lambda (condition stream)
     (let ((*print-level* 6)
           (*print-length* 12))
       (format stream "Development check failed: ~A.~%Object: ~A~%Origin: ~S"
               (failure-check condition) (failure-object condition)
               (ignore-errors (orgn (failure-object condition))))
       (when (failure-degree condition)
         (format stream "~%Degree: ~D" (failure-degree condition)))
       (when (failure-gnrt condition)
         (format stream "~%Generator: ~A" (first (failure-gnrt condition))))
       (when (failure-detail condition)
         (format stream "~%~A" (failure-detail condition)))))))

(DEFUN CHECK-FAIL (check object &key degree (gnrt nil gnrt-p) detail)
  (incf *check-failures*)
  (cerror "Ignore this failure and go on."
          'development-check-failure
          :check check :object object :degree degree
          :gnrt (when gnrt-p (list gnrt)) :detail detail))

;;;
;;; Combinations
;;;

(DEFUN CHECK-CMBN-FORM (cmbn degr cmpr check object gnrt-degr gnrt)
  "CMBN must be a combination of degree DEGR, with non-zero integer
coefficients and generators strictly increasing for CMPR."
  (cond
    ((not (cmbn-p cmbn))
     (check-fail check object :degree gnrt-degr :gnrt gnrt
                 :detail (format nil "The result is not a combination: ~S" cmbn)))
    ((/= (cmbn-degr cmbn) degr)
     (check-fail check object :degree gnrt-degr :gnrt gnrt
                 :detail (format nil "The result has degree ~D instead of ~D:~A"
                                 (cmbn-degr cmbn) degr cmbn)))
    (t
     (do ((mark (cmbn-list cmbn) (cdr mark)))
         ((endp mark))
       (let ((cffc (-cffc mark)))
         (unless (and (integerp cffc) (not (zerop cffc)))
           (check-fail check object :degree gnrt-degr :gnrt gnrt
                       :detail (format nil "A coefficient is ~S in:~A" cffc cmbn))))
       (when (rest mark)
         (unless (eq :less (funcall cmpr (-gnrt mark) (-gnrt (rest mark))))
           (check-fail check object :degree gnrt-degr :gnrt gnrt
                       :detail (format nil "The generators ~A and ~A are not in ~
                                            increasing order in:~A"
                                       (-gnrt mark) (-gnrt (rest mark)) cmbn))))))))

(DEFUN CHECK-ZERO (cmbn check object degr gnrt)
  "CMBN must be zero; :UNDEFINED is not checked."
  (unless (or (eq cmbn :undefined) (cmbn-zero-p cmbn))
    (check-fail check object :degree degr :gnrt gnrt
                :detail (format nil "The difference is not zero:~A" cmbn))))

;;; Kenzo evaluates morphisms in degrees >= 0 only, but a complex can have
;;; generators in degree -1: a bicone puts its middle complex one degree down,
;;; and a tensor product with a bicone has generators of degree >= 0 with a
;;; factor of degree -1.  Kenzo's computations never apply a morphism there,
;;; but an identity such as d f = f d would.  Such an identity is not checked;
;;; *CHECKS-SKIPPED* counts them.

(DEFVAR *CHECKS-SKIPPED* 0
  "Number of identities not checked, for lack of a value in degree -1.")

(DEFUN NEGATIVE-INDEX-ERROR-P (condition)
  "True for the error Kenzo signals when a morphism is asked for a value in
degree -1: the result store of a morphism is a vector indexed by the degree.
Kenzo's own computations never ask for such a value; a check can, through a
generator of degree -1 inside a bicone, a tensor product or a cone."
  (and (typep condition #+sbcl 'sb-int:invalid-array-index-error #-sbcl 'type-error)
       (integerp (type-error-datum condition))
       (minusp (type-error-datum condition))))

(DEFUN DEFINED-? (mrph cmbn)
  "MRPH applied to CMBN, a combination obtained through a differential, or
:UNDEFINED."
  (cond ((eq cmbn :undefined) :undefined)
        ((cmbn-zero-p cmbn) (zero-cmbn (+ (cmbn-degr cmbn) (degr mrph))))
        ((minusp (cmbn-degr cmbn)) (incf *checks-skipped*) :undefined)
        (t (block evaluation
             (handler-bind ((error #'(lambda (condition)
                                       (when (negative-index-error-p condition)
                                         (incf *checks-skipped*)
                                         (return-from evaluation :undefined)))))
               (? mrph cmbn))))))

(DEFUN CALL-CHECKED (function object degr gnrt)
  "Calls FUNCTION, which checks OBJECT on the generator GNRT of degree DEGR.  An
error of Kenzo's functions there is a failure of OBJECT, except a value asked
in degree -1 (see NEGATIVE-INDEX-ERROR-P), which skips the generator."
  (let ((caught nil))
    (block call
      (handler-bind ((error #'(lambda (condition)
                                (unless (typep condition 'development-check-failure)
                                  (setf caught condition)
                                  (return-from call)))))
        (funcall function)))
    (when caught
      (if (negative-index-error-p caught)
          (incf *checks-skipped*)
          (check-fail "Kenzo's functions can be evaluated" object :degree degr :gnrt gnrt
                      :detail (let ((*print-level* 4) (*print-length* 8))
                                (format nil "They signal an error: ~A" caught)))))
    nil))

(DEFUN DEFINED-SBTR (cmpr cmbn &rest cmbns)
  "CMBN minus CMBNS, or :UNDEFINED."
  (if (or (eq cmbn :undefined) (member :undefined cmbns))
      :undefined
      (reduce #'(lambda (cmbn1 cmbn2) (2cmbn-sbtr cmpr cmbn1 cmbn2))
              cmbns :initial-value cmbn)))

;;;
;;; Generators to check on
;;;
;;; A probe set is a function of a degree giving a list of generators.

(DEFUN CHECK-SPREAD (list)
  "At most *CHECK-SAMPLE* elements of LIST, spread over it, first and last
included."
  (let ((n (length list))
        (k (max 2 *check-sample*)))
    (if (<= n k)
        list
        (let ((vector (coerce list 'simple-vector)))
          (loop for i below k
                collect (svref vector (floor (* i (1- n)) (1- k))))))))

(DEFUN MEMO-PROBES (function)
  (let ((table (make-hash-table)))
    #'(lambda (degr)
        (multiple-value-bind (probes found) (gethash degr table)
          (if found
              probes
              (setf (gethash degr table) (funcall function degr)))))))

(DEFUN BASIS-PROBES (chcm)
  "Probes of an effective CHCM, NIL if it is locally effective.  The basis of
a degree is listed only if the basis of the degree below has at most
*CHECK-BASIS-LIMIT* generators: an effective complex can be far too big to
list, a product K(Z/12,1) x K(Z/12,1) has 2.9 million generators in degree 3."
  (let ((basis (basis chcm)))
    (when (functionp basis)
      (let ((sizes (make-hash-table)))
        (labels ((listable (degr)
                   (or (zerop degr)
                       (let ((below (size (1- degr))))
                         (and below (<= below *check-basis-limit*)))))
                 (size (degr)
                   (multiple-value-bind (size found) (gethash degr sizes)
                     (if found
                         size
                         (setf (gethash degr sizes)
                               (when (listable degr)
                                 (length (funcall basis degr))))))))
          (memo-probes
           #'(lambda (degr)
               (when (and (>= degr 0) (listable degr))
                 (let ((list (funcall basis degr)))
                   (setf (gethash degr sizes) (length list))
                   (check-spread list))))))))))

(DEFUN IMAGE-PROBES (mrph probes)
  "The generators in the images by MRPH of the generators of PROBES."
  (let ((cmpr (cmpr (trgt mrph))))
    (memo-probes
     #'(lambda (degr)
         (let ((found +empty-list+))
           (dolist (gnrt (funcall probes degr))
             (dolist (term (cmbn-list (? mrph degr gnrt)))
               (push (cdr term) found)))
           (setf found (sort found #'(lambda (gnrt1 gnrt2)
                                       (eq :less (funcall cmpr gnrt1 gnrt2)))))
           (check-spread
            (do ((mark found (cdr mark))
                 (rslt +empty-list+))
                ((endp mark) (nreverse rslt))
              (unless (and (rest mark)
                           (eq :equal (funcall cmpr (first mark) (second mark))))
                (push (first mark) rslt)))))))))

(DEFUN EFHM-PROBES (hmeq)
  "Probes of the three complexes of HMEQ: (values lprobes tprobes rprobes),
NIL for those which cannot be reached."
  (let ((rprobes (basis-probes (rbcc hmeq))))
    (if (null rprobes)
        (values nil nil nil)
        (let* ((tprobes (or (basis-probes (tcc hmeq))
                            (image-probes (g1 (rrdct hmeq)) rprobes)))
               (lprobes (or (basis-probes (lbcc hmeq))
                            (image-probes (f1 (lrdct hmeq)) tprobes))))
          (values lprobes tprobes rprobes)))))

(DEFUN OBJECT-PROBES (chcm &optional (compute-efhm nil))
  "Probes of CHCM: its basis, or else what its effective homology reaches.  The
effective homology is computed only when COMPUTE-EFHM."
  (or (basis-probes chcm)
      (when (or compute-efhm (slot-boundp chcm 'efhm))
        (let ((efhm (efhm chcm)))
          (typecase efhm
            (equivalence
             (when (eq (lbcc efhm) chcm)
               (values (efhm-probes efhm))))
            (reduction
             (when (eq (tcc efhm) chcm)
               (let ((bprobes (basis-probes (bcc efhm))))
                 (when bprobes
                   (image-probes (g1 efhm) bprobes))))))))))

;;; A locally effective complex can sit in several reductions; it is checked
;;; once.
(DEFVAR *CHECKED-COMPLEXES* (make-hash-table :test 'eq #+sbcl :weakness #+sbcl :key))

(DEFUN CHECK-REACHED (chcm probes)
  "Checks the locally effective CHCM on PROBES, once."
  (when (and probes
             (not (basis-probes chcm))
             (not (gethash chcm *checked-complexes*)))
    (setf (gethash chcm *checked-complexes*) t)
    (check-chcm-on chcm probes)
    (when (typep chcm 'simplicial-set)
      (check-smst-on chcm probes))))

;;;
;;; The checks
;;;

(DEFUN CHECK-CHCM-ON (chcm probes)
  (let ((cmpr (cmpr chcm)))
    (loop for degr from 0 to *check-degree*
          do (dolist (gnrt (funcall probes degr))
               (incf *checks-done*)
               (call-checked
                #'(lambda ()
                    (let ((dgnrt (? chcm degr gnrt)))
                      (check-cmbn-form dgnrt (1- degr) cmpr "the differential gives a combination"
                                       chcm degr gnrt)
                      (when (>= degr 1)
                        (check-zero (defined-? (dffr chcm) dgnrt) "d d = 0" chcm degr gnrt))))
                chcm degr gnrt)))))

(DEFUN CHECK-SMST-ON (smst probes)
  "Face relations, and the differential against the faces."
  (let* ((cmpr (cmpr smst))
         (face (face smst))
         (bndr (face-bndr cmpr face)))
    (loop
      for dmns from 1 to *check-degree*
      do (dolist (gmsm (funcall probes dmns))
           (incf *checks-done*)
           (call-checked
            #'(lambda ()
                (dotimes (indx (1+ dmns))
                  (let ((face (funcall face indx dmns gmsm)))
                    (unless (absm-p face)
                      (check-fail "a face is a simplex" smst :degree dmns :gnrt gmsm
                                  :detail (format nil "Face ~D: ~S" indx face)))))
                (when (> dmns 1)
                  (let ((dmns-1 (1- dmns)))
                    (dotimes (i dmns)
                      (dotimes (j (1+ i))
                        (let ((rslt1 (a-face4 face i dmns-1 (funcall face j dmns gmsm)))
                              (rslt2 (a-face4 face j dmns-1 (funcall face (1+ i) dmns gmsm))))
                          (unless (eq (a-cmpr3 cmpr rslt1 rslt2) :equal)
                            (check-fail "the face relations" smst :degree dmns :gnrt gmsm
                                        :detail (format nil "d_~D d_~D gives ~A, but d_~D d_~D gives ~A"
                                                        i j rslt1 j (1+ i) rslt2))))))))
                (let ((from-faces (funcall bndr dmns gmsm))
                      (dffr (? smst dmns gmsm)))
                  (unless (cmbn-zero-p (2cmbn-sbtr cmpr from-faces dffr))
                    (check-fail "the differential is the alternating sum of the faces"
                                smst :degree dmns :gnrt gmsm
                                :detail (format nil "The faces give:~AThe differential gives:~A"
                                                from-faces dffr)))))
            smst dmns gmsm)))))

(DEFUN CHECK-BSPN (smst)
  "The base point of an effective simplicial set is one of its vertices, and a
simplicial set with a single vertex has it as base point: loop spaces, among
others, build their generators from the base point."
  (let ((basis (basis smst)))
    (when (functionp basis)
      (incf *checks-done*)
      (let ((vertices (funcall basis 0))
            (bspn (bspn smst))
            (cmpr (cmpr smst)))
        (cond ((and bspn
                    (notany #'(lambda (vertex) (eq (funcall cmpr bspn vertex) :equal))
                            vertices))
               (check-fail "the base point is a vertex" smst :degree 0 :gnrt bspn
                           :detail (format nil "The vertices are ~S." vertices)))
              ((and (null bspn) (= (length vertices) 1) (first vertices))
               (check-fail "a simplicial set with one vertex has it as base point" smst
                           :degree 0
                           :detail (format nil "The base point is NIL, the vertex is ~S."
                                           (first vertices)))))))))

(DEFUN CHECK-RDCT-ON (rdct tprobes bprobes)
  "The reduction identities on the generators of TPROBES (top) and BPROBES
(bottom); either may be NIL."
  (loop
    for degr from 0 to *check-degree*
    do (when bprobes
         (dolist (y (funcall bprobes degr))
           (incf *checks-done*)
           (call-checked #'(lambda () (check-rdct-bottom rdct degr y)) rdct degr y)))
       (when tprobes
         (dolist (x (funcall tprobes degr))
           (incf *checks-done*)
           (call-checked #'(lambda () (check-rdct-top rdct degr x)) rdct degr x)))))

(DEFUN CHECK-RDCT-BOTTOM (rdct degr y)
  "f g = 1, d g = g d and h g = 0 on the generator Y of the bottom complex."
  (let* ((tcc (tcc rdct)) (bcc (bcc rdct))
         (fm (f1 rdct)) (gm (g1 rdct)) (hm (h1 rdct))
         (tcmpr (cmpr tcc)) (bcmpr (cmpr bcc))
         (gy (? gm degr y))
         (dy (? bcc degr y)))
    (check-cmbn-form gy degr tcmpr "g gives a combination" rdct degr y)
    (check-zero (defined-sbtr bcmpr (defined-? fm gy) (term-cmbn degr 1 y))
                "f g = 1" rdct degr y)
    (check-zero (defined-sbtr tcmpr (defined-? (dffr tcc) gy) (defined-? gm dy))
                "d g = g d" rdct degr y)
    (check-zero (defined-? hm gy) "h g = 0" rdct degr y)))

(DEFUN CHECK-RDCT-TOP (rdct degr x)
  "d f = f d, g f + d h + h d = 1, h h = 0 and f h = 0 on the generator X of
the top complex."
  (let* ((tcc (tcc rdct)) (bcc (bcc rdct))
         (fm (f1 rdct)) (gm (g1 rdct)) (hm (h1 rdct))
         (tcmpr (cmpr tcc)) (bcmpr (cmpr bcc))
         (fx (? fm degr x))
         (hx (? hm degr x))
         (dx (? tcc degr x)))
    (check-cmbn-form fx degr bcmpr "f gives a combination" rdct degr x)
    (check-cmbn-form hx (1+ degr) tcmpr "h gives a combination" rdct degr x)
    (check-zero (defined-sbtr bcmpr (defined-? (dffr bcc) fx) (defined-? fm dx))
                "d f = f d" rdct degr x)
    (check-zero (defined-sbtr tcmpr (term-cmbn degr 1 x) (defined-? gm fx)
                              (defined-? (dffr tcc) hx) (defined-? hm dx))
                "g f + d h + h d = 1" rdct degr x)
    (check-zero (defined-? hm hx) "h h = 0" rdct degr x)
    (check-zero (defined-? fm hx) "f h = 0" rdct degr x)))

(DEFUN CHECK-RDCT (rdct)
  (let* ((bprobes (basis-probes (bcc rdct)))
         (tprobes (or (basis-probes (tcc rdct))
                      (when bprobes (image-probes (g1 rdct) bprobes)))))
    (when (or bprobes tprobes)
      (check-rdct-on rdct tprobes bprobes))
    (check-reached (tcc rdct) tprobes)))

(DEFUN CHECK-HMEQ (hmeq &optional (right t))
  "Both reductions (the left one only if not RIGHT), and the locally effective
complexes they join, on the generators the effective complex reaches."
  (multiple-value-bind (lprobes tprobes rprobes) (efhm-probes hmeq)
    (when rprobes
      (when right
        (check-rdct-on (rrdct hmeq) tprobes rprobes))
      (check-rdct-on (lrdct hmeq) tprobes lprobes)
      (check-reached (tcc hmeq) tprobes)
      (check-reached (lbcc hmeq) lprobes))))

(DEFUN CHECK-EFHM-OF (chcm efhm)
  (let ((start (typecase efhm
                 (equivalence (lbcc efhm))
                 (reduction (tcc efhm))
                 (otherwise efhm))))
    (unless (eq start chcm)
      (check-fail "the effective homology is that of the object" chcm
                  :detail (format nil "Its effective homology is ~A, which starts from ~A."
                                  efhm start)))))

(DEFUN CHECK-CLASS (chml-clss smst modulus)
  "CHML-CLSS, given to a Whitehead stage over SMST with coefficients Z/MODULUS
(Z for 0): defined on SMST, of degree -n < 0, with values in Z, and a cocycle."
  (let ((n (- (degr chml-clss)))
        (sorc (sorc chml-clss))
        (trgt (trgt chml-clss)))
    (unless (eq sorc smst)
      (check-fail "the class is defined on the base space" chml-clss
                  :detail (format nil "It is defined on ~A, the base space is ~A." sorc smst)))
    (unless (plusp n)
      (check-fail "the class has a negative degree" chml-clss
                  :detail (format nil "Its degree is ~D." (degr chml-clss))))
    (unless (equal (orgn trgt) '(z-chcm))
      (check-fail "the class takes values in Z" chml-clss
                  :detail (format nil "Its target is ~A." trgt)))
    (let ((probes (object-probes sorc t)))
      (when (and probes (plusp n) (equal (orgn trgt) '(z-chcm)))
        (dolist (x (funcall probes n))
          (incf *checks-done*)
          (call-checked
           #'(lambda ()
               (check-cmbn-form (? chml-clss n x) 0 (cmpr trgt) "the class gives an integer"
                                chml-clss n x))
           chml-clss n x))
        (dolist (x (funcall probes (1+ n)))
          (incf *checks-done*)
          (call-checked #'(lambda () (check-cocycle chml-clss sorc n x modulus))
                        chml-clss (1+ n) x))))))

(DEFUN CHECK-COCYCLE (chml-clss sorc n x modulus)
  "The value of CHML-CLSS on the boundary of the generator X of degree N+1 is
zero (modulo MODULUS if it is positive)."
  (let ((value (defined-? chml-clss (? sorc (1+ n) x))))
    (unless (or (eq value :undefined)
                (every #'(lambda (term)
                           (zerop (if (plusp modulus)
                                      (mod (car term) modulus)
                                      (car term))))
                       (cmbn-list value)))
      (check-fail (if (plusp modulus)
                      (format nil "the class is a cocycle modulo ~D" modulus)
                      "the class is a cocycle")
                  chml-clss :degree (1+ n) :gnrt x
                  :detail (format nil "Its value on the boundary is:~A" value)))))

;;;
;;; Entry points
;;;

(DEFUN DEVELOPMENT-CHECK-NEW (object &optional kind arg1 arg2)
  "Called by the builders when *DEVELOPMENT-CHECKS* is true."
  (let ((*development-checks* nil))
    (case kind
      (:efhm (check-efhm-of object arg1))
      (:class (check-class object arg1 arg2))
      (otherwise
       (typecase object
         ;; BUILD-SMST checks the differential through BUILD-CHCM first.
         (simplicial-set (let ((probes (basis-probes object)))
                           (when probes
                             (check-bspn object)
                             (check-smst-on object probes))))
         (chain-complex (let ((probes (basis-probes object)))
                          (when probes (check-chcm-on object probes))))
         (reduction (check-rdct object))
         ;; BUILD-RDCT has checked the right reduction: its bottom is effective.
         (equivalence (check-hmeq object nil))))))
  object)

(DEFUN DEVELOPMENT-CHECK (object &key (degree *check-degree*) (sample *check-sample*))
  "Checks OBJECT now, a chain complex, a simplicial set, a reduction or an
equivalence; a locally effective complex through its effective homology,
computed if needed.  Returns the number of generators checked."
  (let ((*development-checks* nil)
        (*check-degree* degree)
        (*check-sample* sample)
        (before *checks-done*))
    (etypecase object
      (chain-complex
       (let ((probes (object-probes object t)))
         (unless probes
           (error "DEVELOPMENT-CHECK: no generator of ~A can be reached." object))
         (check-chcm-on object probes)
         (when (typep object 'simplicial-set)
           (check-bspn object)
           (check-smst-on object probes))
         (unless (basis-probes object)
           (let ((efhm (efhm object)))
             (check-efhm-of object efhm)
             (typecase efhm
               (equivalence (check-hmeq efhm))
               (reduction (check-rdct efhm)))))))
      (reduction (check-rdct object))
      (equivalence (check-hmeq object)))
    (- *checks-done* before)))

(DEFMACRO WITH-DEVELOPMENT-CHECKS ((&key (degree '*check-degree*) (sample '*check-sample*))
                                   &body body)
  "Runs BODY with the development checks on."
  `(let ((*development-checks* t)
         (*check-degree* ,degree)
         (*check-sample* ,sample))
     ,@body))
