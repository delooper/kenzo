;;;  FILES  FILES  FILES  FILES  FILES  FILES  FILES  FILES  FILES  FILES
;;;  FILES  FILES  FILES  FILES  FILES  FILES  FILES  FILES  FILES  FILES
;;;  FILES  FILES  FILES  FILES  FILES  FILES  FILES  FILES  FILES  FILES

(IN-PACKAGE #:cat-9)

(DEFUN KENZO-VERSION ()
  (format t "~%*** Kenzo-Version 9 ***~2%")
  (values))

#|
(DECLAIM (OPTIMIZE (speed 3) (safety 1) (space 0) (debug 0)))

#+SBCL
(DECLAIM (SB-EXT:MUFFLE-CONDITIONS style-warning compiler-note))

(DEFCONSTANT +FILE-LIST+
    '("macros"
      "various"
      "classes"
      "combinations"
      "chain-complexes"
      "chcm-elementary-op"
      "effective-homology"
      "homology-groups"
      "searching-homology"
      "cones"
      "bicones"
      "tensor-products"
      "coalgebras"
      "cobar"
      "algebras"
      "bar"
      "simplicial-sets"
      "simplicial-mrphs"
      "delta"
      "special-smsts"
      "suspensions"
      "disk-pasting"
      "chain-complexes-dvf"
      "cartesian-products"
      "eilenberg-zilber"
      "kan"
      "simplicial-groups"
      "fibrations"
      "fibrations-dvf"
      "loop-spaces"
      "ls-twisted-products"
      "lp-space-efhm"
      "classifying-spaces"
      "classifying-spaces-dvf"
      "k-pi-n"
      "serre"
      "cs-twisted-products"
      "cl-space-efhm"
      "whitehead"
      "new-smith"
      ))

(DO ((i 1 (1+ i))
     (mark +file-list+ (cdr mark)))
    ((endp mark) (terpri))
   (format t "~% FILE ~2D: ~A" i (car mark)))

(DEFCONSTANT +SOURCE-EXTENSION+
  #+(or allegro sbcl) "lisp"
  #-(or allegro sbcl)
    (error "Not an Allegro or Sbcl environment."))

(DEFCONSTANT +COMPILED-EXTENSION+
    #+allegro "afasl"
    #+sbcl "sfasl")

(DEFUN LOAD-SFILES ()
   (mapc #'(lambda (file-name)
             (load (concatenate 'string file-name "." +source-extension+)))
         +file-list+))

|#

;; When T *at compile time*, every combination returned by a morphism is
;; checked to be correctly sorted (DO-CONTROL).  This is a debugging aid
;; costing ~13% of run time on large computations; set it to T and
;; recompile Kenzo to re-enable the checks.
(DEFVAR *CMBN-CONTROL*)
(SETF *CMBN-CONTROL* NIL)

;; When true *at run time*, every new chain complex, simplicial set, reduction,
;; equivalence and Whitehead class is checked on a sample of its generators
;; (checks.lisp): generators of degrees 0 to *CHECK-DEGREE*, at most
;; *CHECK-SAMPLE* of them in each degree.  NIL by default; the environment
;; variable KENZO_CHECKS=1 sets it when Kenzo is loaded.
(DEFVAR *DEVELOPMENT-CHECKS*
  (let ((value (and (find-package "UIOP")
                    (funcall (intern "GETENV" "UIOP") "KENZO_CHECKS"))))
    (if (and value (string/= value "") (string/= value "0")) t nil)))
(DEFVAR *CHECK-DEGREE* 4)
(DEFVAR *CHECK-SAMPLE* 12)
;; The basis of a degree is listed for the checks only if the degree below has
;; at most this many generators.
(DEFVAR *CHECK-BASIS-LIMIT* 2000)

#|
(DEFUN COMPILE-FILES ()
  (format t "~%*CMBN-CONTROL*  = ~A~2%" *cmbn-control*)
  (mapc #'(lambda (file-name)
            (compile-file (concatenate 'string file-name "." +source-extension+)
                          :output-file (concatenate 'string file-name "." +compiled-extension+))
            (load (concatenate 'string file-name "." +compiled-extension+)))
    +file-list+))

(DEFUN LOAD-CFILES ()
   (mapc #'(lambda (file-name)
             (load (concatenate 'string file-name "." +compiled-extension+)))
    +file-list+))

(KENZO-VERSION)
|#
