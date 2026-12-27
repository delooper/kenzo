;;;; -*- Mode: Lisp; Syntax: ANSI-Common-Lisp; Base: 10 -*

(in-package :kenzo-test-9)

(in-suite :kenzo-9)

(test chcm-mat
      (progn
        (let ((d (cat-9:delta 3)))
          (princ (cat-9:chcm-mat d 2))
          (princ (cat-9:chcm-mat d 3))
          (princ (cat-9:chcm-mat d 4)))))

(test chcm-homology
      (progn
        (let ((d (cat-9:sphere 3)))
          (princ (cat-9:chcm-homology d 2))
          (princ (cat-9:chcm-homology d 3))
          (princ (cat-9:chcm-homology d 4)))))

(test chcm-homology-gen
      (progn
        (let ((d (cat-9:sphere 3)))
          (princ (cat-9:chcm-homology-gen d 2))
          (princ (cat-9:chcm-homology-gen d 3))
          (princ (cat-9:chcm-homology-gen d 4)))))


#|
()
(setf d (sphere 3))
(chcm-homology-gen-old d 2)
(chcm-homology-gen-old d 3)
(chcm-homology-gen-old d 4)
|#

(test bndr-memo
      ;; the columns of the boundary matrices are kept by MAP-BNDR and given again
      (cat-9:cat-init)
      (flet ((triples (chcm n &optional skip)
               (let ((list nil))
                 (cat-9::map-bndr #'(lambda (i j c) (push (list i j c) list)) chcm n skip)
                 (nreverse list))))
        (let* ((x (cat-9:echcm (cat-9:k-z2 2)))
               (n 6)
               (ncol (length (cat-9:basis x n)))
               (skip (make-array (1+ ncol) :element-type 'bit :initial-element 0)))
          ;; one column in two at first
          (loop for j from 1 to ncol by 2 do (setf (sbit skip j) 1))
          (let ((some (triples x n skip))
                (memo (fifth (first cat-9::*bndr-memo*))))
            (is (eq x (first (first cat-9::*bndr-memo*))))
            (is (= (ceiling ncol 2) (count :unknown memo :start 1)))
            ;; then all of them: the same matrix as without the kept columns
            (let ((all (triples x n)))
              (is (zerop (count :unknown memo :start 1)))
              (is (subsetp some all :test #'equal))
              (setf cat-9::*bndr-memo* nil)
              (is (equal all (triples x n)))
              ;; a few matrices only are kept
              (dotimes (k 6)
                (triples x (+ 2 k)))
              (is (= cat-9::*bndr-memo-length* (length cat-9::*bndr-memo*)))
              (cat-9:cat-init)
              (is (null cat-9::*bndr-memo*)))))))
