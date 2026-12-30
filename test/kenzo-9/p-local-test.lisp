;;;; -*- Mode: Lisp; Syntax: ANSI-Common-Lisp; Base: 10 -*

(in-package :kenzo-test-9)

(in-suite :kenzo-9)

(test p-part
      (is (= 1 (cat-9:p-part 12 5)))
      (is (= 4 (cat-9:p-part 12 2)))
      (is (= 3 (cat-9:p-part 12 3)))
      (is (= 9 (cat-9:p-part 18 3)))
      (is (= 0 (cat-9:p-part 0 3))))

(test p-primary-homotopy
      ;; the p-primary parts of pi_i(S^3) (Toda): Z, Z/2, Z/2, Z/12, Z/2, Z/2, Z/3
      ;; for i = 3..9, Z/15 for i = 10
      (cat-9:cat-init)
      (let ((s3 (cat-9:sphere 3)))
        (is (equal '((2 ()) (3 (0)) (4 (2)) (5 (2)) (6 (4)))
                   (cat-9:p-primary-homotopy s3 2 6)))
        (is (equal '((2 ()) (3 (0)) (4 ()) (5 ()) (6 (3)) (7 ()) (8 ()) (9 (3)))
                   (cat-9:p-primary-homotopy s3 3 9)))
        (is (equal '((9 ()) (10 (5)))
                   (cat-9:p-primary-homotopy
                    (cat-9:fibration-total (cat-9:z-whitehead s3 (cat-9:chml-clss s3 3)))
                    5 10 9))))
      (signals simple-error (cat-9:p-primary-homotopy (cat-9:sphere 3) 6 4)))

(test kill-p-summands
      ;; pi_6 = H_6 = Z/12 after the stages which kill pi_3..pi_5 of S^3: kill
      ;; its 2-primary part, or its 3-primary part, only
      (cat-9:cat-init)
      (let ((x (cat-9:sphere 3)))
        (setf x (kill-summand x 3 0)
              x (kill-summand x 4 0)
              x (kill-summand x 5 0))
        (is (equal '(12) (cat-9:chml-clss-orders x 6)))
        (is (equal '(3) (cat-9:chml-clss-orders (cat-9:kill-p-summands x 6 2) 6)))
        (is (equal '(4) (cat-9:chml-clss-orders (cat-9:kill-p-summands x 6 3) 6)))
        (is (eq x (cat-9:kill-p-summands x 6 5)))))

(test p-primary-k-zm
      ;; K(Z/6,2): the 3-primary part of pi_2 = Z/6, then nothing
      (cat-9:cat-init)
      (is (equal '((2 (3)) (3 ()) (4 ()))
                 (cat-9:p-primary-homotopy (cat-9:k-zm 6 2) 3 4)))
      (is (equal '((2 (2)) (3 ()) (4 ()))
                 (cat-9:p-primary-homotopy (cat-9:k-zm 6 2) 2 4))))
