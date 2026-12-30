;;;; -*- Mode: Lisp; Syntax: ANSI-Common-Lisp; Base: 10 -*

(in-package :kenzo-test-9)

(in-suite :kenzo-9)

(defun broken-moore (orgn)
  ;; The Moore space M(Z/3,2) without the dimension guard of MOORE: the faces
  ;; of N3 give 2 M2, its differential 3 M2.
  (cat-9:build-smst :cmpr #'cat-9::moore-cmpr :basis (cat-9::moore-basis 2) :bspn '*
                    :face (cat-9::moore-face 3 2) :intr-bndr (cat-9::moore-intr-bndr 3 2)
                    :bndr-strt :cmbn :orgn orgn))

(defun first-failure (thunk)
  ;; The name of the first check that fails while THUNK runs, or NIL.
  (handler-case (progn (funcall thunk) nil)
    (cat-9:development-check-failure (failure) (cat-9:failure-check failure))))

(defun wedge-s2-s3 (bspn orgn)
  ;; The wedge S^2 v S^3 of SPHERE-WEDGE, with the base point BSPN.
  (cat-9:build-smst :cmpr #'cat-9:s-cmpr :basis (cat-9::sphere-wedge-basis '(2 3))
                    :bspn bspn :face #'cat-9::sphere-wedge-face
                    :intr-bndr #'cat-9::zero-intr-dffr :bndr-strt :cmbn :orgn orgn))

(defun class-on-delta3 (values orgn)
  ;; A 2-cochain of Delta^3 with the given values on the 2-simplices 7 = 012,
  ;; 11 = 013, 13 = 023, 14 = 123, as a class for a Whitehead stage.
  (cat-9:build-mrph :sorc (cat-9:delta 3) :trgt (cat-9:z-chcm) :degr -2
                    :intr #'(lambda (degr gnrt)
                              (declare (ignore degr))
                              (let ((value (getf values gnrt 0)))
                                (if (zerop value)
                                    (cat-9:zero-cmbn 0)
                                    (cat-9:term-cmbn 0 value :z-gnrt))))
                    :strt :gnrt :orgn orgn))

(test development-checks-off
      (cat-9:cat-init)
      (let ((cat-9:*development-checks* nil)
            (before cat-9:*checks-done*))
        (finishes (broken-moore '(broken-moore checks-off)))
        (is (= before cat-9:*checks-done*))))

(test development-checks-catch
      (cat-9:cat-init)
      (cat-9:with-development-checks ()
        ;; the differential against the faces
        (is (equal "the differential is the alternating sum of the faces"
                   (first-failure #'(lambda () (broken-moore '(broken-moore checks-on))))))
        ;; the base point
        (is (equal "a simplicial set with one vertex has it as base point"
                   (first-failure #'(lambda () (wedge-s2-s3 nil '(wedge no-base-point))))))
        (is (equal "the base point is a vertex"
                   (first-failure #'(lambda () (wedge-s2-s3 'v '(wedge base-point-v))))))
        (is (null (first-failure #'(lambda () (wedge-s2-s3 '* '(wedge base-point-*))))))
        ;; a face function which fails on a simplex the basis lists
        (is (equal "Kenzo's functions can be evaluated"
                   (first-failure
                    #'(lambda ()
                        (cat-9:build-smst
                         :cmpr #'cat-9:s-cmpr
                         :basis #'(lambda (n) (case n (0 '(a)) (1 '(e)) (t nil)))
                         :bspn 'a
                         :face #'(lambda (indx dmns gmsm)
                                   (declare (ignore indx dmns))
                                   (error "No face for ~S." gmsm))
                         :orgn '(face-error))))))
        ;; d d /= 0
        (signals cat-9:development-check-failure
          (cat-9:build-chcm
           :cmpr #'cat-9:s-cmpr
           :basis #'(lambda (n) (case n (0 '(a)) (1 '(b)) (2 '(c)) (t nil)))
           :bsgn 'a
           :intr-dffr #'(lambda (degr gnrt)
                          (case gnrt
                            (c (cat-9:term-cmbn 1 1 'b))
                            (b (cat-9:term-cmbn 0 1 'a))
                            (t (cat-9:zero-cmbn (1- degr)))))
           :strt :gnrt :orgn '(dd-not-zero)))
        ;; generators out of order in a combination
        (signals cat-9:development-check-failure
          (cat-9:build-chcm
           :cmpr #'cat-9:s-cmpr
           :basis #'(lambda (n) (case n (0 '(a b)) (1 '(e)) (t nil)))
           :bsgn 'a
           :intr-dffr #'(lambda (degr gnrt)
                          (if (eq gnrt 'e)
                              (cat-9:make-cmbn :degr 0 :list (list (cons 1 'b) (cons -1 'a)))
                              (cat-9:zero-cmbn (1- degr))))
           :strt :gnrt :orgn '(unsorted)))
        ;; faces which break d_0 d_2 = d_1 d_0
        (signals cat-9:development-check-failure
          (cat-9:build-smst
           :cmpr #'cat-9:s-cmpr
           :basis #'(lambda (n) (case n (0 '(a b)) (1 '(e)) (2 '(tt)) (t nil)))
           :bspn 'a
           :face #'(lambda (indx dmns gmsm)
                     (declare (ignore dmns))
                     (if (eq gmsm 'e)
                         (cat-9:absm 0 (if (= indx 0) 'b 'a))
                         (cat-9:absm 0 'e)))
           :orgn '(bad-faces)))
        ;; f g /= 1
        (signals cat-9:development-check-failure
          (let ((d (cat-9:delta 3)))
            (cat-9:build-rdct :f (cat-9:n-mrph 2 (cat-9:idnt-mrph d)) :g (cat-9:idnt-mrph d)
                              :h (cat-9:zero-mrph d d 1) :orgn '(bad-rdct))))
        ;; not a cocycle: its value on d(0123) is -1
        (signals cat-9:development-check-failure
          (cat-9:z-whitehead (cat-9:delta 3) (class-on-delta3 '(7 1) '(not-a-cocycle))))
        ;; a cocycle modulo 2 only: its value on d(0123) is 2
        (let ((clss (class-on-delta3 '(7 -1 11 1) '(cocycle-mod-2))))
          (signals cat-9:development-check-failure (cat-9:z-whitehead (cat-9:delta 3) clss))
          (finishes (cat-9:z2-whitehead (cat-9:delta 3) clss))
          (finishes (cat-9:zm-whitehead 2 (cat-9:delta 3) clss))
          (signals cat-9:development-check-failure
            (cat-9:zm-whitehead 3 (cat-9:delta 3) clss)))))

(test development-checks-pass
      ;; Correct objects, some locally effective, and three stages of the
      ;; Whitehead tower of S^3: no failure, and generators are checked.
      (cat-9:cat-init)
      (let ((*standard-output* (make-broadcast-stream)))
        (cat-9:with-development-checks ()
          (let ((failures cat-9:*check-failures*))
            (flet ((checked (thunk)
                     (let ((before cat-9:*checks-done*))
                       (funcall thunk)
                       (- cat-9:*checks-done* before))))
              (is (plusp (checked #'(lambda () (cat-9:delta 5)))))
              (is (plusp (checked #'(lambda () (cat-9:soft-delta 3)))))
              (is (plusp (checked #'(lambda () (cat-9:moore 3 4)))))
              ;; with its base point, the loop space of a wedge passes every
              ;; identity (with NIL, g f + d h + h d = 1 failed in degree 1)
              (is (plusp (checked #'(lambda ()
                                      (cat-9:echcm (cat-9:loop-space (cat-9:sphere-wedge 2 3)))))))
              ;; The cone of the identity of Delta^4 has a generator <CONE 1 0> in
              ;; degree 0 from the generator 0 of Delta^4 in degree -1: Kenzo
              ;; cannot give its differential, and it is skipped.
              (let ((skipped cat-9:*checks-skipped*))
                (is (plusp (checked #'(lambda () (cat-9:cone (cat-9:idnt-mrph (cat-9:delta 4)))))))
                (is (> cat-9:*checks-skipped* skipped)))
              (is (plusp (checked #'(lambda () (cat-9:echcm (cat-9:k-z 2))))))
              (is (plusp (checked #'(lambda () (cat-9:echcm (cat-9:loop-space (cat-9:sphere 3)))))))
              (let* ((s3 (cat-9:sphere 3))
                     (x1 (cat-9:fibration-total (cat-9:z-whitehead s3 (cat-9:chml-clss s3 3))))
                     (x2 nil)
                     (x3 nil))
                (is (plusp (checked #'(lambda () (cat-9:echcm x1)))))
                (is (plusp (checked #'(lambda ()
                                        (setf x2 (cat-9:fibration-total
                                                  (cat-9:z2-whitehead x1 (cat-9:chml-clss x1 4))))
                                        (cat-9:echcm x2)))))
                (is (plusp (checked #'(lambda ()
                                        (setf x3 (cat-9:fibration-total
                                                  (cat-9:zm-whitehead 2 x2 (cat-9:chml-clss x2 5))))
                                        (cat-9:echcm x3)))))
                ;; pi_6(S^3) = Z/12
                (is (equal '(12) (cat-9::chml-clss-orders x3 6)))))
            (is (= failures cat-9:*check-failures*))))))

(test development-check
      ;; On demand, without the switch: through the effective homology for a
      ;; locally effective space.
      (cat-9:cat-init)
      (let ((cat-9:*development-checks* nil))
        (is (plusp (cat-9:development-check (cat-9:sphere 4))))
        (is (plusp (cat-9:development-check (cat-9:k-z 2))))
        (is (plusp (cat-9:development-check (cat-9:efhm (cat-9:k-z2 2)))))
        (signals cat-9:development-check-failure
          (cat-9:development-check (broken-moore '(broken-moore on-demand))))))
