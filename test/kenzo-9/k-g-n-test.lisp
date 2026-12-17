;;;; -*- Mode: Lisp; Syntax: ANSI-Common-Lisp; Base: 10 -*

(in-package :kenzo-test-9)

(in-suite :kenzo-9)

(defun groups-of (space first last)
  ;; the homology groups of SPACE in degrees FIRST to LAST, as printed by
  ;; HOMOLOGY: for each degree, the list of its components, such as ("Z/3Z")
  (let ((cat-9:*homology-verbose* nil))
    (loop for n from first to last
          collect (with-input-from-string
                      (i (with-output-to-string (*standard-output*)
                           (cat-9:homology space n)))
                    (loop for l = (read-line i nil)
                          while l
                          when (search "Component " l)
                            collect (subseq l 10))))))

(test k-g-1-grin
      (cat-9:cat-init)
      (let ((grin (cat-9::k-g-1-grin #'(lambda (g) (mod (- 5 g) 5)))))
        (is (equalp (cat-9:absm 0 '(4 3 2)) (funcall grin 3 '(1 2 3))))))

(test group-homology
      (cat-9:cat-init)
      (is (equal (with-output-to-string (*standard-output*)
                   (let ((cat-9:*homology-verbose* nil))
                     (cat-9:group-homology (cat-9:cyclicgroup 4) 3)))
                 (with-output-to-string (*standard-output*)
                   (let ((cat-9:*homology-verbose* nil))
                     (cat-9:homology (cat-9:k-zm 4 1) 3))))))

(test k-zm
      (cat-9:cat-init)
      (is (equal '(("Z") ("Z/12Z") () ("Z/12Z") () ("Z/12Z") () ("Z/12Z"))
                 (groups-of (cat-9:k-zm 12 1) 0 7)))
      ;; also computed from the whole nerve of Z/3, without the resolution
      (is (equal '(("Z") () ("Z/3Z") () ("Z/3Z") () ("Z/9Z") ("Z/3Z") ("Z/3Z"))
                 (groups-of (cat-9:k-zm 3 2) 0 8)))
      (is (equal '(("Z") () ("Z/4Z") () ("Z/8Z") ("Z/2Z") ("Z/4Z") ("Z/2Z"))
                 (groups-of (cat-9:k-zm 4 2) 0 7)))
      (is (equal (groups-of (cat-9:k-z2 2) 0 8)
                 (groups-of (cat-9:k-zm 2 2) 0 8)))
      (is (equal '(() () ("Z/5Z") () () () ("Z/5Z"))
                 (groups-of (cat-9:k-zm 5 3) 1 7))))

(test zm-whitehead
      (cat-9:cat-init)
      ;; killing pi_n of K(Z/m,n) leaves a contractible space
      (let* ((k (cat-9:k-zm 3 2))
             (x (cat-9:fibration-total
                 (cat-9:zm-whitehead 3 k (cat-9:chml-clss k 2)))))
        (is (equal '(("Z") () () () () ()) (groups-of x 0 5))))
      (let* ((k (cat-9:k-zm 4 3))
             (x (cat-9:fibration-total
                 (cat-9:zm-whitehead 4 k (cat-9:chml-clss k 3)))))
        (is (equal '(("Z") () () () () ()) (groups-of x 0 5))))
      ;; pi_4 of the Moore space M(Z/3,3) is null
      (let* ((m (cat-9:moore 3 3))
             (x (cat-9:fibration-total
                 (cat-9:zm-whitehead 3 m (cat-9:chml-clss m 3)))))
        (is (equal '(("Z") () () () ()) (groups-of x 0 4)))))
