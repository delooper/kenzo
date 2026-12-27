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

(test moore-dimension
      ;; below 2m-3 the faces of Kenzo's Moore space do not give m times the cell
      (signals simple-error (cat-9:moore 4 3))
      (finishes (cat-9:moore 4 5))
      ;; pi_6 of M(Z/4,5) is Z/2 = Z/4 (x) pi_1^s
      (cat-9:cat-init)
      (let* ((m (cat-9:moore 4 5))
             (x (cat-9:fibration-total
                 (cat-9:zm-whitehead 4 m (cat-9:chml-clss m 5)))))
        (is (equal '(() ("Z/2Z")) (groups-of x 5 6)))))

(defun kill-summand (x n k)
  ;; the total space of the fibration which kills the summand K of H_n(X)
  (let ((order (nth k (cat-9:chml-clss-orders x n)))
        (class (cat-9:chml-clss x n k)))
    (cat-9:fibration-total
     (case order
       (0 (cat-9:z-whitehead x class))
       (2 (cat-9:z2-whitehead x class))
       (t (cat-9:zm-whitehead order x class))))))

(test chml-clss-summands
      (cat-9:cat-init)
      ;; pi_3 = Z/2 + Z/2, killed one summand at a time; pi_4 = Z/2 + Z/2
      (let ((m (cat-9:crts-prdc (cat-9:moore 2 3) (cat-9:moore 2 3))))
        (is (equal '(2 2) (cat-9:chml-clss-orders m 3)))
        (let ((m1 (kill-summand m 3 0)))
          (is (equal '(("Z/2Z")) (groups-of m1 3 3)))
          (is (equal '(() ("Z/2Z" "Z/2Z")) (groups-of (kill-summand m1 3 0) 3 4)))))
      ;; Z/2 + Z/4: either summand first
      (cat-9:cat-init)
      (let ((m (cat-9:crts-prdc (cat-9:moore 2 5) (cat-9:moore 4 5))))
        (is (equal '(2 4) (cat-9:chml-clss-orders m 5)))
        (is (equal '(("Z/2Z")) (groups-of (kill-summand m 5 1) 5 5)))
        (is (equal '(("Z/4Z")) (groups-of (kill-summand m 5 0) 5 5))))
      ;; Z/3 + Z: the class of a free summand
      (cat-9:cat-init)
      (let ((m (cat-9:crts-prdc (cat-9:sphere 3) (cat-9:moore 3 3))))
        (is (equal '(3 0) (cat-9:chml-clss-orders m 3)))
        (is (equal '(("Z/3Z")) (groups-of (kill-summand m 3 1) 3 3)))
        (is (equal '(("Z")) (groups-of (kill-summand m 3 0) 3 3)))))

(test zm1-rdct
      ;; the reduction of K(Z/m,1) onto the periodic complex: fg = 1,
      ;; gf + dh + hd = 1, hh = fh = hg = 0 and f, g chain maps, on every simplex
      (cat-9:cat-init)
      (dolist (m '(2 3 4 5))
        (let* ((rdct (cat-9::zm1-rdct m))
               (tcc (cat-9:tcc rdct)) (bcc (cat-9:bcc rdct))
               (f (cat-9:f rdct)) (g (cat-9:g rdct)) (h (cat-9:h rdct))
               (cmpr (cat-9:cmpr tcc))
               (ok t))
          (flet ((zero-p (cmbn) (null (cat-9:cmbn-list cmbn)))
                 (? (mrph cmbn) (cat-9:? mrph cmbn))
                 (add (&rest l) (reduce #'(lambda (a b) (cat-9:2cmbn-add cmpr a b)) l))
                 (sub (a b) (cat-9:2cmbn-sbtr cmpr a b)))
            (dotimes (n 5)
              (dolist (bar (cat-9:basis tcc n))
                (let ((x (cat-9:cmbn n 1 bar)))
                  (unless (and (zero-p (sub x (add (? g (? f x)) (? tcc (? h x)) (? h (? tcc x)))))
                               (zero-p (? h (? h x)))
                               (zero-p (? f (? h x)))
                               (zero-p (cat-9:2cmbn-sbtr (cat-9:cmpr bcc)
                                                         (? f (? tcc x)) (? bcc (? f x)))))
                    (setf ok nil))))
              (let ((e (cat-9:cmbn n 1 'cat-9::em)))
                (unless (and (zero-p (cat-9:2cmbn-sbtr (cat-9:cmpr bcc) e (? f (? g e))))
                             (zero-p (? h (? g e)))
                             (zero-p (sub (? tcc (? g e)) (? g (? bcc e)))))
                  (setf ok nil)))))
          (is-true ok))))

(test native-zm
      ;; the native core gives the same groups as Lisp for the Z/m constructions
      (when (cat-9::native-available-p)
        (flet ((both (make from to)
                 (cat-9:cat-init)
                 (let ((lisp (let ((cat-9::*native* nil)) (groups-of (funcall make) from to))))
                   (cat-9:cat-init)
                   (let ((native (let ((cat-9::*native* t)) (groups-of (funcall make) from to))))
                     (is (equal lisp native))
                     native))))
          (both #'(lambda () (cat-9:k-zm 4 3)) 0 8)
          (both #'(lambda () (cat-9:k-zm 6 2)) 0 7)
          ;; a Z/4 stage: pi_6 and pi_7 of M(Z/4,5)
          (is (equal '(("Z/2Z") ("Z/2Z"))
                     (both #'(lambda () (kill-summand (cat-9:moore 4 5) 5 0))
                           6 7))))))

(test native-memory
      ;; with a tiny memory budget, the native core starts again before every
      ;; boundary, and the cores of the other complexes are released
      (is (or (null (cat-9::native-memory-limit)) (plusp (cat-9::native-memory-limit))))
      (when (cat-9::native-available-p)
        (flet ((groups (memory)
                 (cat-9:cat-init)
                 (let ((cat-9::*native* t)
                       (cat-9::*native-memory* memory)
                       (cat-9::*native-memory-interval* 0))
                   (prog1 (groups-of (kill-summand (cat-9:moore 4 5) 5 0) 6 7)
                     (is (<= (loop for core being the hash-values of cat-9::*native-cores*
                                   count (typep core 'cat-9::native-core))
                             (if memory 1 2)))))))
          (is (equal '(("Z/2Z") ("Z/2Z")) (groups nil)))
          (is (equal '(("Z/2Z") ("Z/2Z")) (groups 1))))))

(test native-compact
      ;; a compacted core computes the same boundaries, whatever it keeps
      (when (cat-9::native-available-p)
        (cat-9:cat-init)
        (let* ((cat-9::*native* t)
               (cat-9::*native-memory* nil)
               (x (cat-9:echcm (kill-summand (cat-9:moore 4 5) 5 0))))
          (flet ((matrix (n)
                   (setf cat-9::*bndr-memo* nil)
                   (let ((list nil))
                     (cat-9::map-bndr #'(lambda (i j c) (push (list i j c) list)) x n)
                     (nreverse list))))
            (let ((before (list (matrix 7) (matrix 8))))
              (dolist (keep '((0 1) (2 1/3) (1/2 1/10) (1000000 0)))
                (let ((cat-9::*native-compact* keep)
                      (core (gethash x cat-9::*native-cores*)))
                  (is (typep core 'cat-9::native-core))
                  (is (integerp (cat-9::native-compact core)))
                  (is (equal before (list (matrix 7) (matrix 8)))))))))))

(test native-bound
      ;; a core compacted inside the boundaries, here after every generator,
      ;; computes the same boundaries
      (when (cat-9::native-available-p)
        (cat-9:cat-init)
        (let* ((cat-9::*native* t)
               (cat-9::*native-memory* nil)
               (x (cat-9:echcm (kill-summand (cat-9:moore 4 5) 5 0))))
          (flet ((matrix (n)
                   (setf cat-9::*bndr-memo* nil)
                   (let ((list nil))
                     (cat-9::map-bndr #'(lambda (i j c) (push (list i j c) list)) x n)
                     (nreverse list))))
            (cat-9::native-release)
            (let ((before (list (matrix 7) (matrix 8))))
              (cat-9::native-release)
              (let ((cat-9::*native-bound* 1)
                    (cat-9::*native-bound-interval* 1))
                (is (equal before (list (matrix 7) (matrix 8))))
                (is (plusp (cat-9::native-compactions (gethash x cat-9::*native-cores*))))))))))
