;;;; -*- Mode: Lisp; Syntax: ANSI-Common-Lisp; Base: 10 -*

;;; Homotopy groups one prime at a time.
;;;
;;; A Whitehead tower kills every homotopy group below the one wanted, and its
;;; cost grows quickly with the number of stages.  For the p-primary part of
;;; pi_n(X) it is enough to kill the free part and the p-primary part of each
;;; group below: by Serre's mod-C Hurewicz theorem, C = the finite abelian
;;; groups of order prime to p, if X is simply connected and pi_i(X) is in C
;;; for 1 < i < n, the Hurewicz map pi_n(X) -> H_n(X) has kernel and cokernel
;;; in C, so H_n(X) and pi_n(X) have the same p-primary part and free rank.
;;;
;;; Each stage kills one cyclic summand of H_n(X), with the class CHML-CLSS
;;; gives for it (it need not be (n-1)-connected): for a summand Z/d, d = p^a e
;;; with e prime to p, the fibration of fibre K(Z/p^a, n-1) whose class is the
;;; class of the summand reduced mod p^a (the Z/2 and Z/m stages reduce it); it
;;; kills the summand Z/p^a of pi_n(X) and changes no other homotopy group.  For
;;; a summand Z, the fibration of fibre K(Z, n-1) of the integral class; it may
;;; add to pi_(n-1)(X) a cyclic group of order prime to p, which is in C.
;;;
;;; For the sphere S^3 and an odd prime p few stages are needed: the first
;;; p-torsion is pi_2p(S^3) = Z/p.  (p-primary-homotopy (sphere 3) 3 9) gives
;;; the 3-primary part Z/3 of pi_9(S^3) in a second, with 2 stages instead of
;;; the 6 of the whole tower.

(IN-PACKAGE #:cat-9)

(PROVIDE "p-local")

(DEFUN P-PART (d p)
  ;; the largest power of P which divides D, 0 for D = 0 (a summand Z)
  (declare (type integer d) (fixnum p))
  (if (zerop d)
      0
      (do ((q 1 (* q p))
           (d d (/ d p)))
          ((plusp (mod d p)) q)
        (declare (type integer q d)))))

(DEFUN P-SUMMAND-P (d p)
  ;; whether a cyclic summand of order D, 0 for Z, has a free or a p-primary part
  (declare (type integer d) (fixnum p))
  (or (zerop d) (zerop (mod d p))))

(DEFUN KILL-P-SUMMANDS (smst n p &optional (orders (chml-clss-orders smst n)))
  ;; SMST simply connected, pi_i(SMST) finite of order prime to P for 1 < i < N:
  ;; the total space of the fibrations which kill, one cyclic summand of H_n at
  ;; a time, the free part and the p-primary part of pi_n(SMST).  The other
  ;; homotopy groups keep their p-primary parts.  ORDERS, those of the cyclic
  ;; summands of H_n(SMST) as given by CHML-CLSS-ORDERS, if already known.
  (declare (type simplicial-set smst) (fixnum n p) (list orders))
  (do ((left (count-if #'(lambda (d) (p-summand-p d p)) orders)))
      ((zerop left) smst)
    (declare (fixnum left))
    (let* ((j (position-if #'(lambda (d) (p-summand-p d p)) orders))
           (q (p-part (nth j orders) p))
           (class (chml-clss smst n j)))
      (declare (fixnum j) (type integer q) (type morphism class))
      (setf smst (fibration-total
                  (cond ((zerop q) (z-whitehead smst class))
                        ((= q 2) (z2-whitehead smst class))
                        (t (zm-whitehead q smst class))))
            orders (chml-clss-orders smst n))
      (let ((new (count-if #'(lambda (d) (p-summand-p d p)) orders)))
        (declare (fixnum new))
        ;; one summand less, or SMST is not as required
        (unless (= new (1- left))
          (error "In KILL-P-SUMMANDS, H_~D has still ~D summands to kill, not ~D: ~A."
                 n new (1- left) orders))
        (setf left new)))))

(DEFUN P-PRIMARY-HOMOTOPY (smst p n &optional (from 2))
  ;; SMST simply connected, with effective homology, P a prime: the p-primary
  ;; parts and the free ranks of pi_i(SMST) for FROM <= i <= N, as a list of
  ;; (i orders), ORDERS being the orders of the cyclic summands, 0 for Z; for
  ;; instance (6 (3)) for the 3-primary part Z/3 of pi_6(S^3) = Z/12.  If FROM >
  ;; 2, pi_i(SMST) must be finite of order prime to P for 1 < i < FROM.
  (declare (type simplicial-set smst) (fixnum p n from))
  (unless (and (> p 1) (loop for k from 2 to (isqrt p) never (zerop (mod p k))))
    (error "In P-PRIMARY-HOMOTOPY, ~D is not a prime." p))
  (do ((i from (1+ i))
       (rslt +empty-list+))
      ((> i n) (nreverse rslt))
    (declare (fixnum i) (list rslt))
    (let ((orders (chml-clss-orders smst i)))
      (declare (list orders))
      (push (list i (mapcar #'(lambda (d) (p-part d p))
                            (remove-if-not #'(lambda (d) (p-summand-p d p)) orders)))
            rslt)
      (when (< i n)
        (setf smst (kill-p-summands smst i p orders))))))
