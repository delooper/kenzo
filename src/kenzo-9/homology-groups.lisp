;;  HOMOLOGY-GROUPS  HOMOLOGY-GROUPS  HOMOLOGY-GROUPS  HOMOLOGY-GROUPS
;;  HOMOLOGY-GROUPS  HOMOLOGY-GROUPS  HOMOLOGY-GROUPS  HOMOLOGY-GROUPS
;;  HOMOLOGY-GROUPS  HOMOLOGY-GROUPS  HOMOLOGY-GROUPS  HOMOLOGY-GROUPS

(IN-PACKAGE #:cat-9)

(provide "homology-groups")

;;
;;  Computing ordinary homology-groups. 
;;  


;; Functions.

(defun creer-matrice (n1 n2)
  ;; null matrix with n1 rows and n2 colums
   (let ((mat (make-matrice
                 :leftcol (make-array (1+ n1))
                 :uplig (make-array (1+ n2)))))
      (setf (baselig mat 0) (make-t-mat :ilig 0 :icol 0))
      (setf (basecol mat 0) (baselig mat 0))
      (do ((i 1 (1+ i)))
         ((> i n1))
         (setf (baselig mat i)
            (make-t-mat :ilig i :icol 0 :up (baselig mat (1- i))))
         (setf (left (baselig mat i)) (baselig mat i)))
      (do ((j 1 (1+ j)))
         ((> j n2))
         (setf (basecol mat j)
            (make-t-mat :ilig 0 :icol j :left (basecol mat (1- j))))
         (setf (up (basecol mat j)) (basecol mat j)))
      (setf (up (baselig mat 0)) (baselig mat n1))
      (setf (left (basecol mat 0)) (basecol mat n2))
      mat))

(defun chercher-hor (p ic)
   (do ((p2 p p1)
        (p1 (left p) (left p1)))
        ((<= (icol p1) ic) p2)))

(defun chercher-ver (p il)
   (do ((p2 p p1)
        (p1 (up p) (up p1)))
       ((<= (ilig p1) il) p2)))

(defun inserer-terme (pl pc val)
   (setf (left pl) (make-t-mat :val val
                               :ilig (ilig pl)
                               :icol (icol pc)
                               :left (left pl)
                               :up (up pc))
         (up pc) (left pl)))

(defun supprimer-terme (pl pc)
   (setf (left pl) (left (left pl))
         (up pc) (up (up pc))))

(defun maj-terme (pl pc val)
  (if (= val 0)
      (if (eq (left pl) (up pc)) (supprimer-terme pl pc))
      (if (eq (left pl) (up pc))
          (setf (val (left pl)) val)
          (inserer-terme pl pc val))))

(defun maj-ligne (mat il liste)
  (let ((ptl (baselig mat il)))
    (mapcar
        #'(lambda (elem)
            (maj-terme (chercher-hor ptl (first elem))
                       (chercher-ver (basecol mat (first elem)) il)
                       (second elem)))
      liste)
    ptl))

(defun maj-colonne (mat ic liste)
   (let ((ptc (basecol mat ic)))
        (mapcar
           #'(lambda (elem)
                (maj-terme (chercher-hor (baselig mat (first elem)) ic)
			   (chercher-ver ptc (first elem))
                           (second elem)))
           liste)
        ptc))

(defun maj-matrice (mat liste)
  (mapcar
     #'(lambda (elem) (apply #'maj-ligne mat elem))
     liste)
  mat)

(defun disp-p (p)
   `((,(ilig p) ,(icol p) ,(val p))
     (,(ilig (left p)) ,(icol (left p)) ,(val (left p)))
     (,(ilig (up p)) ,(icol (up p)) ,(val (up p)))))

(defun disp-ligne (mat il)
   (terpri)
   (princ "L")
   (princ il)
   (princ "=")
   (mapcar
      #'(lambda (elem)
           (princ "(")
           (princ (first elem))
           (princ ":")
           (princ (second elem))
           (princ ")"))
      (let ((ptl (baselig mat il))
            (res '()))
         (do ((pl (left ptl) (left pl)))
             ((eq pl ptl))
            (push (list (icol pl) (val pl)) res))
         res))
  (values ))

(defun disp-colonne (mat ic)
   (terpri)
   (princ "C")
   (princ ic)
   (princ "=")
   (mapcar
      #'(lambda (elem)
           (princ "(")
           (princ (first elem))
           (princ ":")
           (princ (second elem))
           (princ ")"))
      (let ((ptc (basecol mat ic))
            (res '()))
         (do ((pc (up ptc) (up pc)))
             ((eq pc ptc))
            (push (list (ilig pc) (val pc)) res))
         res))
   (values ))

(defun nlig (mat) (1- (array-dimension (leftcol mat) 0)))
(defun ncol (mat) (1- (array-dimension (uplig mat) 0)))

(defun disp-matrice (mat)
   (let ((nlig (nlig mat)))
      (do ((i 1 (1+ i)))
          ((> i nlig))
          (disp-ligne mat i)))
   (done))

(DEFMETHOD PRINT-OBJECT ((mtrx matrice) stream)
  (declare (type stream stream))
  (the matrice (progn
    (let ((nlig (nlig mtrx))
	  (ncol (ncol mtrx)))
      (declare (type fixnum nlig ncol))
      (format stream "~%========== MATRIX ~D row(s) + ~D column(s) ====="
	      nlig ncol)
      (do ((ilig 1 (1+ ilig)))
	  ((> ilig nlig))
	  (declare (type fixnum ilig))
	(format stream "~%R~D=" ilig)
	(dolist (item (let ((baselig (baselig mtrx ilig)))
			(declare (type t-mat baselig))
			(do ((rslt +empty-list+ (cons t-mat rslt))
			     (t-mat (left baselig) (left t-mat)))
			    ((eq t-mat baselig) rslt)
			    (declare
			      (list rslt)
			      (type t-mat t-mat)))))
	   (declare (type t-mat item))
	   (format stream "[C~D=~D]" (icol item) (val item))))
      (format stream "~%========== END-MATRIX"))
                 mtrx)))


(defun disp-matrice-colonnes (mat)
   (let ((ncol (ncol mat)))
      (do ((i 1 (1+ i)))
          ((> i ncol))
          (disp-colonne mat i)))
   (done))

(defun terme (mat i j)
   (let ((p (left (chercher-hor (baselig mat i) j))))
        (if (= j (icol p))
            (val p)
          0)))

#|
(setf m (random-matrix 3 6 0.5 10))
(do ((i 1 (1+ i)))
    ((> i 3))
  (do ((j 1 (1+ j)))
      ((> j 6))
    (print (list i j (terme m i j)))))
|#

(defun mat-aleat (n1 n2 dens x)
   (let ((mat (creer-matrice n1 n2))
         (n (truncate (* dens n1 n2)))
         (2x (* 2 x))
         (res nil))
      (dotimes (i n)
         (let* ((il (1+ (random n1)))
                (ic (1+ (random n2)))
                (val (let ((pval (- (random 2x) x)))
                        (if (minusp pval)
                            pval
                            (1+ pval))))
                (elem (member il res
                         :test #'(lambda (x y) (eql x (first y))))))
            (if elem
                (push (list ic val) (cadar elem))
                (push (list il (list (list ic val))) res))))
      (maj-matrice mat res)))

(defun op-elem (pl pc alpha)
   (if (eq (left pl) (up pc))
       (if (= alpha (val (left pl)))
           (supprimer-terme pl pc)
           (decf (val (left pl)) alpha))
       (inserer-terme pl pc (- alpha))))

(defun peigne-ver (mat ptl il)
       (if (< il (ilig ptl))
           (do ((res nil (cons (chercher-ver pl il)
                               res))
                (pl (left ptl) (left pl)))
               ((eq pl ptl) (nreverse res)))
           (do ((res nil (cons (chercher-ver (basecol mat (icol pl)) il)
                               res))
                (pl (left ptl) (left pl)))
               ((eq pl ptl) (nreverse res)))))

(defun peigne-hor (mat ptc ic)
       (if (< ic (icol ptc))
           (do ((res nil (cons (chercher-hor pc ic)
                               res))
                (pc (up ptc) (up pc)))
               ((eq pc ptc) (nreverse res)))
           (do ((res nil (cons (chercher-hor (baselig mat (ilig pc)) ic)
                               res))
                (pc (up ptc) (up pc)))
               ((eq pc ptc) (nreverse res)))))

(defun op-lig (ptl1 ptl2 peigne lambda)
  (do ((pl1 (left ptl1) (left pl1))
       (pp peigne (rest pp))
       (pl2 ptl2))
      ((endp pp) ptl2)
    (setf pl2 (chercher-hor pl2 (icol pl1)))
    (op-elem pl2 (first pp) (* lambda (val pl1)))))

(defun op-col (ptc1 ptc2 peigne lambda)
  (do ((pc1 (up ptc1) (up pc1))
       (pp peigne (rest pp))
       (pc2 ptc2))
      ((endp pp) ptc2)
    (setf pc2 (chercher-ver pc2 (ilig pc1)))
    (op-elem (first pp) pc2 (* lambda (val pc1)))))

(defun op-lig-n (mat l1 l2 lambda)
  (op-lig (baselig mat l1)
          (baselig mat l2)
          (peigne-ver mat (baselig mat l1) l2)
          lambda))

(defun op-col-n (mat c1 c2 lambda)
  (op-col (basecol mat c1)
          (basecol mat c2)
          (peigne-hor mat (basecol mat c1) c2)
          lambda))

(defun n-lig (mat)
  (1- (array-dimension (leftcol mat) 0)))

(defun n-col (mat)
  (1- (array-dimension (uplig mat) 0)))

(defun copier-matrice (mat)
  (let ((mat2 (creer-matrice (n-lig mat) (n-col mat))))
    (do ((i 1 (1+ i)))
        ((> i (n-lig mat)) mat2)
      (do ((ptl1 (baselig mat i))
           (pl1 (left (baselig mat i)) (left pl1))
           (pl2 (baselig mat2 i) (left pl2)))
          ((eq pl1 ptl1))
        (inserer-terme pl2 (basecol mat2 (icol pl1)) (val pl1))))))

(defun reste (a b)
  (second (multiple-value-list (round a b))))

(defun diviseur (a b)
  (round a b))

(defun maj-peigne-ver (peigne il)
  (do ((pp peigne (rest pp)))
      ((endp pp) peigne)
    (setf (first pp) (chercher-ver (first pp) il))))

(defun maj-peigne-hor (peigne ic)
  (do ((pp peigne (rest pp)))
      ((endp pp) peigne)
    (setf (first pp) (chercher-hor (first pp) ic))))

(defun identite (n)
  (let ((mat (creer-matrice n n)))
    (do ((ptl (baselig mat n) (up ptl))
         (ptc (basecol mat n) (left ptc)))
        ((eq ptl ptc))
      (inserer-terme ptl ptc 1))
    mat))

(defun init-peigne-ver (mat ptl)
  (do ((res nil (cons (basecol mat (icol pl))
                      res))
       (pl (left ptl) (left pl)))
      ((eq pl ptl) (nreverse res))))

(defun init-peigne-hor (mat ptc)
  (do ((res nil (cons (baselig mat (ilig pc))
                      res))
       (pc (up ptc) (up pc)))
      ((eq pc ptc) (nreverse res))))

(defun disp-peigne (peigne)
  (mapcar #'(lambda (elem) (first (disp-p elem)))
          peigne))

(defun terme-minimal-matrice (mat)
  (catch '?
    (do* ((fin (baselig mat 0))
          (ptl (up fin) (up ptl)))
         ((eq ptl fin) (throw '? nil))
      (if (not (eq ptl (left ptl)))
          (let* ((pmin (left ptl))
                 (min (abs (val pmin))))
            (if (= min 1) (throw '? pmin))
            (do ((ptl ptl (up ptl)))
                ((eq ptl fin) (throw '? pmin))
              (do ((pl (left ptl) (left pl)))
                  ((eq pl ptl))
                (let ((val (abs (val pl))))
                  (when (< val min)
                    (if (= val 1) (throw '? pl))
                    (setq pmin pl min val))))))))))

(defun tuer-ligne (mat il)
  (let* ((ptl (baselig mat il))
         (peigne (peigne-ver mat ptl il)))
    (do ((pp peigne (rest pp)))
        ((endp pp))
      (supprimer-terme ptl (first pp)))
    (setf (up (chercher-ver (baselig mat 0) il)) (up ptl)))
  mat)

(defun tuer-colonne (mat ic)
  (let* ((ptc (basecol mat ic))
         (peigne (peigne-hor mat ptc ic)))
    (do ((pp peigne (rest pp)))
        ((endp pp))
      (supprimer-terme (first pp) ptc))
    (setf (left (chercher-hor (basecol mat 0) ic)) (left ptc)))
  mat)

(defun pivot (mat p)
  (let* ((div (val p))
         (ptl (baselig mat (ilig p)))
         (ptc (basecol mat (icol p)))
         (peigne (init-peigne-ver mat ptl))
         (peigne2 '*non-defini*))
    (do ((pc (up ptc) (up pc)))
        ((eq pc ptc))
      (maj-peigne-ver peigne (ilig pc))
      (if (eq pc p)
          (setf peigne2 (copy-list peigne))
          (op-lig ptl
                  (baselig mat (ilig pc))
                  peigne
                  (truncate (val pc) div))))
    (do ((pp peigne2 (rest pp)))
        ((endp pp))
      (supprimer-terme ptl (first pp)))
    (setf (left (chercher-hor (basecol mat 0) (icol p))) (left ptc))
    (setf (up   (chercher-ver (baselig mat 0) (ilig p))) (up   ptl))
    (list (ilig p) (icol p) (val p))))

(defun pivot-parallele (M N p)
  (let* ((div (val p))
         (ic (icol p))
         (ptl (baselig M (ilig p)))
         (ptc (basecol N ic))
         (peigne (init-peigne-hor N ptc))
         (peigne2 '*non-defini*))
    (do ((pl (left ptl) (left pl)))
        ((eq pl ptl))
      (maj-peigne-hor peigne (icol pl))
      (if (eq pl p)
          (setf peigne2 (copy-list peigne))
          (op-col ptc
                  (basecol N (icol pl))
                  peigne
                  (truncate (val pl) div))))
    (do ((pp peigne2 (rest pp)))
        ((endp pp))
      (supprimer-terme (first pp) ptc))
    (setf (left (chercher-hor (basecol N 0) ic)) (left ptc))))

(defun generateur-torsion-H* (B N p)
  (let ((tab (make-array (1+ (n-lig B)) :initial-element 0))
        (ptcN (basecol N (icol p))))
    (do ((pcN (up ptcN) (up pcN)))
        ((eq pcN ptcN))
      (let ((facteur (truncate (val pcN) (val p)))
            (ptcB (basecol B (ilig pcN))))
        (do ((pcB (up ptcB) (up pcB)))
            ((eq pcB ptcB))
          (incf (aref tab (ilig pcB)) (* (val pcB) facteur)))))
    (cons (abs (val p))
          (let ((res '()))
            (do ((ind (n-lig B) (1- ind)))
                ((zerop ind) res)
              (if (/= 0 (aref tab ind))
                  (push (cons (aref tab ind) ind) res)))))))

(defun terminer-H* (B)
  (let ((res '())
        (fin (basecol B 0)))
    (do ((ptc (left fin) (left ptc)))
        ((eq ptc fin) res)
      (push (cons 0
                  (do ((pc (up ptc) (up pc))
                       (res '() (cons (cons (val pc) (ilig pc)) res)))
                      ((eq pc ptc) res)))
            res))))

(defun reste-minimal-ligne (mat p)
  (block ?
    (let ((div (val p))
          (ptl (baselig mat (ilig p))))
      (do ((pl (left ptl) (left pl)))
          ((eq pl ptl) (return-from ? nil))
        (let ((val (reste (val pl) div)))
          (if (/= 0 val)
              (if (= 1 val)
                  (return-from ? pl)
                  (let ((pmin pl)
                        (min val))
                    (do ((pl (left pl) (left pl)))
                        ((eq pl ptl) (return-from ? pmin))
                      (let ((val (reste (val pl) div)))
                        (if (and (/= 0 val) (< val min))
                            (if (= 1 val)
                                (return-from ? pl)
                                (setf pmin pl min val)))))))))))))

(defun reste-minimal-colonne (mat p)
  (block ?
    (let ((div (val p))
          (ptc (basecol mat (icol p))))
      (do ((pc (up ptc) (up pc)))
          ((eq pc ptc) (return-from ? nil))
        (let ((val (reste (val pc) div)))
          (if (/= 0 val)
              (if (= 1 val)
                  (return-from ? pc)
                  (let ((pmin pc)
                        (min val))
                    (do ((pc (up pc) (up pc)))
                        ((eq pc ptc) (return-from ? pmin))
                      (let ((val (reste (val pc) div)))
                        (if (and (/= 0 val) (< val min))
                            (if (= 1 val)
                                (return-from ? pc)
                                (setf pmin pc min val)))))))))))))



(defun homologie (M N)
  (prog ((B (identite (n-col M)))
         (res nil)
         (p1) (p2) (div))
    depart1
      (setf p1 (terme-minimal-matrice M))
    loop1
      (if (null p1)
          (go depart2)
          (if (= 1 (abs (val p1)))
              (go pivot1)
              (progn (setf p2 (reste-minimal-colonne M p1))
                     (if (null p2)
                         (progn (setf p2 (reste-minimal-ligne M p1))
                                (if (null p2)
                                    (go pivot1)
                                    (go op-col1)))
                         (go op-lig1)))))
    op-lig1
      (op-lig-n M (ilig p1) (ilig p2) (diviseur (val p2) (val p1)))
      (setf p1 p2)
      (go loop1)
    op-col1
      (setf div (diviseur (val p2) (val p1)))
      (op-col-n M (icol p1) (icol p2) div)
      (op-col-n B (icol p1) (icol p2) div)
      (op-lig-n N (icol p2) (icol p1) (- div))
      (setf p1 p2)
      (go loop1)
    pivot1
      (tuer-ligne N (icol p1))
      (pivot-parallele M B p1)
      (pivot M p1)
      (go depart1)

    depart2
      (setf p1 (terme-minimal-matrice N))
    loop2
      (if (null p1)
          (go depart3)
          (if (= 1 (abs (val p1)))
              (go pivot2)
              (progn (setf p2 (reste-minimal-ligne N p1))
                     (if (null p2)
                         (progn (setf p2 (reste-minimal-colonne N p1))
                                (if (null p2)
                                    (go pivot2-torsion)
                                    (go op-lig2)))
                         (go op-col2)))))
    op-lig2
      (setf div (diviseur (val p2) (val p1)))
      (op-col-n B (ilig p2) (ilig p1) (- div))
      (op-lig-n N (ilig p1) (ilig p2) div)
      (setf p1 p2)
      (go loop2)
    op-col2
      (op-col-n N (icol p1) (icol p2) (diviseur (val p2) (val p1)))
      (setf p1 p2)
      (go loop2)
    pivot2-torsion
      (setf res (cons (generateur-torsion-H* B N p1) res))
    pivot2
      (tuer-colonne B (ilig p1))
      (pivot N p1)
      (go depart2)

    depart3
      (return (append res (terminer-H* B)))))

(DEFVAR *HOMOLOGY-VERBOSE* t)

(DEFUN ROW-FINDER (basis cmpr)
  (declare (type list basis) (type function cmpr))
  (let* ((v (let ((i 0)) (map 'simple-vector #'(lambda (g) (cons g (incf i))) basis)))
         (v (sort v #'(lambda (a b) (eq (funcall cmpr (car a) (car b)) :less)))))
    (declare (type simple-vector v))
    #'(lambda (g)
        (let ((lo 0) (hi (length v)))
          (declare (type fixnum lo hi))
          (loop
            (when (>= lo hi) (error "~A is not in the basis." g))
            (let* ((mid (ash (+ lo hi) -1)) (item (svref v mid)))
              (ecase (funcall cmpr g (car item))
                (:equal (return (cdr item)))
                (:less (setf hi mid))
                (:greater (setf lo (1+ mid))))))))))

(DEFVAR *BNDR-MEMO* nil)
;; The columns of the last boundary matrices computed by MAP-BNDR: a list of
;; (chcm n sorc trgt columns), the last one used at first.  COLUMNS: a vector,
;; from 1, of lists of (row . coefficient), or :UNKNOWN.  CHML-CLSS needs again
;; the matrices which HOMOLOGY has just computed, and the native core may have
;; been released meanwhile, see *NATIVE-MEMORY*.

(DEFVAR *BNDR-MEMO-LENGTH* 4)
(DECLAIM (type fixnum *bndr-memo-length*))

(DEFUN BNDR-MEMO (chcm n sorc trgt)
  ;; the vector of the columns kept for this matrix, a new one if there is none
  (declare (type chain-complex chcm) (type fixnum n) (list sorc trgt))
  (flet ((same (list1 list2)
           (or (eq list1 list2)
               (and (= (length list1) (length list2))
                    (let ((cmpr (cmpr chcm)))
                      (every #'(lambda (gnrt1 gnrt2)
                                 (eq :equal (funcall cmpr gnrt1 gnrt2)))
                        list1 list2))))))
    (let ((entry (find-if #'(lambda (entry)
                              (and (eq chcm (first entry)) (= n (second entry))))
                   *bndr-memo*)))
      (unless (and entry (same sorc (third entry)) (same trgt (fourth entry)))
        (setf entry (list chcm n sorc trgt
                          (make-array (1+ (length sorc)) :initial-element :unknown))))
      (setf *bndr-memo*
        (cons entry (remove-if #'(lambda (other)
                                   (and (eq chcm (first other)) (= n (second other))))
                               *bndr-memo*)))
      (when (> (length *bndr-memo*) *bndr-memo-length*)
        (setf *bndr-memo* (subseq *bndr-memo* 0 *bndr-memo-length*)))
      (fifth entry))))

(DEFUN MAP-BNDR (function chcm n &optional skip)
  ;; calls (FUNCTION i j c) for every term c of the boundary matrix in dimension
  ;; n, row i, column j, the columns in increasing order.  SKIP is NIL or a bit
  ;; vector: the columns with 1 are not computed.  The columns are kept for the
  ;; next calls, see *BNDR-MEMO*.
  ;; -> the numbers of rows and columns
  (declare
   (type function function)
   (type chain-complex chcm)
   (type fixnum n)
   (type (or null simple-bit-vector) skip))
  (when (eq (basis chcm) :locally-effective)
    (error "CHCM-MAT cannot work with a LOCALLY-EFFECTIVE chain complex."))
  (let* ((sorc (basis chcm n))
         (trgt (basis chcm (1- n)))
         (sorcl (length sorc))
         (find-row (row-finder trgt (cmpr chcm)))
         (memo (bndr-memo chcm n sorc trgt))
         (j 0))
    (declare
     (list sorc trgt)
     (type fixnum sorcl j)
     (type function find-row)
     (type simple-vector memo))
    (format t "~%Computing boundary-matrix in dimension ~D.
Rank of the source-module : ~D.~2%"
      n sorcl)
    (dolist (gnrt sorc)
      (incf j)
      (unless (and skip (= 1 (sbit skip j)))
        (when (eq :unknown (svref memo j))
          (when *homology-verbose*
            (clock)
            (format t "Computing the boundary of the generator ~D/~D (dimension ~D) :"
              j sorcl n)
            (print gnrt))
          ;; in Lisp or by the native core, see native.lisp
          (setf (svref memo j)
            (mapcar #'(lambda (term)
                        (declare (type term term))
                        (cons (funcall find-row (gnrt term)) (cffc term)))
              (cmbn-list (mat-bndr chcm n gnrt))))
          (when *homology-verbose*
            (format t "~%End of computing.~2%")))
        (dolist (entry (svref memo j))
          (funcall function (car entry) j (cdr entry)))))
    (values (length trgt) sorcl)))

(DEFUN CHCM-MAT (chcm n)
  (declare
   (type chain-complex chcm)
   (type fixnum n))
  (when (eq (basis chcm) :locally-effective)
    (error "CHCM-MAT cannot work with a LOCALLY-EFFECTIVE chain complex."))
  (let ((mat (creer-matrice (length (basis chcm (1- n))) (length (basis chcm n)))))
    (declare (type matrice mat))
    (map-bndr #'(lambda (i j c)
                  (maj-terme (chercher-hor (baselig mat i) j)
                             (chercher-ver (basecol mat j) i)
                             c))
              chcm n)
    mat))

#|
()
(setf d (delta 3))
(chcm-mat d 2)
(chcm-mat d 3)
(chcm-mat d 4)
|#

;;;
;;; Homology groups without generators: only the rank of one matrix and the
;;; elementary divisors of the other one are needed.  HOMOLOGIE also computes
;;; generators and chooses its pivots without looking at the size of the
;;; matrix, so that its coefficients can have thousands of digits even for
;;; small sparse matrices.  Here the pivot is among the smallest terms, and
;;; among them one creating few new terms (Markowitz).
;;;
;;; A row is a list of (column . value), the columns increasing.  The rows
;;; waiting for a pivot are in a heap, ordered by (smallest absolute value,
;;; length).  Nothing is searched in the whole matrix.
;;;

(DEFSTRUCT (SPRS (:conc-name sprs-))
  (rows #() :type simple-vector)
  ;; column -> rows where it appears; can also contain obsolete ones
  (cols #() :type simple-vector)
  ;; column -> number of non-null terms
  (cnts #() :type simple-vector)
  ;; heap of entries (min length . row); obsolete entries are discarded when met
  (heap (make-array 64 :adjustable t :fill-pointer 0) :type vector))

(DEFUN SPRS-LESS (item1 item2)
  (declare (type cons item1 item2))
  (let ((min1 (first item1)) (min2 (first item2)))
    (declare (type integer min1 min2))
    (or (< min1 min2)
        (and (= min1 min2)
             (< (the fixnum (second item1)) (the fixnum (second item2)))))))

(DEFUN SPRS-PUSH (item heap)
  (declare (type cons item) (type vector heap))
  (vector-push-extend item heap)
  (do ((i (1- (length heap))))
      ((zerop i))
    (declare (type fixnum i))
    (let ((parent (ash (1- i) -1)))
      (unless (sprs-less (aref heap i) (aref heap parent)) (return))
      (rotatef (aref heap i) (aref heap parent))
      (setf i parent))))

(DEFUN SPRS-POP (heap)
  (declare (type vector heap))
  (let ((rslt (aref heap 0))
        (last (vector-pop heap))
        (n (length heap)))
    (declare (type fixnum n))
    (when (plusp n)
      (setf (aref heap 0) last)
      (do ((i 0))
          (nil)
        (declare (type fixnum i))
        (let ((son (1+ (* 2 i))))
          (declare (type fixnum son))
          (when (>= son n) (return))
          (when (and (< (1+ son) n)
                     (sprs-less (aref heap (1+ son)) (aref heap son)))
            (incf son))
          (unless (sprs-less (aref heap son) (aref heap i)) (return))
          (rotatef (aref heap i) (aref heap son))
          (setf i son))))
    rslt))

(DEFUN SPRS-SCHEDULE (sprs il)
  ;; to be called when the row il is modified
  (declare (type sprs sprs) (type fixnum il))
  (let ((row (svref (sprs-rows sprs) il)))
    (declare (type list row))
    (when row
      (let ((min (abs (the integer (cdar row)))) (length 0))
        (declare (type integer min) (type fixnum length))
        (dolist (term row)
          (incf length)
          (let ((val (abs (the integer (cdr term)))))
            (when (< val min) (setf min val))))
        (sprs-push (list* min length il row) (sprs-heap sprs))))))

(DEFUN MATRICE-SPRS (mat)
  (declare (type matrice mat))
  (let* ((nlig (nlig mat)) (ncol (ncol mat))
         (sprs (make-sprs :rows (make-array (1+ nlig) :initial-element nil)
                          :cols (make-array (1+ ncol) :initial-element nil)
                          :cnts (make-array (1+ ncol) :initial-element 0))))
    (do ((il 1 (1+ il)))
        ((> il nlig))
      (let* ((ptl (baselig mat il)) (row nil))
        (do ((pl (left ptl) (left pl)))
            ((eq pl ptl))
          (push (cons (icol pl) (val pl)) row)
          (push il (svref (sprs-cols sprs) (icol pl)))
          (incf (svref (sprs-cnts sprs) (icol pl))))
        (setf (svref (sprs-rows sprs) il) row)
        (sprs-schedule sprs il)))
    sprs))

(DEFUN SPRS-ADD-ROW (sprs il1 il2 lambda)
  ;; row il2 := row il2 + lambda * row il1
  (declare (type sprs sprs) (type fixnum il1 il2) (type integer lambda))
  (let* ((rows (sprs-rows sprs)) (cols (sprs-cols sprs)) (cnts (sprs-cnts sprs))
         (mark1 (svref rows il1)) (mark2 (svref rows il2))
         (head (list nil)) (tail head))
    (declare (type list mark1 mark2) (type cons head tail))
    (flet ((add (term)
             (setf tail (setf (cdr tail) (list term)))))
      (declare (inline add))
      (loop
        (when (endp mark1)
          ;; the end is shared, the rows are never modified in place
          (setf (cdr tail) mark2)
          (return))
        (let ((ic1 (caar mark1))
              (ic2 (if mark2 (caar mark2) most-positive-fixnum)))
          (declare (type fixnum ic1 ic2))
          (cond ((< ic2 ic1) (add (pop mark2)))
                ((< ic1 ic2)
                 (add (cons ic1 (* lambda (the integer (cdar mark1)))))
                 (pop mark1)
                 (push il2 (svref cols ic1))
                 (incf (the fixnum (svref cnts ic1))))
                (t
                 (let ((val (+ (the integer (cdar mark2))
                               (* lambda (the integer (cdar mark1))))))
                   (if (zerop val)
                       (decf (the fixnum (svref cnts ic1)))
                     (add (cons ic1 val))))
                 (pop mark1)
                 (pop mark2))))))
    (setf (svref rows il2) (cdr head))))

(DEFUN SPRS-TERM (sprs il ic)
  (declare (type sprs sprs) (type fixnum il ic))
  (dolist (term (svref (sprs-rows sprs) il) 0)
    (let ((ic2 (car term)))
      (declare (type fixnum ic2))
      (cond ((= ic2 ic) (return (cdr term)))
            ((> ic2 ic) (return 0))))))

(DEFUN SPRS-COLUMN (sprs ic)
  ;; the rows where the column ic is present, each one once
  (declare (type sprs sprs) (type fixnum ic))
  (let ((rslt (delete-if #'(lambda (il) (eql 0 (sprs-term sprs il ic)))
                (delete-adjacent-duplicates
                 (sort (svref (sprs-cols sprs) ic) #'<)))))
    (setf (svref (sprs-cols sprs) ic) rslt)
    (copy-list rslt)))

(DEFUN DELETE-ADJACENT-DUPLICATES (list)
  (do ((mark list))
      ((endp (cdr mark)) list)
    (if (eql (car mark) (cadr mark))
        (setf (cdr mark) (cddr mark))
      (setf mark (cdr mark)))))

(DEFUN SPRS-CHOOSE (sprs)
  ;; NIL if the matrix is null, otherwise the row and the column of a pivot
  (declare (type sprs sprs))
  (let ((heap (sprs-heap sprs)) (cnts (sprs-cnts sprs))
        (candidates nil) (min nil)
        (best-cost nil) (best-il nil) (best-ic nil))
    (loop
      (when (or (zerop (length heap))
                (and min (> (the integer (first (aref heap 0))) min))
                (>= (length candidates) 8)
                (and best-cost (zerop best-cost)))
        (return))
      (let ((item (sprs-pop heap)))
        (destructuring-bind (min2 length il . row) item
          (declare (type fixnum length il))
          (when (eq row (svref (sprs-rows sprs) il))
            (push item candidates)
            (setf min min2)
            (dolist (term row)
              (when (= (abs (the integer (cdr term))) min2)
                (let ((cost (* (1- length)
                               (1- (the fixnum (svref cnts (car term)))))))
                  (when (or (null best-cost) (< cost best-cost))
                    (setf best-cost cost best-il il best-ic (car term))))))))))
    (dolist (item candidates)
      (unless (eql (third item) best-il)
        (sprs-push item heap)))
    (values best-il best-ic)))

(DEFUN SPRS-PIVOT (sprs il ic)
  ;; isolates a term by row and column operations, removes its row and its
  ;; column, and returns its absolute value.
  (declare (type sprs sprs) (type fixnum il ic))
  (let ((rows (sprs-rows sprs)) (cnts (sprs-cnts sprs)) (modified nil))
    (loop
      (let ((pivot (sprs-term sprs il ic)) (min nil) (min-il nil))
        (declare (type integer pivot))
        ;; the column
        (dolist (il2 (sprs-column sprs ic))
          (unless (eql il2 il)
            (sprs-add-row sprs il il2
                          (- (round (the integer (sprs-term sprs il2 ic)) pivot)))
            (pushnew il2 modified)
            (let ((rest (abs (the integer (sprs-term sprs il2 ic)))))
              (when (and (plusp rest) (or (null min) (< rest min)))
                (setf min rest min-il il2)))))
        (if min
            (progn (pushnew il modified) (setf il min-il))
          ;; the column is null elsewhere: the column operations modify this
          ;; row only
          (let ((row nil) (min nil) (min-ic nil))
            (dolist (term (svref rows il))
              (destructuring-bind (ic2 . val) term
                (let ((rest (if (eql ic2 ic) val (nth-value 1 (round val pivot)))))
                  (declare (type integer rest))
                  (cond ((zerop rest) (decf (the fixnum (svref cnts ic2))))
                        (t
                         (push (cons ic2 rest) row)
                         (unless (eql ic2 ic)
                           (when (or (null min) (< (abs rest) min))
                             (setf min (abs rest) min-ic ic2))))))))
            (setf (svref rows il) (nreverse row))
            (unless min
              (decf (the fixnum (svref cnts ic)))
              (setf (svref rows il) nil)
              (dolist (il2 modified)
                (sprs-schedule sprs il2))
              (return (abs pivot)))
            (setf ic min-ic)))))))

(DEFUN SPRS-DIVISORS (sprs)
  ;; -> the list of the elementary divisors greater than 1, each one dividing
  ;; the next one, the rank, and two bit vectors: the rows and the columns of
  ;; the unit pivots, see below.  SPRS is destroyed.
  (declare (type sprs sprs))
  (let ((rank 0) (divisors nil) (straight t)
        (unit-rows (make-array (length (sprs-rows sprs))
                               :element-type 'bit :initial-element 0))
        (unit-cols (make-array (length (sprs-cols sprs))
                               :element-type 'bit :initial-element 0)))
    (declare (type fixnum rank) (type list divisors))
    (loop
      (multiple-value-bind (il ic) (sprs-choose sprs)
        (unless il (return))
        (incf rank)
        ;; the other pivots can change the bases in a more complicated way
        (unless (= 1 (abs (the integer (sprs-term sprs il ic))))
          (setf straight nil))
        (when straight
          (setf (sbit unit-rows il) 1
                (sbit unit-cols ic) 1))
        (let ((divisor (sprs-pivot sprs il ic)))
          (unless (eql divisor 1)
            (push divisor divisors)))))
    (do ((mark1 divisors (cdr mark1)))
        ((endp mark1))
      (do ((mark2 (cdr mark1) (cdr mark2)))
          ((endp mark2))
        (let ((gcd (gcd (car mark1) (car mark2))))
          (setf (car mark2) (* (car mark1) (floor (car mark2) gcd))
                (car mark1) gcd))))
    (values (delete 1 divisors) rank unit-rows unit-cols)))

(DEFUN MATRICE-DIVISORS (mat)
  ;; -> the list of the elementary divisors greater than 1, each one dividing
  ;; the next one, and the rank.  The matrix is not modified.
  (declare (type matrice mat))
  (multiple-value-bind (divisors rank) (sprs-divisors (matrice-sprs mat))
    (values divisors rank)))

;;;
;;; The unit pivots of a boundary matrix make a part of the next ones useless,
;;; because d_n o d_(n+1) = 0.  As long as every pivot is +1 or -1:
;;;
;;;   - the pivot (i,j) of d_(n+1) gives a boundary +-g_i + (generators of C_n
;;;     which are not the row of an earlier pivot).  Its image by d_n is null,
;;;     so that the column i of d_n is a combination of the other ones: it has
;;;     not even to be computed.
;;;   - in the same way, the pivot (i,j) of d_n is in a combination of the rows
;;;     of d_n, null when multiplied by d_(n+1), so that the row j of d_(n+1)
;;;     is a combination of the other ones.
;;;
;;; The rank and the elementary divisors are the same without these columns or
;;; without these rows.
;;;

(DEFUN BNDR-DIVISORS (chcm n &key skip-rows skip-cols)
  ;; SPRS-DIVISORS of the boundary matrix in dimension n.  SKIP-ROWS and SKIP-COLS are NIL or bit vectors.
  (declare (type chain-complex chcm) (type fixnum n)
           (type (or null simple-bit-vector) skip-rows skip-cols))
  (when (eq (basis chcm) :locally-effective)
    (error "BNDR-DIVISORS cannot work with a LOCALLY-EFFECTIVE chain complex."))
  (let* ((nlig (length (the list (basis chcm (1- n)))))
         (ncol (length (the list (basis chcm n))))
         (rows (make-array (1+ nlig) :initial-element nil))
         (cols (make-array (1+ ncol) :initial-element nil))
         (cnts (make-array (1+ ncol) :initial-element 0))
         (sprs (make-sprs :rows rows :cols cols :cnts cnts)))
    (declare (type fixnum nlig ncol) (type simple-vector rows cols cnts))
    (map-bndr #'(lambda (i j c)
                  (declare (type fixnum i j))
                  (unless (and skip-rows (= 1 (sbit skip-rows i)))
                    (push (cons j c) (svref rows i))
                    (push i (svref cols j))
                    (incf (the fixnum (svref cnts j)))))
              chcm n skip-cols)
    (do ((i 1 (1+ i)))
        ((> i nlig))
      (declare (type fixnum i))
      (setf (svref rows i) (nreverse (svref rows i))))
    ;; by the native library if possible, see smith.rs
    (multiple-value-bind (divisors rank unit-rows unit-cols) (native-smith rows ncol)
      (when (and rank *native-smith-check*)
        (let ((sprs2 (make-sprs :rows (copy-seq rows)
                                :cols (make-array (1+ ncol) :initial-element nil)
                                :cnts (make-array (1+ ncol) :initial-element 0))))
          (do ((i 1 (1+ i)))
              ((> i nlig))
            (dolist (term (svref rows i))
              (push i (svref (sprs-cols sprs2) (car term)))
              (incf (svref (sprs-cnts sprs2) (car term))))
            (sprs-schedule sprs2 i))
          (multiple-value-bind (divisors2 rank2) (sprs-divisors sprs2)
            (unless (and (eql rank rank2) (equal divisors divisors2))
              (error "BNDR-DIVISORS in dimension ~D: rank ~D and divisors ~A by the ~
                      library, ~D and ~A in Lisp." n rank divisors rank2 divisors2)))))
      (if rank
          (values divisors rank unit-rows unit-cols)
        (progn
          (do ((i 1 (1+ i)))
              ((> i nlig))
            (declare (type fixnum i))
            (sprs-schedule sprs i))
          (sprs-divisors sprs))))))

(DEFUN CHCM-HOMOLOGY-NEXT (chcm n &optional rank unit-cols)
  ;; prints the homology group in dimension n.  RANK and UNIT-COLS are those of
  ;; d_n if they are known, and those of d_(n+1) are returned, so that each
  ;; matrix is computed once for consecutive dimensions.
  (declare (type chain-complex chcm) (type fixnum n))
  (multiple-value-bind (divisors rank2 unit-rows unit-cols2)
      (bndr-divisors chcm (1+ n) :skip-rows unit-cols)
    (declare (type list divisors) (type fixnum rank2))
    (unless rank
      (setf rank (nth-value 1 (bndr-divisors chcm n :skip-cols unit-rows))))
    (format t "~3%Homology in dimension ~D :~%" n)
    (dolist (item (append divisors
                          (make-list (- (length (the list (basis chcm n)))
                                        (the fixnum rank) rank2)
                                     :initial-element 0)))
      (declare (type integer item))
      (format t "~2%Component Z")
      (unless (zerop item)
        (format t "/~DZ" item)))
    (terpri) (terpri)
    (done)
    (values rank2 unit-cols2)))

(defun chcm-homology (cc n)
  (declare (type chain-complex cc) (type fixnum n))
  (chcm-homology-next cc n)
  (values))

#|
()
(setf d (sphere 3))
(chcm-homology d 2)
(chcm-homology d 3)
(chcm-homology d 4)
|#

(defun chcm-homology-gen (cc n)
  (declare (type chain-complex cc) (type fixnum n))
  (let ((src (cons :unused (basis cc n)))
        (rsl (homologie (chcm-mat cc n) (chcm-mat cc (1+ n)))))
    (declare (type list src rsl))
    (format t "~3%Homology in dimension ~D :~%" n)
    (dolist (item rsl)
      (declare (type list item))
      (format t "~%Component Z")
      (unless (zerop (first item)) 
        (format t "/~DZ" (first item))))
    (terpri) (terpri)
    (setf rsl (mapcar #'cdr rsl))
    (setf rsl (mapcar #'(lambda (item)
                          (declare (type list item))
                          (mapcar #'(lambda (term)
                                      (declare (type term term))
                                      (term (car term) (nth (cdr term) src)))
                            item))
                rsl))
    (setf rsl (mapcar #'(lambda (item)
                          (declare (type list item))
                          (make-cmbn :degr n :list item))
                rsl))
    rsl))    
    
#|
()
(setf d (sphere 3))
(chcm-homology-gen d 2)
(chcm-homology-gen d 3)
(chcm-homology-gen d 4)

|#

(defun chcm-homology-gen-old (cc n)
  (declare (type chain-complex cc) (type fixnum n))
  (let ((src (cons :unused (basis cc n)))
        (rsl (homologie (chcm-mat cc n) (chcm-mat cc (1+ n)))))
    (declare (type list src rsl))
    (format t "~3%Homology in dimension ~D :~%" n)
    (dolist (item rsl)
      (declare (type list item))
      (format t "~2%Component Z")
      (unless (zerop (first item)) 
	(format t "/~DZ" (first item)))
      (format t "~2%Generator :")
      (dolist (item2 (rest item))
	(declare (type cons item2))
	(format t "~%~D~6T*  ~S" (car item2) (nth (cdr item2) src)))))
  (done))

#|
()
(setf d (sphere 3))
(chcm-homology-gen-old d 2)
(chcm-homology-gen-old d 3)
(chcm-homology-gen-old d 4)
|#

(defun matrix-line (m i)
  (declare (type matrice m) (type fixnum i))
  (the list
    (let ((start (baselig m i)))
      (do ((p (left start) (left p))
           (rslt +empty-list+ (cons (list (icol p) (val p)) rslt)))
          ((eq p start) rslt)))))

#|
(setf m (creer-matrice 3 6))
(maj-ligne m 1 '((1 2) (3 4) (5 6)))
m
(maj-ligne m 2 '((1 2) (3 4) (5 6)))
m
(dotimes (i 3)
  (print (matrix-line m (1+ i))))
|#
  
(defun matrix-transpose (m)
  (declare (type matrice m))
  (the matrice
    (let ((rslt (creer-matrice (ncol m) (nlig m))))
      (do ((ilig 1 (1+ ilig)))
          ((> ilig (nlig m)))
        (maj-colonne rslt ilig (matrix-line m ilig)))
      rslt)))

#|
(setf m (mat-aleat 5 8 0.5 10))
(matrix-transpose m)
|#
