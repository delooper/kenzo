;;;  NEW-SMITH  NEW-SMITH  NEW-SMITH  NEW-SMITH  NEW-SMITH  NEW-SMITH
;;;  NEW-SMITH  NEW-SMITH  NEW-SMITH  NEW-SMITH  NEW-SMITH  NEW-SMITH
;;;  NEW-SMITH  NEW-SMITH  NEW-SMITH  NEW-SMITH  NEW-SMITH  NEW-SMITH

(IN-PACKAGE #:cat-9)

(PROVIDE "smith")

;; New-version uses the other type MATRICE = sparse-matrices
;; (DEFTYPE MATRIX () '(array fixnum (* *)))


;; Replaces (DEFUN RANDOM-MATRIX (line-n column-n max)...

(DEFMACRO RANDOM-MATRIX (line-n column-n dnst max)
  `(mat-aleat ,line-n ,column-n ,dnst ,max))

#|
(random-matrix 5 10 .2 100)
|#
  
;; Replaces (DEFUN IDNT-MTRX (n)...

(DEFMACRO IDNT-MTRX (n)
  `(identite ,n))

#|
(idnt-mtrx 3)
|#

;; Replaces (DEFUN COPY-MTRX (mtrx)...
(DEFMACRO COPY-MTRX (mtrx)
  `(copier-matrice ,mtrx))

#|
(setf m (random-matrix 3 4 .4 10))
(copy-mtrx m)
;; Warning: The next (equalp ) cannot work
;;     because of the new circular structure of m.
;;   Generates an ACL crash !
;; (equalp m (copy-mtrx m))
|#

#|
(setf m (random-matrix 3 4 .4 10))
(line-number m)
(column-number m)
|#

;; In the former smith, the indices start from 0
;;   and the intervals have the format [0 .. n-1[

;; Now the indices start from 1
;;   and the intervals have the format [1 .. n]

;; So that the below submatrix has k columns numbered [1 .. k]

(DEFUN LEFT-SUBMATRIX (mtrx k)
  ;;; keeps the columns of index <= k
  (declare (type matrice mtrx) (type fixnum k))
  (the matrice
    (let ((line-number (line-number mtrx)))
      (declare (type fixnum line-number))
      (let ((rslt (creer-matrice line-number k)))
        (declare (type matrice rslt))
        (do ((basecol (uplig mtrx))
             (il 1 (1+ il)))
            ((> il line-number))
          (declare (type array basecol) (type fixnum il))
          (let ((spl0 (baselig mtrx il)))
            (declare (type t-mat spl0))
            (do ((spl (left (chercher-hor spl0 k)) (left spl))
                 (tpl (baselig rslt il) (left tpl)))
                ((eq spl spl0))
              (declare (type t-mat spl tpl))
              (inserer-terme tpl (aref basecol (icol spl)) (val spl)))))
        rslt))))

#|
(setf m (random-matrix 5 10 .6 10))
(left-submatrix m 5)
(left-submatrix m 10)
(left-submatrix m 0)
(setf m (creer-matrice 5 10))
(left-submatrix m 5)
|#


(DEFUN MTRX-PRDC (mtrx1 mtrx2)
  (declare (type matrice mtrx1 mtrx2))
  (the matrice
    (let ((nl (line-number mtrx1))
          (nc (column-number mtrx2))
          (n (column-number mtrx1)))
      (declare (type fixnum nl nc n))
      (assert (eql n (line-number mtrx2)))
      (let ((rslt (creer-matrice nl nc)))
        (declare (type matrice rslt))
        (do ((il 1 (1+ il)))
            ((> il nl))
          (declare (type fixnum il))
          (do ((pl01 (baselig mtrx1 il))
               (pl0r (baselig rslt il))               
               (ic 1 (1+ ic)))
              ((> ic nc))
            (declare (type t-mat pl01 pl0r) (type fixnum ic))
            (let ((pl (left pl01))
                  (pc (up (basecol mtrx2 ic)))
                  (sum 0))
              (declare (type t-mat pl pc) (type integer sum))
              (loop
                (let ((ilic (icol pl))
                      (icil (ilig pc)))
                  (declare (type fixnum ilic icil))
                  (when (zerop ilic) (return))
                  (when (zerop icil) (return))
                  (cond ((eql ilic icil)
                         (incf sum (safe-* (val pl) (val pc)))
                         (setf pl (left pl) pc (up pc)))
                        ((> ilic icil)
                         (setf pl (left pl)))
                        (t
                         (setf pc (up pc))))))
              (unless (zerop sum)
                (inserer-terme pl0r (basecol rslt ic) sum)))))
        rslt))))

#|
(setf m (random-matrix 1 1 1 10))
(mtrx-prdc m m)
(setf m1 (random-matrix 2 3 .8 5))
(setf m2 (random-matrix 3 2 .8 5))
(mtrx-prdc m1 m2)
(setf m1 (random-matrix 3 5 .8 2))
(setf m2 (random-matrix 5 1 .8 2))
(mtrx-prdc m1 m2)
(setf m1 (creer-matrice 3 5))
(setf m2 (random-matrix 5 4 .8 10))
(mtrx-prdc m1 m2)
(setf m1 (creer-matrice 3 5))
(setf m2 (random-matrix 6 3 .8 10))
(mtrx-prdc m2 m1)
(setf m1 (creer-matrice 3 5))
(setf m2 (creer-matrice 5 4))
(mtrx-prdc m1 m2)
(setf m1 (random-matrix 1 2 2 10))
(setf m2 (creer-matrice 2 1))
(inserer-terme (baselig m2 1) (basecol m2 1) (val (up (basecol m1 2))))
(inserer-terme (baselig m2 2) (basecol m2 1) (- (val (up (basecol m1 1)))))
m2
(mtrx-prdc m1 m2)
|#

(DEFMACRO CHCM-MTRX (chcm degr)
  `(chcm-mat ,chcm ,degr))

#|
(setf d (delta 5))
(chcm-mtrx d 3)
(mtrx-prdc (chcm-mtrx d 2) (chcm-mtrx d 3))
(setf m (moore 2 2))
(dotimes (i 5)
  (print (chcm-mtrx m i)))
(dotimes (i 6)
  (print (list (length (leftcol (chcm-mtrx m i)))
               (length (uplig (chcm-mtrx m i))))))
|#

(DEFUN EXTRACT-LINE (mtrx ilig)
  (declare (type matrice mtrx) (type fixnum ilig))
  (the list
    (let ((pl0 (baselig mtrx ilig)))
      (declare (type t-mat pl0))
      (do ((pl (left pl0) (left pl))
           (rslt +empty-list+ (cons (list (icol pl) (val pl)) rslt)))
          ((eq pl pl0) rslt)
        (declare (type t-mat pl) (type list rslt))))))

#|
(setf m (random-matrix 4 10 1 10))
(extract-line m 3)
|#

(DEFUN EXTRACT-COLUMN (mtrx icol)
  (declare (type matrice mtrx) (type fixnum icol))
  (the list
    (let ((pc0 (basecol mtrx icol)))
      (declare (type t-mat pc0))
      (do ((pc (up pc0) (up pc))
           (rslt +empty-list+ (cons (list (ilig pc) (val pc)) rslt)))
          ((eq pc pc0) rslt)
        (declare (type t-mat pc) (type list rslt))))))

#|
(setf m (random-matrix 4 10 1 10))
(extract-column m 3)
|#

(DEFUN EXTRACT-TERM (matrix il ic)
  (declare (type matrice matrix) (type fixnum ic il))
  (the integer
    (do ((p (left (baselig matrix il)) (left p)))
        (nil)
      (declare (type t-mat p))
      (let ((p-ic (icol p)))
        (declare (type fixnum p-ic))
        (when (<= p-ic ic)
          (return-from extract-term
            (if (eql p-ic ic)
                (val p)
              0)))))))

#|
(setf m (random-matrix 2 3 1 10))
(dotimes (il 2)
  (dotimes (ic 3)
    (print (list il ic (extract-term m (1+ il) (1+ ic))))))
|#

(DEFUN NEW-LINE (mtrx ilig list)
  (declare (type matrice mtrx) (type fixnum ilig) (type list list))
  (the matrice
    (let ((peigne (peigne-ver mtrx (basecol mtrx 0) ilig))
          (pl0 (baselig mtrx ilig)))
      (declare (type list peigne) (type t-mat pl0))
      (map nil #'(lambda (item)
                   (declare (type t-mat item))
                   (when (eq (left pl0) (up item))
                     (supprimer-terme pl0 item)))
        peigne)
      (do ((markp (nreverse peigne) (cdr markp))
           (icol 1 (1+ icol))
           (markl list))
          ((endp markl))
        (declare (type list markp markl) (type fixnum icol))
        (when (eql (caar markl) icol)
          (inserer-terme pl0 (car markp) (cadar markl))
          (setf markl (cdr markl))))      
      mtrx)))

#|
(setf m (random-matrix 5 10 1 10))
(new-line m 3 nil)
(setf m (random-matrix 5 10 1 10))
(new-line m 3 '((2 5) (10 10)))
|#

(DEFUN NEW-COLUMN (mtrx icol list)
  (declare (type matrice mtrx) (type fixnum icol) (type list list))
  (the matrice
    (let ((peigne (peigne-hor mtrx (baselig mtrx 0) icol))
          (pc0 (basecol mtrx icol)))
      (declare (type list peigne) (type t-mat pc0))
      (map nil #'(lambda (item)
                   (declare (type t-mat item))
                   (when (eq (up pc0) (left item))
                     (supprimer-terme item pc0)))
        peigne)
      (do ((markp (nreverse peigne) (cdr markp))
           (ilig 1 (1+ ilig))
           (markc list))
          ((endp markc))
        (declare (type list markp markc) (type fixnum ilig))
        (when (eql (caar markc) ilig)
          (inserer-terme (car markp) pc0 (cadar markc))
          (setf markc (cdr markc))))      
      mtrx)))

#|
(setf m (random-matrix 5 10 1 10))
(new-column m 3 nil)
(setf m (random-matrix 5 10 1 10))
(new-column m 3 '((2 5) (5 10)))
|#

(DEFUN SAFE-* (arg1 arg2)
  ;; Matrix entries are Lisp integers: machine integers (fixnums) that
  ;; become bignums only when a result overflows.  This used to signal
  ;; an error on overflow instead.
  (declare (type integer arg1 arg2))
  (* arg1 arg2))

#|
(safe-* 23170 23170)
(safe-* 23170 23171)
|#

(DEFUN SAFE-+ (arg1 arg2)
  ;; Matrix entries are Lisp integers: machine integers (fixnums) that
  ;; become bignums only when a result overflows.  This used to signal
  ;; an error on overflow instead.
  (declare (type integer arg1 arg2))
  (+ arg1 arg2))

#|
(safe-+ 268435456 268435455)
(safe-+ 268435456 268435456)
|#


(DEFUN LINE-OP (mtrx lambda iline1 iline2)
  ;; line2 := line2 + lambda * line1
  (declare
   (type matrice mtrx)
   (type integer lambda) (type fixnum iline1 iline2))
  (the matrice
    (let ((mark1 (extract-line mtrx iline1))
          (mark2 (extract-line mtrx iline2))
          (new-line2 +empty-list+))
      (declare (type list mark1 mark2 new-line2))
      (loop
        (when (endp mark1)
          (setf new-line2 (nreconc new-line2 mark2))
          (return))
        (when (endp mark2)
          (setf new-line2
            (nreconc new-line2
                     (mapcar #'(lambda (item)
                                 (declare (type list item))
                                 (list (first item)
                                       (safe-* lambda (second item))))
                       mark1)))
          (return))
        (let ((icol1 (caar mark1))
              (icol2 (caar mark2)))
          (declare (type fixnum icol1 icol2))
          (cond ((< icol1 icol2)
                 (push (list icol1 (safe-* lambda (second (pop mark1))))
                       new-line2))
                ((> icol1 icol2)
                 (push (list icol2 (second (pop mark2))) new-line2))
                (t (let ((new-val (safe-+ (safe-* lambda (second (pop mark1)))
                                     (second (pop mark2)))))
                     (declare (type integer new-val))
                     (unless (zerop new-val)
                       (push (list icol1 new-val) new-line2)))))))
      (new-line mtrx iline2 new-line2)
      mtrx)))

#|
(setf m (random-matrix 5 10 1 10))
(line-op m 2 3 4)
|#
    
(DEFUN COLUMN-OP (mtrx lambda icol1 icol2)
  ;; col2 := col2 + lambda * col1
  (declare
   (type matrice mtrx)
   (type integer lambda) (type fixnum icol1 icol2))
  (the matrice
    (let ((mark1 (extract-column mtrx icol1))
          (mark2 (extract-column mtrx icol2))
          (new-column2 +empty-list+))
      (declare (type list mark1 mark2 new-column2))
      (loop
        (when (endp mark1)
          (setf new-column2 (nreconc new-column2 mark2))
          (return))
        (when (endp mark2)
          (setf new-column2
            (nreconc new-column2
                     (mapcar #'(lambda (item)
                                 (declare (type list item))
                                 (list (first item)
                                       (safe-* lambda (second item))))
                       mark1)))
          (return))
        (let ((ilig1 (caar mark1))
              (ilig2 (caar mark2)))
          (declare (type fixnum ilig1 ilig2))
          (cond ((< ilig1 ilig2)
                 (push (list ilig1 (safe-* lambda (second (pop mark1))))
                       new-column2))
                ((> ilig1 ilig2)
                 (push (list ilig2 (second (pop mark2))) new-column2))
                (t (let ((new-val (safe-+ (safe-* lambda (second (pop mark1)))
                                     (second (pop mark2)))))
                     (declare (type integer new-val))
                     (unless (zerop new-val)
                       (push (list ilig1 new-val) new-column2)))))))
      (new-column mtrx icol2 new-column2)
      mtrx)))

#|
(setf m (random-matrix 5 10 1 10))
(column-op m 2 3 4)
|#

;;; The matrices cannot be compared by equalp,
;;;   because of their circular structure,
;;;   needing a specific equality function.

(DEFUN EQUAL-MATRIX (mtrx1 mtrx2)
  (declare (type matrice mtrx1 mtrx2))
  (the boolean
    (let ((line-number (line-number mtrx1)))
      (declare (type fixnum line-number))
      (unless (eql line-number (line-number mtrx2))
        (return-from equal-matrix +false+))
      (unless (eql (column-number mtrx1) (column-number mtrx2))
        (return-from equal-matrix +false+))
      (do ((il 1 (1+ il)))
          ((> il line-number))
        (declare (type fixnum il))
        (let ((p10 (baselig mtrx1 il))
              (p20 (baselig mtrx2 il)))
          (declare (type t-mat p10 p20))
          (do ((p1 (left p10) (left p1))
               (p2 (left p20) (left p2)))
              (nil)
            (declare (type t-mat p1 p2))
            (when (eq p1 p10)
              (unless (eq p2 p20)
                (return-from equal-matrix +false+))
              (return))
            (when (eq p2 p20)
              (unless (eq p1 p10)
                (return-from equal-matrix +false+)))
            (unless (eql (icol p1) (icol p2))
              (return-from equal-matrix +false+))
            (unless (eql (val p1) (val p2))
              (return-from equal-matrix +false+)))))
      (return-from equal-matrix +true+))))

#|
(setf m1 (creer-matrice 2 3))
(setf m2 (creer-matrice 3 3))
(equal-matrix m1 m2)
(setf m1 (creer-matrice 2 3))
(setf m2 (creer-matrice 2 4))
(equal-matrix m1 m2)
(setf m1 (creer-matrice 1 1))
(setf m2 (creer-matrice 1 1))
(new-line m2 1 '((1 1)))
(equal-matrix m1 m2)
(new-line m1 1 '((1 1)))
(new-line m2 1 nil)
(equal-matrix m1 m2)
(setf m1 (creer-matrice 1 2))
(setf m2 (creer-matrice 1 2))
(new-line m1 1 '((2 1)))
(new-line m2 1 '((1 1)))
(equal-matrix m1 m2)
(new-line m2 1 '((2 2)))
(equal-matrix m1 m2)
(new-line m2 1 '((2 1)))
(equal-matrix m1 m2)
(setf m1 (random-matrix 5 10 1 10))
(setf m2 (copier-matrice m1))
(equal-matrix m1 m2)          
|#

;;; mtrx-list = (P P^-1 M Q Q^-1)

;;; All the standard operations on lines and colums
;;; have a zzz-5 version organised as follows.
;;; The list returned leaves unchanged the product P M Q^(-1).

#|
(setf p (idnt-mtrx 4) p-1 (idnt-mtrx 4)
      m (random-matrix 4 5 1 10)
      q (idnt-mtrx 5) q-1 (idnt-mtrx 5))
(setf list (list p p-1 m q q-1))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))  
(line-op-5 list 3 1 3)
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(mtrx-prdc p p-1)
(mtrx-prdc q q-1)
|#

#|
(setf p (idnt-mtrx 4) p-1 (idnt-mtrx 4)
      m (random-matrix 4 5 1 10)
      q (idnt-mtrx 5) q-1 (idnt-mtrx 5))
(setf list (list p p-1 m q q-1))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(column-op-5 list 3 1 3)
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(mtrx-prdc p p-1)
(mtrx-prdc q q-1)
|#
  
(DEFUN LINE-SWAP (mtrx iline1 iline2)
  ;; swaps line1 and line2
  (declare
    (type matrice mtrx) (type fixnum iline1 iline2))
  (the matrice
    (let ((new-line1 (extract-line mtrx iline2))
          (new-line2 (extract-line mtrx iline1)))
      (declare (type list new-line1 new-line2))
      (new-line mtrx iline1 new-line1)
      (new-line mtrx iline2 new-line2)
      mtrx)))

#|
(setf m (random-matrix 3 4 1 10))
(line-swap m 1 2)
|#

#|
(setf p (idnt-mtrx 4) p-1 (idnt-mtrx 4)
      m (random-matrix 4 5 1 10)
      q (idnt-mtrx 5) q-1 (idnt-mtrx 5))
(setf list (list p p-1 m q q-1))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(line-swap-5 list 1 3)
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(mtrx-prdc p p-1)
(mtrx-prdc q q-1)
|#

(DEFUN COLUMN-SWAP (mtrx icol1 icol2)
  ;; swaps column1 and column2
  (declare
    (type matrice mtrx) (type fixnum icol1 icol2))
  (the matrice
    (let ((new-column1 (extract-column mtrx icol2))
          (new-column2 (extract-column mtrx icol1)))
      (declare (type list new-column1 new-column2))
      (new-column mtrx icol1 new-column1)
      (new-column mtrx icol2 new-column2)
      mtrx)))

#|
(setf m (random-matrix 3 4 1 10))
(column-swap m 3 2)
|#

#|
(setf p (idnt-mtrx 4) p-1 (idnt-mtrx 4)
      m (random-matrix 4 5 1 10)
      q (idnt-mtrx 5) q-1 (idnt-mtrx 5))
(setf list (list p p-1 m q q-1))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(column-swap-5 list 1 3)
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(mtrx-prdc p p-1)
(mtrx-prdc q q-1)
|#

(DEFUN SAFE-- (arg)
  ;; May return a bignum: see SAFE-*.
  (declare (type integer arg))
  (- arg))

#|
(safe-- -536870911)
(safe-- -536870912)
|#

(DEFUN LINE-MINUS (mtrx iline)
  ;; line := - line
  (declare (type matrice mtrx) (type fixnum iline))
  (the matrice
    (new-line mtrx iline
              (mapcar #'(lambda (item)
                          (declare (type list item))
                          (the list
                            (list (first item)
                                  (safe-- (second item)))))
                (extract-line mtrx iline)))))

(DEFUN COLUMN-MINUS (mtrx icol)
  ;; column := - column
  (declare (type matrice mtrx) (type fixnum icol))
  (the matrice
    (new-column mtrx icol
                (mapcar #'(lambda (item)
                            (declare (type list item))
                            (the list
                              (list (first item)
                                    (safe-- (second item)))))
                  (extract-column mtrx icol)))))


#|
(setf m (random-matrix 3 4 1 10))
(line-minus m 2)
(column-minus m 1)
|#

#|
(setf p (idnt-mtrx 4) p-1 (idnt-mtrx 4)
      m (random-matrix 4 5 1 10)
      q (idnt-mtrx 5) q-1 (idnt-mtrx 5))
(setf list (list p p-1 m q q-1))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(line-minus-5 list 3)
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(mtrx-prdc p p-1)
(mtrx-prdc q q-1)
(column-minus-5 list 2)
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(mtrx-prdc p p-1)
(mtrx-prdc q q-1)
|#

(DEFUN MINIMAL-TERM (matrix begin)
  (declare (type matrice matrix) (type fixnum begin))
  (the (values integer fixnum fixnum)
    (do ((il (line-number matrix) (1- il))
         (min 0)
         (min-il -1)
         (min-ic -1))
        ((< il begin)
         (return-from minimal-term
           (values min min-il min-ic)))
      (declare (type fixnum il min-il min-ic) (type integer min))
      (do ((p (left (baselig matrix il)) (left p)))
          ((< (icol p) begin))
        (declare (type t-mat p))
        (let ((term (abs (val p))))
          (declare (type integer term))
          (when (eql term 1)
            (return-from minimal-term (values 1 il (icol p))))
          (when (plusp term)
            (when (or (< term min) (zerop min))
              (setf min term
                min-il il
                min-ic (icol p)))))))))

#|
(setf m (random-matrix 4 5 1 10))
(minimal-term m 1)
(setf m (creer-matrice 3 5))
(minimal-term m 1)
(setf m (random-matrix 4 5 1 10))
(setf m2 (copier-matrice m))
(minimal-term m 1)
(minimal-term m 2)
(minimal-term m 3)
(minimal-term m 4)
(minimal-term m 5)
|#

(DEFUN MINIMAL-REST-1 (matrix begin)
  ;; Let c (= corner) the term M_{b,b} (b = begin).
  ;; This function looks for the minimal rest of the division
  ;; of M_{il,ic} by c
  ;;              for il = begin and ic > begin
  ;;               or ic = begin and il > begin
  ;; asserts c defined and non-null
  (declare (type matrice matrix) (type fixnum begin))
  (the (values integer fixnum fixnum)
    (let ((min 0) (min-il -1) (min-ic -1)
          (corner (do ((p (left (baselig matrix begin)) (left p)))
                      ((eql (icol p) begin) (val p))
                    (declare (type t-mat p))
                    (when (zerop (icol p))
                      (error "Illegal matrix in MINIMAL-REST-1")))))
      (declare (type fixnum min-il min-ic) (type integer min corner))
      (assert (not (zerop corner)))
      (do ((p (left (baselig matrix begin)) (left p)))
          ((eql (icol p) begin))
        (declare (type t-mat p))
        (let ((term (abs (second (multiple-value-list
                                  (round (val p) corner))))))
          (declare (type integer term))
          (when (= term 1)
            (return-from minimal-rest-1 (values 1 begin (icol p))))
          (when (plusp term)
            (when (or (< term min) (zerop min))
              (setf min term
                min-il begin
                min-ic (icol p))))))
      (do ((p (up (basecol matrix begin)) (up p)))
          ((eql (ilig p) begin))
        (declare (type t-mat p))
        (let ((term (abs (second (multiple-value-list
                                  (round (val p) corner))))))
          (declare (type integer term))
          (when (= term 1)
            (return-from minimal-rest-1 (values 1 (ilig p) begin)))
          (when (plusp term)
            (when (or (< term min) (zerop min))
              (setf min term
                min-il (ilig p)
                min-ic begin)))))
      (values min min-il min-ic))))
      

#|
(setf m (random-matrix 4 5 1 10))
;;; pay attention corner /= 0
|#

(DEFUN MINIMAL-REST-2 (matrix begin)
  ;; Let c (= corner) the term M_{b,b} (b = begin).
  ;; This function looks for the minimal rest of the division
  ;; of M_{il,ic} by c for il > begin and ic > begin.
  (declare (type matrice matrix) (type fixnum begin))
  (the (values integer fixnum fixnum)
    (let ((min 0) (min-il -1) (min-ic -1)
          (corner (do ((p (left (baselig matrix begin)) (left p)))
                      ((eql (icol p) begin) (val p))
                    (declare (type t-mat p))
                    (when (zerop (icol p))
                      (error "Illegal matrix in MINIMAL-REST-1")))))
      (declare (type fixnum min-il min-ic) (type integer min corner))
      (assert (not (zerop corner)))
      (do ((il (line-number matrix) (1- il)))
          ((eql il begin))
        (declare (type fixnum il))
        (do ((p (left (baselig matrix il)) (left p)))
            ((<= (icol p) begin))
          (declare (type t-mat p))
          (let ((term (abs (second (multiple-value-list
                                    (round (val p) corner))))))
            (declare (type integer term))
            (when (= 1 term)
              (return-from minimal-rest-2 (values 1 il (icol p))))
            (when (plusp term)
              (when (or (< term min) (zerop min))
                (setf min term
                  min-il il
                  min-ic (icol p)))))))
      (values min min-il min-ic))))

#|
(setf m (random-matrix 6 8 1 10))
|#


(DEFUN MINIMAL-TERM-TOP-LEFT (mtrx-list begin il ic)
  (declare (list mtrx-list)  (type fixnum begin il ic))
  (the list
    (progn
      (assert (<= begin il))
      (assert (<= begin ic))
      (when (< begin il)
        (line-swap-5 mtrx-list begin il))
      (when (< begin ic)
        (column-swap-5 mtrx-list begin ic))
      (let ((corner (extract-term (third mtrx-list) begin begin)))
        (declare (type integer corner))
        (when (minusp corner)
          (line-minus-5 mtrx-list begin)))
      mtrx-list)))

#|
(setf p (idnt-mtrx 4) p-1 (idnt-mtrx 4)
  m (random-matrix 4 5 1 10)
  mm (copier-matrice m)
  q (idnt-mtrx 5) q-1 (idnt-mtrx 5))
(setf list (list p p-1 m q q-1))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(minimal-term-top-left list 1 1 3)
mm
m
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(mtrx-prdc p p-1)
(mtrx-prdc q q-1)

(setf p (idnt-mtrx 4) p-1 (idnt-mtrx 4)
  m (random-matrix 4 5 1 10)
  mm (copier-matrice m)
  q (idnt-mtrx 5) q-1 (idnt-mtrx 5))
(setf list (list p p-1 m q q-1))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(minimal-term-top-left list 2 4 2)
mm
m
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(mtrx-prdc p p-1)
(mtrx-prdc q q-1)

(setf p (idnt-mtrx 4) p-1 (idnt-mtrx 4)
  m (random-matrix 4 5 1 10)
  mm (copier-matrice m)
  q (idnt-mtrx 5) q-1 (idnt-mtrx 5))
(setf list (list p p-1 m q q-1))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(minimal-term-top-left list 2 3 4)
mm
m
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(mtrx-prdc p p-1)
(mtrx-prdc q q-1)

|#

(DEFUN PIVOTT (mtrx-list begin &aux (mtrx (third mtrx-list)))
  (declare (type list mtrx-list) (type fixnum begin)
           (type matrice mtrx))
  (the list
    (let ((corner (extract-term mtrx begin begin))
          (pc0 (basecol mtrx begin))
          (pl0 (baselig mtrx begin)))
      (declare (type integer corner) (type t-mat pc0 pl0))
      (do ((p (up pc0) (up pc0)))
          (nil)
        (declare (type t-mat p))
        (let ((il (ilig p)))
          (declare (type fixnum il))
          (when (eql il begin)
            (return))
          (let ((lambda (safe-- (/ (val p) corner))))
            (declare (type integer lambda))
            (line-op-5 mtrx-list lambda begin il))))
      (do ((p (left pl0) (left pl0)))
          (nil)
        (declare (type t-mat p))
        (let ((ic (icol p)))
          (declare (type fixnum ic))
          (when (eql ic begin)
            (return))
          (let ((lambda (safe-- (/ (val p) corner))))
            (declare (type integer lambda))
            (column-op-5 mtrx-list lambda begin ic))))
      mtrx-list)))

#|
(setf p (idnt-mtrx 4) p-1 (idnt-mtrx 4)
      m (random-matrix 4 5 1 10)
      q (idnt-mtrx 5) q-1 (idnt-mtrx 5))
(setf list (list p p-1 m q q-1))
m
(new-line m 1 '((1 1) (2 2) (4 4)))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(pivott list 1)
m
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(mtrx-prdc p p-1)
(mtrx-prdc q q-1)
|#

(DEFUN LIST-SMITH (mtrx-list)
  (declare (list mtrx-list))
  (the list
    (progn
      (let ((matrix (third mtrx-list))
            (begin 1))
        (declare (type matrice matrix) (type fixnum begin))
        (loop
          (multiple-value-bind (term il ic) (minimal-term matrix begin)
            (declare (type integer term) (type fixnum il ic))
            ;; (format t "~%*BEGIN* = ~D ; MIN = ~D." begin term)
            (when (zerop term)
              (return-from list-smith mtrx-list))
            (minimal-term-top-left mtrx-list begin il ic)
            ; (print (list 1 begin il ic t2))
            ; (break)
            )
          (loop
            (multiple-value-bind (term il ic) (minimal-rest-1 matrix begin)
              (declare (type integer term) (type fixnum il ic))
              (cond ((zerop term)
                     (pivott mtrx-list begin)
                     ; (print (list 2 t2))
                     ; (break)
                     (multiple-value-bind (term il ic) (minimal-rest-2 matrix begin)
                       (declare (type integer term) (type fixnum il) (ignore ic))
                       (cond ((zerop term)
                              (return))
                             (t
                              (line-op-5 mtrx-list 1 il begin)
                              ; (print (list 3 t2))
                              ; (break)
                              ))))
                    ((= il begin)
                     (column-op-5 mtrx-list
                                  (safe-- (round (extract-term matrix begin ic)
                                            (extract-term matrix begin begin)))
                                  begin ic)
                     ; (print (list 4 t2))
                     ; (break)
                     (column-swap-5 mtrx-list begin ic)
                     ; (print (list 5 t2))
                     ; (break)
                     (when (minusp (extract-term matrix begin begin))
                       (column-minus-5 mtrx-list begin)
                       ; (print (list 6 t2))
                       ; (break)
                       ))
                    (t
                     (line-op-5 mtrx-list
                                (safe-- (round (extract-term matrix il begin)
                                          (extract-term matrix begin begin)))
                                begin il)
                     ; (print (list 7 t2))
                     ; (break)
                     (line-swap-5 mtrx-list begin il)
                     ; (print (list 8 t2))
                     ; (break)
                     (when (minusp (extract-term matrix begin begin))
                       (column-minus-5 mtrx-list begin)
                       ; (print (list 9 t2))
                       ; (break)
                       )))))
          ;; (Format t "~%  Finally the diagonal term is ~D." (aref matrix begin begin))
          (incf begin)))
      mtrx-list)))

#| ;; the choice of 2 in random-matrix makes list-mith work correctly
(setf p (idnt-mtrx 20) p-1 (idnt-mtrx 20)
      m (random-matrix 20 30 0.1 2)
      q (idnt-mtrx 30) q-1 (idnt-mtrx 30))
(setf list (list p p-1 m q q-1))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(third (list-smith list))
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(equal-matrix (idnt-mtrx 20) (mtrx-prdc p p-1))
(equal-matrix (idnt-mtrx 30) (mtrx-prdc q q-1))
|#

#| ;; the choice of 5 in random-matrix makes list-mith work NOT correctly
(setf p (idnt-mtrx 20) p-1 (idnt-mtrx 20)
      m (random-matrix 20 30 0.1 5)
      q (idnt-mtrx 30) q-1 (idnt-mtrx 30))
(setf list (list p p-1 m q q-1))
(setf t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(third (list-smith list))
(equal-matrix t1 (mtrx-prdc p (mtrx-prdc m q-1)))
(equal-matrix (idnt-mtrx 20) (mtrx-prdc p p-1))
(equal-matrix (idnt-mtrx 30) (mtrx-prdc q q-1))
|#

;;;
;;;  Smith form after Regina's SNFAlgorithm::Metrical (B. Burton, R. Budney,
;;;  engine/maths/matrix-impl.h, makeSmithMetrical).  The pivot is taken among
;;;  the lines whose gcd is smallest: an entry of smallest absolute value, the
;;;  ties between units decided by the smallest (line norm - 1)(column norm - 1),
;;;  the norms being the sums of absolute values, the other ties by the smallest
;;;  line norm, then column norm.  Each entry of the pivot line, then of the
;;;  pivot column, is cleared in one unimodular 2x2 step (Bezout); the line
;;;  whose gcd with the corner is smallest is added to the pivot line until the
;;;  corner divides the rest of the matrix.  Unlike LIST-SMITH, whose remainder
;;;  steps can make the entries explode, the entries stay small: on random 2-16 x
;;;  2-16 matrices with entries up to 9, at most 554 bits against more than
;;;  10^5, and in the S^3 tower the cohomology class of pi_8 has 25 bits
;;;  instead of 60.
;;;

(DEFVAR *SMITH-METHOD* :metrical
  "The algorithm of SMITH: :METRICAL (LIST-SMITH-METRICAL) or :KENZO (LIST-SMITH).")
(DECLAIM (type (member :metrical :kenzo) *smith-method*))

(DEFUN BEZOUT (a b)
  ;; (values g u v): g = gcd(a,b) >= 0 and u a + v b = g, with u = sign(a) and
  ;; v = 0 when a divides b, so that an entry already divisible by the corner
  ;; is cleared by an elementary operation
  (declare (type integer a b))
  (cond ((zerop a) (values (abs b) 0 (signum b)))
        ((zerop (mod b a)) (values (abs a) (signum a) 0))
        (t (let ((r0 a) (r1 b) (s0 1) (s1 0) (t0 0) (t1 1))
             (declare (type integer r0 r1 s0 s1 t0 t1))
             (loop until (zerop r1)
                   do (let ((q (round r0 r1)))
                        (declare (type integer q))
                        (psetf r0 r1 r1 (- r0 (* q r1)))
                        (psetf s0 s1 s1 (- s0 (* q s1)))
                        (psetf t0 t1 t1 (- t0 (* q t1)))))
             (if (minusp r0)
                 (values (- r0) (- s0) (- t0))
                 (values r0 s0 t0))))))

(DEFUN LIST-COMB (list1 list2 a b)
  ;; a list1 + b list2, for lists of (index value) by increasing index
  (declare (list list1 list2) (type integer a b))
  (let ((rslt +empty-list+))
    (declare (list rslt))
    (loop
      (cond ((and (endp list1) (endp list2))
             (return (nreverse rslt)))
            ((or (endp list2)
                 (and list1 (< (the fixnum (caar list1)) (the fixnum (caar list2)))))
             (let* ((item (pop list1)) (v (* a (the integer (second item)))))
               (unless (zerop v) (push (list (first item) v) rslt))))
            ((or (endp list1)
                 (< (the fixnum (caar list2)) (the fixnum (caar list1))))
             (let* ((item (pop list2)) (v (* b (the integer (second item)))))
               (unless (zerop v) (push (list (first item) v) rslt))))
            (t
             (let* ((item1 (pop list1)) (item2 (pop list2))
                    (v (+ (* a (the integer (second item1)))
                          (* b (the integer (second item2))))))
               (unless (zerop v) (push (list (first item1) v) rslt))))))))

(DEFUN LINE-COMB (mtrx iline1 iline2 a b c d)
  ;; lines iline1, iline2 := a line1 + b line2, c line1 + d line2
  (declare (type matrice mtrx) (type fixnum iline1 iline2) (type integer a b c d))
  (let ((line1 (extract-line mtrx iline1))
        (line2 (extract-line mtrx iline2)))
    (new-line mtrx iline1 (list-comb line1 line2 a b))
    (new-line mtrx iline2 (list-comb line1 line2 c d))
    mtrx))

(DEFUN COLUMN-COMB (mtrx icol1 icol2 a b c d)
  ;; columns icol1, icol2 := a column1 + b column2, c column1 + d column2
  (declare (type matrice mtrx) (type fixnum icol1 icol2) (type integer a b c d))
  (let ((column1 (extract-column mtrx icol1))
        (column2 (extract-column mtrx icol2)))
    (new-column mtrx icol1 (list-comb column1 column2 a b))
    (new-column mtrx icol2 (list-comb column1 column2 c d))
    mtrx))

(DEFUN LINE-COMB-5 (mtrx-list iline1 iline2 a b c d)
  ;; M := E M and P^-1 := E P^-1, E = (a b ; c d) on the lines iline1, iline2,
  ;; ad - bc = 1; P := P E^-1, E^-1 = (d -b ; -c a).  P M Q^-1 is unchanged.
  (declare (list mtrx-list) (type fixnum iline1 iline2) (type integer a b c d))
  (assert (= 1 (- (* a d) (* b c))))
  (line-comb (third mtrx-list) iline1 iline2 a b c d)
  (line-comb (second mtrx-list) iline1 iline2 a b c d)
  (column-comb (first mtrx-list) iline1 iline2 d (- c) (- b) a)
  mtrx-list)

(DEFUN COLUMN-COMB-5 (mtrx-list icol1 icol2 a b c d)
  ;; the columns icol1, icol2 of M and Q := a column1 + b column2,
  ;; c column1 + d column2, ad - bc = 1; the lines icol1, icol2 of Q^-1
  ;; change by the inverse.  P M Q^-1 is unchanged.
  (declare (list mtrx-list) (type fixnum icol1 icol2) (type integer a b c d))
  (assert (= 1 (- (* a d) (* b c))))
  (column-comb (third mtrx-list) icol1 icol2 a b c d)
  (column-comb (fourth mtrx-list) icol1 icol2 a b c d)
  (line-comb (fifth mtrx-list) icol1 icol2 d (- c) (- b) a)
  mtrx-list)

(DEFUN LINE-GCD (mtrx iline)
  (declare (type matrice mtrx) (type fixnum iline))
  (the integer
    (let ((pl0 (baselig mtrx iline)) (g 0))
      (declare (type t-mat pl0) (type integer g))
      (do ((p (left pl0) (left p)))
          ((eq p pl0) g)
        (declare (type t-mat p))
        (setf g (gcd g (val p)))))))

(DEFUN METRICAL-TERM (matrix begin)
  ;; the pivot of LIST-SMITH-METRICAL in the lines and columns >= BEGIN:
  ;; (values |pivot| il ic), or 0 when this part of the matrix is null
  (declare (type matrice matrix) (type fixnum begin))
  (let* ((nl (line-number matrix))
         (nc (column-number matrix))
         (line-norm (make-array (1+ nl) :initial-element 0))
         (line-gcd (make-array (1+ nl) :initial-element 0))
         (column-norm (make-array (1+ nc) :initial-element 0))
         (min-gcd 0) (best 0) (best-il -1) (best-ic -1))
    (declare (type fixnum nl nc best-il best-ic) (type integer min-gcd best)
             (type simple-vector line-norm line-gcd column-norm))
    (do ((il begin (1+ il)))
        ((> il nl))
      (declare (type fixnum il))
      (do ((p (left (baselig matrix il)) (left p)))
          ((< (icol p) begin))
        (declare (type t-mat p))
        (let ((v (abs (val p))))
          (declare (type integer v))
          (incf (svref line-norm il) v)
          (incf (svref column-norm (icol p)) v)
          (setf (svref line-gcd il) (gcd (svref line-gcd il) v))))
      (let ((g (svref line-gcd il)))
        (declare (type integer g))
        (when (and (plusp g) (or (zerop min-gcd) (< g min-gcd)))
          (setf min-gcd g))))
    (when (zerop min-gcd)
      (return-from metrical-term (values 0 -1 -1)))
    (do ((il begin (1+ il)))
        ((> il nl))
      (declare (type fixnum il))
      (when (= (svref line-gcd il) min-gcd)
        (do ((p (left (baselig matrix il)) (left p)))
            ((< (icol p) begin))
          (declare (type t-mat p))
          (let ((ic (icol p))
                (a (abs (val p))))
            (declare (type fixnum ic) (type integer a))
            (cond ((or (minusp best-il) (< a best))
                   (setf best a best-il il best-ic ic))
                  ((> a best))
                  ((= a 1)
                   (when (< (* (- (svref line-norm il) 1) (- (svref column-norm ic) 1))
                            (* (- (svref line-norm best-il) 1)
                               (- (svref column-norm best-ic) 1)))
                     (setf best-il il best-ic ic)))
                  ((= il best-il)
                   (when (< (svref column-norm ic) (svref column-norm best-ic))
                     (setf best-ic ic)))
                  ((< (svref line-norm il) (svref line-norm best-il))
                   (setf best-il il best-ic ic)))))))
    (values best best-il best-ic)))

(DEFUN LIST-SMITH-METRICAL (mtrx-list)
  ;; same contract as LIST-SMITH: MTRX-LIST = (P P^-1 M Q Q^-1), M becomes the
  ;; Smith form, P M Q^-1 unchanged
  (declare (list mtrx-list))
  (let ((matrix (third mtrx-list))
        (begin 1))
    (declare (type matrice matrix) (type fixnum begin))
    (loop
      (multiple-value-bind (term il ic) (metrical-term matrix begin)
        (declare (type integer term) (type fixnum il ic))
        (when (zerop term)
          (return-from list-smith-metrical mtrx-list))
        (when (< begin il) (line-swap-5 mtrx-list begin il))
        (when (< begin ic) (column-swap-5 mtrx-list begin ic)))
      (loop
        ;; clear the line BEGIN by column operations
        (dolist (item (extract-line matrix begin))
          (let ((ic (first item)))
            (declare (type fixnum ic))
            (when (> ic begin)
              (let ((x (extract-term matrix begin ic)))
                (declare (type integer x))
                (unless (zerop x)
                  (let ((corner (extract-term matrix begin begin)))
                    (declare (type integer corner))
                    (multiple-value-bind (g u v) (bezout corner x)
                      (declare (type integer g u v))
                      (column-comb-5 mtrx-list begin ic
                                     u v (- (/ x g)) (/ corner g)))))))))
        ;; clear the column BEGIN by line operations
        (dolist (item (extract-column matrix begin))
          (let ((il (first item)))
            (declare (type fixnum il))
            (when (> il begin)
              (let ((x (extract-term matrix il begin)))
                (declare (type integer x))
                (unless (zerop x)
                  (let ((corner (extract-term matrix begin begin)))
                    (declare (type integer corner))
                    (multiple-value-bind (g u v) (bezout corner x)
                      (declare (type integer g u v))
                      (line-comb-5 mtrx-list begin il
                                   u v (- (/ x g)) (/ corner g)))))))))
        ;; the line operations may have refilled the line BEGIN
        (when (every #'(lambda (item) (<= (the fixnum (first item)) begin))
                     (extract-line matrix begin))
          (when (minusp (extract-term matrix begin begin))
            (column-minus-5 mtrx-list begin))
          ;; the corner must divide the rest of the matrix: otherwise add the line
          ;; whose gcd with the corner is smallest
          (let ((corner (extract-term matrix begin begin))
                (best-il -1)
                (best-g 0))
            (declare (type integer corner best-g) (type fixnum best-il))
            (setf best-g corner)
            (do ((il (1+ begin) (1+ il)))
                ((> il (line-number matrix)))
              (declare (type fixnum il))
              (let ((g (gcd corner (line-gcd matrix il))))
                (declare (type integer g))
                (when (< g best-g)
                  (setf best-g g best-il il))))
            (if (plusp best-il)
                (line-comb-5 mtrx-list begin best-il 1 1 0 1)
                (return)))))
      (incf begin))))

(DEFUN SMITH (matrix)
  (declare (type matrice matrix))
  (the list
    (let* ((line-n (line-number matrix))
           (column-n (column-number matrix))
           (mtrx-list (list (idnt-mtrx line-n) (idnt-mtrx line-n)
                            matrix
                            (idnt-mtrx column-n) (idnt-mtrx column-n))))
      (declare (type fixnum line-n column-n))
      (ecase *smith-method*
        (:metrical (list-smith-metrical mtrx-list))
        (:kenzo (list-smith mtrx-list))))))

;;;
;;;  WARNING  WARNING  WARNING  WARNING  WARNING  WARNING  WARNING
;;;  No protection via safe-x from now on
;;; 



;;; ECHCM -> The same without the first epimorphism
;;;
;;; epi: C_f <- C_{f+1}
;;  rank(C_f) = n
;;  rank(C_{f+1}) = m
;;  f = first

(eval-when (:compile-toplevel :load-toplevel :execute)
  (UNLESS (FIND-PACKAGE "GNRTS")
    (make-package "GNRTS"))
  (DEFINE-CONSTANT +GNRTS-PCKG+
    (find-package "GNRTS")))

(DEFUN GNRT-NAME-BASIS (n)
  (declare (type fixnum n))
  (the list
  (do ((i (1- n) (1- i))
       (rslt +empty-list+ (cons (gnrt-name i) rslt)))
      ((minusp i) rslt)
      (declare
        (type fixnum i)
	(list rslt)))))

#|
(gnrt-name 4)
(gnrt-name-basis 4)
|#

(DEFUN ECHCM-KILL-EPI-F-INTR (cmpr first n m f+1-basis mtrx-list)
  (declare
   (type cmprf cmpr)
   (type fixnum first n m)
   (list f+1-basis mtrx-list))
  (let ((f+1 (1+ first))
        (m-n (- m n))
        (q-1 (fifth mtrx-list)))
    (declare (type fixnum f+1 m-n) (type matrice q-1))
    (flet ((rslt (cmbn)
                 (declare (type cmbn cmbn))
                 (with-cmbn (degr list) cmbn
                   (when (= degr first)
                     (return-from rslt (zero-cmbn degr)))
                   (unless (= degr f+1)
                     (return-from rslt cmbn))
                   (let ((rslt-cffcs (make-array m-n :element-type 't
                                                 :initial-element 0)))
                     (declare (type (array t *) rslt-cffcs))
                     (do ((cmbn-mark list (cdr cmbn-mark))
                          (basis-mark f+1-basis)
                          (ic #|0|# 1))
                         ((endp cmbn-mark))
                       (declare
                        (list cmbn-mark basis-mark)
                        (type fixnum ic))
                       (with--term (cffc gnrt) cmbn-mark
                         (loop (when (eq :equal (funcall cmpr gnrt (car basis-mark)))
                                 (return))
                               (pop basis-mark)
                               (incf ic))
                         (dotimes (il m-n)
                           (incf (aref rslt-cffcs il)
                                 (* cffc (terme q-1 (+ n il #||# 1) ic))))
                         (pop basis-mark)
                         (incf ic)))
                     (do ((term-list +empty-list+)
                          (il (1- m-n) (1- il)))
                         ((minusp il) (make-cmbn :degr degr
                                                 :list term-list))
                       (declare
                        (list term-list)
                        (type fixnum il))
                       (let ((cffc (aref rslt-cffcs il)))
                         (declare (type integer cffc))
                         (unless (zerop cffc)
                           (push (term cffc (gnrt-name il)) term-list))))))))
      (the intr-mrph #'rslt))))
 
#|
(setf q-1 (creer-matrice 2 2))
(maj-matrice q-1 '((1 ((1 2) (2 3))) (2 ((1 1) (2 2)))))
(setf f (echcm-kill-epi-f-intr #'s-cmpr 2 1 2 '(a b)
                               (list 0 0 0 0 q-1)))
(funcall f (cmbn 2 1 'a))
(funcall f (cmbn 4 1 'a))
(funcall f (cmbn 3 1 'a 10 'b))

(setf q-1 (random-matrix 5 5 .5 10))
(setf f (echcm-kill-epi-f-intr #'s-cmpr 2 2 5 '(a b c d e)
		      (list 0 0 0 0 q-1)))
(funcall f (cmbn 2 1 'a))
(funcall f (cmbn 4 1 'a))
(funcall f (cmbn 3 1 'a 10 'b 100 'c 1000 'd 10000 'e))
|#

(DEFUN ECHCM-KILL-EPI-G-INTR (first n m f+1-basis mtrx-list)
  (declare (type fixnum first n m) (list f+1-basis mtrx-list))
  (let ((f+1 (1+ first))
        (m-n (- m n))
        (q (fourth mtrx-list)))
    (declare
     (type fixnum f+1 m-n)
     (type matrice q))
    (flet ((rslt (cmbn)
                 (declare (type cmbn cmbn))
                 (with-cmbn (degr list) cmbn
                   (unless (= degr f+1)
                     (return-from rslt cmbn))
                   (let ((rslt-cffcs (make-array m :element-type 't
                                                 :initial-element 0)))
                     (declare (type (array t *) rslt-cffcs))
                     (do ((cmbn-mark list (cdr cmbn-mark))
                          (basis-mark (gnrt-name-basis m-n))
                          (ic #|0|# 1))
                         ((endp cmbn-mark))
                       (declare (list cmbn-mark basis-mark) (type fixnum ic))
                       (with--term (cffc gnrt) cmbn-mark
                         (loop (when (eq :equal (s-cmpr gnrt (car basis-mark)))
                                 (return))
                               (pop basis-mark)
                               (incf ic))
                         (dotimes (il m)
                           (incf (aref rslt-cffcs il)
                                 (* cffc (terme q #|il|# (+ il 1) (+ n ic)))))
                         (pop basis-mark)
                         (incf ic)))
                     (do ((term-list +empty-list+)
                          (il (1- m) (1- il)))
                         ((minusp il) (make-cmbn :degr degr
                                                 :list term-list))
                       (declare (list term-list) (type fixnum il))
                       (let ((cffc (aref rslt-cffcs il)))
                         (declare (type integer cffc))
                         (unless (zerop cffc)
                           (push (term cffc (nth il f+1-basis)) term-list))))))))
      (the intr-mrph #'rslt))))
    
#|
(setf q (random-matrix 5 5 0.5 10))
(setf g (echcm-kill-epi-g-intr 2 2 5 '(a b c d e)
		      (list 0 0 0 q 0)))
(funcall g (cmbn 2))
(funcall g (cmbn 4 1 'a))
(funcall g (cmbn 3 1 :gn-00000 10 :gn-00001 100 :gn-00002))
|#

(DEFUN ECHCM-KILL-EPI-H-INTR (cmpr first n m f-basis f+1-basis mtrx-list)
  (declare
   (type cmprf cmpr)
   (type fixnum first n m)
   (list f-basis f+1-basis mtrx-list))
  (let ((lqxp-1 (mtrx-prdc (left-submatrix (fourth mtrx-list) n) ;;; ***
                           (second mtrx-list))))
    (declare (type matrice lqxp-1))
    (flet ((rslt (cmbn)
                 (declare (type cmbn cmbn))
                 (with-cmbn (degr list) cmbn
                   (unless (= degr first)
                     (return-from rslt (zero-cmbn (1+ degr))))
                   (let ((rslt-cffcs (make-array m :element-type 't
                                                 :initial-element 0)))
                     (declare (type (array t *) rslt-cffcs))
                     (do ((cmbn-mark list (cdr cmbn-mark))
                          (basis-mark f-basis)
                          (ic 1))
                         ((endp cmbn-mark))
                       (declare
                        (list cmbn-mark basis-mark)
                        (type fixnum ic))
                       (with--term (cffc gnrt) cmbn-mark
                         (loop (when (eq :equal (funcall cmpr gnrt (car basis-mark)))
                                 (return))
                               (pop basis-mark)
                               (incf ic))
                         (dotimes (il m)
                           (incf (aref rslt-cffcs il)
                                 (* cffc (terme lqxp-1 (1+ il) ic))))
                         (pop basis-mark)
                         (incf ic)))
                     (do ((term-list +empty-list+)
                          (il (1- m) (1- il)))
                         ((minusp il) (make-cmbn :degr (1+ degr)
                                                 :list term-list))
                       (declare (list term-list) (type fixnum il))
                       (let ((cffc (aref rslt-cffcs il)))
                         (declare (type integer cffc))
                         (unless (zerop cffc)
                           (push (term cffc (nth il f+1-basis)) term-list))))))))
      (the intr-mrph #'rslt))))

#|
(setf p-1 (random-matrix 2 2 0.5 10))
(setf q (random-matrix 5 5 0.5 10))
(setf h (echcm-kill-epi-h-intr #'s-cmpr 2 2 5 '(a b) '(a b c d e)
		      (list 0 p-1 0 q 0)))
(funcall h (cmbn 2 1 'a 1000 'b))
(funcall h (cmbn 4 1 'a))
|#

(DEFUN ECHCM-WITHOUT-EPI (echcm first n m intr-f)
  (declare
   (type chain-complex echcm)
   (type fixnum first n m)
   (type intr-mrph intr-f))
  (the chain-complex
    (with-slots (cmpr basis dffr orgn) echcm
      (declare
       (type cmprf cmpr)
       (type basis basis)
       (type morphism dffr)
       (list orgn))
      (build-chcm
       :cmpr #'(lambda (gnrt1 gnrt2)
                 (if (and (symbolp gnrt1)
                          (eq (symbol-package gnrt1)
                              +gnrts-pckg+))
                     (s-cmpr gnrt1 gnrt2)
                   (funcall cmpr gnrt1 gnrt2)))
       :basis #'(lambda (degr)
                  (declare (type fixnum degr))
                  (cond ((= degr first)
                         +empty-list+)
                        ((= degr (1+ first))
                         (gnrt-name-basis (- m n)))
                        (t
                         (funcall basis degr))))
       :intr-dffr #'(lambda (cmbn)
                      (declare (type cmbn cmbn))
                      (case (- (cmbn-degr cmbn) first)
                        (1 (zero-cmbn first))
                        (2 (funcall intr-f
                                    (cmbn-? dffr cmbn)))
                        (otherwise
                         (cmbn-? dffr cmbn))))
       :strt :cmbn
       :orgn `(echcm-without-epi ,echcm)))))

(DEFUN ECHCM-KILL-EPI (echcm first)
  (declare (type chain-complex echcm) (type fixnum first))
  (the reduction
    (with-slots (cmpr basis) echcm
      (declare
       (type cmprf cmpr)
       (type basis basis))
      (assert (not (eq basis :locally-effective)))
      (let* ((f-basis (funcall basis first))
             (f+1-basis (funcall basis (1+ first)))
             (mtrx-list (smith (chcm-mat echcm (1+ first)))) ;;; ***
             (smith (third mtrx-list))
             (m (column-number smith))
             (n (line-number smith))
             (intr-f (echcm-kill-epi-f-intr cmpr first n m
                                            f+1-basis
                                            mtrx-list))
             (intr-g (echcm-kill-epi-g-intr first n m f+1-basis mtrx-list))
             (intr-h (echcm-kill-epi-h-intr cmpr first n m
                                            f-basis f+1-basis
                                            mtrx-list))
             (echcm2 (echcm-without-epi echcm first n m intr-f)))				      
        (declare
         (list mtrx-list)
         (type matrice smith)
         (type fixnum m n)
         (type intr-mrph intr-f intr-g intr-h)
         (type chain-complex echcm2))
        (assert (dotimes (i n +true+)
                  (unless (= 1 (terme smith (1+ i) (1+ i)))
                    (return +false+))))
        (build-rdct
         :f (build-mrph
             :sorc echcm :trgt echcm2 :degr 0
             :intr intr-f :strt :cmbn
             :orgn `(echcm-kill-epi-f ,echcm))
         :g (build-mrph
             :sorc echcm2 :trgt echcm :degr 0
             :intr intr-g :strt :cmbn
             :orgn `(echcm-kill-epi-g ,echcm))
         :h (build-mrph
             :sorc echcm :trgt echcm :degr +1
             :intr intr-h :strt :cmbn
             :orgn `(echcm-kill-epi-h ,echcm))
         :orgn `(echcm-kill-epi ,echcm))))))

#|
(cat-init)
(setf s3 (sphere 3))  ;;;  xxx
(setf s3-chml-clss (chml-clss s3 3))
(setf s3-fibration (z-whitehead s3 s3-chml-clss))
(setf s3-4 (fibration-total s3-fibration))
(homology s3-4 0 5)
(setf ecc (echcm s3-4))
(setf rdct (echcm-kill-epi ecc 2))
(pre-check-rdct rdct)
(setf *tc* (cmbn 0 1 (bsgn ecc))
      *bc* *tc*)
(check-rdct)
(setf *tc* (cmbn 2 1 (first (basis ecc 2))))
(check-rdct)
(setf *tc* (cmbn 3 1 (first (basis ecc 3))))
(check-rdct)
(setf *tc* (cmbn 4 1 (first (basis ecc 4)))
      *bc* *tc*)
(check-rdct)
(setf s3-4-chml-clss (chml-clss s3-4 4))
(setf s3-4-fibration (z2-whitehead s3-4 s3-4-chml-clss))
(setf s3-5 (fibration-total s3-4-fibration))
(setf ecc (echcm s3-5))
(dotimes (i 7)
  (format t "~%DIM = ~D ; LENGTH = ~D" i (length (basis ecc i))))
(setf rdct1 (echcm-kill-epi ecc 2))
(setf rdct2 (echcm-kill-epi (bcc rdct1) 3))
(setf rdct3 (echcm-kill-epi (bcc rdct2) 4))
(setf rdct12 (cmps rdct2 rdct1))
(setf rdct123 (cmps rdct3 rdct12))
(pre-check-rdct rdct123)
(setf *tc* (cmbn 0 1 (bsgn ecc)) *bc* *tc*)
(check-rdct)
(setf *tc* (cmbn 2 1 (first (basis ecc 2))))
(check-rdct)
(let ((b3 (basis ecc 3)))
  (setf *tc* (cmbn 3 1 (first b3) 10 (second b3))))
(check-rdct)
(let ((b4 (basis ecc 4)))
  (setf *tc* (cmbn 4 1 (first b4) 10 (second b4))))
(check-rdct)
(let ((b5 (basis ecc 5)))
  (setf *tc* (cmbn 5 1 (first b5)
		     10 (second b5)
		     100 (third b5)
		     1000 (fourth b5))))
(check-rdct)
(let ((b6 (basis ecc 6)))
  (setf *tc* (cmbn 6 1 (first b6)
		     10 (second b6)
		     100 (third b6)
		     1000 (fourth b6)
		     10000 (fifth b6)
		     100000 (sixth b6)
		     1000000 (seventh b6))))
(check-rdct)
|#

(DEFUN KILL-EPI (chcm first)
  (declare (type chain-complex chcm) (type fixnum first))
  (the reduction
    (let ((rdct (efhm chcm))
          (echcm (echcm chcm)))
      (declare (type reduction rdct) (type chain-complex echcm))
      (let ((last-rdct (echcm-kill-epi echcm first)))
        (declare (type reduction last-rdct))
        (setf (slot-value chcm 'efhm)
          (cmps last-rdct rdct))
        (setf (slot-value (efhm chcm) 'orgn )
          `(kill-epi ,chcm ,first))
        (efhm chcm)))))

(DEFUN KILL-EPIS (chcm first end)
  (declare (type chain-complex chcm) (type fixnum first end))
  (the equivalence
    (progn
      (do ((indx first (1+ indx)))
          ((= indx end))
        (declare (type fixnum indx))
        (kill-epi chcm indx))
      (efhm chcm))))

#|
(cat-init)
(setf s3 (sphere 3))
(setf s3-chml-clss (chml-clss s3 3))
(setf s3-fibration (z-whitehead s3 s3-chml-clss))
(setf s3-4 (fibration-total s3-fibration))
(setf s3-4-chml-clss (chml-clss s3-4 4))
(setf s3-4-fibration (z2-whitehead s3-4 s3-4-chml-clss))
(setf s3-5 (fibration-total s3-4-fibration))
(time (homology s3-5 6))
(kill-epis s3-5 2 5)
(homology s3-5 0 7)

(cat-init)
(setf s3 (sphere 3))
(setf s3-chml-clss (chml-clss 's3))
(setf s3-fibration (z-whitehead s3 3 s3-chml-clss))
(setf s3-4 (fibration-total s3-fibration))
(kill-epi s3-4 2)
(setf s3-4-chml-clss (chml-clss 's3-4))
(setf s3-4-fibration (z2-whitehead s3-4 4 s3-4-chml-clss))
(setf s3-5 (fibration-total s3-4-fibration))
(time (homology s3-5 6))
|#

(DEFUN MTRX-ROW (mtrx i)
  ;; the line I of MTRX, as a simple-vector indexed from 0
  (declare (type matrice mtrx) (type fixnum i))
  (let ((v (make-array (column-number mtrx) :initial-element 0)))
    (dotimes (j (column-number mtrx) v)
      (setf (svref v j) (terme mtrx i (1+ j))))))

(DEFUN CHML-CLSS-SUMMANDS (chcm first)
  ;; The cyclic summands of H_first(CHCM), as a list of (order coefficients),
  ;; order 0 for a summand Z, the torsion summands first, by increasing order.
  ;; COEFFICIENTS, a simple-vector indexed like the basis of C_first of the
  ;; effective complex, is the coordinate on this summand: a cocycle mod order.
  ;;
  ;; P^-1 A Q = D, the Smith form of A: C_first <- C_first+1, gives the basis
  ;; e_i (columns of P) of C_first, and the boundaries are spanned by the d_i e_i
  ;; with d_i /= 0.  The line i of P^-1 is the coordinate on Z/d_i if d_i > 1.
  ;; The other e_i span W, and the cycles of W are the free part of H_first: if
  ;; B = (d_first restricted to W) = U D' V^-1, the kernel of B is spanned by the
  ;; columns of V beyond its rank, and the dual coordinates are the lines of
  ;; V^-1 composed with the coordinates on W.
  (declare (type chain-complex chcm) (type fixnum first))
  (let* ((echcm (echcm chcm))
         (mtrx-list (smith (chcm-mtrx echcm (1+ first))))
         (p (first mtrx-list))
         (p-1 (second mtrx-list))
         (smith (third mtrx-list))
         (n (line-number smith))
         (m (column-number smith))
         (torsion +empty-list+)
         (w +empty-list+))
    (declare (type chain-complex echcm) (list mtrx-list torsion w)
             (type matrice p p-1 smith) (type fixnum n m))
    (do ((i 1 (1+ i)))
        ((> i n))
      (declare (type fixnum i))
      (let ((d (if (<= i m) (abs (terme smith i i)) 0)))
        (cond ((zerop d) (push i w))
              ((> d 1) (push (list d (mtrx-row p-1 i)) torsion)))))
    (setf w (nreverse w))
    (append
     (nreverse torsion)
     (when w
       (let* ((dn (if (plusp first) (chcm-mtrx echcm first) nil))
              (l (if dn (line-number dn) 0))
              (b (creer-matrice (max l 1) (length w))))
         (declare (type matrice b) (type fixnum l))
         ;; B = d_first P[:, w]
         (when (plusp l)
           (do ((jw w (cdr jw))
                (j 1 (1+ j)))
               ((endp jw))
             (declare (type fixnum j))
             (dotimes (r l)
               (let ((v (loop for k from 1 to n
                              sum (* (terme dn (1+ r) k) (terme p k (car jw))))))
                 (unless (zerop v)
                   (inserer-terme (baselig b (1+ r)) (basecol b j) v))))))
         (let* ((ls (smith b))
                (db (third ls))
                (v-1 (fifth ls))
                (rank (loop for k from 1 to (min (line-number db) (column-number db))
                            count (/= 0 (terme db k k)))))
           (declare (type matrice db v-1) (type fixnum rank))
           (loop for j from (1+ rank) to (length w)
                 collect (let ((coefs (make-array n :initial-element 0)))
                           (do ((jw w (cdr jw))
                                (tt 1 (1+ tt)))
                               ((endp jw))
                             (declare (type fixnum tt))
                             (let ((c (terme v-1 j tt)))
                               (unless (zerop c)
                                 (let ((row (mtrx-row p-1 (car jw))))
                                   (dotimes (k n)
                                     (incf (svref coefs k) (* c (svref row k))))))))
                           (list 0 coefs)))))))))

(DEFUN CHML-CLSS-ORDERS (chcm first)
  ;; the orders of the cyclic summands of H_first(CHCM), 0 for Z, in the order
  ;; of the argument SUMMAND of CHML-CLSS
  (declare (type chain-complex chcm) (type fixnum first))
  (mapcar #'first (chml-clss-summands chcm first)))

(DEFUN CHML-CLSS-INTR (chcm first &optional (summand 0))
  (declare (type chain-complex chcm) (type fixnum first summand))
  (let* ((echcm (echcm chcm))
         (cmpr (cmpr echcm))
         (f-basis (funcall (basis echcm) first))
         (summands (chml-clss-summands chcm first))
         (coefs (progn
                  (unless summands
                    (error "In CHML-CLSS, the cohomology-group is null."))
                  (unless (< -1 summand (length summands))
                    (error "In CHML-CLSS, H_~D has ~D cyclic summands, not ~D."
                           first (length summands) (1+ summand)))
                  (second (nth summand summands)))))
    (declare
     (type chain-complex echcm)
     (type cmprf cmpr)
     (list f-basis summands)
     (simple-vector coefs))
    (flet ((rslt (cmbn)
                 (declare (type cmbn cmbn))
                 (with-cmbn (degr list) cmbn
                   (unless (= degr first)
                     (return-from rslt (zero-cmbn (- degr first))))
                   (do ((rslt 0)
                        (bmark f-basis)
                        (ic 0)
                        (cmark list (cdr cmark)))
                       ((endp cmark)
                        (if (zerop rslt)
                            (zero-cmbn 0)
                          (term-cmbn 0 rslt :z-gnrt)))
                     (declare
                      (type integer rslt)
                      (type fixnum ic)
                      (list bmark cmark))
                     (with--term (cffc gnrt) cmark
                       (loop
                         (when (eq :equal (funcall cmpr gnrt (car bmark)))
                           (return))
                         (pop bmark)
                         (incf ic))
                       (incf rslt (* cffc (svref coefs ic)))
                       (pop bmark)
                       (incf ic))))))
      (the intr-mrph #'rslt))))

#|
(cat-init)
(setf s3 (sphere 3))
(setf c (chml-clss-intr s3 3))
(funcall c (cmbn 3 5 's3))
(setf s3-chml-clss (chml-clss 's3))
(setf s3-fibration (z-whitehead s3 3 s3-chml-clss))
(setf s3-4 (fibration-total s3-fibration))
(kill-epi s3-4 2)
(setf c (chml-clss-intr s3-4 4))
(funcall c (cmbn 4 5 (first (basis (echcm s3-4) 4))))
(setf s3-4-chml-clss (chml-clss 's3-4))
(setf s3-4-fibration (z2-whitehead s3-4 4 s3-4-chml-clss))
(setf s3-5 (fibration-total s3-4-fibration))
(kill-epis s3-5 3 5)
(setf c (chml-clss-intr s3-5 5))
(let ((b5 (basis (echcm s3-5) 5)))
  (funcall c (cmbn 5 1 (first b5) 10 (second b5))))
|#

(DEFUN CHML-CLSS-LAST (chcm first &optional (summand 0))
  (declare
    (type chain-complex chcm)
    (type fixnum first summand))
  (the morphism
    (build-mrph
      :sorc (echcm chcm) :trgt (z-chcm) :degr (- first)
      :intr (chml-clss-intr chcm first summand)
      :strt :cmbn
      :orgn (if (zerop summand)
                `(chml-clss ,chcm ,first)
              `(chml-clss ,chcm ,first ,summand)))))

#|
(cat-init)
(setf s3 (sphere 3))
(setf s3-chml-clss (chml-clss s3 3))
(setf s3-fibration (z-whitehead s3 s3-chml-clss))
(setf s3-4 (fibration-total s3-fibration))
(homology s3-4 0 6)
(kill-epi s3-4 2)
(setf s3-4-chml-clss (chml-clss s3-4 4))
(setf s3-4-fibration (z2-whitehead s3-4 4 s3-4-chml-clss))
(setf s3-5 (fibration-total s3-4-fibration))
(homology s3-5 0 6)
(kill-epis s3-5 3 5)
(setf s3-5p_i-chml-clss (chml-clss s3-5 5))
(setf s3-5-fibration (z2-whitehead s3-5 5 s3-5-chml-clss))
(setf s3-6 (fibration-total s3-5-fibration))
(homology s3-6 0 7)
|#

(DEFUN CHML-CLSS (chcm first &optional (summand 0))
  ;; A cohomology class of degree FIRST of CHCM, (FIRST-1)-connected: the
  ;; projection on the cyclic summand number SUMMAND (from 0) of H_first, in
  ;; the order of CHML-CLSS-ORDERS.  A class with values in Z/d if the summand
  ;; is Z/d, in Z if it is Z.
  (declare (type chain-complex chcm) (type fixnum first summand))
  (the morphism
    (let* ((efhm (efhm chcm))
           (echcm (echcm chcm))
           (chml-clss-last (chml-clss-last echcm first summand)))
      (declare (type effective-homology efhm)
               (type chain-complex echcm)
               (type morphism chml-clss-last))
      (etypecase efhm
        (chain-complex chml-clss-last)
        (reduction (cmps chml-clss-last (f efhm)))
        (equivalence (cmps chml-clss-last (cmps (rf efhm) (lg efhm))))))))

#|
(cat-init)
(setf s3 (sphere 3))
(setf cc (chml-clss s3 3))
(? cc 3 's3)
(setf k (k-z 3))
(setf cc (chml-clss k 3))
(? cc 3 (gbar 3 0 (gbar 2 0 '(12) 0 nil) 1 (gbar 0) 0 (gbar 0)))
|#
