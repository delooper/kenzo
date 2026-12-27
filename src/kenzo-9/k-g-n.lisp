;;;; -*- Mode: Lisp; Syntax: ANSI-Common-Lisp; Base: 10 -*

;;; Groups, resolutions, K(G,n), and the Whitehead stages for pi = Z/mZ.
;;;
;;; From Ana Romero's programs (Universidad de La Rioja), in
;;; examples/anromero/suspended-classifying-spaces-lisp-files: resolutions.cl,
;;; cylinders.cl and fundamental-classes.cl, used for A. Romero, J. Rubio,
;;; "Homotopy groups of suspended classifying spaces: an experimental approach",
;;; Math. Comp. 82 (2013).  Changes: GROUP-HOMOLOGY instead of a method on
;;; HOMOLOGY; K-G-1-GRIN called the macro GRIN; morphisms were kept in the list
;;; of chain complexes; declarations of variables which do not exist; the names
;;; K-ZM, ZM-WHITEHEAD... (m need not be prime); ZM-WHITEHEAD-SINTR no longer
;;; composes CHML-CLSS with the equivalence, as Kenzo 9's CHML-CLSS does it;
;;; ZM-COCYCLE-GBAR gave the group instead of its neutral element 0 to
;;; G-BAR-ABSM.  For a cyclic group, K-G-1 now has the explicit reduction
;;; ZM1-RDCT onto the periodic complex instead of the cylinder of the two
;;; resolutions; the native core (native.lisp) knows it.
;;;
;;; (k-zm m n): K(Z/mZ, n), with effective homology from the periodic
;;; resolution of Z/mZ.  (zm-whitehead m X class): X (n-1)-connected, CLASS from
;;; CHML-CLSS of degree n, the generator of a summand Z/m of H_n(X) = pi_n(X):
;;; the fibration whose total space kills this summand.

(IN-PACKAGE #:cat-9)

(PROVIDE "k-g-n")

;;;;;;;;;;;;;;;;;;;;;
;;;;; clases y tipos
;;;;;;;;;;;;;;;;;;;;;

(DEFUN ZGgnrt-P (object)
   (declare (type any object))
   (the boolean
     (and (consp object)
          (eql :ZGgnrt (car object))
          (consp (cdr object))
          ;;(consp (cadr object))
          ;;(consp (cddr object))
          (typep (cadr object) 'gnrt)
          (typep (cddr object) 'gnrt)
          )))

(DEFTYPE ZGgnrt () '(satisfies ZGgnrt-p)) 

(DEFUN ZGTERM-P (object)
   (declare (type any object))
   (the boolean
     (and (consp object)
          (typep (car object) 'fixnum)
          (typep (cdr object) 'ZGgnrt))))

(DEFTYPE ZGTERM () '(satisfies zgterm-p))

;; IZGCMBN = Internal-ZGCoMBiNation 
(DEFUN IZGCMBN-P (object)
;; IZGCMBN = Internal ZGCoMBiNation,    
;; without the keyword and the degree
   (declare (type any object))
   (the boolean
     (and (listp object)
          (every #'zgterm-p object))))

(DEFTYPE IZGCMBN () '(satisfies izgcmbn-p)) 

;; ZGCMBN = ZGCoMBiNation 
(DEFUN ZGCMBN-P (object)
   (declare (type any object))
   (the boolean
     (and (cmbn-p object)
          (typep (cmbn-list object) 'iZGcmbn))))

(DEFTYPE ZGCMBN () '(satisfies ZGcmbn-p)) 


(DEFTYPE GROUP-BASIS () '(or list (eql :locally-effective))) 

;;(DEFCLASS GROUP-MRPH () ()) ;; to be redefined later
  
(DEFCLASS GROUP ()
   ((elements :type group-basis :initarg :elements :reader elements)
   (cmpr :type cmprf :initarg :cmpr :reader cmpr1)
   (mult :type function :initarg :mult :reader mult1)
   (inv :type function :initarg :inv :reader inv1)
   (nullel :type gnrt :initarg :nullel :reader nullel)
   (idnm :type fixnum :initform (incf *idnm-counter*) :reader idnm)
   (orgn :type list :initarg :orgn :reader orgn)
   (resolution :type reduction :initarg :resolution :reader resolution))
  )

(DEFCLASS AB-GROUP (GROUP)
    ())

(DEFCLASS GROUP-MRPH ()
    ;; SOuRCe     
    ((sorc :type group :initarg :sorc :reader sorc)
     ;; TaRGeT 
     (trgt :type group :initarg :trgt :reader trgt)
      
     ;; INTeRnal      
     (intr :type function :initarg :intr :reader intr)      
          ;; IDentification NuMber      
     (idnm :type fixnum :initform (incf *idnm-counter*) :reader idnm)      
     ;; ORiGiN      
     (orgn :type list :initarg :orgn :reader orgn)))


(DEFVAR *group-list*)
(SETF *group-list* +empty-list+)
(PUSHNEW '*group-list* *list-list*)

(DEFVAR *ab-group-list*)
(SETF *ab-group-list* +empty-list+)
(PUSHNEW '*ab-group-list* *list-list*)

(DEFVAR *group-mrph-list*)
(SETF *group-mrph-list* +empty-list+)
(PUSHNEW '*group-mrph-list* *list-list*)


(DEFMETHOD PRINT-OBJECT ((group GROUP) stream)
   (the GROUP
     (progn
      (format stream "[K~D Group]" (idnm group))
      group)))

(DEFMETHOD PRINT-OBJECT ((group ab-GROUP) stream)
   (the ab-GROUP
     (progn
      (format stream "[K~D Abelian-Group]" (idnm group))
      group)))

(DEFMETHOD PRINT-OBJECT ((group-mrph GROUP-MRPH) stream)
   (the GROUP-MRPH
     (progn
      (format stream "[K~D Group-morphism]" (idnm group-mrph))
      group-mrph)))


(DEFUN GROUP (idnm)
   (declare (type fixnum idnm))
   (the (or GROUP null)
      (find idnm *group-list* :key #'idnm)))

(DEFUN AB-GROUP (idnm)
   (declare (type fixnum idnm))
   (the (or AB-GROUP null)
      (find idnm *ab-group-list* :key #'idnm)))

(DEFUN GROUP-MRPH (idnm)
   (declare (type fixnum idnm))
   (the (or GROUP-MRPH null)
      (find idnm *group-mrph-list* :key #'idnm)))


   

;;(DEFCLASS ZG-MORPHISM () ())  ;; will be redefined later.


(DEFCLASS ZG-CHAIN-COMPLEX (chain-complex)
    (
     (group :type group :initarg :group :reader group1)
     (zgcmpr :type cmprf :initarg :zgcmpr :reader zgcmpr1)
     (zgbasis :type basis :initarg :zgbasis :reader zgbasis1)
     (zgbsgn :type gnrt :initarg :zgbsgn :reader zgbsgn)
     (zgbndr :type ZG-morphism :initarg :zgbndr :reader zgbndr1)
     ))

(DEFVAR *zgcc-list*)
(SETF *zgcc-list* +empty-list+)
(PUSHNEW '*zgcc-list* *list-list*)

(DEFMETHOD PRINT-OBJECT ((zgcm ZG-CHAIN-COMPLEX) stream)
   (the ZG-CHAIN-COMPLEX
     (progn
      (format stream "[K~D ZG-Chain-Complex]" (idnm zgcm))
      zgcm)))

(DEFUN ZGCC (idnm)
   (declare (type fixnum idnm))
   (the (or ZG-CHAIN-COMPLEX null)
      (find idnm *zgcc-list* :key #'idnm)))


;; ZGSTRT = ZGSTRaTegy 
(DEFTYPE ZGSTRT () '(member :gnrt :zggnrt :zgcmbn))

;; INTR-ZGMRPH = INTeRnal-ZGMoRPHism 
(DEFTYPE INTR-ZGMRPH () 'function)                
;; (or (function (degr gnrt) zgcmbn)    ;; if :gnrt strategy
;;     (function (degr zggnrt) zgcmbn)  ;; if :zggnrt strategy                
;;     (function (zgcmbn) zgcmbn)     ;; if :zgcmbn strategy 

(DEFCLASS ZG-MORPHISM (morphism)
    (
     (zgintr :type intr-zgmrph :initarg :zg-intr :reader intr-zgmrph)
     (zgstrt :type zgstrt :initarg :zgstrt :reader zgstrt) 
    ))

(DEFVAR *zgmrph-list*)
(SETF *zgmrph-list* +empty-list+)
(PUSHNEW '*zgmrph-list* *list-list*)


(DEFMETHOD PRINT-OBJECT ((mrph ZG-MORPHISM) stream)
   (the ZG-MORPHISM
      (progn
	(format stream "[K~D ZG-Morphism (degree ~D): K~D -> K~D]"
		  (idnm mrph) (degr mrph)
		  (idnm (sorc mrph)) (idnm (trgt mrph)))
         mrph)))


(DEFUN zgmrph (idnm)
   (declare (type fixnum idnm))
   (the (or ZG-MORPHISM null)
      (find idnm *zgmrph-list* :key #'idnm)))


;;;;;;;;;;;;;;;;;;;;;;;;;
;;;;;;;;;;;;;;;;; macros
;;;;;;;;;;;;;;;;;;;;;;;;


(DEFMACRO ZGgnrt (gnrt1 gnrt2)
  `(cons  :zggnrt
     (cons ,gnrt1 ,gnrt2)))


(DEFMACRO zggnrt1 (ZGgnrt)
   `(car (cdr ,ZGgnrt)))

(DEFMACRO zggnrt2 (ZGgnrt)
  `(cddr ,ZGgnrt))

;; (setf gn1 (zggnrt 'g1 'b1))
;; (setf gn2 (zggnrt 'g2 'b1))
;; (setf gn3 (zggnrt 'g1 'b2))
;; (setf gn4 (zggnrt 'g2 'b2))

(DEFMACRO WITH-ZGgnrt ((zggnrt1 zggnrt2) zggnrt . body)
   `(let (,@(if zggnrt1 `((,zggnrt1 (zggnrt1 ,zggnrt))) nil)
          ,@(if zggnrt2 `((,zggnrt2 (zggnrt2 ,zggnrt))) nil))
       (declare
         (type gnrt ,@(if zggnrt1 `(,zggnrt1) nil) ,@(if zggnrt2 `(,zggnrt2) nil)))
       ,@body))

;;(with-zggnrt (gnrt1 gnrt2) gn3
;;     (progn
;;      (format t "~D" gnrt1)
;;      (format t "~D" gnrt2))) 


;; Sobra??? podemos usar directamente el macro term
(DEFMACRO ZGTERM (cffc zggnrt)
  `(cons ,cffc ,zggnrt))


;; Sobra??? podemos usar directamente el macro with-term
(DEFMACRO WITH-zgTERM ((cffc zggnrt) zgterm . body)
   `(let (,@(if cffc `((,cffc (cffc ,zgterm))) nil)
          ,@(if zggnrt `((,zggnrt (gnrt ,zgterm))) nil))
       (declare
          (fixnum ,@(if cffc `(,cffc) nil))
          (type zggnrt ,@(if zggnrt `(,zggnrt) nil)))
       ,@body))


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;


(defun build-group 
    (&key elements cmpr mult inv nullel orgn)
   (declare 
     (type group-basis elements)
     (type cmprf cmpr)
     (type function mult)
     (type function inv)
     (type gnrt nullel)
     (list orgn))
   (the group
     (progn
      (let ((already (find orgn *group-list* :test #'equal :key #'orgn)))
         (declare (type (or group null) already))
         (when already
            (return-from build-group already)))
      (unless elements
         (setf elements :locally-effective))
      (let ((group (make-instance 'group
                     :cmpr cmpr
                     :elements elements
                     :mult mult
                     :inv inv
                     :nullel nullel
                     :orgn orgn)))
         (declare (type group group))   
         (push group *group-list*)
         group))))

(DEFUN BUILD-GRMR (&key sorc trgt intr orgn)
   (declare
      (type group sorc trgt)
      (type (or intr-mrph null) intr)
      (list orgn))
   (the group-mrph
     (progn
         (let ((already (find orgn *group-mrph-list* :test #'equal :key #'orgn)))
            (declare (type (or group-mrph null) already))
            (when already
               (return-from build-grmr already)))
         (let ((mrph (make-instance 'group-mrph
                        :sorc sorc :trgt trgt 
                        :intr intr 
                        :orgn orgn)))
            (declare (type group-mrph mrph))
            (push mrph *group-mrph-list*)
            mrph))))


(DEFMACRO BUILD-AB-GROUP (&rest rest)
  `(change-class (build-group ,@rest) 'ab-group))

  
   
(DEFMETHOD ?2 ((grmrph group-mrph) grelt)
   (declare (type gnrt grelt))
   (the gnrt
     (with-slots (intr) grmrph
       (funcall intr grelt))))


(DEFMETHOD ?3 ((group group) g1 g2)
   (declare
      (type gnrt g1 g2))
   (the gnrt
     (with-slots (mult) group
      (funcall mult g1 g2))))


      


        
(DEFUN ZGGNRT-CMPR (grcmpr zgcmpr)
   (declare (type cmprf grcmpr zgcmpr))
   (flet ((rslt (gnrt1 gnrt2)
            (declare (type zggnrt gnrt1 gnrt2))
            (the cmpr
              (let ((gnrt12 (zggnrt2 gnrt1))
                    (gnrt22 (zggnrt2 gnrt2)))
                 (declare (type gnrt gnrt12 gnrt22))
                 (lexico
                  (funcall zgcmpr gnrt12 gnrt22)
                  (let ((gnrt11 (zggnrt1 gnrt1))
                        (gnrt21 (zggnrt1 gnrt2)))
                     (declare (type gnrt gnrt11 gnrt21))
                     (funcall grcmpr gnrt11 gnrt21)))))))
     (the cmprf #'rslt)))


;;(setf cmpr (zggnrt-cmpr #'s-cmpr #'s-cmpr))
;;(funcall cmpr gn1 gn2)

(DEFUN ZGCHCM-BASIS (grbasis zgbasis)
   (declare (type group-basis grbasis)
            (type basis zgbasis))
   (when (or (eq grbasis :locally-effective)
             (eq zgbasis :locally-effective))
      (return-from ZGCHCM-BASIS :locally-effective))
   (flet ((rslt (degr)
             (declare (fixnum degr))
             (the list
                (progn
                   (when (minusp degr)
                      (return-from rslt +empty-list+))
                   (the list
                     (mapcan
                      #'(lambda (gnrt2)
                          (declare (type gnrt gnrt2))
                          (the list
                            (mapcar
                             #'(lambda (gnrt1)
                                 (declare (type gnrt gnrt1))
                                 (the zggnrt
                                   (zggnrt gnrt1 gnrt2)))
                             grbasis)))
                       (funcall zgbasis degr)))
                      ))
                      ))
      (the basis #'rslt)))

;; (setf basis1 '(0 1 2 3 4))
;; (setf basis2 
;;       #'(lambda (degr)
;;           (<a-b> 0 degr)))
;; (setf zgbasis (ZGCHCM-BASIS basis1 basis2))
   


(DEFUN ZGMRPH-GNRT-GNRT (intr degr gnrt)
   (declare
    (type intr-zgmrph intr)
    (fixnum degr)
    (type gnrt gnrt))
   (funcall intr degr gnrt))

(DEFUN ZGMRPH-GNRT-ZGGNRT (grcmpr zgcmpr grmult intr degr zggnrt)
   (declare
    (type cmprf grcmpr zgcmpr)
    (type function grmult)
    (type intr-zgmrph intr)
    (fixnum degr)
    (type zggnrt zggnrt))
   (let* ((zggnrt1 (zggnrt1 zggnrt))
          (zggnrt2 (zggnrt2 zggnrt))
          (zgcmbn (ZGMRPH-GNRT-GNRT intr degr zggnrt2))
          (degr (cmbn-degr zgcmbn))
          (list (cmbn-list zgcmbn))
          (n-cmbn-list +empty-list+))
      (declare (list n-cmbn-list))
      (if list 
         (progn 
           (mapcar #'(lambda (zgterm)
                  (declare (type zgterm zgterm))
                  (with-zgterm (cffc gnrt) zgterm
                   (declare (type fixnum cffc)
                     (type zggnrt gnrt))
                   (with-zggnrt (gnrt1 gnrt2) gnrt
                    (declare (type gnrt gnrt1 gnrt2))
                    (push (cons 1
                      (term-cmbn degr cffc (zggnrt (funcall grmult zggnrt1 gnrt1) gnrt2)))
                      n-cmbn-list))))
             list)
           (cmbn-cmbn (zggnrt-cmpr grcmpr zgcmpr) n-cmbn-list))
         (zero-cmbn degr))))

;; (setf grbasis '(0 1 2 3 4))
;; (setf zgbasis 
;;      #'(lambda (degr)
;;           (<a-b> 0 degr)))
;; (setf grmult #'(lambda (g1 g2)
;;                  (mod (+ g1 g2) 5)))
;; (setf grcmpr #'f-cmpr zgcmpr #'f-cmpr)
;;(setf intr #'(lambda (degr gnrt)
;;               (declare
;;                (fixnum degr)
;;                (type gnrt gnrt))
;;               (let ((cmbn (cmbn degr)))
;;                  (declare (type cmbn cmbn))
;;                  (mapcar #'(lambda (i)
;;                              (declare (fixnum i))
;;                              (setf cmbn
;;                               (2cmbn-add (zggnrt-cmpr #'f-cmpr #'f-cmpr) cmbn (term-cmbn degr i (zggnrt i gnrt))
;;                               )))
;;                    (<a-b> 1 4))
;;                  cmbn)))

;;(ZGMRPH-GNRT-ZGGNRT grcmpr zgcmpr grmult intr 5 (zggnrt 1 3))

(DEFUN ZGMRPH-GNRT-ZGCMBN (grcmpr zgcmpr grmult intr zgcmbn)
   (declare
    (type cmprf grcmpr zgcmpr)
    (type function grmult)
    (type intr-zgmrph intr)
    (type zgcmbn zgcmbn))
      (the cmbn
        (with-cmbn (degr list) zgcmbn
          (if list
             (let ((n-cmbn-list +empty-list+))
                (declare (list n-cmbn-list))
                (do ((mark list (cdr mark))
                     )
                    ((endp mark))
                   (declare (list mark))
                   (with-term (cffc gnrt) (car mark) 
                   (push 
                     (cons cffc 
                       (zgmrph-gnrt-zggnrt grcmpr zgcmpr grmult intr degr gnrt))
                     n-cmbn-list)))
                (cmbn-cmbn (zggnrt-cmpr grcmpr zgcmpr) n-cmbn-list))
             (cmbn degr)))))

;;(ZGMRPH-GNRT-ZGCMBN grcmpr zgcmpr grmult intr (cmbn 5 2 (zggnrt 1 3) 3 (zggnrt 2 4)))


(DEFUN ZGMRPH-ZGGNRT-ZGGNRT (intr degr zggnrt)
   (declare
    (type intr-zgmrph intr)
    (fixnum degr)
    (type zggnrt zggnrt))
   (funcall intr degr zggnrt))


(DEFUN ZGMRPH-ZGGNRT-ZGCMBN (grcmpr zgcmpr intr zgcmbn)
   (declare
    (type intr-zgmrph intr)
    (type cmprf grcmpr zgcmpr)
    (type zgcmbn zgcmbn))
   
      (the cmbn
      (with-cmbn (degr list) zgcmbn
         (let ((n-cmbn-list +empty-list+))
            (declare (list n-cmbn-list))
            (do ((mark list (cdr mark))
                 )
                ((endp mark))
               (declare (list mark))
               (with-term (cffc gnrt) (car mark) 
                   (push 
                     (cons cffc 
                       (zgmrph-zggnrt-zggnrt intr degr gnrt))
                     n-cmbn-list)))
	    (cmbn-cmbn (zggnrt-cmpr grcmpr zgcmpr) n-cmbn-list)))))


(DEFUN ZGmrph-GNRT-? (ZGmrph degr gnrt)
   (declare
      (type zg-morphism ZGmrph)
      (fixnum degr)
      (type gnrt gnrt))
   (the cmbn
     (with-slots (zgintr zgstrt trgt) zgmrph
       (with-slots (group) trgt
            (declare
             (type intr-zgmrph zgintr)
             (type zgstrt zgstrt)
             (type group group))

       (with-slots (nullel) group
         (prog1
          (ecase zgstrt
            (:gnrt
             (zgmrph-gnrt-gnrt zgintr degr gnrt))
            (:zggnrt
             (funcall zgintr degr (zggnrt nullel gnrt)))
            (:cmbn
             (funcall zgintr (term-cmbn degr 1 (zggnrt nullel gnrt)))))
          ))))))


(DEFUN ZGmrph-ZGGNRT-? (ZGmrph degr zggnrt)
   (declare
      (type ZG-morphism ZGmrph)
      (fixnum degr)
      (type zggnrt zggnrt))
   (the cmbn
     (with-slots (trgt zgintr zgstrt ) zgmrph
       (with-slots (group) trgt
            (declare
               (type zg-chain-complex trgt)
               (type intr-zgmrph zgintr)
               (type zgstrt zgstrt)
             (type group group))
       (with-slots ((grcmpr cmpr) mult nullel) group
         (with-slots (zgcmpr)  trgt
            (declare (type cmprf zgcmpr grcmpr))
           (prog1
                     (ecase zgstrt
                        (:gnrt
                         (zgmrph-gnrt-zggnrt grcmpr zgcmpr mult zgintr degr zggnrt))
                        (:zggnrt
                         (funcall zgintr degr zggnrt))
                        (:cmbn
                         (funcall zgintr (term-cmbn degr 1 zggnrt))))
            )))))))


(DEFUN ZGmrph-ZGCMBN-? (ZGmrph zgcmbn)
   (declare
      (type ZG-morphism ZGmrph)
      (type cmbn zgcmbn))
   (the cmbn
     (with-slots (trgt zgintr zgstrt ) zgmrph
       (with-slots (group zgcmpr) trgt
            (declare
             (type zg-chain-complex trgt)
             (type intr-zgmrph zgintr)
             (type zgstrt zgstrt)
             (type group group)
             )
       (with-slots ((grcmpr cmpr) mult nullel) group
         (declare
          (type cmprf grcmpr)
          (type function mult)
          (type gnrt nullel))
         (prog1
          (ecase zgstrt
            (:gnrt
             (zgmrph-gnrt-zgcmbn grcmpr zgcmpr mult zgintr zgcmbn))
            (:zggnrt
             (zgmrph-zggnrt-zgcmbn grcmpr zgcmpr zgintr zgcmbn))
            (:cmbn
             (funcall zgintr zgcmbn)))
            ))))))

(Defun izgmrph-imrph (grcmpr zgcmpr mult intr strt)
   (declare (type intr-zgmrph intr)
     (type zgstrt strt))
   (flet ((rslt (degr zggnrt)
             (declare
                (fixnum degr)
                (type zggnrt zggnrt))
             (ecase strt
                        (:gnrt
                         (zgmrph-gnrt-zggnrt grcmpr zgcmpr mult intr degr zggnrt))
                        (:zggnrt
                         (funcall intr degr zggnrt))
                        (:cmbn
                         (funcall intr (term-cmbn degr 1 zggnrt))))))
     (the intr-mrph #'rslt)))


(DEFUN INTR-ZGCHCM-MRPH (zgmrph)
   (declare (type zg-morphism zgmrph))
   (flet ((rslt (degr zggnrt)
             (declare
                (fixnum degr)
                (type zggnrt zggnrt))
             (zgmrph-zggnrt-? zgmrph degr zggnrt)))
     (the intr-mrph #'rslt)))
                
               
(DEFUN BUILD-ZGCHCM
    (&key group zgcmpr zgbasis zgbsgn intr-zgbndr zgbndr-strt orgn)
   (declare
    (type group group)
    (type cmprf zgcmpr)
    (type basis zgbasis)
    (type gnrt zgbsgn)
    (type intr-zgmrph intr-zgbndr)
    (type zgstrt zgbndr-strt)
    (list orgn))
   (let ((already (find orgn *zgcc-list* :test #'equal :key #'orgn)))
      (declare (type (or zg-chain-complex null) already))
      (when already
         (return-from build-zgchcm already)))
   (if intr-zgbndr
      (unless zgbndr-strt
            (error "In BUILD-ZGCHCM, an intr-zgbndr is given but not its strategy."))
      )
   (the zg-chain-complex
     (with-slots ((grcmpr cmpr) (grbasis elements) mult nullel) group
       (let* ((cmpr (zggnrt-cmpr grcmpr zgcmpr))
              (basis (ZGCHCM-BASIS grbasis zgbasis))
              (bsgn (zggnrt nullel zgbsgn))
              (intr-dffr (izgmrph-imrph grcmpr zgcmpr mult intr-zgbndr zgbndr-strt))
              (rslt (build-chcm :cmpr cmpr :basis basis :bsgn bsgn
                     :intr-dffr intr-dffr :strt :gnrt :orgn orgn)))
         (change-class rslt 'zg-chain-complex)
         (setf (slot-value rslt 'group) group)
         (setf (slot-value rslt 'zgcmpr) zgcmpr)
         (setf (slot-value rslt 'zgbasis) zgbasis)
         (setf (slot-value rslt 'zgbsgn) zgbsgn)
         (setf (slot-value rslt 'zgbndr) (build-zgmrph :sorc rslt :trgt rslt :degr -1
                                          :zgintr intr-zgbndr :zgstrt zgbndr-strt :orgn `(zgbndr ,rslt)))
         (push rslt *zgcc-list*)
         rslt))))


(DEFUN BUILD-ZGMRPH (&key sorc trgt degr zgintr zgstrt orgn)
   (declare
    (type zg-chain-complex sorc trgt)
    (fixnum degr)
    (type intr-zgmrph zgintr)
    (type zgstrt zgstrt)
    (list orgn))
   (the zg-morphism
     (with-slots (group zgcmpr) trgt
       (with-slots ((grcmpr cmpr) (grbasis elements) mult nullel ) group
         (let* ((intr (izgmrph-imrph grcmpr zgcmpr mult zgintr zgstrt))
                (rslt (build-mrph :sorc sorc :trgt trgt :degr degr
                        :intr intr :strt :gnrt :orgn orgn)))
            (change-class rslt 'zg-morphism)
            (setf (slot-value rslt 'zgintr) zgintr)
            (setf (slot-value rslt 'zgstrt) zgstrt)
            (push rslt *zgmrph-list*)
            rslt)))))


;;(DEFMETHOD zg-?2 ((zgmrph zg-morphism) zgcmbn)
;;   (declare (type zgcmbn zgcmbn))
;;   (the zgcmbn
;;      (zgmrph-zgcmbn-? zgmrph zgcmbn)))


;;(DEFMETHOD zg-?3 ((zgmrph zg-morphism) degr gnrt)
;;   (declare
;;      (fixnum degr)
;;      (type gnrt gnrt))
;;   (the zgcmbn
;;      (zgmrph-gnrt-? zgmrph degr gnrt)))


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;;;;;;;;TENSOR WITH INTEGERS
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;


(DEFUN zgcmbn-twi (zgcmpr zgcmbn)
   (declare (type zgcmbn zgcmbn))
   (with-cmbn (degr list) zgcmbn
     (if list
        (let* ((cmbn-list +empty-list+))
           (mapcar #'(lambda (zgterm)
                       (with-zgterm (cffc zggnrt) zgterm
                         (let ((gnrt2 (zggnrt2 zggnrt)))
                            (push (cons 1
                                    (term-cmbn degr cffc gnrt2))
                              cmbn-list))))
             list)
           (cmbn-cmbn zgcmpr cmbn-list))
     (zero-cmbn degr))))

;; (setf zgcmbn (cmbn 5 2 (zggnrt 1 3) 3 (zggnrt 2 4)))
;; (zgcmbn-twi #'f-cmpr zgcmbn)
;; (setf zgcmbn2 (cmbn 5 2 (zggnrt 1 3) 3 (zggnrt 2 4) -8 (zggnrt 6 3)))
;; (zgcmbn-twi #'f-cmpr zgcmbn2)


(Defun zgmrph-twi-intr (mrph)
   (declare (type zg-morphism mrph))     
   (flet ((rslt (degr gnrt)
             (declare
                (fixnum degr)
                (type gnrt gnrt))
            (with-slots (trgt) mrph
              (with-slots (zgcmpr) trgt
             (zgcmbn-twi zgcmpr (zgmrph-gnrt-? mrph degr gnrt))))))
     (the intr-mrph #'rslt)))

(defun zgmrph-twi (mrph)
   (declare (type zg-morphism mrph))
   (the morphism
     (with-slots (sorc trgt degr zgintr zgstrt orgn) mrph
       (build-mrph :sorc (chcm-twi sorc) :trgt (chcm-twi trgt) :degr degr
                     :intr (zgmrph-twi-intr mrph) :strt :gnrt :orgn `(tensor-with-integers ,orgn))
                    )))

(defun chcm-twi (chcm)
   (declare (type zg-chain-complex chcm))
   (the chain-complex
     (if (string= (car (orgn chcm)) 'bar-zgchcm) 
        (with-slots (group) chcm
          (k-g-1 group))
     (with-slots (zgcmpr zgbasis zgbsgn zgbndr orgn) chcm
       (build-chcm :cmpr zgcmpr :basis zgbasis :bsgn zgbsgn :intr-dffr (zgmrph-twi-intr zgbndr) 
        :strt :gnrt :orgn `(tensor-with-integers ,orgn))))))


;;;;; EJEMPLOS


;; ya está definido con la función (z-chcm) 

(defun cyclicgroup (n)
   (declare (fixnum n))
   (build-ab-group :elements (<a-b> 0 (1- n)) :cmpr #'f-cmpr :mult #'(lambda (g1 g2)
                                                                  (mod (+ g1 g2) n))
           :inv #'(lambda (g)
                 (mod (- n g) n)) :nullel 0 :orgn `(Cyclic-group of order ,n)))


(defun z-group ()
    (build-ab-group :elements :locally-effective :cmpr #'f-cmpr :mult #'(lambda (g1 g2)
                                                                  (+ g1 g2) )
           :inv #'(lambda (g)
                 (- g)) :nullel 0 :orgn `(z-group)))


(DEFMETHOD SLOT-UNBOUND (class (group group) (slot-name (eql 'resolution)))
   (declare (ignore class))
   (the reduction
     (let ((rsltn (search-resolution group (first (orgn group)))))
       (setf (slot-value group 'resolution)
	     (or rsltn
          (error "I don't know how to determine ~
                         a resolution for 
                         ~A (Origin: ~A)." group (orgn group)))))))

(DEFGENERIC SEARCH-resolution (group orgn))

(DEFMETHOD SEARCH-RESOLUTION (group orgn)
  (declare (ignore group orgn))
  nil)


      

(defun cyclicgroup-zgchcm (n)
   (let* ((group (cyclicgroup n))
          (zgbasis #'(lambda (degr) (list degr)))
          (zgcmpr #'f-cmpr)
          (intr #'(lambda(degr gnrt)
               (let ((degr- (1- degr)))
                  (if (zerop degr) (zero-cmbn -1)
                     (if (oddp degr)
                        (cmbn degr- -1 (zggnrt 0 degr-)  1 (zggnrt 1 degr-))
                        (let ((list +empty-list+))
                           (mapcar #'(lambda (i)
                                       (push (cons 1 (zggnrt (- n i) degr-)) list))
                             (<a-b> 1  n))
                           (make-cmbn :degr degr- :list list))))))))
          (BUILD-ZGCHCM
    :group group :zgcmpr zgcmpr :zgbasis zgbasis :zgbsgn 0 
           :intr-zgbndr intr :zgbndr-strt :gnrt :orgn  `(ZG-Chain complex for ,group)
)))
                     
   


(defun cyclicgroup-rsltn (n)
   (let* ((group (cyclicgroup n))
          (zgchcm (cyclicgroup-zgchcm n))
          (cmpr (cmpr1 zgchcm))
          (f-intr #'(lambda (degr zggnrt)
                      (with-zggnrt (gnrt1 gnrt2) zggnrt
                        (if (zerop degr) (cmbn degr 1 :zgnrt) (zero-cmbn degr)))))
          (g-intr #'(lambda (degr gnrt)
                      (if (zerop degr) (cmbn degr 1 (zggnrt 0 0)) (zero-cmbn degr))))
          (h-intr #'(lambda (degr zggnrt)
                      (with-zggnrt (gnrt1 gnrt2) zggnrt
                        (if (oddp degr)
                           (if (= gnrt1 (1- n)) (cmbn (1+ degr) 1 (zggnrt 0 (1+ degr)))
                              (zero-cmbn (1+ degr)))
                           (let ((list +empty-list+))
                              (dotimes (i gnrt1)
                                 (push (cons 1 (zggnrt i (1+ degr))) list ))
                              (make-cmbn :degr (1+ degr) :list (nreverse list)))))))
          (f (build-mrph :sorc zgchcm :trgt (z-chcm) :degr 0 :intr f-intr :strt :gnrt :orgn `(f-mrph for ,group)))
          (g (build-mrph :sorc (z-chcm) :trgt zgchcm :degr 0 :intr g-intr :strt :gnrt :orgn  `(g-mrph for ,group)))
          (h (build-mrph :sorc zgchcm :trgt zgchcm :degr 1 :intr h-intr :strt :gnrt :orgn `(h-mrph for ,group))))
      (build-rdct :f f :g g :h h :orgn `(Resolution of ,group)))) 
                      

(DEFMETHOD SEARCH-RESOLUTION (group (orgn (eql 'Cyclic-group)))
  (declare
     (type group group))
  (the reduction
    (with-slots (elements) group
      (let ((n (length elements)))
         (cyclicgroup-rsltn n)))))


                      


(DEFUN GROUP-HOMOLOGY (group degr1 &optional (degr2 (1+ degr1)))
   ;; the homology of the group, from its resolution
   (declare (type group group) (fixnum degr1 degr2))
   (with-slots (resolution) group 
     (let ((chcm (chcm-twi (tcc resolution))))
        (homology chcm degr1 degr2))))
            


;;;; BAR RESOLUTION


(defun bar-zgcmpr (grcmpr)
   (declare (type cmprf grcmpr))
   (labels ((rslt (gnrt1 gnrt2)
           (declare (list gnrt1 gnrt2))
           (unless gnrt1
              (return-from rslt (if gnrt2 :less :equal)))
           (unless gnrt2
              (return-from rslt :greater))
           (lexico
            (funcall grcmpr (first gnrt1) (first gnrt2))
            (rslt (rest gnrt1) (rest gnrt2)))
         ))
      (the cmprf #'rslt)))

(defun bar-zgbasis (elements nullel)
   (declare (type group-basis elements)
     (type gnrt nullel))
   (when (eq elements :locally-effective)
      (return-from bar-zgbasis :locally-effective))
   (labels ((rslt (degr)
            (declare (fixnum degr))
            ;;(the list
              (progn
               (when (minusp degr)
                  (return-from rslt +empty-list+))
               (when (zerop degr)
                  (return-from rslt (list (list))))
               (let ((basis-1 (rslt (1- degr)))
                     (elements-0 (remove nullel elements)))
                    (mapcan #'(lambda (gbar)
                                (mapcar #'(lambda (g)
                                            (append gbar (list g)))
                                  elements-0)
                                )
                      basis-1)))))
     ;;)
     (the basis #'rslt)))
                    
                    

(DEFUN bar-bndr-i (grmult nullel indx degr gnrt)
   (declare
    (fixnum indx degr)
    (list gnrt))
   (the cmbn
     (cond ((zerop indx) (cmbn (1- degr) 1 (zggnrt (car gnrt) (rest gnrt))))
           ((= indx degr) (cmbn (1- degr) 1 (zggnrt nullel (butlast gnrt))))
           (t
            (do ((rslt +empty-list+ (cons (car mark) rslt))
                 (mark gnrt (cdr mark))
                 (i 1 (1+ i)))
                ((= i indx) (let ((new-k (funcall grmult (car mark) (cadr mark))))
                                        (declare (type gnrt new-k))
                               (if (equal nullel new-k)
                                  (zero-cmbn (1- degr)) 
                                  (cmbn (1- degr) 1 (zggnrt nullel (nreconc rslt (cons new-k (cddr mark))))))))
               (declare
                (list rslt mark)
                (fixnum i)))))))


(defun bar-bndr-intr (grcmpr grmult nullel)
    #'(lambda (degr gnrt)
        (if (zerop degr)
           (zero-cmbn -1)
           (let ((cmbn-list
                  (mapcar #'(lambda (indx)
                              (let ((cmbn (bar-bndr-i grmult nullel indx degr gnrt)))
                                 (if (oddp indx)
                                    (cons -1 cmbn)
                                    (cons 1 cmbn))))
                    (<a-b> 0 degr))))
              (cmbn-cmbn (zggnrt-cmpr grcmpr (bar-zgcmpr grcmpr)) cmbn-list)))))
     


(defun bar-zgchcm (group)
   (declare (type group group))
  (the zg-chain-complex
    (with-slots (elements cmpr mult nullel) group
     (build-zgchcm
      :group group
      :zgcmpr (bar-zgcmpr cmpr)
	:zgbasis (bar-zgbasis elements nullel)
	:zgbsgn +empty-list+
	:intr-zgbndr (bar-bndr-intr cmpr mult nullel)
      :zgbndr-strt :gnrt
	:orgn  `(bar-zgchcm ,group)))))

(defun bar-cntrhmtp-intr (grcmpr grmult nullel)
   #'(lambda (degr zggnrt)
                      (with-zggnrt (gnrt1 gnrt2) zggnrt
                        (if (equal nullel gnrt1)
                           (zero-cmbn (1+ degr))
                           (if (zerop degr)
                              (cmbn 1 1 (zggnrt nullel (list gnrt1)))
                              (cmbn (1+ degr) 1 (zggnrt nullel (cons gnrt1 gnrt2))))))))
   

(defun bar-f-intr ()
   #'(lambda (degr zggnrt)
       (if (zerop degr) (cmbn degr 1 :zgnrt) (zero-cmbn degr))))


(defun bar-g-intr (nullel)
   #'(lambda (degr gnrt)
         (if (zerop degr) (cmbn degr 1 (zggnrt nullel +empty-list+)) (zero-cmbn degr))))

(defun bar-rsltn (group)
   (declare (type group group))
   (the reduction
    (with-slots (cmpr mult nullel) group
      (let* ((zgchcm (bar-zgchcm group))
             (f (build-mrph :sorc zgchcm :trgt (z-chcm) :degr 0 :intr (bar-f-intr) :strt :gnrt :orgn `(f-mrph in bar-resolution for ,group)))
             (g (build-mrph :sorc (z-chcm) :trgt zgchcm :degr 0 :intr (bar-g-intr nullel) :strt :gnrt :orgn  `(g-mrph in bar-resolution for ,group)))
             (h (build-mrph :sorc zgchcm :trgt zgchcm :degr 1 :intr (bar-cntrhmtp-intr cmpr mult nullel)
                  :strt :gnrt :orgn `(h-mrph in bar-resolution for ,group))))
         (build-rdct :f f :g g :h h :orgn `(Bar-resolution of ,group)))))) 


                   
;;; EJEMPLOS

 


(defun K-G-1-cmpr (grcmpr)
   (declare (type cmprf grcmpr))
   (labels ((rslt (gnrt1 gnrt2)
           (declare (list gnrt1 gnrt2))
           (unless gnrt1
              (return-from rslt (if gnrt2 :less :equal)))
           (unless gnrt2
              (return-from rslt :greater))
           (lexico
            (funcall grcmpr (first gnrt1) (first gnrt2))
            (rslt (rest gnrt1) (rest gnrt2)))
         ))
      (the cmprf #'rslt)))


(defun K-G-1-basis (elements nullel)
   (declare (type group-basis elements)
     (type gnrt nullel))
   (when (eq elements :locally-effective)
      (return-from K-G-1-basis :locally-effective))
   (labels ((rslt (degr)
            (declare (fixnum degr))
            ;;(the list
              (progn
               (when (minusp degr)
                  (return-from rslt +empty-list+))
               (when (zerop degr)
                  (return-from rslt (list (list))))
               (let ((basis-1 (rslt (1- degr)))
                     (elements-0
                      
                  (do ((indx 0 (1+ indx))
                      (aux +empty-list+))
                    ((>= indx (length elements)) (nreverse aux))
                    (if (not (equal nullel (nth indx elements)))
                       (push (nth indx elements) aux)))))
                     
                   
                    (mapcan #'(lambda (gbar)
                                (mapcar #'(lambda (g)
                                            (append gbar (list g)))
                                  elements-0)
                                )
                      basis-1)))))
     ;;)
     (the basis #'rslt)))
                    
                    

(DEFUN K-G-1-FACE (grmult nullel)
   (flet ((face (indx dmns gmsm)
            (declare
             (fixnum indx dmns)
             (list gmsm))
            (the absm
              (cond ((zerop indx) (absm 0 (rest gmsm)))
                    ((= indx dmns) (absm 0 (butlast gmsm)))
                    (t
                     (do ((rslt +empty-list+ (cons (car mark) rslt))
                          (mark gmsm (cdr mark))
                          (i 1 (1+ i)))
                         ((= i indx) (let ((new-k (funcall grmult (car mark) (cadr mark))))
                                        (declare (type gnrt new-k))
                                        (if (equal nullel new-k)
                                           (absm (2-exp (1- indx)) (nreconc rslt (cddr mark)))
                                           (absm 0 (nreconc rslt (cons new-k (cddr mark)))))))
                        (declare
                         (list rslt mark)
                         (fixnum i))))))))
     (the face #'face)))
         
   
(DEFUN G-ABSM-BAR (nullel absm)
  (declare (type absm absm))
  (the list
    (with-absm (dgop bar1) absm
      (do ((dgop dgop (ash dgop -1))
	   (rslt +empty-list+))
	  ((and (zerop dgop) (endp bar1)) (nreverse rslt))
	  (declare
	     (fixnum dgop)
	     (list rslt))
	  (push (if (oddp dgop)
		    nullel
		  (pop bar1))
		rslt)))))


(DEFUN G-BAR-ABSM (nullel bar)
  (declare (list bar))
  (the absm
     (do ((rslt-dgop 0)
	  (rslt-bar +empty-list+)
	  (mark bar (cdr mark))
	  (bark 1 (+ bark bark)))
	 ((endp mark) (absm rslt-dgop (nreverse rslt-bar)))
	(declare
	   (fixnum rslt-dgop bark)
	   (list rslt-bar mark))
	(let ((k-i (car mark)))
	  (declare (fixnum k-i))
	  (if (equal nullel k-i)
	     (incf rslt-dgop bark)
	     (push k-i rslt-bar))))))

 

(DEFUN K-G-1-GRML (grmult nullel)
   (flet ((grml (dmns crpr)
            (declare
             (fixnum dmns)
             (type crpr crpr))
            (the absm
              (with-crpr (dgop1 bar1 dgop2 bar2) crpr
                (do ((indx 1 (1+ indx))
                     (dgop1 dgop1 (ash dgop1 -1))
                     (dgop2 dgop2 (ash dgop2 -1))
                     (bark 1 (ash bark +1))
                     (rslt-dgop 0)
                     (rslt-bar +empty-list+))
                    ((> indx dmns) (absm rslt-dgop (nreverse rslt-bar)))
                   (declare
                    (fixnum indx dgop1 dgop2 bark rslt-dgop)
		(list rslt-bar))
                   (let ((item (if (evenp dgop1)
                                  (if (evenp dgop2)
                                     (funcall grmult (pop bar1) (pop bar2))
                                     (pop bar1))
                                  (if (evenp dgop2)
                                     (pop bar2)
                                     nullel))))
                      (declare (type gnrt item))
                      (if (equal nullel item)
                         (incf rslt-dgop bark)
                         (push item rslt-bar))))))))
     (the intr-mrph #'grml)))


(DEFUN K-G-1-GRIN (inv)
   (declare (type function inv))
   (flet ((rslt (dmns bar)
            (declare
             (ignore dmns)
             (list bar))
            (the absm
              (absm 0 (mapcar inv bar)))))
     (the intr-mrph #'rslt)))
          


(DEFMETHOD K-G-1 ((group GROUP))
   (declare (type group group))
  (the simplicial-group
    (if (string= (car (orgn group)) 'z-group) 
        (k-z-1)
       
       (with-slots (elements cmpr mult nullel inv) group
         (build-smgr
          :cmpr (k-g-1-cmpr cmpr)
          :basis (k-g-1-basis elements nullel)
          :bspn +empty-list+
          :face (k-g-1-face mult nullel)
          :sintr-grml (k-g-1-grml mult nullel)
          :sintr-grin (k-g-1-grin inv)
          :orgn  `(k-g-1 ,group)))
       )))

(DEFMETHOD K-G-1 ((group AB-GROUP))
   (declare (type AB-group group))
  (the AB-simplicial-group
    (if (string= (car (orgn group)) 'z-group) 
        (k-z-1)
       (with-slots (elements cmpr mult nullel inv) group
     (build-AB-smgr
      :cmpr (k-g-1-cmpr cmpr)
	:basis (k-g-1-basis elements nullel)
	:bspn +empty-list+
	:face (k-g-1-face mult nullel)
	:sintr-grml (k-g-1-grml mult nullel)
	:sintr-grin (k-g-1-grin inv)
	:orgn  `(k-g-1 ,group)))
    )))


(defun K-G-0-basis (elements)
   (declare (type group-basis elements))
   (when (eq elements :locally-effective)
      (return-from K-G-0-basis :locally-effective))
   (labels ((rslt (degr)
            (declare (fixnum degr))
            ;;(the list
              (progn
               (when (not (equal degr 0))
                  (return-from rslt +empty-list+))
               (return-from rslt elements)
               )))
     ;;)
     (the basis #'rslt)))


(DEFUN K-G-0-FACE ()
   (flet ((face (indx dmns gmsm)
            (declare
             (fixnum indx dmns)
             (gnrt gmsm))
            (the absm
              (absm 0 gmsm))))
     (the face #'face)))

(DEFUN K-G-0-GRML (grmult)
   (flet ((grml (dmns crpr)
            (declare
             (fixnum dmns)
             (type crpr crpr))
            (the absm
              (with-crpr (dgop1 g1 dgop2 g2) crpr
               (absm (dgop-ext-int (nreverse (<a-b> 0 (1- dmns)))) (funcall grmult g1 g2)))
                )))
     (the intr-mrph #'grml)))

(DEFUN K-G-0-GRIN (grin)
   (flet ((grin (dmns g)
            (declare
             (ignore dmns)
             (gnrt g))
            (the absm
              (absm 0 (funcall grin g)))))
     (the intr-mrph #'grin)))


(DEFMETHOD K-G-0 ((group GROUP))
   (declare (type group group))
  (the simplicial-group
    (with-slots (elements cmpr mult nullel inv) group
     (build-smgr
      :cmpr cmpr
	:basis (k-g-0-basis elements)
	:bspn nullel
	:face (k-g-0-face)
	:sintr-grml (k-g-0-grml mult)
	:sintr-grin (k-g-0-grin inv)
	:orgn  `(k-g-0 ,group)))
    ))

(DEFMETHOD K-G-0 ((group AB-GROUP))
   (declare (type AB-group group))
  (the AB-simplicial-group
    (with-slots (elements cmpr mult nullel inv) group
     (build-AB-smgr
      :cmpr cmpr
	:basis (k-g-0-basis elements)
	:bspn nullel
	:face (k-g-0-face)
	:sintr-grml (k-g-0-grml mult)
	:sintr-grin (k-g-0-grin inv)
	:orgn  `(k-g-0 ,group)))

    ))


(DEFMETHOD K-G ((gROUP ab-group) n)
   (declare (fixnum n)
     (type AB-group group))
   (the ab-simplicial-group
     (if (= n 0)
        (k-g-0 group)
        (if (= n 1)
           (k-g-1 group)
           (classifying-space (k-g group (1- n)))))))

(DEFMETHOD K-G ((group gROUP) n)
   (declare (fixnum n)
     (type group group))
   (the simplicial-group
     (if (= n 0)
        (k-g-0 group)
        (if (= n 1)
           (k-g-1 group)
           (classifying-space (k-g group (1- n)))))))

(DEFUN K-ZM-1 (p)
   (k-g-1 (cyclicgroup p)))

(DEFUN K-ZM (p n)
   (declare (fixnum p n)
     )
   (the ab-simplicial-group
     (if (= n 0) 
        (k-g-0 (cyclicgroup p))
      (if (= n 1)
         (K-ZM-1 p)
         (classifying-space (K-ZM p (1- n)))))))


(defun univ-fbrt-intr (G n)
   (declare
    (type group G)
    (fixnum n))
   (flet ((rslt (degr gmsm)
            (declare 
              (fixnum degr)
              (type gnrt gmsm))
            (if (equal n 1)
               (absm (dgop-ext-int (nreverse (<a-b> 0 (- degr 2)))) (first (last gmsm)))
               (with-gbar (d list) gmsm
                 (first list)))))
     (the sintr #'rslt)))
            
            
(defun univ-fbrt-tw (G n)
   (the fibration
      (build-smmr
         :sorc (k-g g n) :trgt (k-g g (1- n)) :degr -1
         :sintr (univ-fbrt-intr G n)
         :orgn `(universal fibration ,G ,n))))
  

(defun rsltn-zgchcm (rsltn)
   (declare (type reduction rsltn))
   (tcc rsltn))

(defun rsltn-cntrhmtp (rsltn)
   (declare (type reduction rsltn))
   (h rsltn))
   
(defun 2rsltn-zgmrph-intr (rsltn1 rsltn2)
   (let ((zgchcm1 (rsltn-zgchcm rsltn1))
         (zgchcm2 (rsltn-zgchcm rsltn2))
         (h2 (rsltn-cntrhmtp rsltn2))
         (f1 (f rsltn1))
         (g2 (g rsltn2))
         (d1 (zgbndr1 (rsltn-zgchcm rsltn1))))
      
      (with-slots (group (zgcmpr2 zgcmpr)) zgchcm2
        (with-slots ((grcmpr cmpr) mult nullel) group
          (labels ((rslt (degr gnrt)
                     (if (zerop degr)
                        (? g2 (? f1 degr (zggnrt nullel gnrt)))
                        (? h2 
                          
                          (with-cmbn (degr- list) (zgmrph-gnrt-? d1 degr gnrt)
                            (let ((n-cmbn-list +empty-list+))
                               (declare (list n-cmbn-list))
                               (do ((mark list (cdr mark))
                                    )
                                   ((endp mark))
                                  (declare (list mark))
                                  (with-term (cffc ZGgnrt) (car mark) 
                                    (push 
                                      (cons cffc 
                                        
                                        (let* ((gnrt1 (zggnrt1 zggnrt))
                                               (gnrt2 (zggnrt2 zggnrt))
                                               (zgcmbn (rslt degr- gnrt2))
                                               (list (cmbn-list zgcmbn))
                                               (n-cmbn-list2 +empty-list+))
                                           (declare (list n-cmbn-list2))
                                           (if list 
                                              (progn 
                                                (mapcar #'(lambda (zgterm)
                                                            (declare (type zgterm zgterm))
                                                            (with-zgterm (cffc2 zggnrt2) zgterm
                                                             (declare (type fixnum cffc2)
                                                               (type zggnrt zggnrt2))
                                                             (with-zggnrt (gnrt21 gnrt22) zggnrt2
                                                              (declare (type gnrt gnrt21 gnrt22))
                                                              (push (cons 1
                                                                      (term-cmbn degr- cffc2 (zggnrt (funcall mult gnrt1 gnrt21) gnrt22)))
                                                                n-cmbn-list2))))
                                                  list)
                                                (cmbn-cmbn (zggnrt-cmpr grcmpr zgcmpr2) n-cmbn-list2))
                                              (zero-cmbn degr-))))
                                        

                                        n-cmbn-list)))
                               (cmbn-cmbn (zggnrt-cmpr grcmpr zgcmpr2) n-cmbn-list)))))))
            #'rslt)))))
                          


                    


(defun 2rsltn-zgmrph (rsltn1 rsltn2)
   (let ((zgchcm1 (rsltn-zgchcm rsltn1))
         (zgchcm2 (rsltn-zgchcm rsltn2)))
      (build-zgmrph :sorc zgchcm1 :trgt zgchcm2 :degr 0 :zgintr (2rsltn-zgmrph-intr rsltn1 rsltn2)
       :zgstrt :gnrt :orgn `(ZG-morphism from ,rsltn1 to ,rsltn2))))


(defun 2rsltn-hmtpop-intr (rsltn1 rsltn2)
   (let ((zgchcm1 (rsltn-zgchcm rsltn1))
         (h1 (rsltn-cntrhmtp rsltn1))
         (m (2rsltn-zgmrph rsltn1 rsltn2))
         (n (2rsltn-zgmrph rsltn2 rsltn1))
         (d1 (zgbndr1 (rsltn-zgchcm rsltn1))))
      
      
      (with-slots (group (zgcmpr1 zgcmpr)) zgchcm1
        (with-slots ((grcmpr cmpr) mult nullel) group
          (let ((cmpr (zggnrt-cmpr grcmpr zgcmpr1)))
             
             (labels ((rslt (degr gnrt)
                       (if (zerop degr)
                        (2cmbn-sbtr cmpr (? h1 degr (zggnrt nullel gnrt)) 
                                         (? h1 (zgmrph-zgcmbn-? n (zgmrph-gnrt-? m degr gnrt))))
                          (2cmbn-sbtr cmpr (2cmbn-sbtr cmpr (? h1 degr (zggnrt nullel gnrt)) 
                                         (? h1 (zgmrph-zgcmbn-? n (zgmrph-gnrt-? m degr gnrt))))
                           (? h1 
                             (with-cmbn (degr- list) (zgmrph-gnrt-? d1 degr gnrt)
                            (let ((n-cmbn-list +empty-list+))
                               (declare (list n-cmbn-list))
                               (do ((mark list (cdr mark))
                                    )
                                   ((endp mark))
                                  (declare (list mark))
                                  (with-term (cffc ZGgnrt) (car mark) 
                                    (push 
                                      (cons cffc 
                                        
                                        (let* ((gnrt1 (zggnrt1 zggnrt))
                                               (gnrt2 (zggnrt2 zggnrt))
                                               (zgcmbn (rslt degr- gnrt2))
                                               (list (cmbn-list zgcmbn))
                                               (n-cmbn-list2 +empty-list+))
                                           (declare (list n-cmbn-list2))
                                           (if list 
                                              (progn 
                                                (mapcar #'(lambda (zgterm)
                                                            (declare (type zgterm zgterm))
                                                            (with-zgterm (cffc2 zggnrt2) zgterm
                                                             (declare (type fixnum cffc2)
                                                               (type zggnrt zggnrt2))
                                                             (with-zggnrt (gnrt21 gnrt22) zggnrt2
                                                              (declare (type gnrt gnrt21 gnrt22))
                                                              (push (cons 1
                                                                      (term-cmbn degr cffc2 (zggnrt (funcall mult gnrt1 gnrt21) gnrt22)))
                                                                n-cmbn-list2))))
                                                  list)
                                                (cmbn-cmbn cmpr n-cmbn-list2))
                                              (zero-cmbn degr))))
                                        

                                        n-cmbn-list)))
                               (cmbn-cmbn cmpr n-cmbn-list)))
                             
                             
                             
                             
                             
                             
                             
                             
                             )))))
                          
                          
            #'rslt))))))

(defun 2rsltn-hmtpop (rsltn1 rsltn2)
   (let ((zgchcm1 (rsltn-zgchcm rsltn1))
         )
      (build-zgmrph :sorc zgchcm1 :trgt zgchcm1 :degr 1 :zgintr (2rsltn-hmtpop-intr rsltn1 rsltn2)
       :zgstrt :gnrt :orgn `(ZG-homotopy-operator from ,rsltn1 to ,rsltn2))))


 


 
;;;
;;; Effective homology of K(G,1) from a resolution of G: a cylinder
;;; between the bar resolution and the given one.
;;;


(DEFUN CYLN-P (object)
   (declare (type any object))
   (the boolean
     (and (consp object)
          (typep (car object) '(member :CYLNA1 :CYLNB :CYLNA2))
          (typep (cdr object) 'gnrt))))

(DEFTYPE CYLN () '(satisfies CYLN-P))

(DEFMACRO CYLNX (CYLN)
   `(car ,CYLN))

(DEFMACRO ICYLN (CYLN)
   `(cdr ,CYLN))

(DEFMACRO CYLNA1 (gnrt)
   `(cons :CYLNA1 ,gnrt))

(DEFMACRO CYLNB (gnrt)
   `(cons :CYLNB ,gnrt))

(DEFMACRO CYLNA2 (gnrt)
   `(cons :CYLNA2 ,gnrt))

(DEFMACRO WITH-CYLN ((CYLNx iCYLN) CYLN . body)
   `(let ((,CYLNx (CYLNx ,CYLN))
          (,iCYLN (iCYLN ,CYLN)))
       (declare
          (type (member :CYLNA1 :CYLNB :CYLNA2) ,CYLNx)
          (type gnrt ,iCYLN))
       ,@body))


(DEFUN DISPATCH-CYLN-CMBN (cmbn)
   (declare (type cmbn cmbn))
   (the (values cmbn cmbn cmbn)
      (with-cmbn (degr list) cmbn
         (let ((listA1 +empty-list+)
               (listB +empty-list+)
               (listA2 +empty-list+))
            (declare (list listA1 listB listA2))
            (dolist (term list)
               (declare (type term term))
               (with-term (cffc cyln) term
                  (with-cyln (cylnx icyln) cyln
                     (ecase cylnx
                        (:cylnA1 (push (term cffc icyln) listA1))
                        (:cylnB (push (term cffc icyln) listB))
                        (:cylnA2 (push (term cffc icyln) listA2))))))
            (values
               (make-cmbn :degr (1- degr) :list (nreverse listA1))
               (make-cmbn :degr degr :list (nreverse listB))
               (make-cmbn :degr degr :list (nreverse listA2)))))))


(DEFUN CYLN-CMBN-CMBNA1 (cmbn)
   (declare (type cmbn cmbn))
   (the cmbn
      (with-cmbn (degr list) cmbn
         (make-cmbn :degr (1- degr)
            :list (do ((rslt +empty-list+)
                       (mark list (cdr mark)))
                      ((endp mark) (nreverse rslt))
                     (declare (list rslt mark))
                     (with--term (cffc CYLN) mark
                     (with-CYLN (CYLNx gnrtA1) CYLN
                        (if (eq CYLNx :CYLNA1)
                           (push (term cffc gnrtA1) rslt)
                           (return (nreverse rslt))))))))))

(DEFUN CYLN-CMBN-CMBNB (cmbn)
   (declare (type cmbn cmbn))
   (the cmbn
      (with-cmbn (degr list) cmbn
         (make-cmbn :degr degr
            :list (do ((rslt +empty-list+)
                       (mark (member :CYLNb list :key #'cadr) (cdr mark)))
                      ((endp mark) (nreverse rslt))
                     (declare (list rslt mark))
                     (with--term (cffc CYLN) mark
                     (with-CYLN (CYLNx gnrtB) CYLN
                        (if (eq CYLNx :CYLNB)
                           (push (term cffc gnrtB) rslt)
                           (return (nreverse rslt))))))))))

(DEFUN CYLN-CMBN-CMBNA2 (cmbn)
   (declare (type cmbn cmbn))
   (the cmbn
      (with-cmbn (degr list) cmbn
         (make-cmbn :degr degr
            :list (mapcar
                     #'(lambda (term)
                          (declare (type term term))
                          (with-term (cffc CYLN) term
                             (term cffc (iCYLN CYLN))))
                     (member :CYLNA2 list :key #'cadr))))))


(DEFUN MAKE-CYLN-CMBN (cmbnA1 cmbnB cmbnA2)
   (declare (type cmbn cmbnA1 cmbnB cmbnA2))
   (the cmbn
      (with-cmbn (degrA1 listA1) cmbnA1
      (with-cmbn (degrB listB) cmbnB
      (with-cmbn (degrA2 listA2) cmbnA2
         (unless (= (1+ degrA1) degrB degrA2)
            (error "In MAKE-CYLN-CMBN, the degrees are not coherent."))
         (make-cmbn :degr degrB
            :list (nconc
                     (mapcar #'(lambda (termA1)
                                  (declare (type term termA1))
                                  (with-term (cffc gnrtA1) termA1
                                     (term cffc (CYLNA1 gnrtA1))))
                        listA1)
                     (mapcar #'(lambda (termB)
                                  (declare (type term termB))
                                  (with-term (cffc gnrtB) termB
                                     (term cffc (CYLNB gnrtB))))
                        listB)
                     (mapcar #'(lambda (termA2)
                                  (declare (type term termA2))
                                  (with-term (cffc gnrtA2) termA2
                                     (term cffc (CYLNA2 gnrtA2))))
                        listA2))))))))


(DEFMETHOD PRINT-KEYCONS ((car (eql :CYLNA1)) cdr stream)
   (declare
      (type gnrt cdr)
      (stream stream))
   (the (eql t)
      (progn
         (format stream "<CylnA1 ~A>" cdr)
         t)))

(DEFMETHOD PRINT-KEYCONS ((car (eql :CYLNB)) cdr stream)
   (declare
      (type gnrt cdr)
      (stream stream))
   (the (eql t)
      (progn
         (format stream "<CylnB ~A>" cdr)
         t)))

(DEFMETHOD PRINT-KEYCONS ((car (eql :CYLNA2)) cdr stream)
   (declare
      (type gnrt cdr)
      (stream stream))
   (the (eql t)
      (progn
         (format stream "<CylnA2 ~A>" cdr)
         t)))


(DEFUN cylnX-CMPR (s1 s2)
   (declare (symbol s1 s2))
   (the cmpr
      (if (string= s1 s2) :equal
         (if (string= s1 :cylnA1) :less
            (if (string= s2 :cylnA1) :greater
               (if (string= s1 :cylnB) :less
                  :greater))))))
         

(DEFUN CYLINDER-CMPR (cmprA cmprB)
   (declare (type cmprf cmpra cmprb))
   (flet ((rslt (cyln1 cyln2)
             (declare (type cyln cyln1 cyln2))
             (let ((cylnx1 (cylnx cyln1)))
                (declare (type (member :cylnA1 :cylnB :cylnA2) cylnx1))
                (lexico
                   (cylnX-CMPR cylnx1 (cylnx cyln2))
                   (case cylnx1
                      (:cylnA1 (funcall cmprA (icyln cyln1) (icyln cyln2)))
                      (:cylnB (funcall cmprB (icyln cyln1) (icyln cyln2)))
                      (:cylnA2 (funcall cmprA (icyln cyln1) (icyln cyln2))))))))
      (the cmprf #'rslt)))


(DEFUN CYLINDER-BASIS (basisA basisB)
   (declare (type basis basisA basisB))
   (the basis
      (if (or (eq :locally-effective basisA)
              (eq :locally-effective basisB)
              )
         :locally-effective
         (flet ((rslt (degr)
                   (declare (fixnum degr))
                   (append
                      (mapcar #'(lambda (item)
                                   (declare (type gnrt item))
                                   (cylnA1 item))
                         (funcall basisA (1- degr)))
                      (mapcar #'(lambda (item)
                                   (declare (type gnrt item))
                                   (cylnB item))
                         (funcall basisB degr))
                      (mapcar #'(lambda (item)
                                   (declare (type gnrt item))
                                   (cylnA2 item))
                         (funcall basisA degr)))))
            (the basis #'rslt)))))


(DEFUN CYLINDER-INTR-DFFR (cmprA cmprB dffrA dffrB f)
   (declare
      (type cmprf cmprA cmprB)
      (type morphism dffrA dffrB f))
   (flet ((rslt (cmbn)
             (declare (type cmbn cmbn))
             (the cmbn
                (multiple-value-bind (cmbnA1 cmbnB cmbnA2) (dispatch-cyln-cmbn cmbn)
                   (declare (type cmbn cmbnA1 cmbnB cmbnA2))
                   (let ((dffrA1-cmbn (cmbn-? dffrA cmbnA1))
                         (dffrB-cmbn (cmbn-? dffrB cmbnB))
                         (dffrA2-cmbn (cmbn-? dffrA cmbnA2))
                         (f-cmbn (cmbn-? f cmbnA1))
                         )
                      (declare (type cmbn dffrA1-cmbn dffrB-cmbn dffrA2-cmbn f-cmbn))
                      (let ((cmbnB (2cmbn-add cmprB f-cmbn dffrB-cmbn))
                            (cmbnA2 (2cmbn-sbtr cmprA dffrA2-cmbn cmbnA1)))
                         (declare (type cmbn cmbnB cmbnA2))
                         (make-cyln-cmbn (cmbn-opps dffrA1-cmbn) cmbnB cmbnA2)))))))
      (the intr-mrph #'rslt)))


(DEFUN CYLINDER (f)
   (declare (type morphism f))
   (the chain-complex
     (with-slots (sorc trgt) f
       (declare
        (type chain-complex sorc trgt ))
       (let ((rslt (build-chcm
                    :cmpr (cylinder-cmpr (cmpr sorc) (cmpr trgt))
                    :basis (cylinder-basis (basis sorc) (basis trgt))
                    :bsgn :undefined
                    :intr-dffr (cylinder-intr-dffr (cmpr sorc) (cmpr trgt)
                                     (dffr sorc) (dffr trgt) f)
                    :strt :cmbn
                    :orgn `(cylinder ,f))))
          (declare (type chain-complex rslt))
          (slot-makunbound rslt 'bsgn)
          rslt))))


(defun cylinder-rrdct (f)
   (declare (type morphism f))
   (the reduction
     (with-slots (sorc (Bcc trgt)) f
       (with-slots ((cmprb cmpr)) Bcc
         (let ((cylinder (cylinder f)))
            (let ((rf (build-mrph
                       :sorc cylinder :trgt Bcc :degr 0
                       :intr #'(lambda (cmbn)
                                 (declare (type cmbn cmbn))
                                 (2cmbn-add cmprB (cyln-cmbn-cmbnB cmbn) (cmbn-? f (cyln-cmbn-cmbnA2 cmbn))))
                       :strt :cmbn
                       :orgn `(cylinder ,f rf)))
                  (rg (build-mrph
                       :sorc Bcc :trgt cylinder :degr 0
                       :intr #'(lambda (cmbn)
                                 (declare (type cmbn cmbn))
                                 (let* ((cmbnA1 (zero-cmbn (1- (cmbn-degr cmbn))))
                                        (cmbnA2 (zero-cmbn (cmbn-degr cmbn))))
                                    (declare (type cmbn cmbnA1 cmbnA2))
                                    (make-cyln-cmbn cmbnA1 cmbn cmbnA2)))
                       :strt :cmbn
                       :orgn `(cylinder ,f rg)))
                  (rh (build-mrph
                       :sorc cylinder :trgt cylinder :degr +1
                       :intr #'(lambda (cmbn)
                                 (declare (type cmbn cmbn))
                                 (let* ((cmbnA1 (cmbn-opps (cyln-cmbn-cmbnA2 cmbn)))
                                        (cmbnB (zero-cmbn (1+ (cmbn-degr cmbn))))
                                        (cmbnA2 (zero-cmbn (1+ (cmbn-degr cmbn)))))
                                    (declare (type cmbn cmbnA1 cmbnB cmbnA2))
                                    (make-cyln-cmbn cmbnA1 cmbnB cmbnA2)))
                       :strt :cmbn
                       :orgn `(cylinder ,f rh))))
               (declare
                (type chain-complex cylinder)
                (type morphism rf rg rh))
               (build-rdct :f rf :g rg :h rh :orgn `(cylinder right reduction ,f))))))))


(defun cylinder-lrdct (f g h k)
   (declare (type morphism f g h k))
   (the reduction
     (with-slots ((Acc sorc) (Bcc trgt)) f
       (with-slots ((cmprA cmpr)) Acc
         (with-slots ((cmprb cmpr)) Bcc
           (let ((cylinder (cylinder f)))
              (let ((lf (build-mrph
                         :sorc cylinder :trgt Acc :degr 0
                         :intr #'(lambda (cmbn)
                                   (declare (type cmbn cmbn))
                                   (2cmbn-sbtr cmprA 
                                     (2cmbn-add cmpra (cyln-cmbn-cmbnA2 cmbn) (cmbn-? g (cyln-cmbn-cmbnB cmbn)))
                                     (cmbn-? h (cyln-cmbn-cmbnA1 cmbn))))
                         :strt :cmbn
                         :orgn `(cylinder hmtpeq ,f lf)))
                    (lg (build-mrph
                         :sorc Acc :trgt cylinder :degr 0
                         :intr #'(lambda (cmbn)
                                   (declare (type cmbn cmbn))
                                   (let* ((cmbnA1 (zero-cmbn (1- (cmbn-degr cmbn))))
                                          (cmbnB (zero-cmbn (cmbn-degr cmbn)))
                                          )
                                      (declare (type cmbn cmbnA1 cmbnB ))
                                      (make-cyln-cmbn cmbnA1 cmbnB cmbn)))
                         :strt :cmbn
                         :orgn `(cylinder hmtpeq ,f lg)))
                    (lh (build-mrph
                         :sorc cylinder :trgt cylinder :degr +1
                         :intr #'(lambda (cmbn)
                                   (declare (type cmbn cmbn))
                                   (multiple-value-bind (cmbnA1 cmbnB cmbnA2) 
                                       (dispatch-cyln-cmbn cmbn)
                                      (let* ((cmbnA11 (cmbn-opps (cmbn-? h cmbnA1)))
                                             (cmbnA12 (cmbn-opps (cmbn-? g (cmbn-? k (cmbn-? f cmbnA1)))))
                                             (cmbnA13 (cmbn-? g (cmbn-? f (cmbn-? h cmbnA1))))
                                             (cmbnA14 (cmbn-? g cmbnB))
                                             (cmbnB1 (cmbn-opps (cmbn-? k (cmbn-? k (cmbn-? f cmbnA1)))))
                                             (cmbnB2 (cmbn-? k (cmbn-? f (cmbn-? h cmbnA1))))
                                             (cmbnB3 (cmbn-? k cmbnB))
                                             (cmbnA21 (cmbn-opps (cmbn-? h (cmbn-? h cmbnA1))))
                                             (cmbnA22 (cmbn-opps (cmbn-? h (cmbn-? g (cmbn-? k (cmbn-? f cmbnA1))))))
                                             (cmbnA23 (cmbn-? h (cmbn-? g (cmbn-? f (cmbn-? h cmbnA1)))))
                                             (cmbnA24 (cmbn-? g (cmbn-? k (cmbn-? k (cmbn-? f cmbnA1)))))
                                             (cmbnA25 (cmbn-opps (cmbn-? g (cmbn-? k (cmbn-? f (cmbn-? h cmbnA1))))))
                                             (cmbnA26 (cmbn-? h (cmbn-? g cmbnB)))
                                             (cmbnA27 (cmbn-opps (cmbn-? g (cmbn-? k cmbnB)))))
                                         (declare (type cmbn cmbnA11 cmbnA12 cmbnA13 cmbnA14
                                                    cmbnB1 cmbnB2 cmbnB3 
                                                    cmbnA21 cmbnA22 cmbnA23 cmbnA24 cmbnA25 cmbnA26 cmbnA27))
                                         (make-cyln-cmbn (ncmbn-add cmprA cmbnA11 cmbnA12 cmbnA13 cmbnA14)
                                     (ncmbn-add cmprB cmbnB1 cmbnB2 cmbnB3)
                                     (ncmbn-add cmprA cmbnA21 cmbnA22 cmbnA23 cmbnA24 cmbnA25 cmbnA26 cmbnA27)))))
                                     
                         :strt :cmbn
                         :orgn `(cylinder hmtpeq ,f lh))))
            (declare
                     (type chain-complex cylinder)
                     (type morphism lf lg lh))
            (build-rdct :f lf :g lg :h lh :orgn `(cylinder left reduction ,f)))))))))


;;;
;;; K(Z/m,1): an explicit reduction onto the periodic complex.
;;;
;;; The chains of K(Z/m,1) (simplices = lists of residues 1..m-1) reduce onto
;;; P_m: one generator EM in each degree, d EM_2k = m EM_2k-1, d EM_2k+1 = 0.
;;; f and g are the standard comparison maps between the bar resolution and
;;; the periodic resolution of Z/m, tensored with Z; with c(a,b) = 1 if
;;; a+b >= m, else 0:
;;;   f[a1|...|a2k]   = prod_j c(a2j-1, a2j) EM
;;;   f[a1|...|a2k+1] = a1 prod_j c(a2j, a2j+1) EM
;;;   g(EM_2k)   = sum [i1|1|i2|1|...|ik|1]
;;;   g(EM_2k+1) = sum [1|i1|1|...|ik|1]          (every ij in 1..m-1)
;;; h is computed in the bar resolution B (coefficients in Z[Z/m]):
;;;   h~(x) = s(x - g~f~(x) - h~(dx)),   s(g[b]) = [g|b],
;;; on the basis elements x = [a1|...|an], extended Z/m-linearly, then
;;; tensored with Z.  fg = 1, gf + dh + hd = 1 and hh = fh = hg = 0 were
;;; checked on every simplex for m = 2..6 (degrees <= 4..7) and m = 12
;;; (degrees <= 3).
;;;

(DEFUN CYCLIC-GROUP-ORDER (group)
  ;; m if group is (CYCLICGROUP m), else NIL
  (let ((orgn (orgn group)))
    (and (consp orgn)
         (eq 'cyclic-group (first orgn))
         (fourth orgn))))

(DEFUN ZM-CARRY (m a b)
  (declare (fixnum m a b))
  (if (>= (+ a b) m) 1 0))

(DEFUN ZM-F-VALUE (m bar)
  ;; f~[bar] = sum_{t < value} T^t EM for an odd length, value EM for an even
  ;; one; tensored with Z, f[bar] = value EM.
  (declare (fixnum m) (list bar))
  (if (evenp (length bar))
      (loop for (a b) on bar by #'cddr
            unless (= 1 (zm-carry m a b)) return 0
            finally (return 1))
      (if (loop for (a b) on (rest bar) by #'cddr
                always (= 1 (zm-carry m a b)))
          (first bar)
          0)))

(DEFUN ZM-G-BARS (m n)
  ;; the simplices of g(EM_n), each with the coefficient +1
  (declare (fixnum m n))
  (let ((rslt (list +empty-list+)))
    (dotimes (j (floor n 2))
      (setf rslt (loop for tail in rslt
                       nconc (loop for i from 1 below m collect (list* i 1 tail)))))
    (if (oddp n) (mapcar #'(lambda (bar) (cons 1 bar)) rslt) rslt)))

(DEFUN ZMB-ADD (table g bar c)
  ;; adds c (g . bar) to a combination of the bar resolution, coded as a hash
  ;; table (g . bar) -> coefficient; degenerate simplices are zero
  (declare (hash-table table) (fixnum g c) (list bar))
  (unless (or (zerop c) (member 0 bar))
    (let* ((key (cons g bar))
           (new (+ c (gethash key table 0))))
      (if (zerop new)
          (remhash key table)
          (setf (gethash key table) new)))))

(DEFUN MAKE-ZM-H~ (m)
  ;; bar -> h~[bar], a list of ((g . bar) . coefficient), cached
  (declare (fixnum m))
  (let ((cache (make-hash-table :test 'equal)))
    (labels ((h~ (bar)
               (multiple-value-bind (value found) (gethash bar cache)
                 (if found
                     value
                     (setf (gethash bar cache) (compute bar)))))
             (compute (bar)
               (let ((n (length bar))
                     (z (make-hash-table :test 'equal))
                     (rslt +empty-list+))
                 (when (zerop n)
                   (return-from compute +empty-list+))
                 (zmb-add z 0 bar 1)
                 (let ((count (zm-f-value m bar)))
                   (when (plusp count)
                     (let ((gbars (zm-g-bars m n)))
                       (dotimes (tt (if (evenp n) 1 count))
                         (dolist (b gbars) (zmb-add z tt b -1))))))
                 (flet ((sub-h (g c face)
                          (dolist (term (h~ face))
                            (zmb-add z (mod (+ g (caar term)) m) (cdar term)
                                     (- (* c (cdr term)))))))
                   (sub-h (first bar) 1 (rest bar))
                   (loop for i from 1 below n
                         for k = (mod (+ (nth (1- i) bar) (nth i bar)) m)
                         unless (zerop k)
                           do (sub-h 0 (if (oddp i) -1 1)
                                     (append (subseq bar 0 (1- i)) (list k)
                                             (nthcdr (1+ i) bar))))
                   (sub-h 0 (if (oddp n) -1 1) (butlast bar)))
                 (maphash #'(lambda (key c)
                              (unless (zerop (car key))
                                (push (cons (cons 0 (cons (car key) (cdr key))) c)
                                      rslt)))
                          z)
                 rslt)))
      #'h~)))

(DEFUN ZM-PERIODIC (m)
  (declare (fixnum m))
  (the chain-complex
    (build-chcm
     :cmpr #'(lambda (gnrt1 gnrt2) (declare (ignore gnrt1 gnrt2)) :equal)
     :basis #'(lambda (degr) (if (minusp degr) +empty-list+ (list 'em)))
     :bsgn 'em
     :intr-dffr #'(lambda (degr gnrt)
                    (declare (ignore gnrt))
                    (if (and (plusp degr) (evenp degr))
                        (term-cmbn (1- degr) m 'em)
                        (zero-cmbn (1- degr))))
     :strt :gnrt
     :orgn `(zm-periodic ,m))))

(DEFUN ZM1-RDCT (m)
  (declare (fixnum m))
  (the reduction
    (let* ((k-zm-1 (k-zm-1 m))
           (periodic (zm-periodic m))
           (cmpr (cmpr k-zm-1))
           (h~ (make-zm-h~ m)))
      (build-rdct
       :f (build-mrph
           :sorc k-zm-1 :trgt periodic :degr 0
           :intr #'(lambda (degr bar)
                     (let ((value (zm-f-value m bar)))
                       (if (zerop value)
                           (zero-cmbn degr)
                           (term-cmbn degr value 'em))))
           :strt :gnrt :orgn `(zm1-rdct-f ,m))
       :g (build-mrph
           :sorc periodic :trgt k-zm-1 :degr 0
           :intr #'(lambda (degr gnrt)
                     (declare (ignore gnrt))
                     (make-cmbn
                      :degr degr
                      :list (mapcar #'(lambda (bar) (term 1 bar))
                                    (sort (zm-g-bars m degr)
                                          #'(lambda (b1 b2)
                                              (eq :less (funcall cmpr b1 b2)))))))
           :strt :gnrt :orgn `(zm1-rdct-g ,m))
       :h (build-mrph
           :sorc k-zm-1 :trgt k-zm-1 :degr +1
           :intr #'(lambda (degr bar)
                     (let ((table (make-hash-table :test 'equal))
                           (terms +empty-list+))
                       (dolist (term (funcall h~ bar))
                         (let ((new (+ (cdr term) (gethash (cdar term) table 0))))
                           (setf (gethash (cdar term) table) new)))
                       (maphash #'(lambda (b c)
                                    (unless (zerop c) (push (term c b) terms)))
                                table)
                       (make-cmbn
                        :degr (1+ degr)
                        :list (sort terms #'(lambda (t1 t2)
                                              (eq :less (funcall cmpr (gnrt t1) (gnrt t2))))))))
           :strt :gnrt :orgn `(zm1-rdct-h ,m))
       :orgn `(zm1-rdct ,m)))))


 (DEFMETHOD SEARCH-EFHM (smst (orgn (eql 'k-g-1)))
   (declare (type simplicial-group smst))
   (the equivalence
    (let* ((group (second (orgn smst)))
           (m (cyclic-group-order group)))
      (when m
        ;; Z/m: the explicit reduction onto the periodic complex, above
        (return-from search-efhm
          (build-hmeq :lrdct (trivial-rdct smst) :rrdct (zm1-rdct m)
                      :orgn `(efhm of ,smst))))
     (let* (
           (rsltn1 (bar-rsltn group))
           (rsltn2 (resolution group))
           (f (zgmrph-twi (2rsltn-zgmrph rsltn1 rsltn2)))
           (g (zgmrph-twi (2rsltn-zgmrph rsltn2 rsltn1)))
           (h (zgmrph-twi (2rsltn-hmtpop rsltn1 rsltn2)))
           (k (zgmrph-twi (2rsltn-hmtpop rsltn2 rsltn1)))
           (rrdct (cylinder-rrdct f))
           (lrdct (cylinder-lrdct f g h k)))
       (build-hmeq :lrdct lrdct :rrdct rrdct :orgn `(efhm of ,smst))))))

 
        

;;;
;;; Fundamental classes and Whitehead stages with pi = Z/mZ.
;;;


(DEFUN ZM-FUNDAMENTAL-GMSM (m dmns pi-elm)  ;; pi-elm not "equal" to 0
   (declare (fixnum dmns pi-elm))
   (the gmsm
      (if (= 1 dmns)
         (list pi-elm)
         (let ((bspn (if (= 2 dmns) nil +null-gbar+)))
            (declare (type gmsm bspn))
            (make-gbar :dmns dmns
               :list (cons (absm 0 (ZM-FUNDAMENTAL-GMSM m (1- dmns) pi-elm))
                        (mapcar
                           #'(lambda (k)
                                (declare (fixnum k))
                                (absm (mask k) bspn))
                           (nreverse (<a-b> 0 (- dmns 2))))))))))


(DEFUN ZM-COCYCLE-GBAR (m n dmns cocycle)
  ;; cocycle \in Z^n(\Delta^{dmns}, \pi) with \pi = Z/mZ
  (declare
    (fixnum m n dmns)
    (list cocycle))
  (the absm
    (progn
      (mapc
        #'(lambda (cons)
	    (declare (cons cons))
            (setf (cdr cons)
                  (mod (cdr cons) m)))
       cocycle)
      (cond ((= n 1)
	     (g-bar-absm 0 (nreverse (mapcar #'cdr cocycle))))
	    ((= n dmns)
	     (let ((value (cdr (first cocycle))))
	       (declare (fixnum value))
	       (if (zerop value)
		   (absm (mask dmns) +null-gbar+)
		 (absm 0 (ZM-FUNDAMENTAL-GMSM m dmns value)))))
	    (t
	     (let ((cocycle1 +empty-list+)
		   (cocycle2 +empty-list+))
	       (declare (list cocycle1 cocycle2))
	       (dolist (cons cocycle)
		 (declare (cons cons))
		 (if (evenp (car cons))
		     (push (cons (ash (car cons) -1) (cdr cons))
			   cocycle1)
		   (push (cons (ash (car cons) -1) (cdr cons))
			 cocycle2)))
	       (setf cocycle1 (nreverse cocycle1)
		     cocycle2 (nreverse cocycle2))
	       (mapc
		#'(lambda (cons)
		    (declare (cons cons))
		    (when (evenp (car cons))
			  (setf (cdr cons)
				(mod (- (cdr cons)
					(cdr (assoc (1+ (car cons)) cocycle1)))
				     m))))
		cocycle2)
	       (let ((head-absm (ZM-COCYCLE-GBAR m (1- n) (1- dmns) cocycle2))
		     (tail-absm (ZM-COCYCLE-GBAR m n (1- dmns) cocycle1)))
		 (declare (type absm head-absm tail-absm))
		 (normalize-gbar
		  (cons dmns
			(cons head-absm
			      (rest (unnormalize-gbar tail-absm
						      (if (= n 2) () +null-gbar+)))))))))))))


(DEFUN ZM-COCYCLE-GBAR-HEAD (m n dmns cocycle)
  ;; cocycle \in Z^n(\Delta^{dmns}, \pi) with \pi = Z/mZ
  (declare
    (fixnum n dmns)
    (list cocycle))
  (the absm
    (progn
      (mapc
        #'(lambda (cons)
	    (declare (cons cons))
            (setf (cdr cons)
                  (mod (cdr cons) m)))
       cocycle)
      (cond ((= n 1)
	     (error "In ZM-COCYCLE-GBAR-HEAD, this point should not have been reached."))
		 ; (zp-bar-absm (nreverse (mapcar #'cdr cocycle))))
	    ((= n dmns)
	     (let ((value (cdr (first cocycle))))
	       (declare (fixnum value))
	       (if (zerop value)
		   (if (= n 2)
		       (absm 1 +empty-list+)
		     (absm (mask (1- dmns)) +null-gbar+))
		 (absm 0 (ZM-FUNDAMENTAL-GMSM m (1- dmns) value)))))
	    (t
	     (let ((cocycle1 +empty-list+)
		   (cocycle2 +empty-list+))
	       (declare (list cocycle1 cocycle2))
	       (dolist (cons cocycle)
		 (declare (cons cons))
		 (if (evenp (car cons))
		     (push (cons (ash (car cons) -1) (cdr cons))
			   cocycle1)
		   (push (cons (ash (car cons) -1) (cdr cons))
			 cocycle2)))
	       (setf cocycle1 (nreverse cocycle1)
		     cocycle2 (nreverse cocycle2))
	       (mapc
		#'(lambda (cons)
		    (declare (cons cons))
		    (when (evenp (car cons))
			  (setf (cdr cons)
				(mod (- (cdr cons)
					(cdr (assoc (1+ (car cons)) cocycle1)))
				     m))))
		cocycle2)
	       (ZM-COCYCLE-GBAR m (1- n) (1- dmns) cocycle2)))))))


(DEFUN ZM-WHITEHEAD-SINTR (m smst n chml-clss
				&aux (face (face smst))
				     (k-zm-n-1 (k-zm m (1- n)))
				     (idnt (bspn k-zm-n-1)))
   (declare
      (type simplicial-set smst)
      (fixnum n)
      (type morphism chml-clss)
      (type face face)
      (type ab-simplicial-group k-zm-n-1)
      (type gmsm idnt))
   (flet ((rslt (dmns gmsm)
	    (declare
	      (fixnum dmns)
	      (type gmsm gmsm))
	    (if (< dmns n)
	        (absm (mask (1- dmns)) idnt)
	      (ZM-COCYCLE-GBAR-HEAD m n dmns
		(gmsm-cocycle face n dmns gmsm chml-clss)))))
     (the sintr #'rslt)))

(DEFUN ZM-WHITEHEAD (m smst chml-clss &aux (n (- (degr chml-clss))))
   (declare
      (type simplicial-set smst)
      (fixnum m n)
      (type morphism chml-clss))
   (development-check-hook chml-clss :class smst m)
   (the fibration
      (build-smmr
         :sorc smst :trgt (k-zm m (1- n)) :degr -1
         :sintr (ZM-WHITEHEAD-SINTR m smst n chml-clss)
         :orgn `(zm-whitehead ,m ,smst ,chml-clss))))
