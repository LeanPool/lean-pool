/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.DeligneDrinfeld.Foundations

/-!
# Scalar-independent infinitesimal braid relations and first-order lifts

Extracted from the rational and real copies in openai/math (commit 25d68c0, Apache-2.0).
-/

@[expose] public section

noncomputable section

namespace DeligneDrinfeld

namespace BraidSix
variable {M : Type*} [LieRing M]

/-- The sum of the six chord values in a four-strand presentation. -/
def total (a b c d e f : M) : M := a+b+c+d+e+f

/-- The symmetric chord matrix with zero diagonal assembled from the six edge values. -/
def matrix (a b c d e f : M) : Fin 4 → Fin 4 → M :=
  ![![0,a,d,f],![a,0,b,e],![d,b,0,c],![f,e,c,0]]

/-- The centrality, disjointness, and three-strand conditions on a six-chord presentation. -/
structure Relations (a b c d e f : M) : Prop where
  central : ∀ u∈({a,b,c,d,e,f}:Set M),⁅u,total a b c d e f⁆=0
  ac : ⁅a,c⁆=0
  de : ⁅d,e⁆=0
  aK : ⁅a,a+b+d⁆=0
  bK : ⁅b,a+b+d⁆=0
  bL : ⁅b,b+c+e⁆=0
  cL : ⁅c,b+c+e⁆=0

variable {a b c d e f : M}

theorem bf (h : Relations a b c d e f) : ⁅b,f⁆=0 := by
  calc
    _=⁅b,total a b c d e f⁆-⁅b,a+b+d⁆-⁅b,b+c+e⁆ := by
      simp only [total,lie_add,lie_self]
      abel
    _=0 := by rw [h.central b (by simp),h.bK,h.bL]; abel

theorem dK (h : Relations a b c d e f) : ⁅d,a+b+d⁆=0 := by
  have hh := lie_self (a+b+d)
  rw [add_lie,add_lie,h.aK,h.bK] at hh
  simpa only [zero_add] using hh

theorem eL (h : Relations a b c d e f) : ⁅e,b+c+e⁆=0 := by
  have hh := lie_self (b+c+e)
  rw [add_lie,add_lie,h.bL,h.cL] at hh
  simpa only [zero_add] using hh

theorem aM (h : Relations a b c d e f) : ⁅a,a+e+f⁆=0 := by
  calc
    _=⁅a,total a b c d e f⁆-⁅a,a+b+d⁆-⁅a,c⁆ := by
      simp only [total,lie_add,lie_self]; abel
    _=0 := by rw [h.central a (by simp),h.aK,h.ac]; abel

theorem eM (h : Relations a b c d e f) : ⁅e,a+e+f⁆=0 := by
  calc
    _=⁅e,total a b c d e f⁆-⁅e,b+c+e⁆+⁅d,e⁆ := by
      simp only [total,lie_add,lie_self]
      rw [←lie_skew d e]
      abel
    _=0 := by rw [h.central e (by simp),eL h,h.de]; abel

theorem fM (h : Relations a b c d e f) : ⁅f,a+e+f⁆=0 := by
  have hh := lie_self (a+e+f)
  rw [add_lie,add_lie,aM h,eM h] at hh
  simpa only [zero_add] using hh

theorem dP (h : Relations a b c d e f) : ⁅d,d+c+f⁆=0 := by
  calc
    _=⁅d,total a b c d e f⁆-⁅d,a+b+d⁆-⁅d,e⁆ := by
      simp only [total,lie_add,lie_self]; abel
    _=0 := by rw [h.central d (by simp),dK h,h.de]; abel

theorem cP (h : Relations a b c d e f) : ⁅c,d+c+f⁆=0 := by
  calc
    _=⁅c,total a b c d e f⁆-⁅c,b+c+e⁆+⁅a,c⁆ := by
      simp only [total,lie_add,lie_self]
      rw [←lie_skew a c]
      abel
    _=0 := by rw [h.central c (by simp),h.cL,h.ac]; abel

theorem fP (h : Relations a b c d e f) : ⁅f,d+c+f⁆=0 := by
  have hh := lie_self (d+c+f)
  rw [add_lie,add_lie,dP h,cP h] at hh
  simpa only [zero_add] using hh

theorem matrix_self (i : Fin 4) : matrix a b c d e f i i=0 := by
  fin_cases i <;> rfl

theorem matrix_symm (i j : Fin 4) : matrix a b c d e f i j=matrix a b c d e f j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem matrix_disjoint_0 (h : Relations a b c d e f) (j k l : Fin 4)
    (hik : (0 : Fin 4) ≠ k) (hil : (0 : Fin 4) ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅matrix a b c d e f 0 j,matrix a b c d e f k l⁆=0 := by
  have hac := h.ac
  have hde := h.de
  have hbf := bf h
  have hca := commute_symm h.ac
  have hed := commute_symm h.de
  have hfb := commute_symm (bf h)
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [matrix]

theorem matrix_disjoint_1 (h : Relations a b c d e f) (j k l : Fin 4)
    (hik : (1 : Fin 4) ≠ k) (hil : (1 : Fin 4) ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅matrix a b c d e f 1 j,matrix a b c d e f k l⁆=0 := by
  have hac := h.ac
  have hde := h.de
  have hbf := bf h
  have hca := commute_symm h.ac
  have hed := commute_symm h.de
  have hfb := commute_symm (bf h)
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [matrix]

theorem matrix_disjoint_2 (h : Relations a b c d e f) (j k l : Fin 4)
    (hik : (2 : Fin 4) ≠ k) (hil : (2 : Fin 4) ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅matrix a b c d e f 2 j,matrix a b c d e f k l⁆=0 := by
  have hac := h.ac
  have hde := h.de
  have hbf := bf h
  have hca := commute_symm h.ac
  have hed := commute_symm h.de
  have hfb := commute_symm (bf h)
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [matrix]

theorem matrix_disjoint_3 (h : Relations a b c d e f) (j k l : Fin 4)
    (hik : (3 : Fin 4) ≠ k) (hil : (3 : Fin 4) ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅matrix a b c d e f 3 j,matrix a b c d e f k l⁆=0 := by
  have hac := h.ac
  have hde := h.de
  have hbf := bf h
  have hca := commute_symm h.ac
  have hed := commute_symm h.de
  have hfb := commute_symm (bf h)
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [matrix]

theorem matrix_disjoint (h : Relations a b c d e f) (i j k l : Fin 4)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅matrix a b c d e f i j,matrix a b c d e f k l⁆=0 := by
  fin_cases i
  · exact matrix_disjoint_0 h j k l hik hil hjk hjl
  · exact matrix_disjoint_1 h j k l hik hil hjk hjl
  · exact matrix_disjoint_2 h j k l hik hil hjk hjl
  · exact matrix_disjoint_3 h j k l hik hil hjk hjl

theorem matrix_three_0 (h : Relations a b c d e f) (j k : Fin 4)
    (hij : (0 : Fin 4) ≠ j) (hik : (0 : Fin 4) ≠ k) (hjk : j ≠ k) :
    ⁅matrix a b c d e f 0 j,matrix a b c d e f 0 k+matrix a b c d e f j k⁆=0 := by
  have ha : ⁅a,b+d⁆=0 := by simpa only [lie_add,lie_self,zero_add] using h.aK
  have hb : ⁅b,a+d⁆=0 := by simpa only [lie_add,lie_self,add_zero] using h.bK
  have hd : ⁅d,a+b⁆=0 := by simpa only [lie_add,lie_self,add_zero] using dK h
  have hb' : ⁅b,c+e⁆=0 := by simpa only [lie_add,lie_self,zero_add] using h.bL
  have hc : ⁅c,b+e⁆=0 := by simpa only [lie_add,lie_self,add_zero] using h.cL
  have he : ⁅e,b+c⁆=0 := by simpa only [lie_add,lie_self,add_zero] using eL h
  have ha' : ⁅a,e+f⁆=0 := by simpa only [lie_add,lie_self,zero_add] using aM h
  have he' : ⁅e,a+f⁆=0 := by simpa only [lie_add,lie_self,add_zero] using eM h
  have hf : ⁅f,a+e⁆=0 := by simpa only [lie_add,lie_self,add_zero] using fM h
  have hd' : ⁅d,c+f⁆=0 := by simpa only [lie_add,lie_self,zero_add] using dP h
  have hc' : ⁅c,d+f⁆=0 := by simpa only [lie_add,lie_self,add_zero] using cP h
  have hf' : ⁅f,d+c⁆=0 := by simpa only [lie_add,lie_self,add_zero] using fP h
  fin_cases j <;> fin_cases k <;>
    simp_all [matrix,add_comm]

theorem matrix_three_1 (h : Relations a b c d e f) (j k : Fin 4)
    (hij : (1 : Fin 4) ≠ j) (hik : (1 : Fin 4) ≠ k) (hjk : j ≠ k) :
    ⁅matrix a b c d e f 1 j,matrix a b c d e f 1 k+matrix a b c d e f j k⁆=0 := by
  have ha : ⁅a,b+d⁆=0 := by simpa only [lie_add,lie_self,zero_add] using h.aK
  have hb : ⁅b,a+d⁆=0 := by simpa only [lie_add,lie_self,add_zero] using h.bK
  have hd : ⁅d,a+b⁆=0 := by simpa only [lie_add,lie_self,add_zero] using dK h
  have hb' : ⁅b,c+e⁆=0 := by simpa only [lie_add,lie_self,zero_add] using h.bL
  have hc : ⁅c,b+e⁆=0 := by simpa only [lie_add,lie_self,add_zero] using h.cL
  have he : ⁅e,b+c⁆=0 := by simpa only [lie_add,lie_self,add_zero] using eL h
  have ha' : ⁅a,e+f⁆=0 := by simpa only [lie_add,lie_self,zero_add] using aM h
  have he' : ⁅e,a+f⁆=0 := by simpa only [lie_add,lie_self,add_zero] using eM h
  have hf : ⁅f,a+e⁆=0 := by simpa only [lie_add,lie_self,add_zero] using fM h
  have hd' : ⁅d,c+f⁆=0 := by simpa only [lie_add,lie_self,zero_add] using dP h
  have hc' : ⁅c,d+f⁆=0 := by simpa only [lie_add,lie_self,add_zero] using cP h
  have hf' : ⁅f,d+c⁆=0 := by simpa only [lie_add,lie_self,add_zero] using fP h
  fin_cases j <;> fin_cases k <;>
    simp_all [matrix,add_comm]

theorem matrix_three_2 (h : Relations a b c d e f) (j k : Fin 4)
    (hij : (2 : Fin 4) ≠ j) (hik : (2 : Fin 4) ≠ k) (hjk : j ≠ k) :
    ⁅matrix a b c d e f 2 j,matrix a b c d e f 2 k+matrix a b c d e f j k⁆=0 := by
  have ha : ⁅a,b+d⁆=0 := by simpa only [lie_add,lie_self,zero_add] using h.aK
  have hb : ⁅b,a+d⁆=0 := by simpa only [lie_add,lie_self,add_zero] using h.bK
  have hd : ⁅d,a+b⁆=0 := by simpa only [lie_add,lie_self,add_zero] using dK h
  have hb' : ⁅b,c+e⁆=0 := by simpa only [lie_add,lie_self,zero_add] using h.bL
  have hc : ⁅c,b+e⁆=0 := by simpa only [lie_add,lie_self,add_zero] using h.cL
  have he : ⁅e,b+c⁆=0 := by simpa only [lie_add,lie_self,add_zero] using eL h
  have ha' : ⁅a,e+f⁆=0 := by simpa only [lie_add,lie_self,zero_add] using aM h
  have he' : ⁅e,a+f⁆=0 := by simpa only [lie_add,lie_self,add_zero] using eM h
  have hf : ⁅f,a+e⁆=0 := by simpa only [lie_add,lie_self,add_zero] using fM h
  have hd' : ⁅d,c+f⁆=0 := by simpa only [lie_add,lie_self,zero_add] using dP h
  have hc' : ⁅c,d+f⁆=0 := by simpa only [lie_add,lie_self,add_zero] using cP h
  have hf' : ⁅f,d+c⁆=0 := by simpa only [lie_add,lie_self,add_zero] using fP h
  fin_cases j <;> fin_cases k <;>
    simp_all [matrix,add_comm]

theorem matrix_three_3 (h : Relations a b c d e f) (j k : Fin 4)
    (hij : (3 : Fin 4) ≠ j) (hik : (3 : Fin 4) ≠ k) (hjk : j ≠ k) :
    ⁅matrix a b c d e f 3 j,matrix a b c d e f 3 k+matrix a b c d e f j k⁆=0 := by
  have ha : ⁅a,b+d⁆=0 := by simpa only [lie_add,lie_self,zero_add] using h.aK
  have hb : ⁅b,a+d⁆=0 := by simpa only [lie_add,lie_self,add_zero] using h.bK
  have hd : ⁅d,a+b⁆=0 := by simpa only [lie_add,lie_self,add_zero] using dK h
  have hb' : ⁅b,c+e⁆=0 := by simpa only [lie_add,lie_self,zero_add] using h.bL
  have hc : ⁅c,b+e⁆=0 := by simpa only [lie_add,lie_self,add_zero] using h.cL
  have he : ⁅e,b+c⁆=0 := by simpa only [lie_add,lie_self,add_zero] using eL h
  have ha' : ⁅a,e+f⁆=0 := by simpa only [lie_add,lie_self,zero_add] using aM h
  have he' : ⁅e,a+f⁆=0 := by simpa only [lie_add,lie_self,add_zero] using eM h
  have hf : ⁅f,a+e⁆=0 := by simpa only [lie_add,lie_self,add_zero] using fM h
  have hd' : ⁅d,c+f⁆=0 := by simpa only [lie_add,lie_self,zero_add] using dP h
  have hc' : ⁅c,d+f⁆=0 := by simpa only [lie_add,lie_self,add_zero] using cP h
  have hf' : ⁅f,d+c⁆=0 := by simpa only [lie_add,lie_self,add_zero] using fP h
  fin_cases j <;> fin_cases k <;>
    simp_all [matrix,add_comm]

theorem matrix_three (h : Relations a b c d e f) (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⁅matrix a b c d e f i j,matrix a b c d e f i k+matrix a b c d e f j k⁆=0 := by
  fin_cases i
  · exact matrix_three_0 h j k hij hik hjk
  · exact matrix_three_1 h j k hij hik hjk
  · exact matrix_three_2 h j k hij hik hjk
  · exact matrix_three_3 h j k hij hik hjk

end BraidSix

namespace TangentBraid
open FreeDerivations BraidSix
variable {R M : Type*} [CommRing R] [LieRing M] [LieAlgebra R M]

/-- The relations on the original and auxiliary evaluations needed to construct an infinitesimal
braid action.
-/
structure Data (a b c d e f A B C D E H I J P Q : M) : Prop where
  base : BraidSix.Relations a b c d e f
  central : ∀ u : M,⁅total a b c d e f,u⁆=0
  aD : ⁅a,D⁆=0
  bB : ⁅b,B⁆=0
  cE : ⁅c,E⁆=0
  KA : ⁅a+b+d,A⁆=0
  LC : ⁅b+c+e,C⁆=0
  special_d : ⁅b,A⁆+⁅d,A+H⁆=0
  special_e : ⁅c,C⁆+⁅e,C+I⁆=0
  cyclic : C+I=J
  pentagon : D+E=A+B+C
  permuted : P+Q= -H+B+J
  dP : ⁅d,P⁆=0
  eQ : ⁅e,Q⁆=0

variable {a b c d e f A B C D E H I J P Q : M}

theorem crossing {a b h k p q : M} (hab : ⁅a, b⁆ = 0)
    (hk : k - h = p + q) (hap : ⁅a, p⁆ = 0) (hbq : ⁅b, q⁆ = 0) :
    ⁅⁅a,h⁆,b⁆+⁅a,⁅b,k⁆⁆=0 := by
  calc
    _=⁅a,⁅b,k-h⁆⁆ := by
      rw [lie_sub,lie_sub,leibniz_lie a b h,hab,zero_lie,zero_add,←lie_skew b ⁅a,h⁆]
      abel
    _=0 := by
      rw [hk,lie_add,lie_add,hbq,lie_zero,add_zero,leibniz_lie,hab,hap,zero_lie,lie_zero,add_zero]

theorem inner_pair {a b h : M} (hab : ⁅a, b⁆ = 0) :
    ⁅⁅a,h⁆,b⁆+⁅a,⁅b,h⁆⁆=0 := by
  rw [leibniz_lie a b h,hab,zero_lie,zero_add,←lie_skew b ⁅a,h⁆]
  abel

theorem commute_lie {a b h : M} (ha : ⁅a, h⁆ = 0) (hb : ⁅b, h⁆ = 0) : ⁅⁅a,b⁆,h⁆=0 := by
  rw [lie_lie,ha,hb,lie_zero,lie_zero,sub_self]

/-- The zero velocity of the first edge generator. -/
def va : M := 0
/-- The commutator giving the velocity of the second edge generator. -/
def vb (b A : M) : M := ⁅b,A⁆
/-- The commutator giving the velocity of the third edge generator. -/
def vc (c D : M) : M := ⁅c,D⁆
/-- The opposite of the second edge velocity, giving the fourth edge velocity. -/
def vd (b A : M) : M := -⁅b,A⁆
/-- The difference of two commutators giving the fifth edge velocity. -/
def ve (b e A D E : M) : M := ⁅b+e,D+E⁆-⁅b,A⁆
/-- The negative sum of the third and fifth edge velocities, giving the sixth edge velocity. -/
def vf (b c e A D E : M) : M := -vc c D-ve b e A D E

theorem vd_tangent (h : Data a b c d e f A B C D E H I J P Q) : vd b A=⁅d,A+H⁆ := by
  exact neg_eq_of_add_eq_zero_right h.special_d

theorem bC (h : Data a b c d e f A B C D E H I J P Q) : ⁅b,C⁆=⁅e,I⁆ := by
  apply sub_eq_zero.mp
  calc
    _=⁅b+c+e,C⁆-(⁅c,C⁆+⁅e,C+I⁆) := by simp only [add_lie,lie_add]; abel
    _=0 := by rw [h.LC,h.special_e,sub_self]

theorem ve_tangent (h : Data a b c d e f A B C D E H I J P Q) :
    ve b e A D E=⁅e,A+B+C+I⁆ := by
  rw [ve,h.pentagon]
  simp only [add_lie,lie_add]
  rw [h.bB,bC h]
  abel

theorem gauge_difference (h : Data a b c d e f A B C D E H I J P Q) :
    (A+B+C+I)-(A+H)=P+Q := by
  rw [h.permuted,←h.cyclic]
  abel

theorem crossing_de (h : Data a b c d e f A B C D E H I J P Q) :
    ⁅vd b A,e⁆+⁅d,ve b e A D E⁆=0 := by
  rw [vd_tangent h,ve_tangent h]
  exact crossing h.base.de (gauge_difference h) h.dP h.eQ

theorem velocity_K : (0:M)+vb b A+vd b A=0 := by simp only [vb,vd,zero_add,add_neg_cancel]
theorem velocity_L (h : Data a b c d e f A B C D E H I J P Q) :
    vb b A+vc c D+ve b e A D E=⁅b+c+e,A+B⁆ := by
  calc
    _=⁅b+c+e,D+E⁆ := by simp only [vb,vc,ve,add_lie,lie_add,h.cE]; abel
    _=⁅b+c+e,A+B⁆ := by rw [h.pentagon,lie_add,h.LC,add_zero]

theorem velocity_b (h : Data a b c d e f A B C D E H I J P Q) :
    vb b A=⁅b,A+B⁆ := by simp only [vb,lie_add,h.bB,add_zero]
theorem velocity_c (h : Data a b c d e f A B C D E H I J P Q) :
    vc c D=⁅c,A+B⁆+⁅c,C⁆ := by
  have hh := congrArg (fun u => ⁅c,u⁆) h.pentagon
  simpa only [vc,lie_add,h.cE,add_zero] using hh

theorem velocity_total :
    total (0:M) (vb b A) (vc c D) (vd b A) (ve b e A D E) (vf b c e A D E)=0 := by
  simp only [total,vb,vc,vd,vf]
  abel

/-- The tangent jet of the first edge, whose velocity is zero. -/
def ja (a : M) : Jet R M := ⟨a,0⟩
/-- The tangent jet of the second edge with its prescribed commutator velocity. -/
def jb (b A : M) : Jet R M := ⟨b,vb b A⟩
/-- The tangent jet of the third edge with its prescribed commutator velocity. -/
def jc (c D : M) : Jet R M := ⟨c,vc c D⟩
/-- The tangent jet of the fourth edge with the negative of the second edge velocity. -/
def jd (d b A : M) : Jet R M := ⟨d,vd b A⟩
/-- The tangent jet of the fifth edge with the prescribed difference of commutators. -/
def je (e b A D E : M) : Jet R M := ⟨e,ve b e A D E⟩
/-- The tangent jet of the sixth edge with the balancing velocity. -/
def jf (f b c e A D E : M) : Jet R M := ⟨f,vf b c e A D E⟩

theorem relations (h : Data a b c d e f A B C D E H I J P Q) :
    BraidSix.Relations (ja (R:=R) a) (jb b A) (jc c D) (jd d b A)
      (je e b A D E) (jf f b c e A D E) := by
  constructor
  · intro u _
    apply Jet.ext
    · change ⁅u.base,total a b c d e f⁆=0
      exact commute_symm (h.central u.base)
    · change ⁅u.velocity,total a b c d e f⁆+⁅u.base,
        total 0 (vb b A) (vc c D) (vd b A) (ve b e A D E) (vf b c e A D E)⁆=0
      rw [velocity_total,lie_zero,add_zero]
      exact commute_symm (h.central u.velocity)
  · apply Jet.ext
    · exact h.base.ac
    · change ⁅(0:M),c⁆+⁅a,⁅c,D⁆⁆=0
      rw [zero_lie,zero_add,leibniz_lie,h.base.ac,h.aD,zero_lie,lie_zero,add_zero]
  · apply Jet.ext
    · exact h.base.de
    · exact crossing_de h
  · apply Jet.ext
    · exact h.base.aK
    · change ⁅(0:M),a+b+d⁆+⁅a,(0:M)+vb b A+vd b A⁆=0
      rw [velocity_K,zero_lie,lie_zero,add_zero]
  · apply Jet.ext
    · exact h.base.bK
    · change ⁅⁅b,A⁆,a+b+d⁆+⁅b,(0:M)+vb b A+vd b A⁆=0
      rw [velocity_K,lie_zero,add_zero]
      exact commute_lie h.base.bK (commute_symm h.KA)
  · apply Jet.ext
    · exact h.base.bL
    · change ⁅vb b A,b+c+e⁆+⁅b,vb b A+vc c D+ve b e A D E⁆=0
      rw [velocity_L h,velocity_b h]
      exact inner_pair h.base.bL
  · apply Jet.ext
    · exact h.base.cL
    · change ⁅vc c D,b+c+e⁆+⁅c,vb b A+vc c D+ve b e A D E⁆=0
      rw [velocity_L h,velocity_c h,add_lie]
      have hz := commute_lie h.base.cL (commute_symm h.LC)
      rw [hz,add_zero]
      exact inner_pair h.base.cL

end TangentBraid

end DeligneDrinfeld

namespace DeligneDrinfeld.ScalarBraid

open BraidSix

variable {R : Type*} [CommRing R]

local notation "Free" => FreeLieAlgebra R Bool
local notation "Four" => ScalarBraid.T4 R
local notation "t" => ScalarBraid.t (R := R)
local notation "chord" => ScalarBraid.chord (R := R)
local notation "eval" => BaseChangeEquations.eval (R := R)
local notation "weight" => ScalarWeight.weightPiece (R := R) (fun _ : Bool => 1)

namespace T4Basic

/-- The edge generator joining strands zero and one. -/
abbrev a : Four := t 0 1
/-- The edge generator joining strands one and two. -/
abbrev b : Four := t 1 2
/-- The edge generator joining strands two and three. -/
abbrev c : Four := t 2 3
/-- The edge generator joining strands zero and two. -/
abbrev d : Four := t 0 2
/-- The edge generator joining strands one and three. -/
abbrev e : Four := t 1 3
/-- The edge generator joining strands zero and three. -/
abbrev f : Four := t 0 3

local notation "a" => a (R := R)
local notation "b" => b (R := R)
local notation "c" => c (R := R)
local notation "d" => d (R := R)
local notation "e" => e (R := R)
local notation "f" => f (R := R)

theorem induction {P : Four → Prop} (hz : P 0) (ht : ∀ i j, P (t i j))
    (ha : ∀ p q, P p → P q → P (p + q)) (hs : ∀ (r : R) p, P p → P (r • p))
    (hl : ∀ p q, P p → P q → P ⁅p, q⁆) (p : Four) : P p := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
    induction p using freeLie_induction with
    | h0 => exact hz
    | hg ij =>
      have hh : (FreeLieAlgebra.of R ij : BraidFree R)=chord ij.val.1 ij.val.2 := by
        simp only [ScalarBraid.chord,dite_eq_left ij.property]
      rw [hh]
      exact ht _ _
    | ha p q hp hq => exact ha _ _ hp hq
    | hs r p hp => exact hs r _ hp
    | hl p q hp hq => exact hl _ _ hp hq

theorem hom_ext {M : Type*} [LieRing M] [LieAlgebra R M] {F G : Four →ₗ⁅R⁆ M}
    (h : ∀ i j, F (t i j) = G (t i j)) : F=G := by
  apply LieHom.ext
  intro p
  induction p using induction with
  | hz => simp
  | ht i j => exact h i j
  | ha p q hp hq => simp only [map_add,hp,hq]
  | hs r p hp => simp only [map_smul,hp]
  | hl p q hp hq => simp only [LieHom.map_lie,hp,hq]

theorem matrix_t (i j : Fin 4) : matrix a b c d e f i j=t i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem central_a : ⁅a,total a b c d e f⁆=0 := by
  have h₁ := t_three (R := R) 0 1 2 (by decide) (by decide) (by decide)
  have h₂ := t_three (R := R) 0 1 3 (by decide) (by decide) (by decide)
  have h₃ :=
    t_disjoint (R := R) 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  calc
    _=⁅t 0 1,t 0 2+t 1 2⁆+⁅t 0 1,t 0 3+t 1 3⁆+⁅t 0 1,t 2 3⁆ := by
      simp only [T4Basic.a,T4Basic.b,T4Basic.c,T4Basic.d,T4Basic.e,T4Basic.f,
        total,lie_add,lie_self]
      abel
    _=0 := by rw [h₁,h₂,h₃]; simp

theorem central_b : ⁅b,total a b c d e f⁆=0 := by
  have h₁ := t_three (R := R) 1 2 0 (by decide) (by decide) (by decide)
  have h₂ := t_three (R := R) 1 2 3 (by decide) (by decide) (by decide)
  have h₃ :=
    t_disjoint (R := R) 1 2 0 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  calc
    _=⁅t 1 2,t 1 0+t 2 0⁆+⁅t 1 2,t 1 3+t 2 3⁆+⁅t 1 2,t 0 3⁆ := by
      simp only [T4Basic.a,T4Basic.b,T4Basic.c,T4Basic.d,T4Basic.e,T4Basic.f,
        total,lie_add,lie_self,t_comm (R := R) 1 0,t_comm (R := R) 2 0]
      abel
    _=0 := by rw [h₁,h₂,h₃]; simp

theorem central_c : ⁅c,total a b c d e f⁆=0 := by
  have h₁ := t_three (R := R) 2 3 0 (by decide) (by decide) (by decide)
  have h₂ := t_three (R := R) 2 3 1 (by decide) (by decide) (by decide)
  have h₃ :=
    t_disjoint (R := R) 2 3 0 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  calc
    _=⁅t 2 3,t 2 0+t 3 0⁆+⁅t 2 3,t 2 1+t 3 1⁆+⁅t 2 3,t 0 1⁆ := by
      simp only [T4Basic.a,T4Basic.b,T4Basic.c,T4Basic.d,T4Basic.e,T4Basic.f,
        total,lie_add,lie_self,t_comm (R := R) 2 0,t_comm (R := R) 2 1,
        t_comm (R := R) 3 0,t_comm (R := R) 3 1]
      abel
    _=0 := by rw [h₁,h₂,h₃]; simp

theorem central_d : ⁅d,total a b c d e f⁆=0 := by
  have h₁ := t_three (R := R) 0 2 1 (by decide) (by decide) (by decide)
  have h₂ := t_three (R := R) 0 2 3 (by decide) (by decide) (by decide)
  have h₃ :=
    t_disjoint (R := R) 0 2 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  calc
    _=⁅t 0 2,t 0 1+t 2 1⁆+⁅t 0 2,t 0 3+t 2 3⁆+⁅t 0 2,t 1 3⁆ := by
      simp only [T4Basic.a,T4Basic.b,T4Basic.c,T4Basic.d,T4Basic.e,T4Basic.f,
        total,lie_add,lie_self,t_comm (R := R) 2 1]
      abel
    _=0 := by rw [h₁,h₂,h₃]; simp

theorem central_e : ⁅e,total a b c d e f⁆=0 := by
  have h₁ := t_three (R := R) 1 3 0 (by decide) (by decide) (by decide)
  have h₂ := t_three (R := R) 1 3 2 (by decide) (by decide) (by decide)
  have h₃ :=
    t_disjoint (R := R) 1 3 0 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  calc
    _=⁅t 1 3,t 1 0+t 3 0⁆+⁅t 1 3,t 1 2+t 3 2⁆+⁅t 1 3,t 0 2⁆ := by
      simp only [T4Basic.a,T4Basic.b,T4Basic.c,T4Basic.d,T4Basic.e,T4Basic.f,
        total,lie_add,lie_self,t_comm (R := R) 1 0,
        t_comm (R := R) 3 0,t_comm (R := R) 3 2]
      abel
    _=0 := by rw [h₁,h₂,h₃]; simp

theorem central_f : ⁅f,total a b c d e f⁆=0 := by
  have h₁ := t_three (R := R) 0 3 1 (by decide) (by decide) (by decide)
  have h₂ := t_three (R := R) 0 3 2 (by decide) (by decide) (by decide)
  have h₃ :=
    t_disjoint (R := R) 0 3 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  calc
    _=⁅t 0 3,t 0 1+t 3 1⁆+⁅t 0 3,t 0 2+t 3 2⁆+⁅t 0 3,t 1 2⁆ := by
      simp only [T4Basic.a,T4Basic.b,T4Basic.c,T4Basic.d,T4Basic.e,T4Basic.f,
        total,lie_add,lie_self,t_comm (R := R) 3 1,t_comm (R := R) 3 2]
      abel
    _=0 := by rw [h₁,h₂,h₃]; simp

theorem central (p : Four) : ⁅total a b c d e f,p⁆=0 := by
  induction p using induction with
  | hz => exact lie_zero _
  | ht i j =>
    rw [←matrix_t i j]
    have ha := commute_symm (central_a (R := R))
    have hb := commute_symm (central_b (R := R))
    have hc := commute_symm (central_c (R := R))
    have hd := commute_symm (central_d (R := R))
    have he := commute_symm (central_e (R := R))
    have hf := commute_symm (central_f (R := R))
    fin_cases i <;> fin_cases j <;> simp_all [matrix]
  | ha p q hp hq => rw [lie_add,hp,hq,add_zero]
  | hs r p hp => rw [lie_smul,hp,smul_zero]
  | hl p q hp hq => rw [leibniz_lie,hp,hq,zero_lie,lie_zero,add_zero]

theorem relations : Relations a b c d e f := by
  constructor
  · intro u _; exact commute_symm (central u)
  · exact t_disjoint (R := R) 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact t_disjoint (R := R) 0 2 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · have h := t_three (R := R) 0 1 2 (by decide) (by decide) (by decide)
    change ⁅t 0 1,t 0 1+t 1 2+t 0 2⁆=0
    simp only [lie_add,lie_self] at h ⊢
    rw [add_comm] at h
    simpa only [zero_add] using h
  · have h := t_three (R := R) 1 2 0 (by decide) (by decide) (by decide)
    simpa only [T4Basic.a,T4Basic.b,T4Basic.d,lie_add,lie_self,add_zero,
      t_comm (R := R) 1 0,t_comm (R := R) 2 0] using h
  · have h := t_three (R := R) 1 2 3 (by decide) (by decide) (by decide)
    change ⁅t 1 2,t 1 2+t 2 3+t 1 3⁆=0
    simp only [lie_add,lie_self] at h ⊢
    rw [add_comm] at h
    simpa only [zero_add] using h
  · have h := t_three (R := R) 2 3 1 (by decide) (by decide) (by decide)
    simpa only [T4Basic.b,T4Basic.c,T4Basic.e,lie_add,lie_self,add_zero,
      t_comm (R := R) 2 1,t_comm (R := R) 3 1] using h

end T4Basic

namespace TriangleSolutions

theorem third {M : Type*} [LieRing M]
    (u v w : M) (hu : ⁅u, u + v + w⁆ = 0) (hv : ⁅v, u + v + w⁆ = 0) :
    ⁅w, u + v + w⁆ = 0 := by
  have h := lie_self (u+v+w)
  rw [add_lie,add_lie,hu,hv,zero_add,zero_add] at h
  exact h

variable {M : Type*} [LieRing M] [LieAlgebra R M]

theorem shift_u {n : ℕ} {q : FreeLieAlgebra R Bool} (hqn : q ∈ weight n) (hn : 2 < n)
    (u v w : M) (hu : ⁅u, u + v + w⁆ = 0) (hv : ⁅v, u + v + w⁆ = 0) :
    eval u w q=eval u (-u-v) q := by
  have hsum : w=(-u-v)+(u+v+w) := by abel
  have hneg : ⁅-u-v,u+v+w⁆=0 := by rw [sub_lie,neg_lie,hu,hv,neg_zero,sub_zero]
  conv_lhs => rw [hsum]
  exact ScalarWeight.eval_central_shift (R := R) u (-u-v) (u+v+w) hu hneg
    (n := n) (p := q) hqn (by omega)

theorem shift_v {n : ℕ} {q : FreeLieAlgebra R Bool} (hqn : q ∈ weight n) (hn : 2 < n)
    (u v w : M) (hu : ⁅u, u + v + w⁆ = 0) (hv : ⁅v, u + v + w⁆ = 0) :
    eval v w q=eval v (-u-v) q := by
  have hsum : w=(-u-v)+(u+v+w) := by abel
  have hneg : ⁅-u-v,u+v+w⁆=0 := by rw [sub_lie,neg_lie,hu,hv,neg_zero,sub_zero]
  conv_lhs => rw [hsum]
  exact ScalarWeight.eval_central_shift (R := R) v (-u-v) (u+v+w) hv hneg
    (n := n) (p := q) hqn (by omega)

theorem cyclic {n : ℕ} {q : FreeLieAlgebra R Bool} (hq : q ∈ ScalarSolutions.W)
    (hqn : q ∈ weight n) (hn : 2 < n)
    (u v w : M) (hu : ⁅u, u + v + w⁆ = 0) (hv : ⁅v, u + v + w⁆ = 0) :
    eval u v q+eval v w q=eval u w q := by
  have h := ScalarSolutions.solution_three hq u v
  rw [ScalarSolutions.solution_swap hq (-u-v) u,←shift_u hqn hn u v w hu hv,
    ←shift_v hqn hn u v w hu hv] at h
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)

theorem special {n : ℕ} {q : FreeLieAlgebra R Bool} (hq : q ∈ ScalarSolutions.W)
    (hqn : q ∈ weight n) (hn : 2 < n)
    (u v w : M) (hu : ⁅u, u + v + w⁆ = 0) (hv : ⁅v, u + v + w⁆ = 0)
    (hs : ⁅v, eval u v q⁆ + ⁅-v - u, eval u (-v - u) q⁆ = 0) :
    ⁅v, eval u v q⁆ + ⁅w, eval u v q + eval v w q⁆ = 0 := by
  have h := hs
  have hc : -v-u= -u-v := by abel
  rw [hc,←shift_u hqn hn u v w hu hv] at h
  have hk : ⁅u+v+w,eval u w q⁆=0 :=
    BaseChangeEquations.eval_commutes u w (u+v+w) (commute_symm hu)
      (commute_symm (third u v w hu hv)) q
  have he : ⁅-u-v,eval u w q⁆=⁅w,eval u w q⁆ := by
    have hh : -u-v=w-(u+v+w) := by abel
    rw [hh,sub_lie,hk,sub_zero]
  rw [he] at h
  rw [cyclic hq hqn hn u v w hu hv]
  exact h

end TriangleSolutions

open T4Basic
local notation "a" => T4Basic.a (R := R)
local notation "b" => T4Basic.b (R := R)
local notation "c" => T4Basic.c (R := R)
local notation "d" => T4Basic.d (R := R)
local notation "e" => T4Basic.e (R := R)
local notation "f" => T4Basic.f (R := R)

namespace T4SolutionData

/-- The evaluation at the first and second edge generators used in the braid comparison. -/
abbrev A (q : Free) : Four := eval a b q
/-- The evaluation with the two sums of edge generators on the middle pentagon insertion. -/
abbrev B (q : Free) : Four := eval (a+d) (e+c) q
/-- The evaluation at the adjacent second and third edge generators. -/
abbrev C (q : Free) : Four := eval b c q
/-- The evaluation at the sum of the fourth and second edges and at the third edge. -/
abbrev D (q : Free) : Four := eval (d+b) c q
/-- The evaluation at the first edge and the sum of the second and fifth edges. -/
abbrev E (q : Free) : Four := eval a (b+e) q
/-- The auxiliary evaluation at the second and fourth edge generators. -/
abbrev H (q : Free) : Four := eval b d q
/-- The auxiliary evaluation at the third and fifth edge generators. -/
abbrev I (q : Free) : Four := eval c e q
/-- The auxiliary evaluation at the second and fifth edge generators. -/
abbrev J (q : Free) : Four := eval b e q
/-- The auxiliary evaluation at the sum of the first two edges and at the fifth edge. -/
abbrev P (q : Free) : Four := eval (a+b) e q
/-- The auxiliary evaluation at the fourth edge and the sum of the second and third edges. -/
abbrev Q (q : Free) : Four := eval d (b+c) q

theorem pentagon {q : Free} (hq : q ∈ ScalarSolutions.W) : D q+E q=A q+B q+C q := by
  calc
    _=E q+D q := add_comm _ _
    _=C q+B q+A q := hq.2.2
    _=_ := by abel

theorem permuted {q : Free} (hq : q ∈ ScalarSolutions.W) : P q+Q q= -H q+B q+J q := by
  have hh := congrArg (t4Rename (R := R) (Equiv.swap (1:Fin 4) 2)) hq.2.2
  simp only [map_add,BaseChangeEquations.map_eval,t4Rename_t] at hh
  change eval d (b+c) q+eval (a+b) e q=eval b e q+eval (d+a) (c+e) q+eval d b q at hh
  rw [add_comm d a,add_comm c e,ScalarSolutions.solution_swap hq d b] at hh
  calc
    _=Q q+P q := add_comm _ _
    _=J q+B q+(-H q) := hh
    _=_ := by abel

/-- The tangent braid relations for a polynomial's evaluations on the six chords. -/
abbrev Conditions (q : Free) : Prop :=
  TangentBraid.Data a b c d e f (A q) (B q) (C q) (D q) (E q) (H q) (I q) (J q) (P q) (Q q)

theorem data {n : ℕ} {q : Free} (hq : q ∈ ScalarSolutions.W) (hqn : q ∈ weight n) (hn : 2 < n)
    (special : ∀ u v : Four, ⁅u, eval v u q⁆ + ⁅-u - v, eval v (-u - v) q⁆ = 0) :
    Conditions (R := R) q := by
  have base := relations (R := R)
  have ha : ⁅a,b+d⁆=0 := by simpa only [lie_add,lie_self,zero_add] using base.aK
  have hb : ⁅b,a+d⁆=0 := by simpa only [lie_add,lie_self,add_zero] using base.bK
  have hd : ⁅d,a+b⁆=0 := by
    simpa only [lie_add,lie_self,add_zero] using BraidSix.dK base
  have hb' : ⁅b,c+e⁆=0 := by simpa only [lie_add,lie_self,zero_add] using base.bL
  have hc : ⁅c,b+e⁆=0 := by simpa only [lie_add,lie_self,add_zero] using base.cL
  have he : ⁅e,b+c⁆=0 := by
    simpa only [lie_add,lie_self,add_zero] using BraidSix.eL base
  constructor
  · exact base
  · exact central (R := R)
  · exact BaseChangeEquations.eval_commutes (d+b) c a (by simpa only [add_comm d b] using ha)
      base.ac q
  · exact BaseChangeEquations.eval_commutes (a+d) (e+c) b hb
      (by simpa only [add_comm e c] using hb') q
  · exact BaseChangeEquations.eval_commutes a (b+e) c (commute_symm base.ac) hc q
  · exact BaseChangeEquations.eval_commutes a b (a+b+d)
      (commute_symm base.aK) (commute_symm base.bK) q
  · exact BaseChangeEquations.eval_commutes b c (b+c+e)
      (commute_symm base.bL) (commute_symm base.cL) q
  · exact TriangleSolutions.special hq hqn hn a b d base.aK base.bK (special b a)
  · exact TriangleSolutions.special hq hqn hn b c e base.bL base.cL (special c b)
  · exact TriangleSolutions.cyclic hq hqn hn b c e base.bL base.cL
  · exact pentagon hq
  · exact permuted hq
  · exact BaseChangeEquations.eval_commutes (a+b) e d hd base.de q
  · exact BaseChangeEquations.eval_commutes d (b+c) e (commute_symm base.de) he q

end T4SolutionData

namespace T4Derivation
open T4Basic T4SolutionData FreeDerivations TangentBraid
/-- The matrix of four-strand chord generators with their assigned tangent velocities. -/
def jets (q : Free) : Fin 4 → Fin 4 → Jet R Four :=
  BraidSix.matrix (ja a) (jb b (A q)) (jc c (T4SolutionData.D q)) (jd d b (A q))
    (je e b (A q) (T4SolutionData.D q) (E q)) (jf f b c e (A q) (T4SolutionData.D q) (E q))

theorem jets_base (q : Free) (i j : Fin 4) : (jets q i j).base=t i j := by
  rw [←matrix_t i j]
  fin_cases i <;> fin_cases j <;> rfl

/-- The Lie homomorphism lifting the braid presentation into tangent jets. -/
def lift {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) : Four →ₗ⁅R⁆ Jet R Four :=
  ScalarBraid.lift (R := R) (jets q) BraidSix.matrix_symm BraidSix.matrix_self
    (fun i j k l _ hik hil hjk hjl _ =>
      BraidSix.matrix_disjoint (TangentBraid.relations (R := R) h) i j k l hik hil hjk hjl)
    (BraidSix.matrix_three (TangentBraid.relations (R := R) h))

theorem lift_t {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) (i j : Fin 4) :
    lift h (t i j)=jets q i j := by
  unfold lift
  exact ScalarBraid.lift_t (R := R) _ _ _ _ _ i j

theorem lift_base {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) (p : Four) :
    (lift h p).base=p := by
  have he : Jet.baseHom.comp (lift h)=LieHom.id := by
    apply T4Basic.hom_ext
    intro i j
    change (lift h (t i j)).base=t i j
    rw [lift_t,jets_base]
  exact LieHom.congr_fun he p

/-- The Lie derivation obtained by taking the velocity of the tangent lift. -/
def derivation {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) :
    LieDerivation R Four Four where
  toFun p := (lift h p).velocity
  map_add' p r := by change (lift h (p+r)).velocity=_; rw [map_add]; rfl
  map_smul' s p := by change (lift h (s • p)).velocity=_; rw [map_smul]; rfl
  leibniz' p r := by
    change (lift h ⁅p,r⁆).velocity=
      ⁅p,(lift h r).velocity⁆-⁅r,(lift h p).velocity⁆
    rw [LieHom.map_lie,Jet.velocity_lie,lift_base,lift_base,sub_eq_add_neg,lie_skew,add_comm]

theorem derivation_t {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) (i j : Fin 4) :
    derivation h (t i j)=(jets q i j).velocity := by
  change (lift h (t i j)).velocity=_
  rw [lift_t]

theorem derivation_a {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) : derivation h a=
    0 := by
  exact derivation_t h 0 1
theorem derivation_b {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) : derivation h b=
    ⁅b,A q⁆ := by
  exact derivation_t h 1 2
theorem derivation_c {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) : derivation h c=
    ⁅c,T4SolutionData.D q⁆ := by
  exact derivation_t h 2 3
theorem derivation_d {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) : derivation h d=
    -⁅b,A q⁆ := by
  exact derivation_t h 0 2
theorem derivation_e {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) :
    derivation h e=⁅b+e,T4SolutionData.D q+E q⁆-⁅b,A q⁆ := by
  exact derivation_t h 1 3
theorem derivation_f {q : FreeLieAlgebra R Bool} (h : Conditions (R := R) q) :
    derivation h f= -⁅c,T4SolutionData.D q⁆-(⁅b+e,T4SolutionData.D q+E q⁆-⁅b,A q⁆) := by
  exact derivation_t h 0 3

end T4Derivation

end DeligneDrinfeld.ScalarBraid

end
