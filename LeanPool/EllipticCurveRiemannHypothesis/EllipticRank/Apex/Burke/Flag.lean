/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burke.Badge
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Lead
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Shape
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Priorities and factors of a fleet -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial Matrix

open Burke Route

namespace Fleet

open scoped Classical in
/-- The integer priority of a slot of the fleet: `cx i j` for a left slot `(i, j)` and `cy k i` for
a right slot `(k, i)`. -/
def priority (F : Fleet) : F.Slot → ℤ
  | ⟨_,.inl (i,j)⟩ => cx i j
  | ⟨_,.inr (k,i)⟩ => cy k i

open scoped Classical in
/-- Monomial weight shared by all routes. -/
def weight (F : Fleet) : Weight F.Slot :=
  Finsupp.liftAddHom (fun s =>
    ⟨⟨fun n => n * F.priority s, by simp⟩,fun _ _ => by simp [add_mul]⟩)

open scoped Classical in
lemma weight_one {F : Fleet} (s : F.Slot) :
    F.weight (Finsupp.single s 1) = F.priority s := by simp [weight]

variable (F : Fleet)
variable (K : Type) [CommRing K]

open scoped Classical in
/-- Entry polynomial in slot variables. -/
def quad (e : F.Entry) : MvPolynomial F.Slot K :=
  ∑ i, X (F.x e.1 i e.2.2) * X (F.y e.1 e.2.1 i)

end Fleet

namespace Flag

variable {F : Fleet} (k : F.I) (r : Route (F.c k).l (F.c k).m (F.c k).n)

open scoped Classical in
/-- The finitely supported function on slots equal to the indicator of the slot `F.x k a (lane h)`
if the node `i` is marked, and `0` otherwise. -/
def xw (i : r.Node) (a : (F.c k).Col) : F.Slot →₀ ℕ :=
  if h : r.Mark i then Finsupp.single (F.x k a (lane h)) 1 else 0

open scoped Classical in
/-- The finitely supported function on slots equal to the indicator of the slot `F.y k (r.row j) a`.
-/
def yw (j : r.Node) (a : (F.c k).Col) : F.Slot →₀ ℕ :=
  Finsupp.single (F.y k (r.row j) a) 1

open scoped Classical in
/-- Exponents in determinant term. -/
def tracks (f : r.Node → (F.c k).Col) (p : Equiv.Perm r.Node) :=
  ∑ i, (xw k r i (f i) + yw k r (p i) (f i))

open scoped Classical in
theorem charge (f : r.Node → (F.c k).Col) (p : Equiv.Perm r.Node) :
    F.weight (tracks k r f p) = r.charge f p := by
  rw [tracks,map_sum,Route.charge]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_add,yw,Fleet.weight_one]
  congr 1
  rw [xw,cx']
  split
  · rw [Fleet.weight_one]; rfl
  · rw [map_zero]

open scoped Classical in
/-- Route monomial exponents; see `path_at_x`, `path_at_y`. -/
def path := tracks k r Subtype.val 1

variable (K : Type) [CommRing K]

open scoped Classical in
/-- Use columns of Y, except columns of YX for marks. -/
def mat : Matrix r.Node r.Node (MvPolynomial F.Slot K) :=
  of fun j i => if h : r.Mark i then
    F.quad K ⟨k, r.row j, lane h⟩ else X (F.y k (r.row j) i)

open scoped Classical in
/-- The polynomial `X (F.x k a (lane h))` if the node `i` is marked, and otherwise `1` if `a = i`
and `0` if not. -/
def factor (i : r.Node) (a : (F.c k).Col) : MvPolynomial F.Slot K :=
  if h : r.Mark i then X (F.x k a (lane h)) else if a = i then 1 else 0

open scoped Classical in
/-- Select single term per column from column expansion on Y. -/
def sel (f : r.Node → (F.c k).Col) : Matrix r.Node r.Node (MvPolynomial F.Slot K) :=
  of fun j i => factor k r K i (f i) * X (F.y k (r.row j) (f i))

open scoped Classical in
theorem det_sum : (mat k r K).det = ∑ f, (sel k r K f).det := by
  have mult j i : mat k r K j i =
      ∑ a, factor k r K i a * X (F.y k (r.row j) a) := by
    by_cases h : r.Mark i
    · simp [mat,factor,h,Fleet.quad]
    · simp [mat,factor,h]
  simp_rw [det_apply',mult,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]; rfl

open scoped Classical in
/-- Distinct Y columns, respecting unmarked columns. -/
def Good (f : r.Node → (F.c k).Col) :=
  Function.Injective f ∧ ∀ i, ¬ r.Mark i → f i = i

open scoped Classical in
/-- Discard other assignments before comparing term weights. -/
theorem det_zero {f : r.Node → (F.c k).Col} (h : ¬ Good k r f) :
    (sel k r K f).det = 0 := by
  refine (Matrix.det_mul_row (fun i => factor k r K i (f i))
    (of fun j i => X (F.y k (r.row j) (f i)))).trans ?_
  by_cases inj : Function.Injective f
  · have : ¬ ∀ i, ¬ r.Mark i → f i = i := fun rule => h ⟨inj,rule⟩
    push Not at this
    obtain ⟨i,hm,ne⟩ := this
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [factor,dite_eq_right hm, ite_eq_right ne])) _
  · obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp inj
    exact mul_eq_zero_of_right _ (det_zero_of_column_eq ne fun _ => by simp [e])

open scoped Classical in
theorem term_lead {f : r.Node → (F.c k).Col} (h : Good k r f) (p : Equiv.Perm r.Node) :
    Lead F.weight (∏ i, sel k r K f (p i) i) (tracks k r f p) := by
  refine Lead.prod _ (fun i _ => ?_)
  rw [sel,of_apply]
  apply Lead.mul _ (Lead.mon _ _)
  rw [factor,xw]
  split
  · exact Lead.mon _ _
  · rw [ite_eq_left (h.2 i ‹_›)]
    exact Lead.mon _ _

open scoped Classical in
theorem coeff_edge (b : F.Slot →₀ ℕ) (low : F.weight b ≤ F.weight (path k r)) :
    (mat k r K).det.coeff b = (monomial (path k r) 1).coeff b := by
  have off (f : r.Node → (F.c k).Col) (h : Good k r f) (p : Equiv.Perm r.Node)
      (ne : ¬ (f = Subtype.val ∧ p = 1)) :
      ((Equiv.Perm.sign p : ℤ) • ∏ i, sel k r K f (p i) i).coeff b = 0 := by
    rw [AddMonoidAlgebra.coeff_smul]
    apply smul_eq_zero_of_right
    by_contra nz
    have cheap := ((term_lead k r K h p).lower nz).trans low
    rw [charge,path,charge] at cheap
    exact ne (r.priority f p h.1 h.2 cheap)
  rw [det_sum,coeff_sum,Finset.sum_eq_single_of_mem Subtype.val (Finset.mem_univ _)]
  · have good : Good k r Subtype.val := ⟨Subtype.val_injective,fun _ _ => rfl⟩
    rw [det_apply,coeff_sum,Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _),map_one,one_smul]
    · exact (term_lead k r K good 1).coeff_match low
    · exact fun p _ ne => off _ good p (fun h => ne h.2)
  · intro f _ ne
    by_cases h : Good k r f
    · rw [det_apply,coeff_sum]
      exact Finset.sum_eq_zero fun p _ => off f h p (fun e => ne e.1)
    · rw [det_zero k r K h, AddMonoidAlgebra.coeff_zero, zero_apply]

open scoped Classical in
/-- Route determinant leads with the route monomial (`priority`). -/
theorem lead : Lead F.weight (mat k r K).det (path k r) where
  one := (coeff_edge k r K _ le_rfl).trans (by simp)
  vanish b ne low := (coeff_edge k r K b low).trans (by simp [ne])

end Flag
end OAI.NumberTheory.EllipticRank.Apex
