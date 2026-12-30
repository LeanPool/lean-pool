/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.SmallBalls

/-! # Sets encoded by finitely many labels

The relation between U and W is built into the sampling scheme.
After moving the labels by g one can compute W directly. Its
distribution is that of U by a weight-preserving permutation.
-/

@[expose] public section

namespace BabaiDiameter

-- SetScheme.lean
section

namespace Four
open Finset Equiv Law Five
universe u
noncomputable section

/-- The scheme data used by `Four`, carrying `I`, `K`, `w`, `nn`, `total`. -/
structure Scheme (V : Type u) where
  /-- The `I` component of `Scheme`, of type `Type u`. -/
  I : Type u
  /-- The `K` component of `Scheme`, of type `Type`. -/
  K : Type
  [indices : Fintype I]
  [labels : Fintype K]
  /-- The `w` component of `Scheme`, of type `I → ℝ`. -/
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  /-- The `P` component of `Scheme`, of type `I → K → V`. -/
  P : I → K → V
  /-- The `R` component of `Scheme`, of type `(K → V) → Finset V`. -/
  R : (K → V) → Finset V
  /-- The `U` component of `Scheme`, of type `I → Finset V`. -/
  U : I → Finset V
  /-- The `W` component of `Scheme`, of type `I → Perm V → Finset V`. -/
  W : I → Perm V → Finset V
  decode : ∀ i g, W i g = R (g ∘ P i)
  action : ∀ g, ∃ e : I ≃ I, ∀ i, w (e i) = w i ∧ W i g = U (e i)

attribute [instance] Scheme.indices Scheme.labels

namespace Scheme
variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma distribution (S : Scheme V) (g : Perm V) (f : Finset V → ℝ) :
    ∑ i, S.w i * f (S.W i g) = ∑ i, S.w i * f (S.U i) := by
  obtain ⟨e, he⟩ := S.action g
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [(he i).1, (he i).2]

/-- The numerical first used in the scheme estimate. -/
def first (hn : 0 < Fintype.card V) : Scheme V where
  I := V
  K := Unit
  w _ := (Fintype.card V : ℝ)⁻¹
  nn _ := by positivity
  total := by
    have hp : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hp]
  P x _ := x
  R y := {y ()}
  U x := {x}
  W x g := {g x}
  decode _ _ := rfl
  action g := ⟨g, fun _ => ⟨rfl, rfl⟩⟩

/-- The sum over `i` of `S.w i * p.E (fun g => setChange (S.U i) (S.W i g) g)`. -/
def transport (S : Scheme V) (p : Prob V) :=
  ∑ i, S.w i * p.E (fun g => setChange (S.U i) (S.W i g) g)

/-- The sum over `i` of `S.w i * max (t - ((S.U i).card : ℝ)) 0`. -/
def deficit (S : Scheme V) (t : ℝ) :=
  ∑ i, S.w i * max (t - ((S.U i).card : ℝ)) 0

/-- The sum over `i` of `S.w i * bit (S.U i) x`. -/
def marginal (S : Scheme V) (x : V) := ∑ i, S.w i * bit (S.U i) x

theorem first_transport (hn : 0 < Fintype.card V) (p : Prob V) :
    (first hn).transport p = 0 := by
  have h (g : Perm V) (x : V) : setChange {x} {g x} g = 0 := by
    simp [setChange, bit, g.injective.eq_iff]
  simp [transport, first, h, Prob.E]

theorem first_marginal (hn : 0 < Fintype.card V) (x : V) :
    (first hn).marginal x = (Fintype.card V : ℝ)⁻¹ := by
  simp only [marginal, first, bit, mem_singleton, mul_ite, mul_one, mul_zero, sum_ite_eq,
    ite_eq_left_iff, zero_eq_inv]
  exact fun h => (h (mem_univ _)).elim

end Scheme
end
end Four

end

-- ScaleOps.lean
section

/-! # The deterministic parts of the two operations on sets

An expansion uses the union of two neighborhoods. A discrepancy of
membership at a vertex costs at least one unit of discrepancy in one
of the two incoming counts.
-/
namespace Four
open Finset Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/--
The filtered set `univ.filter fun x => 0 < incoming A U 1 x + incoming B U 1 x` used by
`Four`.
-/
def expandSet (U : Finset V) (A B : Finset (V × V)) : Finset V :=
  univ.filter fun x => 0 < incoming A U 1 x + incoming B U 1 x

theorem mem_expandSet (x : V) (U : Finset V) (A B : Finset (V × V)) :
    x ∈ expandSet U A B ↔ 0 < incoming A U 1 x + incoming B U 1 x := by simp [expandSet]

theorem expand_occupied (x : V) (U : Finset V) (A B : Finset (V × V)) :
    bit (expandSet U A B) x ≤ (incoming A U 1 x : ℝ) + incoming B U 1 x := by
  unfold bit
  split
  · rename_i h
    exact_mod_cast (show 1 ≤ incoming A U 1 x + incoming B U 1 x from (mem_expandSet _ _ _ _).mp h)
  · positivity

lemma occupied_diff (a b c d : ℕ) :
    |(if 0 < a + b then (1 : ℝ) else 0) - (if 0 < c + d then 1 else 0)| ≤
      |(a : ℝ)-c| + |(b : ℝ)-d| := by
  split_ifs with h k k
  · rw [sub_self, abs_zero]
    positivity
  · have hu : (1 : ℝ) + (c + d) ≤ a + b := by exact_mod_cast (show 1 + (c + d) ≤ a + b by omega)
    rw [sub_zero, abs_one]
    linarith only [hu, le_abs_self ((a : ℝ)-c), le_abs_self ((b : ℝ)-d)]
  · have hu : (1 : ℝ) + (a + b) ≤ c + d := by exact_mod_cast (show 1 + (a + b) ≤ c + d by omega)
    rw [zero_sub, abs_neg, abs_one]
    linarith only [hu, neg_le_abs ((a : ℝ)-c), neg_le_abs ((b : ℝ)-d)]
  · rw [sub_self, abs_zero]
    positivity

theorem change_expandSet (A B C R : Finset (V × V)) (U W : Finset V)
    (g : Perm V) {D : ℝ} (hc : rowBound C D) (hr : rowBound R D) :
    setChange (expandSet U A B) (expandSet W C R) g ≤
      ((∑ z ∈ U, rowChange A C g z) + D * setChange U W g) +
      ((∑ z ∈ U, rowChange B R g z) + D * setChange U W g) := by
  have single (F G : Finset (V × V)) (hg : rowBound G D) :
      (∑ x, |(incoming F U 1 x : ℝ)-incoming G W 1 (g x)|) ≤
      (∑ z ∈ U, rowChange F G g z) + D * setChange U W g := by
    have hz (z : V) : rowChange F F 1 z = 0 := by simp [rowChange]
    simpa only [hz, sum_const_zero, zero_add] using change_counts F F G U W 1 g hg
  refine le_trans ?_ (add_le_add (single A C hc) (single B R hr))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [bit, mem_expandSet]
  exact occupied_diff _ _ _ _

end
end Four

end

-- ScaleMeans.lean
section

/-! # One or two independent draws from a finite set of labels -/

namespace Four.Scale
open Finset Five Law
noncomputable section
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]

/-- The draw one given by `w p.1 * (Fintype.card J : ℝ)⁻¹`. -/
def drawOne (w : I → ℝ) (p : I × J) := w p.1 * (Fintype.card J : ℝ)⁻¹

/-- The draw two given by `w p.1 * ((Fintype.card J : ℝ)⁻¹) ^ 2`. -/
def drawTwo (w : I → ℝ) (p : I × J × J) := w p.1 * ((Fintype.card J : ℝ)⁻¹) ^ 2

lemma drawOne_eq (w : I → ℝ) (F : I → J → ℝ) :
    (∑ p : I × J, drawOne w p * F p.1 p.2) =
      (Fintype.card J : ℝ)⁻¹ * ∑ j, ∑ i, w i * F i j := by
  rw [Fintype.sum_prod_type, sum_comm (f := fun j i => w i * F i j), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [drawOne]
  rw [← mul_sum,← mul_sum]
  ring

lemma drawTwo_eq (w : I → ℝ) (F : I → J → ℝ) (hj : 0 < Fintype.card J) :
    (∑ p : I × J × J, drawTwo w p * (F p.1 p.2.1 + F p.1 p.2.2)) =
      2 * ((Fintype.card J : ℝ)⁻¹ * ∑ j, ∑ i, w i * F i j) := by
  rw [Fintype.sum_prod_type, sum_comm (f := fun j i => w i * F i j), mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [drawTwo]
  rw [← mul_sum,← mul_sum, Fintype.sum_prod_type]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,← mul_sum]
  have hj' : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr hj
  field_simp
  ring

theorem drawOne_total (w : I → ℝ) (ht : ∑ i, w i = 1) (hj : 0 < Fintype.card J) :
    ∑ p : I × J, drawOne w p = 1 := by
  have hj' : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr hj
  simpa only [mul_one, ht, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel₀ hj'.ne'] using
    drawOne_eq w (fun _ (_j : J) => 1)

theorem drawTwo_total (w : I → ℝ) (ht : ∑ i, w i = 1) (hj : 0 < Fintype.card J) :
    ∑ p : I × J × J, drawTwo w p = 1 := by
  have hj' : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr hj
  have hh := drawTwo_eq w (fun _ _ => 1) hj
  simp only [mul_one, ht, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel₀ hj'.ne',
    mul_add, sum_add_distrib] at hh
  linarith only [hh]

theorem mean_mask {r : ℝ} (w : I → ℝ) (U : I → Finset V)
    (hm : ∀ x, ∑ i, w i * bit (U i) x ≤ r) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i, w i * ∑ x ∈ U i, f x) ≤ r * ∑ x, f x := by
  have he (i : I) : (∑ x ∈ U i, f x) = ∑ x, bit (U i) x * f x := by
    unfold bit
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [he, mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm x) (hf x)

theorem mean_E (w : I → ℝ) (ρ : Prob V) (f : I → Equiv.Perm V → ℝ) :
    (∑ i, w i * ρ.E (f i)) = ρ.E (fun g => ∑ i, w i * f i g) := by
  unfold Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma E_mono (ρ : Prob V) {f h : Equiv.Perm V → ℝ} (hf : ∀ g, f g ≤ h g) :
    ρ.E f ≤ ρ.E h := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hf g) (ρ.nonneg g)

lemma E_add (ρ : Prob V) (f h : Equiv.Perm V → ℝ) :
    ρ.E (fun g => f g + h g) = ρ.E f + ρ.E h := by
  simp only [Prob.E, mul_add, sum_add_distrib]

end
end Four.Scale

end

-- ScaleExpand.lean
section

/-! # Propagating inclusion probabilities and equivariance under expansion -/

namespace Four.Scale
open Finset Law Five LowDegree Equiv
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {D r η a : ℝ}

/-- The expand u given by `expandSet (U p.1) (A p.2.1) (A p.2.2)`. -/
def expandU (U : I → Finset V) (A : Tuple V 5 → Finset (V × V))
    (p : I × Tuple V 5 × Tuple V 5) : Finset V :=
  expandSet (U p.1) (A p.2.1) (A p.2.2)

/-- The expand w given by `expandSet (W p.1 g) (A (onTuple 5 g p.2.1)) (A (onTuple 5 g p.2.2))`. -/
def expandW (W : I → Perm V → Finset V) (A : Tuple V 5 → Finset (V × V))
    (p : I × Tuple V 5 × Tuple V 5) (g : Perm V) : Finset V :=
  expandSet (W p.1 g) (A (onTuple 5 g p.2.1)) (A (onTuple 5 g p.2.2))

variable (w : I → ℝ) (U : I → Finset V) (W : I → Perm V → Finset V)
  (A : Tuple V 5 → Finset (V × V))

end
end Four.Scale

end

-- ScaleIntersect.lean
section

/-! # Propagating inclusion probabilities and equivariance under intersection -/

namespace Four.Scale
open Finset Law Five LowDegree Equiv
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {q r η a : ℝ}

/-- The inter u given by `U p.1 ∩ D p.2`. -/
def interU (U : I → Finset V) (D : Tuple V 6 → Finset V)
    (p : I × Tuple V 6) : Finset V := U p.1 ∩ D p.2

/-- The inter w given by `W p.1 g ∩ D (onTuple 6 g p.2)`. -/
def interW (W : I → Perm V → Finset V) (D : Tuple V 6 → Finset V)
    (p : I × Tuple V 6) (g : Perm V) : Finset V :=
  W p.1 g ∩ D (onTuple 6 g p.2)

variable (w : I → ℝ) (U : I → Finset V) (W : I → Perm V → Finset V)
    (D : Tuple V 6 → Finset V)

end
end Four.Scale

end

-- SetOperations.lean
section

/-! # Append new, independent labels to the current sampling scheme -/
namespace Four.Scheme
open Finset Equiv LowDegree Law Scale Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The expand data in the scheme construction. -/
def expand (S : Scheme V) (A : Family V) (hn : 0 < Fintype.card (Tuple V 5)) : Scheme V where
  I := S.I × Tuple V 5 × Tuple V 5
  K := S.K ⊕ Fin 5 ⊕ Fin 5
  w := drawTwo S.w
  nn p := mul_nonneg (S.nn p.1) (sq_nonneg _)
  total := drawTwo_total S.w S.total hn
  P p := Sum.elim (S.P p.1) (Sum.elim p.2.1 p.2.2)
  R Y := expandSet (S.R (Y ∘ Sum.inl))
    (lookupGraph A (Y ∘ Sum.inr ∘ Sum.inl)) (lookupGraph A (Y ∘ Sum.inr ∘ Sum.inr))
  U := expandU S.U A
  W := expandW S.W A
  decode p g := by
    change expandSet (S.W p.1 g) (A (onTuple 5 g p.2.1)) (A (onTuple 5 g p.2.2)) =
      expandSet (S.R (g ∘ S.P p.1)) (lookupGraph A (g ∘ p.2.1)) (lookupGraph A (g ∘ p.2.2))
    rw [S.decode, lookup_image, lookup_image]
  action g := by
    obtain ⟨e, he⟩ := S.action g
    refine ⟨e.prodCongr ((onTuple 5 g).prodCongr (onTuple 5 g)), fun p => ?_⟩
    constructor
    · unfold drawTwo
      exact congrArg (fun c => c * ((Fintype.card (Tuple V 5) : ℝ)⁻¹) ^ 2) (he p.1).1
    · unfold expandW
      rw [(he p.1).2]
      rfl

/-- The lookup set given by `if h : Function.Injective Z then D ⟨Z, h⟩ else ∅`. -/
def lookupSet (D : Tuple V 6 → Finset V) (Z : Fin 6 → V) : Finset V :=
  if h : Function.Injective Z then D ⟨Z, h⟩ else ∅

omit [Fintype V] in
lemma lookupSet_image (D : Tuple V 6 → Finset V) (Z : Tuple V 6) (g : Perm V) :
    lookupSet D (g ∘ Z) = D (onTuple 6 g Z) := by
  unfold lookupSet
  rw [dite_eq_left (g.injective.comp Z.injective)]
  rfl

/-- The inter data in the scheme construction. -/
def inter (S : Scheme V) (D : Tuple V 6 → Finset V)
    (hn : 0 < Fintype.card (Tuple V 6)) : Scheme V where
  I := S.I × Tuple V 6
  K := S.K ⊕ Fin 6
  w := drawOne S.w
  nn p := mul_nonneg (S.nn p.1) (by positivity)
  total := drawOne_total S.w S.total hn
  P p := Sum.elim (S.P p.1) p.2
  R Y := S.R (Y ∘ Sum.inl) ∩ lookupSet D (Y ∘ Sum.inr)
  U := interU S.U D
  W := interW S.W D
  decode p g := by
    change S.W p.1 g ∩ D (onTuple 6 g p.2) =
      S.R (g ∘ S.P p.1) ∩ lookupSet D (g ∘ p.2)
    rw [S.decode, lookupSet_image]
  action g := by
    obtain ⟨e, he⟩ := S.action g
    refine ⟨e.prodCongr (onTuple 6 g), fun p => ?_⟩
    constructor
    · unfold drawOne
      exact congrArg (fun c => c * (Fintype.card (Tuple V 6) : ℝ)⁻¹) (he p.1).1
    · unfold interW
      rw [(he p.1).2]
      rfl

end
end Four.Scheme

end

-- MoveDeficit.lean
section

/-! # Moving the current set before the next random operation

The set decoded from the moved labels has the original distribution.
Replace it by the permutation image of the set. This makes estimates
for a fixed set under a nearly uniform permutation applicable.
-/
namespace Four
open Finset Law Equiv Five LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma change_nn (U W : Finset V) (g : Perm V) : 0 ≤ setChange U W g :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem deficit_diff (U W : Finset V) (t : ℝ) :
    max (t - (W.card : ℝ)) 0 ≤ max (t - (U.card : ℝ)) 0 + setChange U W 1 := by
  have he (S : Finset V) : (∑ x, bit S x) = (S.card : ℝ) := by
    unfold bit
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hc : (U.card : ℝ) - W.card ≤ setChange U W 1 := by
    rw [← he,← he,← sum_sub_distrib]
    exact sum_le_sum fun x _ => le_abs_self _
  exact max_le (by linarith only [hc, le_max_left (t - (U.card : ℝ)) 0])
    (add_nonneg (le_max_right _ _) (change_nn _ _ _))

theorem change_map (U W : Finset V) (g : Perm V) :
    setChange (U.map g.toEmbedding) W 1 = setChange U W g := by
  unfold setChange
  rw [← Equiv.sum_comp g (fun x => |bit (U.map g.toEmbedding) x - bit W ((1 : Perm V) x)|)]
  refine sum_congr rfl fun x _ => ?_
  have hx : g x ∈ U.map g.toEmbedding ↔ x ∈ U := by
    change g.toEmbedding x ∈ U.map g.toEmbedding ↔ x ∈ U
    simp
  simp only [bit, hx, Perm.one_apply]
  rfl

theorem expand_diff (U W : Finset V) (A B : Finset (V × V)) (g : Perm V)
    (t : ℝ) {D : ℝ} (ha : rowBound A D) (hb : rowBound B D) :
    max (t - ((expandSet W A B).card : ℝ)) 0 ≤
      max (t - ((expandSet (U.map g.toEmbedding) A B).card : ℝ)) 0 + 2 * D * setChange U W g := by
  refine (deficit_diff _ _ t).trans (add_le_add le_rfl ?_)
  have h := change_expandSet A B A B (U.map g.toEmbedding) W 1 ha hb
  have he (C : Finset (V × V)) (z : V) : rowChange C C 1 z = 0 := by
    simp [rowChange]
  simp only [he, sum_const_zero, zero_add, change_map] at h
  linarith only [h]

end
end Four

end

-- OperationRisk.lean
section

/-! # The expected deficit after appending new labels -/
namespace Four
open Finset Equiv Law Five LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/--
The inter risk given by `(Fintype.card (Tuple V 6) : ℝ)⁻¹ * ∑ Z, max (t - ((U ∩ D Z).card :
ℝ)) 0`.
-/
def interRisk (D : Tuple V 6 → Finset V) (t : ℝ) (U : Finset V) :=
  (Fintype.card (Tuple V 6) : ℝ)⁻¹ * ∑ Z, max (t - ((U ∩ D Z).card : ℝ)) 0

/-- The numerical expand risk used in the four estimate. -/
def expandRisk (A : Family V) (t : ℝ) (U : Finset V) :=
  ((Fintype.card (Tuple V 5) : ℝ)⁻¹) ^ 2 *
    ∑ Z, ∑ Y, max (t - ((expandSet U (A Z) (A Y)).card : ℝ)) 0

end
end Four

end

-- TestBudget.lean
section

/-! # Explicit label and error budgets

Choose s proportional to log n. Even after multiplying the one-test
error by s, the available power of log n absorbs all constants.
-/
namespace Four
open Real

/-- The repetitions given by `⌈4 * 10 ^ 95 * L⌉₊`. -/
noncomputable def repetitions (L : ℝ) : ℕ := ⌈4 * 10 ^ 95 * L⌉₊

end Four

end

-- ScalePacking.lean
section

/-!
# Packing the target sizes in the proof of Lemma 4

All the sizes encountered, including those produced by different
operations, are separated by a ratio of at least 16/9. Summing charges
in increasing order of size gives three telescoping estimates.
-/
namespace Four.Scale
open Finset Real
noncomputable section

/-- The b given by `1000000000000`. -/
def B : ℝ := 1000000000000

/-- The apart given by `16 * x ≤ 9 * y ∨ 16 * y ≤ 9 * x`. -/
def Apart (x y : ℝ) : Prop := 16 * x ≤ 9 * y ∨ 16 * y ≤ 9 * x

/-- The uniform condition `∀ x ∈ A, ∀ y ∈ A, x ≠ y → Apart x y`. -/
def Packed (A : Finset ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Apart x y

/-- The charge given by `20 * x / n + if B ≤ x then 3/√x else 0`. -/
def charge (n x : ℝ) : ℝ := 20 * x / n + if B ≤ x then 3/√x else 0

variable {n : ℝ} {A : Finset ℝ}

end
end Four.Scale

end

-- ScaleTrace.lean
section

/-!
# The two operations on target sizes

A path keeps all previously visited targets as a finite set. Recording
one predecessor for each noninitial target proves that every new value
is separated from all older ones.
-/
namespace Four.Scale
open Finset Real
noncomputable section

/-- The reach data used by `Scale`, carrying `start`, `expand`, `intersect`. -/
inductive Reach (n d δ : ℝ) : ℕ → ℝ → ℝ → Prop
  | start : Reach n d δ 0 1 0
  | expand {i : ℕ} {t b : ℝ} :
      Reach n d δ i t b → t * d / n < 1 / (2 * B) →
      Reach n d δ (i + 1) (2 * d * t) (b + 10 * δ + 20 * (2 * d * t) / n)
  | intersect {i : ℕ} {t b : ℝ} :
      Reach n d δ i t b → B < t * d / n →
      Reach n d δ (i + 1) (t * d / n) (b + 10 * δ + 3/√(t * d / n))

variable {n d δ t b x y r : ℝ} {i : ℕ} {A : Finset ℝ}

/-- The link given by `y = 2 * d * x ∨ y = x * d / n`. -/
def Link (n d x y : ℝ) : Prop := y = 2 * d * x ∨ y = x * d / n

/-- The path data used by `Scale`, carrying `here`, `count`, `box`, `packed`, `prev`. -/
structure Path (n d δ : ℝ) (i : ℕ) (t b : ℝ) (A : Finset ℝ) : Prop where
  here : t ∈ A
  count : A.card = i + 1
  box : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n / B
  packed : Packed A
  prev : ∀ y ∈ A, y = 1 ∨ ∃ x ∈ A, x ≠ t ∧ Link n d x y
  paid : b ≤ (i : ℝ) * (10 * δ) + ∑ x ∈ A, charge n x

end
end Four.Scale

end

-- TrimFamily.lean
section

/-!
# Numerical data of the graph and completion families

Graph labels and completion labels are independent, each uniformly
distributed on the corresponding set of injective tuples.
-/
namespace Four
open Finset LowDegree Law Five
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The family change data used by `Four`, carrying `edges`, `points`. -/
structure FamilyChange (A : Family V) (D : Tuple V 6 → Finset V) (ρ : Prob V)
    (d ε : ℝ) : Prop where
  edges : ∑ z, rowMean A ρ z ≤ ε * (Fintype.card V : ℝ) * d
  points : (Fintype.card (Tuple V 6) : ℝ)⁻¹ *
    ∑ W, ρ.E (fun g => setChange (D W) (D (onTuple 6 g W)) g) ≤ ε * d

/--
The regular family data used by `Four`, carrying `lower`, `upper`, `cap_pos`, `cap_upper`,
`loopless`.
-/
structure RegularFamily (A : Family V) (D : Tuple V 6 → Finset V) (σ ν : Prob V)
    (d a ε : ℝ) : Prop where
  lower : 16 / 9 ≤ 2 * d
  upper : d ≤ (Fintype.card V : ℝ)
  cap_pos : 1 ≤ (1 + a) * d
  cap_upper : (1 + a) * d ≤ 0.52 * ((Fintype.card V : ℝ)-1)
  loopless : ∀ Z x, (x, x) ∉ A Z
  row : ∀ Z, rowBound (A Z) ((1 + a) * d)
  indegree : ∀ Z x, ((univ.filter (fun z => (z, x) ∈ A Z)).card : ℝ) ≤ (1 + a) * d
  column : ∀ Z x, ∑ z, bit (A Z) (z, x) ≤ (1 + a) * d
  size : ∀ W, ((D W).card : ℝ) ≤ (1 + a) * d
  mean_row : ∀ x, (Fintype.card (Tuple V 5) : ℝ)⁻¹ * (∑ Z, ∑ y, bit (A Z) (x, y)) ≤ (1 + a) * d
  mean_column : ∀ x, (Fintype.card (Tuple V 5) : ℝ)⁻¹ * (∑ Z, ∑ y, bit (A Z) (y, x)) ≤ (1 + a) * d
  pair : ∀ x y, (Fintype.card (Tuple V 5) : ℝ)⁻¹ * (∑ Z, bit (A Z) (x, y)) ≤
    (1 + a) * d / ((Fintype.card V : ℝ)-1)
  incidence : ∀ x, (Fintype.card (Tuple V 6) : ℝ)⁻¹ * (∑ W, bit (D W) x) ≤
    (1 + a) * d / Fintype.card V
  edges : (1-ε) * ((Fintype.card V : ℝ)-5) * d ≤
    (Fintype.card (Tuple V 5) : ℝ)⁻¹ * ∑ Z, ((A Z).card : ℝ)
  points : (1-ε) * d ≤ (Fintype.card (Tuple V 6) : ℝ)⁻¹ * ∑ W, ((D W).card : ℝ)
  sigma : FamilyChange A D σ d ε
  nu : FamilyChange A D ν d ε

end Four

end

-- SetPrice.lean
section

/-! # Choosing the starting set for all the tests -/
namespace Four
open Finset Law Five LowDegree
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Family V} {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d t : ℝ}

/-- The eta given by `Real.log n ^ (-35 : ℝ)`. -/
def eta (n : ℕ) : ℝ := Real.log n ^ (-35 : ℝ)
/-- The slack given by `Real.log n ^ (-10 : ℝ)`. -/
def slack (n : ℕ) : ℝ := Real.log n ^ (-10 : ℝ)

end
end Four

end

-- SetRates.lean
section

/-! # Induction bounds for the random set determined by the labels -/
namespace Four
open Finset Equiv Law LowDegree Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The point rate given by `(1 + slack n) ^ i * t / (n : ℝ)`. -/
def pointRate (n i : ℕ) (t : ℝ) := (1 + slack n) ^ i * t / (n : ℝ)
/-- The loss rate given by `(i : ℝ) * eta n * (1 + slack n) ^ i * t`. -/
def lossRate (n i : ℕ) (t : ℝ) := (i : ℝ) * eta n * (1 + slack n) ^ i * t

/-- The built data used by `Four`, carrying `labels`, `point`, `source`, `target`, `deficit`. -/
structure Built (S : Scheme V) (σ ν : Prob V) (i : ℕ) (t b : ℝ) : Prop where
  labels : Fintype.card S.K ≤ 1 + 10 * i
  point : ∀ x, S.marginal x ≤ pointRate (Fintype.card V) i t
  source : S.transport σ ≤ lossRate (Fintype.card V) i t
  target : S.transport ν ≤ lossRate (Fintype.card V) i t
  deficit : S.deficit t ≤ b * t

variable {n i : ℕ} {t d : ℝ}

end
end Four

end

-- SetRisk.lean
section

/-! # The two deficit recurrences

The estimates for fixed sets are the two only probabilistic inputs.
Changing the current set costs at most two units of the slack at each step.
-/
namespace Four
open Finset Law Equiv LowDegree Five Scale
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Scheme V}
    {A : Family V} {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d t b : ℝ}

/-- The uniform condition on expansion estimate used in the four argument. -/
def ExpansionEstimate (A : Family V) (σ : Prob V) (d t : ℝ) : Prop :=
  ∀ U : Finset V, σ.E (fun g => expandRisk A (2 * d * t) (U.map g.toEmbedding)) ≤
    2 * d * max (t-U.card) 0 +
      (8 * slack (Fintype.card V) + 20 * (2 * d * t) / (Fintype.card V : ℝ)) * (2 * d * t)

/-- The numerical intersection estimate used in the four estimate. -/
def IntersectionEstimate (D : Tuple V 6 → Finset V) (σ : Prob V) (d t : ℝ) : Prop :=
  let n : ℝ := Fintype.card V
  ∀ U : Finset V, σ.E (fun g => interRisk D (t * d / n) (U.map g.toEmbedding)) ≤
    d / n * max (t-U.card) 0 + (8 * slack (Fintype.card V) + 3 / Real.sqrt (t * d / n)) * (t * d /
      n)

end
end Four

end

end BabaiDiameter

namespace BabaiDiameter

-- DistLocal.lean
section

/-! # Transferring moments from the uniform law

A power of a sum of bounded functions, each depending on one new
coordinate, can be compared to its uniform expectation one term at a
time. The same expansion handles repeated indices. -/
namespace Four.Dist
open Finset Law Law.Prob LowDegree Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V} {e : ℝ}
  {k : ℕ}

/-- The uniform condition `∀ g h : Perm V, (∀ z ∈ S, g z = h z) → F g = F h`. -/
def LocalOn (S : Finset V) (F : Perm V → ℝ) : Prop :=
  ∀ g h : Perm V, (∀ z ∈ S, g z = h z) → F g = F h

theorem err_of_close (hc : Five.Close σ k e) : σ.Err k e := by
  rw [err_iff]
  intro x
  let n := Fintype.card (Tuple V k)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun _ => e) ?_) ?_
  · intro y _
    change (n : ℝ) * |σ.imageMass x y - (n : ℝ)⁻¹| ≤ e
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub, mul_inv_cancel₀ hn.ne']
    exact hc x y
  · rw [sum_const, card_univ, nsmul_eq_mul]

theorem local_transfer (hσ : σ.Err k e) {S : Finset V} (hs : S.card ≤ k)
    (hn : k ≤ Fintype.card V) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E F - (unif V).E F| ≤ e := by
  let a := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let x : Tuple V S.card := a.toEmbedding.trans (Function.Embedding.subtype _)
  choose p hp using fun y : Tuple V S.card => ExtendTuples.extend x y
  have eqn : (fun g : Perm V => F (p (onTuple S.card g x))) = F := by
    funext g
    refine hF _ _ fun z hz => ?_
    obtain ⟨i, hi⟩ := a.surjective ⟨z, hz⟩
    have hx : x i = z := congrArg Subtype.val hi
    rw [← hx]
    exact hp _ i
  have h := hσ.mono hs hn x (fun y => F (p y)) fun _ => hb _
  rwa [eqn] at h

theorem e_sum {I : Type*} (p : Prob V) (A : Finset I) (f : I → Perm V → ℝ) :
    p.E (fun g => ∑ i ∈ A, f i g) = ∑ i ∈ A, p.E (f i) := by
  simp only [Prob.E, mul_sum]
  rw [sum_comm]

theorem e_mono (p : Prob V) {F G : Perm V → ℝ} (h : ∀ g, F g ≤ G g) :
    p.E F ≤ p.E G :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (p.nonneg g)

theorem e_nn (p : Prob V) {F : Perm V → ℝ} (h : ∀ g, 0 ≤ F g) : 0 ≤ p.E F :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (h g)

theorem e_right (p : Perm V) (F : Perm V → ℝ) :
    (unif V).E (fun g => F (g * p)) = (unif V).E F := by
  exact Fintype.sum_equiv (Equiv.mulRight p) _ _ fun g => rfl

theorem expand (p : Prob V) (U : Finset V) (F : Perm V → ℝ)
    (f : V → Perm V → ℝ) (r : ℕ) :
    p.E (fun g => F g * (∑ z ∈ U, f z g) ^ (r + 1)) =
      ∑ z ∈ U, p.E (fun g => (F g * f z g) * (∑ w ∈ U, f w g) ^ r) := by
  rw [← e_sum p U (fun z g => (F g * f z g) * (∑ w ∈ U, f w g) ^ r)]
  refine congrArg p.E (funext fun g => ?_)
  rw [← sum_mul,← mul_sum, pow_succ']
  ring

omit [Fintype V] in
theorem local_product {S : Finset V} {F G : Perm V → ℝ} {z : V}
    (hF : LocalOn S F) (hG : LocalOn (insert z S) G) :
    LocalOn (insert z S) (fun g => F g * G g) := by
  intro g h hh
  change F g * G g = F h * G h
  rw [hF g h (fun a ha => hh a (mem_insert_of_mem ha)), hG g h hh]

theorem transfer (hσ : σ.Err k e) (hn : k ≤ Fintype.card V)
    (U : Finset V) (f : V → Perm V → ℝ) (hf : ∀ z g, |f z g| ≤ 1)
    (r : ℕ) {S : Finset V} (hsize : S.card + r ≤ k)
    (hl : ∀ z, LocalOn (insert z S) (f z)) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E (fun g => F g * (∑ z ∈ U, f z g) ^ r) -
      (unif V).E (fun g => F g * (∑ z ∈ U, f z g) ^ r)| ≤ (U.card : ℝ) ^ r * e := by
  induction r generalizing S F with
  | zero =>
    simpa only [pow_zero, mul_one, one_mul] using local_transfer hσ hsize hn F hF hb
  | succ r ih =>
    rw [expand, expand,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum (g := fun _ => (U.card : ℝ) ^ r * e) ?_) ?_
    · intro z _
      apply ih (S := insert z S) _ _ _ (local_product hF (hl z))
      · intro g
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hf z g)).trans (hb g)
      · have h := card_insert_le z S
        omega
      · intro w g h hh
        apply hl w g h
        intro i hi
        apply hh
        rcases mem_insert.mp hi with rfl|hi
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem hi)
    · rw [sum_const, nsmul_eq_mul, pow_succ', mul_assoc]

theorem transfer_power (hσ : σ.Err k e) (hn : k ≤ Fintype.card V)
    (U : Finset V) (f : V → Perm V → ℝ) (hf : ∀ z g, |f z g| ≤ 1)
    (r : ℕ) {S : Finset V} (hsize : S.card + r ≤ k)
    (hl : ∀ z, LocalOn (insert z S) (f z)) :
    |σ.E (fun g => (∑ z ∈ U, f z g) ^ r) -
      (unif V).E (fun g => (∑ z ∈ U, f z g) ^ r)| ≤ (U.card : ℝ) ^ r * e := by
  simpa only [one_mul] using transfer hσ hn U f hf r hsize hl
    (fun _ => 1) (fun _ _ _ => rfl) (by simp)

end
end Four.Dist

end

-- DistUpper.lean
section

/-! # Upper moment bound for sampling without replacement

Given a bounded product depending on a few images, the remaining source
points are exchangeable. The conditional mean of the next factor is at
most the total mass divided by the number of remaining points. -/
namespace Four.Dist
open Finset Law Law.Prob LowDegree Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {U S T : Finset V}
  {D B : ℝ} {F : Perm V → ℝ} {X : V → Perm V → ℝ}

/-- The uniform condition `∀ (p : Perm V), (∀ v ∈ T, p v = v) → ∀ z g, X z (g * p) = X (p z) g`. -/
def Covariant (T : Finset V) (X : V → Perm V → ℝ) : Prop :=
  ∀ (p : Perm V), (∀ v ∈ T, p v = v) → ∀ z g, X z (g * p) = X (p z) g

end
end Four.Dist

end

-- DistLower.lean
section

/-! # A lower second moment for exchangeable signed summands

The off-diagonal moment may be negative. Nonnegativity of the second
moment on the whole population bounds its magnitude from below. -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {U T : Finset V}
  {X : V → Perm V → ℝ} {a b z w : V}

/-- The cross given by `(unif V).E (fun g => X z g * X w g)`. -/
def cross (X : V → Perm V → ℝ) (z w : V) :=
  (unif V).E (fun g => X z g * X w g)

end
end Four.Dist

end

-- DistGraph.lean
section

/-! # Distinguishing two points by the outgoing edges of one source

For a fixed source the number of pairs with unequal indicators is twice
the out-degree times the number of other non-neighbors. Averaging the
source and the pair under one uniform permutation gives a lower bound
in terms of the total number of edges. -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Finset (V × V)} {x y z : V} {D : ℝ}

/-- The edge given by `if (v, w) ∈ A then 1 else 0`. -/
def edge (A : Finset (V × V)) (v w : V) : ℝ := if (v, w) ∈ A then 1 else 0

/-- The sum over `w` of `edge A v w`. -/
def degree (A : Finset (V × V)) (v : V) : ℝ := ∑ w, edge A v w

/-- The score given by `edge A (g z) (g x) - edge A (g z) (g y)`. -/
def score (A : Finset (V × V)) (x y z : V) (g : Perm V) :=
  edge A (g z) (g x) - edge A (g z) (g y)

/-- The sum over `z ∈ U` of `if (h z, h x) ∈ A then 1 else 0`. -/
def count (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) : ℕ :=
  ∑ z ∈ U, if (h z, h x) ∈ A then 1 else 0

end
end Four.Dist

end

-- SetConclusion.lean
section

/-! # From a set of the target size to the seven-point estimate -/
namespace Four
open Finset Law LowDegree Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ ν : Prob V}
    {A : Family V} {D : Tuple V 6 → Finset V} {d t : ℝ}

/-- The required output from the construction of a random set. -/
structure TargetSet (S : Scheme V) (ν : Prob V) (d t : ℝ) : Prop where
  pos : 1 ≤ t
  small : t ≤ (Fintype.card V : ℝ) / Scale.B
  lower : (Fintype.card V : ℝ) / (2 * 10 ^ 12) ≤ t * d
  upper : t * d ≤ 10 ^ 12 * (Fintype.card V : ℝ)
  labels : (Fintype.card S.K : ℝ) ≤ 41 * Real.log (Fintype.card V)
  point : ∀ x, S.marginal x ≤ (1001 / 1000) * t / (Fintype.card V : ℝ)
  error : S.transport ν ≤ 8 * Real.log (Fintype.card V) * eta (Fintype.card V) * t
  deficit : S.deficit t ≤ t / 1000

end
end Four

end

-- TrimSections.lean
section

/-! # Slicing a finite relation by an injective encoding

The ambient product can contain invalid tuples. Both indicators vanish
off the range of the encoding, so their change still sums exactly.
-/
namespace Four
open Finset Five
noncomputable section

variable {X I Y : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype Y] [DecidableEq Y]

/-- The filtered set `univ.filter (fun y => (i, y) ∈ E.map F)` used by `Four`. -/
def slices (F : X ↪ I × Y) (E : Finset X) (i : I) : Finset Y :=
  univ.filter (fun y => (i, y) ∈ E.map F)

end
end Four

end

-- TrimGraph.lean
section

/-! # Graphs and completions defined by a seven-tuple relation -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The pre5 given by `Fin.castLEEmb (by decide)`. -/
def pre5 : Fin 5 ↪ Fin 7 := Fin.castLEEmb (by decide)
/-- The pre6 given by `Fin.castLEEmb (by decide)`. -/
def pre6 : Fin 6 ↪ Fin 7 := Fin.castLEEmb (by decide)
/-- The pre6 prime data in the four construction. -/
def pre6' : Fin 6 ↪ Fin 7 where
  toFun i := ⟨if i.val < 5 then i.val else 6, by split <;> omega⟩
  inj' := by
    intro i j hij
    have h := congrArg Fin.val hij
    change (if i.val < 5 then i.val else 6) = (if j.val < 5 then j.val else 6) at h
    apply Fin.ext
    split_ifs at h <;> omega

/-- The graph map data in the four construction. -/
def graphMap : Tuple V 7 ↪ Tuple V 5 × (V × V) where
  toFun x := (pre5.trans x, x 5, x 6)
  inj' := by
    intro x y h
    change (pre5.trans x, x 5, x 6) = (pre5.trans y, y 5, y 6) at h
    obtain ⟨h₀, hxy⟩ := Prod.mk.inj h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxy
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact DFunLike.congr_fun h₀ (0 : Fin 5)
    · exact DFunLike.congr_fun h₀ (1 : Fin 5)
    · exact DFunLike.congr_fun h₀ (2 : Fin 5)
    · exact DFunLike.congr_fun h₀ (3 : Fin 5)
    · exact DFunLike.congr_fun h₀ (4 : Fin 5)
    · exact h₁
    · exact h₂

/-- The graphs given by `slices graphMap E`. -/
def graphs (E : Finset (Tuple V 7)) : Tuple V 5 → Finset (V × V) := slices graphMap E

/-- The completion map data in the four construction. -/
def completionMap : Tuple V 7 ↪ Tuple V 6 × V where
  toFun x := (pre6.trans x, x 6)
  inj' := by
    intro x y h
    change (pre6.trans x, x 6) = (pre6.trans y, y 6) at h
    obtain ⟨h₀, hxy⟩ := Prod.mk.inj h
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact DFunLike.congr_fun h₀ (0 : Fin 6)
    · exact DFunLike.congr_fun h₀ (1 : Fin 6)
    · exact DFunLike.congr_fun h₀ (2 : Fin 6)
    · exact DFunLike.congr_fun h₀ (3 : Fin 6)
    · exact DFunLike.congr_fun h₀ (4 : Fin 6)
    · exact DFunLike.congr_fun h₀ (5 : Fin 6)
    · exact hxy

/-- The completions given by `slices completionMap E`. -/
def completions (E : Finset (Tuple V 7)) : Tuple V 6 → Finset V := slices completionMap E

end
end Four

end

-- TrimDegrees.lean
section

/-! # Bounds on graphs obtained by fixing six coordinates -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Tuple V 7)} {D : ℝ}

/--
The uniform condition `∀ (i : Fin 6 ↪ Fin 7) (x : Tuple V 6), ((E.filter (fun z => i.trans z
= x)).card : ℝ) ≤ D`.
-/
def SixCap (E : Finset (Tuple V 7)) (D : ℝ) : Prop :=
  ∀ (i : Fin 6 ↪ Fin 7) (x : Tuple V 6),
    ((E.filter (fun z => i.trans z = x)).card : ℝ) ≤ D

end
end Four

end

-- TrimPairs.lean
section

/-! # Probability of a prescribed edge in a random graph -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The numerical last two used in the four estimate. -/
def lastTwo : Fin 2 ↪ Fin 7 where
  toFun i := ⟨5 + i.val, by omega⟩
  inj' := by
    intro i j hij
    have h := congrArg Fin.val hij
    change 5 + i.val = 5 + j.val at h
    omega

/--
The ordered pair given by `if j = 0 then x else y inj' := by intro i j hij fin_cases i <;>
fin_cases j <;> simp_all`.
-/
def orderedPair (x y : V) (h : x ≠ y) : Tuple V 2 where
  toFun j := if j = 0 then x else y
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

end
end Four

end

-- TrimBoundary.lean
section

/-! # Boundary cost of discarding tuples -/
namespace Four
open Finset LowDegree Law Five
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem bit_sum {X : Type*} [Fintype X] [DecidableEq X] (E : Finset X) :
    (∑ x, bit E x) = E.card := by
  simp only [bit,← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]

theorem trim_change {E F : Finset (Tuple V k)} (h : F ⊆ E) (g : Equiv.Perm V) :
    changeSum F g ≤ changeSum E g + 2 * ((E.card : ℝ) - F.card) := by
  let D (x : Tuple V k) := bit E x - bit F x
  have hp (x) : 0 ≤ D x := by
    by_cases hx : x ∈ F
    · simp [D, bit, hx, h hx]
    · unfold D bit
      simp only [hx,↓reduceIte, sub_zero]
      split <;> norm_num
  have hd : (∑ x, D x) = (E.card : ℝ) - F.card := by
    unfold D
    rw [sum_sub_distrib, bit_sum, bit_sum]
  have ha (x y) : |bit F x - bit F y| ≤ |bit E x - bit E y| + (D x + D y) := by
    have hh := abs_le.mp (le_refl |bit E x - bit E y|)
    have hx := hp x
    have hy := hp y
    unfold D at hx hy ⊢
    rw [abs_le]
    constructor <;> linarith only [hh.1, hh.2, hx, hy]
  have hu := sum_le_sum (s := univ) fun x _ => ha x (onTuple k g x)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp (onTuple k g) D, hd,← two_mul] at hu
  exact hu

theorem trim_boundary {E F : Finset (Tuple V k)} (h : F ⊆ E) (ρ : Prob V) :
    boundary ρ F ≤ boundary ρ E + 2 * ((E.card : ℝ) - F.card) := by
  have hu := sum_le_sum (s := univ) fun g _ =>
    mul_le_mul_of_nonneg_left (trim_change h g) (ρ.nonneg g)
  simp only [mul_add, sum_add_distrib,← sum_mul, ρ.total, one_mul] at hu
  exact hu

end Four

end

-- TrimHeavy.lean
section

/-! # Discarding all projections with too many completions -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ} {σ : Prob V} {δ a b : ℝ}

/-- Heavy fibres over a projection onto r coordinates. -/
def heavy (E : Finset (Tuple V k)) (a : ℝ) (i : Fin r ↪ Fin k) : Finset (Tuple V r) :=
  univ.filter fun x => (1 + a) * E.card / Fintype.card (Tuple V r) <
    ((E.filter fun z => i.trans z = x).card : ℝ)

/-- The filtered set `E.filter fun z => i.trans z ∈ heavy E a i` used by `Four`. -/
def discard (E : Finset (Tuple V k)) (a : ℝ) (i : Fin r ↪ Fin k) :=
  E.filter fun z => i.trans z ∈ heavy E a i

/-- The proj seven given by `Σ r : Fin 7, Fin r.val ↪ Fin 7`. -/
abbrev ProjSeven := Σ r : Fin 7, Fin r.val ↪ Fin 7

/-- The trim out given by `univ.biUnion (fun p : ProjSeven => discard E a p.2)`. -/
def trimOut (E : Finset (Tuple V 7)) (a : ℝ) : Finset (Tuple V 7) :=
  univ.biUnion (fun p : ProjSeven => discard E a p.2)

/-- The trim given by `E \ trimOut E a`. -/
def trim (E : Finset (Tuple V 7)) (a : ℝ) : Finset (Tuple V 7) := E \ trimOut E a

end
end Four

end

-- TrimScales.lean
section

/-! # The natural size of a one-point completion -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V]

/-- The completion scale given by `E.card / (Fintype.card (Tuple V 6) : ℝ)`. -/
def completionScale (E : Finset (Tuple V 7)) : ℝ := E.card / (Fintype.card (Tuple V 6) : ℝ)

end
end Four

end

end BabaiDiameter

namespace BabaiDiameter

-- DistSample.lean
section

/-! # An upper variance bound for a sum sampled without replacement

Subtracting the population mean makes all off-diagonal terms
nonpositive by exchangeability and the vanishing of the total. -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}

theorem one_sample (f : V → ℝ) (z : V) :
    (unif V).E (fun g => f (g z)) = (Fintype.card V : ℝ)⁻¹ * ∑ v, f v := by
  have hz : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have he (w : V) : (unif V).E (fun g => f (g w)) = (unif V).E (fun g => f (g z)) := by
    rw [← e_right (swap z w) (fun g => f (g z))]
    simp only [Perm.mul_apply, swap_apply_left]
  have h : (Fintype.card V : ℝ) * (unif V).E (fun g => f (g z)) = ∑ v, f v := by
    calc
      _ = ∑ w, (unif V).E (fun g => f (g w)) := by
        simp_rw [he]
        rw [sum_const, card_univ, nsmul_eq_mul]
      _ = (unif V).E (fun g => ∑ w, f (g w)) := (e_sum _ _ (fun w g => f (g w))).symm
      _ = _ := by simp only [Equiv.sum_comp _ f, E_const]
  rw [← h, inv_mul_cancel_left₀ hz.ne']

theorem sample_mean (U : Finset V) (f : V → ℝ) :
    (unif V).E (fun g => ∑ z ∈ U, f (g z)) =
      U.card * ((Fintype.card V : ℝ)⁻¹ * ∑ v, f v) := by
  rw [e_sum _ U (fun z g => f (g z))]
  simp only [one_sample f, sum_const, nsmul_eq_mul]

theorem offdiag (f : V → ℝ) (hf : ∑ z, f z = 0) {z w : V} (hzw : z ≠ w) :
    (unif V).E (fun g => f (g z) * f (g w)) ≤ 0 := by
  let c (v : V) := (unif V).E (fun g => f (g z) * f (g v))
  have he : ∑ v, c v = 0 := by
    unfold c
    rw [← e_sum _ univ (fun v g => f (g z) * f (g v))]
    simp only [← mul_sum, Equiv.sum_comp _ f, hf, mul_zero, E_const]
  by_contra! hp
  change 0 < c w at hp
  have hc (v : V) : 0 ≤ c v := by
    by_cases hv : v = z
    · subst v
      exact e_nn _ fun _ => mul_self_nonneg _
    · have hh : swap w v z = z := swap_apply_of_ne_of_ne hzw (Ne.symm hv)
      have h : c v = c w := by
        unfold c
        rw [← e_right (swap w v) (fun g => f (g z) * f (g w))]
        simp only [Perm.mul_apply, hh, swap_apply_left]
      exact h.symm ▸ hp.le
  exact hp.not_ge ((single_le_sum (fun v _ => hc v) (mem_univ w)).trans_eq he)

lemma sample_sq_zero (U : Finset V) (f : V → ℝ) (hf : ∑ z, f z = 0) :
    (unif V).E (fun g => (∑ z ∈ U, f (g z)) ^ 2) ≤
      U.card * ((Fintype.card V : ℝ)⁻¹ * ∑ v, f v ^ 2) := by
  have he (z : V) (hz : z ∈ U) :
      (∑ w ∈ U, (unif V).E (fun g => f (g z) * f (g w))) ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ v, f v ^ 2 := by
    refine le_trans (b := ∑ w ∈ U, if z = w then
      (unif V).E (fun g => f (g z) ^ 2) else 0) ?_ ?_
    · refine sum_le_sum fun w _ => ?_
      split
      · rename_i h
        subst w
        simp only [sq, le_refl]
      · rename_i h
        exact offdiag f hf h
    · rw [sum_ite_eq_of_mem U z (fun _ => (unif V).E (fun g => f (g z) ^ 2)) hz,
        one_sample (fun v => f v ^ 2) z]
  have hh := sum_le_sum he
  rw [sum_const, nsmul_eq_mul] at hh
  refine le_trans ?_ hh
  have hrow (z : V) : (∑ w ∈ U, (unif V).E (fun g => f (g z) * f (g w))) =
      (unif V).E (fun g => ∑ w ∈ U, f (g z) * f (g w)) :=
    (e_sum _ U (fun w g => f (g z) * f (g w))).symm
  simp_rw [hrow]
  rw [← e_sum _ U (fun z g => ∑ w ∈ U, f (g z) * f (g w))]
  exact le_of_eq (congrArg (unif V).E (funext fun g => by rw [sq, sum_mul]; simp only [mul_sum]))

theorem sample_variance (U : Finset V) (f : V → ℝ) (m : ℝ)
    (hm : (Fintype.card V : ℝ) * m = ∑ v, f v) :
    (unif V).E (fun g => ((∑ z ∈ U, f (g z)) - U.card * m) ^ 2) ≤
      U.card * ((Fintype.card V : ℝ)⁻¹ * ∑ v, f v ^ 2) := by
  let F := fun z => f z - m
  have hF : ∑ z, F z = 0 := by
    unfold F
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, hm, sub_self]
  have hs : ∑ z, F z ^ 2 ≤ ∑ z, f z ^ 2 := by
    simp only [F, sub_sq, sum_add_distrib, sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const, nsmul_eq_mul, card_univ,← hm]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (sq_nonneg m)]
  have he := sample_sq_zero U F hF
  simp only [F, sum_sub_distrib, sum_const, nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity)) (Nat.cast_nonneg _))

end
end Four.Dist

end

-- DistSampleError.lean
section

/-! # Sampling bounds under an almost uniform law -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}

theorem sample_transfer (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V : ℝ) ^ (-50 : ℝ)))
    (U : Finset V) (f : V → ℝ) (hf : ∀ v, |f v| ≤ 1) {r : ℕ} (hr : r ≤ 2) :
    |σ.E (fun g => (∑ z ∈ U, f (g z)) ^ r) -
      (unif V).E (fun g => (∑ z ∈ U, f (g z)) ^ r)| ≤ 1 / (Fintype.card V : ℝ) ^ 2 := by
  let X := fun z (g : Perm V) => f (g z)
  have hl (z : V) : LocalOn (insert z ∅) (X z) :=
    fun g h he => congrArg f (he z (mem_insert_self _ _))
  have ht := transfer_power (err_of_close hσ) (by omega) U X
    (fun z g => hf (g z)) r (S := ∅) (by rw [card_empty]; omega) hl
  have hn' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have hp : (0 : ℝ) < Fintype.card V := zero_lt_one.trans_le hn'
  refine ht.trans ?_
  calc
    _ ≤ (Fintype.card V : ℝ) ^ r * (Fintype.card V : ℝ) ^ (-50 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _)) _) (by positivity)
    _ ≤ (Fintype.card V : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hn'
      linarith only [show (r : ℝ) ≤ 2 by exact_mod_cast hr]
    _ = _ := by rw [Real.rpow_neg hp.le, Real.rpow_two, one_div]

theorem samples (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V : ℝ) ^ (-50 : ℝ)))
    (U : Finset V) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) :
    let m := (Fintype.card V : ℝ)⁻¹ * ∑ v, f v
    let v := (Fintype.card V : ℝ)⁻¹ * ∑ v, f v ^ 2
    let a := (U.card : ℝ) * m
    let X := fun g : Perm V => ∑ z ∈ U, f (g z)
    let e := 1 / (Fintype.card V : ℝ) ^ 2
    a - e ≤ σ.E X ∧ σ.E (fun g => X g ^ 2) ≤ a ^ 2 + U.card * v + e ∧
      σ.E (fun g => (X g - a) ^ 2) ≤ U.card * v + e := by
  intro m v a X e
  have hn' : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hm : (Fintype.card V : ℝ) * m = ∑ z, f z := mul_inv_cancel_left₀ hn'.ne' _
  have hb : 0 ≤ m := mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
  have hb' : m ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hn').mp
    rw [hm, mul_one]
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using
      (sum_le_sum (s := univ) (fun z _ => hf' z))
  have hvar : (unif V).E (fun g => (X g - a) ^ 2) ≤ U.card * v := sample_variance U f m hm
  have hmean : (unif V).E X = a := sample_mean U f
  have hsquare : (unif V).E (fun g => X g ^ 2) ≤ a ^ 2 + U.card * v := by
    have he : (unif V).E (fun g => (X g - a) ^ 2) =
        (unif V).E (fun g => X g ^ 2) - a ^ 2 := by
      have h (g : Perm V) : (X g - a) ^ 2 = X g ^ 2 - (2 * a * X g - a ^ 2) := by ring
      simp only [h, E_sub, E_mul, E_const, hmean]
      ring
    linarith only [he, hvar]
  have hunit (z : V) : |f z| ≤ 1 := (abs_of_nonneg (hf _)).trans_le (hf' z)
  have ht₁ := sample_transfer hn hσ U f hunit (r := 1) (by decide)
  simp only [pow_one] at ht₁
  have ht₂ := sample_transfer hn hσ U f hunit (r := 2) le_rfl
  have ht₃ := sample_transfer hn hσ U (fun z => f z - m)
    (fun z => abs_le.mpr (by constructor <;> linarith only [hf z, hf' z, hb, hb'])) (r := 2) le_rfl
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at ht₃
  change |σ.E X - (unif V).E X| ≤ e at ht₁
  change |σ.E (fun g => X g ^ 2) - (unif V).E (fun g => X g ^ 2)| ≤ e at ht₂
  change |σ.E (fun g => (X g - a) ^ 2) - (unif V).E (fun g => (X g - a) ^ 2)| ≤ e at ht₃
  exact ⟨by linarith only [(abs_le.mp ht₁).1, hmean],
    by linarith only [(abs_le.mp ht₂).2, hsquare],
    by linarith only [(abs_le.mp ht₃).2, hvar]⟩

end
end Four.Dist

end

-- GrowColumn.lean
section

/-! # Occupancy after one expansion

For a given endpoint take half the sum of the two incidence indicators.
The inequality 1_{j>0} ≥ (3j-j²)/2 for natural j only needs two moments.
The diagonal part of the second moment counts common edges. -/
namespace Four.Grow
open Finset Law Law.Prob LowDegree Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}
  {A B : Finset (V × V)} {D : ℝ}

/-- The column given by `(bit A (z, x) + bit B (z, x)) / 2`. -/
def column (A B : Finset (V × V)) (x z : V) : ℝ :=
  (bit A (z, x) + bit B (z, x)) / 2

/-- The sum over `z` of `bit A (z, x)`. -/
def col (A : Finset (V × V)) (x : V) : ℝ := ∑ z, bit A (z, x)

/-- The sum over `z` of `bit A (z, x) * bit B (z, x)`. -/
def common (A B : Finset (V × V)) (x : V) : ℝ := ∑ z, bit A (z, x) * bit B (z, x)

omit [Fintype V] in
lemma col_unit (A B : Finset (V × V)) (x z : V) :
    0 ≤ column A B x z ∧ column A B x z ≤ 1 := by
  unfold column bit
  split_ifs <;> norm_num

lemma col_sum (A B : Finset (V × V)) (x : V) :
    ∑ z, column A B x z = (col A x + col B x) / 2 := by
  simp only [column, col,← sum_div, sum_add_distrib]

lemma col_square (A B : Finset (V × V)) (x : V) :
    ∑ z, column A B x z ^ 2 = (col A x + col B x + 2 * common A B x) / 4 := by
  have he (z : V) : column A B x z ^ 2 =
      (bit A (z, x) + bit B (z, x) + 2 * (bit A (z, x) * bit B (z, x))) / 4 := by
    unfold column bit
    split_ifs <;> norm_num
  simp only [he, col, common,← sum_div, sum_add_distrib,← mul_sum]

omit [Fintype V] in
lemma incoming_map (A : Finset (V × V)) (S : Finset V) (g : Perm V) (x : V) :
    (incoming A (S.map g.toEmbedding) 1 x : ℝ) = ∑ z ∈ S, bit A (g z, x) := by
  simp only [incoming, sum_map, Perm.one_apply, Equiv.toEmbedding_apply, bit, Nat.cast_sum]
  exact sum_congr rfl fun z _ => by by_cases hz : (g z, x) ∈ A <;> simp [hz]

lemma occupied (A B : Finset (V × V)) (S : Finset V) (g : Perm V) (x : V) :
    let X := ∑ z ∈ S, column A B x (g z)
    3 * X - 2 * X ^ 2 ≤ bit (expandSet (S.map g.toEmbedding) A B) x := by
  intro X
  let J := incoming A (S.map g.toEmbedding) 1 x + incoming B (S.map g.toEmbedding) 1 x
  have he : (J : ℝ) = 2 * X := by
    unfold J X column
    rw [Nat.cast_add, incoming_map, incoming_map,← sum_div, sum_add_distrib]
    ring
  unfold bit
  split
  · rename_i h
    have hp : 0 < J := (mem_expandSet _ _ _ _).mp h
    by_cases h1 : J = 1
    · rw [h1, Nat.cast_one] at he
      rw [show X = 1 / 2 by linarith only [he]]
      norm_num
    · have hx : 1 ≤ X := by
        linarith only [he, show (2 : ℝ) ≤ J by exact_mod_cast (show 2 ≤ J by omega)]
      nlinarith only [hx]
  · rename_i h
    have hz : J = 0 := Nat.eq_zero_of_not_pos (fun hJ => h ((mem_expandSet _ _ _ _).mpr hJ))
    rw [hz, Nat.cast_zero] at he
    rw [show X = 0 by linarith only [he]]
    norm_num

theorem one_column (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V : ℝ) ^ (-50 : ℝ)))
    (S : Finset V) (x : V) (ha : col A x ≤ D) (hb : col B x ≤ D) :
    let n : ℝ := Fintype.card V
    let r := (S.card : ℝ) / n
    r * (col A x + col B x) - r * common A B x - (2 * (r * D) ^ 2 + 5 * (1 / n ^ 2)) ≤
      σ.E (fun g => bit (expandSet (S.map g.toEmbedding) A B) x) := by
  intro n r
  let X (g : Perm V) := ∑ z ∈ S, column A B x (g z)
  let m := (S.card : ℝ) * (n⁻¹ * ∑ z, column A B x z)
  have hr : 0 ≤ r := by unfold r n; positivity
  have he : m = r * ((col A x + col B x) / 2) := by unfold m r; rw [col_sum,
    div_eq_mul_inv (S.card : ℝ) n, mul_assoc]
  have hp : 0 ≤ m := by
    unfold m n
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (sum_nonneg fun z _ => (col_unit A B x z).1))
  have hu : m ^ 2 ≤ (r * D) ^ 2 := by
    apply pow_le_pow_left₀ hp
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha, hb]) hr
  have hh : (S.card : ℝ) * (n⁻¹ * ∑ z, column A B x z ^ 2) =
      r * ((col A x + col B x + 2 * common A B x) / 4) := by
    unfold r
    rw [col_square, div_eq_mul_inv (S.card : ℝ) n, mul_assoc]
  obtain ⟨h₁, h₂, _⟩ := Dist.samples hn hσ S (column A B x)
    (fun z => (col_unit A B x z).1) (fun z => (col_unit A B x z).2)
  change m - 1 / n ^ 2 ≤ σ.E X at h₁
  change σ.E (fun g => X g ^ 2) ≤ m ^ 2 + (S.card : ℝ) *
    (n⁻¹ * ∑ z, column A B x z ^ 2) + 1 / n ^ 2 at h₂
  rw [hh] at h₂
  refine le_trans (b := σ.E (fun g => 3 * X g - 2 * X g ^ 2)) ?_
    (Dist.e_mono _ fun g => occupied A B S g x)
  rw [E_sub, E_mul, E_mul]
  linarith only [he, hu, h₁, h₂]

end
end Four.Grow

end

-- GrowAverage.lean
section

/-! # Overlap and edge counts for two independent graph labels -/
namespace Four.Grow
open Finset Law Law.Prob LowDegree Five
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {A : Family V} {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d a ε : ℝ}

/-- The mean given by `(Fintype.card I : ℝ)⁻¹ * ∑ i, f i`. -/
def mean (f : I → ℝ) := (Fintype.card I : ℝ)⁻¹ * ∑ i, f i

lemma all_edges (G : Finset (V × V)) : (∑ x, ∑ z, bit G (z, x)) = (G.card : ℝ) := by
  have h : (∑ z, bit G z) = (G.card : ℝ) := by
    unfold bit
    rw [← sum_filter]
    simp
  rw [Fintype.sum_prod_type_right] at h
  exact h

/-- The sum over `x` of `∑ z, bit G (z, x) * bit H (z, x)`. -/
def overlap (G H : Finset (V × V)) := ∑ x, ∑ z, bit G (z, x) * bit H (z, x)

end
end Four.Grow

end

-- GrowFixed.lean
section

/-! # A fixed set and two fixed graphs -/
namespace Four.Grow
open Finset Law Law.Prob Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}
  {A B : Finset (V × V)} {D d t : ℝ} {S U : Finset V}

lemma bit_card (U : Finset V) : (∑ x, bit U x) = (U.card : ℝ) := by
  unfold bit
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]

theorem expected_size (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V : ℝ) ^ (-50 : ℝ)))
    (S : Finset V) (ha : ∀ x, col A x ≤ D) (hb : ∀ x, col B x ≤ D) :
    let n : ℝ := Fintype.card V
    let r := (S.card : ℝ) / n
    r * ((A.card : ℝ) + B.card) - r * overlap A B - n * (2 * (r * D) ^ 2 + 5 * (1 / n ^ 2)) ≤
      σ.E (fun g => ((expandSet (S.map g.toEmbedding) A B).card : ℝ)) := by
  intro n r
  have h := sum_le_sum (s := univ) fun x _ => one_column hn hσ S x (ha x) (hb x)
  rw [← Dist.e_sum σ univ
    (fun x g => bit (expandSet (S.map g.toEmbedding) A B) x)] at h
  simp only [bit_card, sum_sub_distrib,← mul_sum, sum_add_distrib,
    col, all_edges, sum_const, card_univ, nsmul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  unfold r n common overlap
  ring

end
end Four.Grow

end

-- DisplaceCount.lean
section

/-!
# Incidences for the displacement lemma

A configuration is the restriction of a word to U. We count ordered
images instead of subsets. This gives a simple upper bound by the number
of all functions on U and the same degree doubling as for subsets.

The word may be required to fix a prescribed set F throughout. This
allows direct use inside a pointwise stabilizer.
-/
namespace Seventeen
open Finset Equiv WordBall
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/--
The filtered set `((ball A R).filter fun g => ∀ z ∈ F, g z = z).image fun g u => g u` used by
`Seventeen`.
-/
def configs (A : Finset (Perm X)) (U F : Finset X) (R : ℕ) : Finset (↥U → X) :=
  ((ball A R).filter fun g => ∀ z ∈ F, g z = z).image fun g u => g u

/-- The filtered set `(M.filter fun f => x ∈ univ.image f).card` used by `Seventeen`. -/
def degree (U : Finset X) (M : Finset (↥U → X)) (x : X) :=
  (M.filter fun f => x ∈ univ.image f).card

variable {A : Finset (Perm X)} {U F V : Finset X} {R W : ℕ}

lemma mem_configs {f : ↥U → X} :
    f ∈ configs A U F R ↔ ∃ g ∈ ball A R, (∀ z ∈ F, g z = z) ∧ (fun u : ↥U => g u) = f := by
  simp only [configs, mem_image, mem_filter, and_assoc]

omit [Fintype X] in
lemma incidence (U : Finset X) (M : Finset (↥U → X)) (Z : Finset X) :
    (∑ x ∈ Z, degree U M x) = ∑ f ∈ M, (Z ∩ univ.image f).card := by
  calc
    _ = ∑ x ∈ Z, ∑ f ∈ M, if x ∈ univ.image f then 1 else 0 := by
      simp [degree]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, sum_const]
      simp

omit [Fintype X] in
lemma degree_lower (U : Finset X) (M : Finset (↥U → X)) (Z : Finset X)
    {d : ℕ} (hd : ∀ x ∈ Z, d ≤ degree U M x) :
    Z.card * d ≤ U.card * M.card := by
  calc
    _ = ∑ _x ∈ Z, d := by simp
    _ ≤ ∑ x ∈ Z, degree U M x := sum_le_sum hd
    _ ≤ ∑ _f ∈ M, U.card := by
      rw [incidence]
      refine sum_le_sum fun f _ => ?_
      exact (card_le_card inter_subset_right).trans
        (card_image_le.trans (by simp))
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype X] in
lemma degree_upper (U : Finset X) (M : Finset (↥U → X)) (Z : Finset X)
    (hhit : ∀ f ∈ M, (Z ∩ univ.image f).Nonempty)
    {d : ℕ} (hd : ∀ x ∈ Z, degree U M x ≤ d) :
    M.card ≤ Z.card * d := by
  calc
    _ = ∑ _f ∈ M, 1 := by simp
    _ ≤ ∑ x ∈ Z, degree U M x := by
      rw [incidence]
      exact sum_le_sum fun f hf => card_pos.mpr (hhit f hf)
    _ ≤ ∑ _x ∈ Z, d := sum_le_sum hd
    _ = _ := by simp

lemma degree_step (U : Finset X) (R : ℕ) {x y : X}
    {a : Perm X} (ha : a ∈ ball A W) (hfix : ∀ z ∈ F, a z = z) (hxy : a x = y) :
    degree U (configs A U F R) x ≤ degree U (configs A U F (W + R)) y := by
  unfold degree
  refine card_le_card_of_injOn (fun f : ↥U → X => a ∘ f) ?_ ?_
  · intro f hf
    obtain ⟨hf, hx⟩ := mem_filter.mp hf
    obtain ⟨g, hg, hg', rfl⟩ := mem_configs.mp hf
    refine mem_filter.mpr ⟨mem_configs.mpr ⟨a * g, mul_mem ha hg,?_, rfl⟩,?_⟩
    · intro z hz
      rw [Perm.mul_apply, hg' z hz, hfix z hz]
    · obtain ⟨u, hu, hu'⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨u, hu, (congrArg a hu').trans hxy⟩
  · exact fun _ _ _ _ he => funext fun u => a.injective (congrFun he u)

omit [Fintype X] [DecidableEq X] in
lemma avoids_fixed {g : Perm X} (hfix : ∀ z ∈ F, g z = z) {x : X}
    (hx : x ∉ F) : g x ∉ F := by
  intro h
  exact hx ((g.injective (hfix (g x) h)) ▸ h)

lemma config_hits (hU : ∀ x ∈ U, x ∉ F)
    (hh : ∀ g ∈ ball A R, (∀ z ∈ F, g z = z) → ∃ x ∈ U, g x ∈ V) :
    ∀ f ∈ configs A U F R, ((V \ F) ∩ univ.image f).Nonempty := by
  intro f hf
  obtain ⟨g, hg, hg', rfl⟩ := mem_configs.mp hf
  obtain ⟨x, hx, hv⟩ := hh g hg hg'
  exact ⟨g x, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv, avoids_fixed hg' (hU x hx)⟩,
    mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩⟩

end
end Seventeen

end

-- DisplaceGrowth.lean
section

/-! # Doubling the degree at each step until the forbidden set is missed -/
namespace Seventeen
open Finset Equiv WordBall
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {W k : ℕ}

lemma degree_start (A : Finset (Perm X)) (hu : 0 < U.card) (hU : ∀ x ∈ U, x ∉ F) :
    ∃ x ∉ F, 1 ≤ degree U (configs A U F 0) x := by
  obtain ⟨x, hx⟩ := card_pos.mp hu
  refine ⟨x, hU x hx, card_pos.mpr ?_⟩
  refine ⟨(fun u : ↥U => (u.val : X)), mem_filter.mpr ⟨?_,?_⟩⟩
  · exact mem_configs.mpr ⟨1, one_mem A _, fun _ _ => rfl, rfl⟩
  · exact mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩

end Seventeen

end

-- DisplaceRadius.lean
section

/-! # Logarithmic radius for displacing a set -/
namespace Seventeen
open Real

/-- The steps given by `1 + ⌈(u : ℝ) * log n / log 2⌉₊`. -/
noncomputable def steps (u n : ℕ) := 1 + ⌈(u : ℝ) * log n / log 2⌉₊

end Seventeen

end

-- DisplaceTuple.lean
section

/-! # Word bounds on tuples and pointwise stabilizers

The tuple bound realizes any given permutation on at most k points.
Conversely, the step from k to k+1 requires one more point to be moved
inside a pointwise stabilizer.
-/
namespace Seventeen
open Finset Equiv WordBall LowDegree
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {k W R : ℕ}

/-- The uniform condition `∀ x y : Tuple X k, ∃ g ∈ ball A W, onTuple k g x = y`. -/
def Routes (A : Finset (Perm X)) (k W : ℕ) : Prop :=
  ∀ x y : Tuple X k, ∃ g ∈ ball A W, onTuple k g x = y

theorem Routes.realize (h : Routes A k W) (hk : k ≤ Fintype.card X) (hF : F.card ≤ k)
    (g : Perm X) : ∃ a ∈ ball A W, ∀ z ∈ F, a z = g z := by
  obtain ⟨T, hT, _, ht⟩ := exists_subsuperset_card_eq (subset_univ F) hF
    (by rwa [card_univ] : k ≤ (univ : Finset X).card)
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans ht)).symm
  let x : Tuple X k := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨a, ha, he⟩ := h x (onTuple k g x)
  refine ⟨a, ha, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨z, hT hz⟩
  have hu : a (e i).val = g (e i).val := DFunLike.congr_fun he i
  rwa [hi] at hu

theorem Routes.pin (h : Routes A k W) (hk : k ≤ Fintype.card X) (hF : F.card < k) :
    ∀ x ∉ F, ∀ y ∉ F, ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y := by
  intro x hx y hy
  obtain ⟨g, hg, he⟩ := h.realize hk
    ((card_insert_le x F).trans hF) (swap x y)
  refine ⟨g, hg, fun z hz => ?_, (he x (mem_insert_self _ _)).trans (swap_apply_left _ _)⟩
  exact (he z (mem_insert_of_mem hz)).trans
    (swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hy (h ▸ hz)))

theorem Routes.succ (h : Routes A k W)
    (hm : ∀ F : Finset X, F.card = k → ∀ x ∉ F, ∀ y ∉ F, x ≠ y →
      ∃ g ∈ ball A R, (∀ z ∈ F, g z = z) ∧ g x = y) :
    Routes A (k + 1) (W + R) := by
  intro x y
  let p := (Fin.succEmb k).trans x
  let q := (Fin.succEmb k).trans y
  obtain ⟨a, ha, he⟩ := h p q
  have hu (i : Fin k) : a (x i.succ) = y i.succ := DFunLike.congr_fun he i
  let F := univ.image q
  have hc : F.card = k := by unfold F; rw [card_image_of_injective _ q.injective, card_univ,
    Fintype.card_fin]
  have hx : a (x 0) ∉ F := by
    intro hh
    obtain ⟨i, _, hi⟩ := mem_image.mp hh
    exact Fin.succ_ne_zero i (x.injective (a.injective ((hu i).trans hi)))
  have hy : y 0 ∉ F := by
    intro hh
    obtain ⟨i, _, hi⟩ := mem_image.mp hh
    exact Fin.succ_ne_zero i (y.injective hi)
  have hb : ∃ b ∈ ball A R, (∀ z ∈ F, b z = z) ∧ b (a (x 0)) = y 0 := by
    by_cases hf : a (x 0) = y 0
    · exact ⟨1, one_mem _ _, fun _ _ => rfl, hf⟩
    · exact hm F hc _ hx _ hy hf
  obtain ⟨b, hb, hfix, h₀⟩ := hb
  rw [Nat.add_comm]
  refine ⟨b * a, mul_mem hb ha, Function.Embedding.ext ?_⟩
  intro i
  change b (a (x i)) = y i
  cases i using Fin.cases with
  | zero => exact h₀
  | succ i =>
    rw [hu i]
    exact hfix _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)

omit [Fintype X] [DecidableEq X] in
theorem pair_map {x y u v : X}
    (hx : x ∉ F) (hy : y ∉ F) (hxy : x ≠ y) (hu : u ∉ U) (hv : v ∉ U)
    (huv : u ≠ v) (hsize : F.card ≤ U.card) :
    ∃ p : Perm X, p x = u ∧ p y = v ∧ ∀ z ∈ F, p z ∈ U := by
  classical
  obtain ⟨T, ht, he⟩ := exists_subset_card_eq hsize
  obtain ⟨p, hp⟩ := Perm.exists_map_finset_eq F T he.symm
  have hz (z : X) (h : z ∈ F) : p z ∈ U := ht (hp ▸ mem_map.mpr ⟨z, h, rfl⟩)
  let q := swap (p x) u * p
  have hq : q x = u := swap_apply_left _ _
  have hqz (z : X) (h : z ∈ F) : q z ∈ U := by
    change swap (p x) u (p z) ∈ U
    rw [swap_apply_of_ne_of_ne (fun h' : p z = p x => hx (p.injective h' ▸ h))
      (fun h' : p z = u => hu (h' ▸ hz z h))]
    exact hz z h
  refine ⟨swap (q y) v * q,?_, swap_apply_left _ _,?_⟩
  · change swap (q y) v (q x) = u
    rw [swap_apply_of_ne_of_ne (fun h => hxy (q.injective h)) (fun h => huv (hq.symm.trans h)), hq]
  · intro z h
    change swap (q y) v (q z) ∈ U
    rw [swap_apply_of_ne_of_ne (fun h' : q z = q y => hy (q.injective h' ▸ h))
      (fun h' : q z = v => hv (h' ▸ hqz z h))]
    exact hqz z h

end Seventeen

end

-- DisplacePosition.lean
section

/-!
# Positioning the fixed points for Proposition 17

The three unprescribed points are moved away from the exceptional
cycles inside the stabilizer of the prescribed images. A simultaneous
move sending the two chosen points to one another now suffices for
the tuple induction.
-/
namespace Seventeen
open Finset Equiv WordBall
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {k W R : ℕ} {x y x₀ y₀ : X}

/-- The position length given by `(1 + ⌊8 * Real.log n⌋₊) * W`. -/
noncomputable def positionLength (n W : ℕ) : ℕ := (1 + ⌊8 * Real.log n⌋₊) * W

end Seventeen

end

-- DisplaceIteration.lean
section

/-! # Iterating the tuple step in Proposition 17 -/
namespace Seventeen
open Finset WordBall LowDegree Sixteen Equiv Real

/-- The factor given by `4 + 2 * ⌊8 * log n⌋₊`. -/
noncomputable def factor (n : ℕ) : ℕ := 4 + 2 * ⌊8 * log n⌋₊

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U V : Finset X} {k K W R : ℕ} {x₀ y₀ : X}

lemma Routes.mono (h : Routes A k W) (hr : W ≤ R) : Routes A k R := by
  intro x y
  obtain ⟨g, hg, he⟩ := h x y
  exact ⟨g, ball_mono hr hg, he⟩

end Seventeen

end

end BabaiDiameter

namespace BabaiDiameter

-- OrderPowerCycles.lean
section

/-! # Point periods of a permutation -/
namespace Seventeen
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Taking the order of the cycle also gives the right period at a fixed point. -/
theorem power_fixes (h : Perm V) (x : V) (m : ℕ) :
    (h ^ m) x = x ↔ orderOf (h.cycleOf x) ∣ m := by
  rw [← h.cycleOf_pow_apply_self x m, orderOf_dvd_iff_pow_eq_one]
  by_cases hx : h x = x
  · simp [(h.cycleOf_eq_one_iff).mpr hx]
  · exact ((h.isCycle_cycleOf hx).pow_eq_one_iff'
      (show h.cycleOf x x ≠ x by rwa [h.cycleOf_apply_self])).symm

theorem period_le (h : Perm V) (x : V) : orderOf (h.cycleOf x) ≤ Fintype.card V := by
  by_cases hx : h x = x
  · rw [(h.cycleOf_eq_one_iff).mpr hx, orderOf_one]
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  · rw [(h.isCycle_cycleOf hx).orderOf]
    exact card_le_univ _

theorem period_dvd (h : Perm V) (x : V) : orderOf (h.cycleOf x) ∣ orderOf h :=
  h.orderOf_cycleOf_dvd_orderOf x

/-- All points on a cycle have the same period and the same fixed-point
status under a given power. -/
theorem period_class (h : Perm V) (m : ℕ) (x : V) (hx : x ∉ (h ^ m).supportFinset) :
    orderOf (h.cycleOf x) ≤
      ((((h ^ m).supportFinset)ᶜ).filter
        fun y => orderOf (h.cycleOf y) = orderOf (h.cycleOf x)).card :=
        by
  by_cases he : h x = x
  · have hmem : x ∈ (((h ^ m).supportFinset)ᶜ).filter
        (fun y => orderOf (h.cycleOf y) = orderOf (h.cycleOf x)) :=
      mem_filter.mpr ⟨mem_compl.mpr hx, rfl⟩
    exact le_trans (by rw [(h.cycleOf_eq_one_iff).mpr he, orderOf_one] : orderOf (h.cycleOf x) ≤ 1)
      (card_pos.mpr ⟨x, hmem⟩)
  · refine (h.isCycle_cycleOf he).orderOf.le.trans (card_le_card ?_)
    intro y hy
    have hy' := (Perm.mem_supportFinset_cycleOf_iff.mp hy).1.cycleOf_eq
    have hd := (power_fixes h x m).mp (Perm.notMem_supportFinset_iff.mp hx)
    have hdy : orderOf (h.cycleOf y) ∣ m := by rw [← hy']; exact hd
    exact mem_filter.mpr ⟨mem_compl.mpr (Perm.notMem_supportFinset_iff.mpr
      ((power_fixes h y m).mpr hdy)), congrArg orderOf hy'.symm⟩

end Seventeen

end

-- OrderPowerFactors.lean
section

/-! # Counting points carrying a full prime-power divisor

If d divides m but not m/p, then d retains the full exponent of p
in m. This avoids constructing the prime powers or multiplying them
in any particular order.
-/
namespace Seventeen
open Finset

theorem full_factor {d m p : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (hp : p.Prime) (hpm : p ∣ m) (hne : ¬ d ∣ m / p) :
    m.factorization p ≤ d.factorization p := by
  by_contra! hl
  have hd' : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hd
  have ht : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm) hp.pos
  apply hne
  rw [← Nat.factorization_le_iff_dvd hd' ht.ne']
  intro q
  rw [Nat.factorization_div hpm, hp.factorization, Finsupp.tsub_apply, Finsupp.single_apply]
  split
  · rename_i he
    subst q
    omega
  · rw [Nat.sub_zero]
    exact (Nat.factorization_le_iff_dvd hd' hm).mpr hd q

/-- A uniform lower bound on the sizes of the exceptional sets yields
a divisibility between the two products in the order estimate. -/
theorem order_prod_dvd {V : Type*} [Fintype V] {m s : ℕ} (d : V → ℕ)
    (hm : m ≠ 0) (hd : ∀ x, d x ∣ m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → s ≤ (univ.filter (fun x => ¬ d x ∣ m / p)).card) :
    m ^ s ∣ ∏ x, d x := by
  have hd' (x : V) : d x ≠ 0 := ne_zero_of_dvd_ne_zero hm (hd x)
  have hn : (∏ x, d x) ≠ 0 := prod_ne_zero_iff.mpr fun x _ => hd' x
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero s hm) hn]
  intro p
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
    Nat.factorization_prod_apply (fun x _ => hd' x)]
  by_cases hz : m.factorization p = 0
  · rw [hz, mul_zero]
    exact Nat.zero_le _
  · have hp : p.Prime := by
      by_contra he
      exact hz (Nat.factorization_eq_zero_of_not_prime m he)
    have hpm : p ∣ m := by
      by_contra he
      exact hz (Nat.factorization_eq_zero_of_not_dvd he)
    let U := univ.filter (fun x => ¬ d x ∣ m / p)
    calc
      _ ≤ U.card * m.factorization p := Nat.mul_le_mul_right _ (hs p hp hpm)
      _ = ∑ _x ∈ U, m.factorization p := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ U, (d x).factorization p :=
        sum_le_sum fun x hx => full_factor hm (hd x) hp hpm (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => Nat.zero_le _)

end Seventeen

end

-- OrderPowerSmall.lean
section

/-! # A nontrivial power with small support

Choose a minimum-support nonidentity power. For each prime divisor p
of the order M, the power with exponent M/p is a competitor. Comparing
p-adic exponents lets us use the same minimum for all primes.
-/
namespace Seventeen
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem minimum_support (h : Perm V) (ho : 1 < orderOf h) :
    ∃ m ≤ orderOf h, h ^ m ≠ 1 ∧
      (orderOf h) ^ (h ^ m).supportFinset.card ∣ ∏ x, orderOf (h.cycleOf x) := by
  let B := (range (orderOf h + 1)).filter fun i => h ^ i ≠ 1
  have h₁ : h ≠ 1 := by
    intro he
    rw [he, orderOf_one] at ho
    exact lt_irrefl _ ho
  have hb : 1 ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [pow_one]⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_image B (fun i => (h ^ i).supportFinset.card) ⟨1, hb⟩
  obtain ⟨hm₀, hm₁⟩ := mem_filter.mp hm
  refine ⟨m, Nat.le_of_lt_succ (mem_range.mp hm₀), hm₁,
    order_prod_dvd _ (by omega) (period_dvd h) ?_⟩
  intro p hp hpm
  have hq : 0 < orderOf h / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
  have hu : orderOf h / p < orderOf h := Nat.div_lt_self (by omega) hp.one_lt
  have hn : h ^ (orderOf h / p) ≠ 1 := by
    intro hh
    exact hu.not_ge (Nat.le_of_dvd hq (orderOf_dvd_iff_pow_eq_one.mpr hh))
  have hmem : orderOf h / p ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega), hn⟩
  have he : (h ^ (orderOf h / p)).supportFinset =
      univ.filter (fun x => ¬ orderOf (h.cycleOf x) ∣ orderOf h / p) := by
    ext x
    simp only [Perm.mem_supportFinset_iff, ne_eq, power_fixes, mem_filter, mem_univ, true_and]
  rw [← he]
  exact hmin _ hmem

theorem small_support_power (h : Perm V) (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (ho : (Fintype.card V) ^ r < orderOf h) :
    ∃ m ≤ orderOf h, h ^ m ≠ 1 ∧ r * (h ^ m).supportFinset.card < Fintype.card V := by
  have hn₀ : 0 < Fintype.card V := by omega
  have h₁ : 1 < orderOf h := lt_of_le_of_lt (one_le_pow₀ (by omega : 1 ≤ Fintype.card V) (n :=
    r)) ho
  obtain ⟨m, hm, he, hdiv⟩ := minimum_support h h₁
  have hpos : 0 < ∏ x, orderOf (h.cycleOf x) :=
    prod_pos fun _ _ => orderOf_pos _
  have hu : (orderOf h) ^ (h ^ m).supportFinset.card ≤ (Fintype.card V) ^ Fintype.card V := by
    refine le_trans (Nat.le_of_dvd hpos hdiv) ?_
    calc
      _ ≤ ∏ _ : V, Fintype.card V :=
        prod_le_prod (s := univ) (fun x _ => period_le h x)
      _ = _ := by rw [prod_const, card_univ]
  refine ⟨m, hm, he,?_⟩
  have hs : (h ^ m).supportFinset.card ≠ 0 := by
    intro hz
    exact he (Perm.supportFinset_eq_empty_iff.mp (card_eq_zero.mp hz))
  have hl := Nat.pow_lt_pow_left ho hs
  by_contra! hh
  rw [← pow_mul] at hl
  exact hl.not_ge (hu.trans (Nat.pow_le_pow_right hn₀ hh))

end Seventeen

end

-- OrderPowerEqual.lean
section

/-! # Many points of the same period outside a power's support -/
namespace Seventeen
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem equal_periods (h : Perm V) (m K : ℕ)
    (hn : K ^ 2 < Fintype.card V - (h ^ m).supportFinset.card) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card V ∧ d ∣ m ∧
      ∃ U : Finset V, K < U.card ∧
        ∀ x ∈ U, x ∉ (h ^ m).supportFinset ∧ orderOf (h.cycleOf x) = d := by
  let T := (h ^ m).supportFinsetᶜ
  let f (x : V) := orderOf (h.cycleOf x)
  let C (d : ℕ) := T.filter fun x => f x = d
  obtain ⟨d, hd⟩ : ∃ d, K < (C d).card := by
    by_contra! hsmall
    have hl (x : V) (hx : x ∈ T) : f x ∈ Icc 1 K :=
      mem_Icc.mpr ⟨orderOf_pos _, (period_class h m x (mem_compl.mp hx)).trans (hsmall (f x))⟩
    have hc : T.card ≤ K ^ 2 := by
      calc
        _ = ∑ d ∈ Icc 1 K, (C d).card := by
          unfold C
          rw [sum_card_fiberwise_eq_card_filter T (Icc 1 K) f, filter_eq_self.mpr hl]
        _ ≤ ∑ _d ∈ Icc 1 K, K := sum_le_sum fun d _ => hsmall d
        _ = _ := by rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, pow_two]
    exact hn.not_ge (by simpa only [T, card_compl] using hc)
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_le K |>.trans_lt hd)
  obtain ⟨hx', he⟩ := mem_filter.mp hx
  have hfix := (power_fixes h x m).mp (Perm.notMem_supportFinset_iff.mp (mem_compl.mp hx'))
  change orderOf (h.cycleOf x) = d at he
  refine ⟨d, he ▸ orderOf_pos _, he ▸ period_le h x, he ▸ hfix, C d, hd,?_⟩
  intro y hy
  obtain ⟨hy', he'⟩ := mem_filter.mp hy
  exact ⟨mem_compl.mp hy', he'⟩

end Seventeen

end

-- ShortPower.lean
section

/-! # Compress a power on a prescribed set of points

A single long power already fixes the desired points and sends the
distinguished point to its required image. Reduce its exponent modulo
a product of at most five periods. No coprimality is needed.
-/
namespace Seventeen
open Finset Equiv WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {U T : Finset V} {R c : ℕ} {h : Perm V}

theorem word_power (hh : h ∈ ball S R) (m : ℕ) : h ^ m ∈ ball S (R * m) := by
  induction m with
  | zero => rw [pow_zero]; exact one_mem S _
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mul_mem ih hh

theorem reduce_power (h : Perm V) (x : V) (m a : ℕ)
    (hx : orderOf (h.cycleOf x) ∣ a) : (h ^ (m%a)) x = (h ^ m) x := by
  have hf := (power_fixes h x (a * (m / a))).mpr (hx.trans (dvd_mul_right _ _))
  calc
    _ = (h ^ (m%a) * h ^ (a * (m / a))) x := by rw [Perm.mul_apply, hf]
    _ = _ := by rw [← pow_add, Nat.mod_add_div]

lemma period_product_bound (h : Perm V) (B : Finset V)
    (hb : B.card ≤ 3) (hn : 0 < Fintype.card V) :
    (∏ z ∈ B, orderOf (h.cycleOf z)) ≤ (Fintype.card V) ^ 3 := by
  calc
    _ ≤ ∏ _z ∈ B, Fintype.card V := Finset.prod_le_prod (fun z _ => period_le h z)
    _ = (Fintype.card V) ^ B.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hn hb

theorem short_power (h : Perm V) (m : ℕ) (x : V)
    (hu : U.Nonempty) (hc : ∀ z ∈ U, orderOf (h.cycleOf z) = c)
    (ht : (T \ U).card ≤ 3) :
    ∃ q ≤ (Fintype.card V) ^ 5, (h ^ q) x = (h ^ m) x ∧
      ∀ z ∈ T, (h ^ q) z = (h ^ m) z := by
  let a := orderOf (h.cycleOf x) * c * ∏ z ∈ T \ U, orderOf (h.cycleOf z)
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨u, hu'⟩ := hu
  have hc' : 0 < c := by rw [← hc u hu']; exact orderOf_pos _
  have hc'' : c ≤ Fintype.card V := by rw [← hc u hu']; exact period_le h u
  have hp : 0 < a := mul_pos (mul_pos (orderOf_pos _) hc')
    (prod_pos fun _ _ => orderOf_pos _)
  have ha : a ≤ (Fintype.card V) ^ 5 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (period_le h x) hc'')
      (period_product_bound h _ ht hn)).trans_eq ?_
    ring
  refine ⟨m%a, (Nat.mod_lt _ hp).le.trans ha, reduce_power h x m a ?_,?_⟩
  · exact (dvd_mul_right _ c).trans (dvd_mul_right _ _)
  · intro z hz
    apply reduce_power
    by_cases hu'' : z ∈ U
    · rw [hc z hu'']
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact (dvd_prod_of_mem (fun y => orderOf (h.cycleOf y)) (mem_sdiff.mpr ⟨hz, hu''⟩)).trans
        (dvd_mul_left _ _)

theorem short_move (hh : h ∈ ball S R) (m : ℕ) (x : V)
    (hu : U.Nonempty) (hc : ∀ z ∈ U, orderOf (h.cycleOf z) = c)
    (hs : Disjoint T (h ^ m).supportFinset) (ht : (T \ U).card ≤ 3) :
    ∃ b ∈ ball S (R * (Fintype.card V) ^ 5), b x = (h ^ m) x ∧ ∀ z ∈ T, b z = z := by
  obtain ⟨q, hq, hx, hf⟩ := short_power h m x hu hc ht
  exact ⟨h ^ q, ball_mono (Nat.mul_le_mul_left R hq) (word_power hh q), hx,
    fun z hz => (hf z hz).trans (Perm.notMem_supportFinset_iff.mp (disjoint_left.mp hs hz))⟩

end Seventeen

end

-- PropositionSeventeen.lean
section

/-! # Proposition 17. A word of order exceeding n²

The two branches are separated at order n^16. Both fit into a single
radius. The proof only requires 9-transitivity.
-/
namespace Seventeen
open WordBall Sixteen Real

theorem tuple_room {n : ℕ} {C : ℝ} (hL : 100000000 ≤ log n)
    (hc : 0 < C) (hu : C + 1 ≤ log n) : 2 * ⌈C * log n⌉₊ ^ 2 ≤ n := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := Sixteen.two_le n hL; omega)
  have h₀ : 0 < log n := by linarith only [hL]
  have he : (⌈C * log n⌉₊:ℝ) ≤ log n ^ 2 := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ C * log n),
      mul_le_mul_of_nonneg_right hu h₀.le, hL]
  have hh := (threshold n hL).2.1.trans
    ((rpow_le_rpow_of_exponent_le hn (by norm_num : (1 : ℝ) / 10000 ≤ 1)).trans_eq (rpow_one _))
  exact_mod_cast (show 2 * (⌈C * log n⌉₊:ℝ) ^ 2 ≤ n by
    linarith only [hh, pow_le_pow_left₀ (Nat.cast_nonneg _) he 2, pow_nonneg h₀.le 4])

end Seventeen

namespace WordBall
open Seventeen Sixteen Real Equiv

end WordBall

end

-- FinalRadius.lean
section

/-! # Combining the radii in the final diameter bound -/
namespace Diameter
open Real WordBall Equiv Seventeen

/-- The size given by `exp (A * log n * log (log n))`. -/
noncomputable def size (n : ℕ) (A : ℝ) : ℝ := exp (A * log n * log (log n))
/-- The radius given by `⌊(W : ℝ) * size n A⌋₊`. -/
noncomputable def radius (n W : ℕ) (A : ℝ) : ℕ := ⌊(W : ℝ) * size n A⌋₊

variable {n M R W : ℕ} {A B : ℝ}

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

/-- The uniform condition `∀ g ∈ alternatingGroup V, g ∈ ball S W`. -/
def Covers (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∀ g ∈ alternatingGroup V, g ∈ ball S W

lemma Covers.mono (h : Covers S W) (hR : W ≤ R) : Covers S R :=
  fun g hg => ball_mono hR (h g hg)

lemma Covers.subset {T : Finset (Perm V)} (h : Covers S W) (hs : S ⊆ T) : Covers T W := by
  intro g hg
  obtain ⟨l, hl, hw, hg⟩ := mem_ball.mp (h g hg)
  exact mem_ball.mpr ⟨l, fun z hz => hs (hl z hz), hw, hg⟩

end Diameter

end

-- RouteMass.lean
section

/-! # A tuple orbit supplies the ball size in Proposition 16 -/
namespace Seventeen
open Real WordBall Sixteen LowDegree Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {k W : ℕ}

theorem Routes.card_lower (h : Routes S k W) (hk : k ≤ Fintype.card V) :
    (Fintype.card V-k) ^ k ≤ (ball S W).card := by
  have hp : 0 < Fintype.card (Tuple V k) := by
    rw [label_card, Nat.descFactorial_pos]
    exact hk
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hp
  have hf : Function.Surjective (fun g : ↥(ball S W) => onTuple k g.val x) := by
    intro y
    obtain ⟨g, hg, he⟩ := h x y
    exact ⟨⟨g, hg⟩, he⟩
  have hcard := Fintype.card_le_of_surjective _ hf
  rw [Fintype.card_coe, label_card] at hcard
  exact (Nat.pow_le_pow_left (by omega : Fintype.card V-k ≤ Fintype.card V + 1-k) k).trans
    ((Nat.pow_sub_le_descFactorial _ _).trans hcard)

theorem route_lower_log {n k : ℕ} {H : ℝ}
    (hn : 9 ≤ n) (hk : 2 * k ≤ n)
    (ht : (2 * H + 2) * log n ≤ k) :
    H * log n * log n ≤ log (((n-k) ^ k : ℕ) : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl := log_nonneg hn'
  have h₂ : (n : ℝ) ≤ ((n-k : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (show n ≤ (n-k) ^ 2 by
      have hm : 2 ≤ n-k := by omega
      have hu : n ≤ 2 * (n-k) := by omega
      nlinarith only [hm, hu])
  have hd := log_le_log (zero_lt_one.trans_le hn') h₂
  rw [log_pow] at hd
  rw [Nat.cast_pow, log_pow]
  push_cast at hd
  linarith only [mul_le_mul_of_nonneg_right ht hl,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) k), sq_nonneg (log n)]

theorem Routes.exponent_lower {H : ℝ} (h : Routes S k W)
    (hn : 9 ≤ Fintype.card V) (hk : 2 * k ≤ Fintype.card V)
    (ht : (2 * H + 2) * log (Fintype.card V) ≤ k) :
    H * log (Fintype.card V) ≤ exponent S W := by
  have h₀ : 0 < (Fintype.card V-k) ^ k := Nat.pow_pos (by omega)
  have h₁ : (1 : ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  apply (le_div_iff₀ (log_pos h₁)).mpr
  exact (route_lower_log hn hk ht).trans (log_le_log (Nat.cast_pos.mpr h₀)
    (Nat.cast_le.mpr (h.card_lower (by omega))))

end Seventeen

end

-- OrderCase.lean
section

/-! # Alternating group diameter when one short word has large order -/
namespace Diameter
open Real WordBall Sixteen Seventeen Equiv
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {A H : ℝ}

/--
The uniform condition `∀ W : ℕ, 1 ≤ W → H * log (Fintype.card V) ≤ exponent S W → Covers S
(radius (Fintype.card V) W A)`.
-/
def Criterion (S : Finset (Perm V)) (H A : ℝ) : Prop :=
  ∀ W : ℕ, 1 ≤ W → H * log (Fintype.card V) ≤ exponent S W →
    Covers S (radius (Fintype.card V) W A)

end Diameter

end

-- TwoScales.lean
section

/-! # The bounded-order input to the diameter theorem

We need Proposition 19 only for the alternating group with a small
symmetric generating set. A failure of coverage at the given radius
expresses the diameter hypothesis.
-/
namespace Diameter
open Real WordBall Sixteen Equiv
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {A H B : ℝ}

/-- The uniform condition on two scales used in the diameter argument. -/
def TwoScales (n₀ : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] (T : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → (∀ g ∈ T, g⁻¹ ∈ T) → Subgroup.closure (T : Set (Perm X)) = alternatingGroup X →
    T.card ≤ n ^ 3 → ∀ R : ℝ, 10 ^ 20 * log n * log (log n) ≤ R →
      let M := ⌊exp R⌋₊
      ¬ Covers T (M ^ 40) → (∀ g ∈ ball T M, orderOf g ≤ n ^ 2) →
      (R * log n) / 2000 ≤ log (ball T (M ^ 11)).card

/--
The total cost given by `max (40 * B) (max (11 * B + A) (B + ((23 + 2 * (2 * H + 2)) + (400 +
A))))`.
-/
noncomputable def totalCost (B H A : ℝ) : ℝ :=
  max (40 * B) (max (11 * B + A) (B + ((23 + 2 * (2 * H + 2)) + (400 + A))))

end Diameter

end

-- SmallDegree.lean
section

/-! # Uniform coverage of the finitely many smaller degrees -/
namespace Diameter
open Real

lemma log_three : 1 < log 3 :=
  (lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr exp_one_lt_three

lemma positive_logs {n : ℕ} (hn : 3 ≤ n) :
    1 < log n ∧ 0 < log (log n) := by
  have hl := log_three.trans_le
    (log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hn : (3 : ℝ) ≤ n))
  exact ⟨hl, log_pos hl⟩

/-- The small cost given by `(N.factorial : ℝ) / (log 3 * log (log 3))`. -/
noncomputable def smallCost (N : ℕ) : ℝ :=
  (N.factorial : ℝ) / (log 3 * log (log 3))

end Diameter

end

-- CayleyGraph.lean
section

/-! # The Cayley graph on the alternating group

The input generators are permutations. The vertices are elements of
the alternating group. Mathlib's undirected Cayley graph ignores identity
generators and allows traversing every edge in either direction.
-/
namespace WordBall
open Equiv Finset SimpleGraph
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ}

/-- The cayley graph given by `SimpleGraph.mulCayley {a : alternatingGroup V | a.val ∈ S}`. -/
def cayleyGraph (S : Finset (Perm V)) : SimpleGraph (alternatingGroup V) :=
  SimpleGraph.mulCayley {a : alternatingGroup V | a.val ∈ S}

theorem cayleyGraph_adj (x y : alternatingGroup V) :
    (cayleyGraph S).Adj x y ↔ x ≠ y ∧ x.val⁻¹ * y.val ∈ S ∪ S⁻¹ := by
  rw [cayleyGraph, mulCayley_adj, mem_union, mem_inv', mul_inv_rev, inv_inv]
  rfl

theorem letter_mem (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    {a : Perm V} (ha : a ∈ S ∪ S⁻¹) : a ∈ alternatingGroup V := by
  rw [← hS]
  rcases mem_union.mp ha with h|h
  · exact Subgroup.subset_closure h
  · obtain ⟨b, hb, rfl⟩ := mem_inv.mp h
    exact Subgroup.inv_mem _ (Subgroup.subset_closure hb)

theorem word_edist (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (x y : alternatingGroup V) (l : List (Perm V))
    (hl : ∀ a ∈ l, a ∈ S ∪ S⁻¹) (hp : l.prod = x.val⁻¹ * y.val) :
    (cayleyGraph S).edist x y ≤ l.length := by
  induction l generalizing x with
  | nil =>
    have he : x = y := Subtype.ext (inv_mul_eq_one.mp hp.symm)
    simp [he]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    let z : alternatingGroup V := x * ⟨a, letter_mem hS ha⟩
    have hu : (cayleyGraph S).edist x z ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq]
      exact or_iff_not_imp_right.mpr fun h => (cayleyGraph_adj _ _).mpr
        ⟨h, by change x.val⁻¹ * (x.val * a) ∈ _; rwa [inv_mul_cancel_left]⟩
    have hv : l.prod = z.val⁻¹ * y.val := by
      change l.prod = (x.val * a)⁻¹ * y.val
      rw [mul_inv_rev, mul_assoc,← hp, List.prod_cons, inv_mul_cancel_left]
    refine (SimpleGraph.edist_triangle (v := z)).trans ?_
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (l.length : ℕ∞)]
    exact add_le_add hu (ih z (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hv)

/-- A word for the quotient gives a route of at most the same length. -/
theorem cayleyGraph_edist_le_of_mem_ball
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (x y : alternatingGroup V) (h : x.val⁻¹ * y.val ∈ ball (S ∪ S⁻¹) W) :
    (cayleyGraph S).edist x y ≤ W := by
  obtain ⟨l, hl, hW, hp⟩ := mem_ball.mp h
  exact (word_edist hS x y l hl hp).trans (Nat.cast_le.mpr hW)

/-- Coverage of the alternating group by a word ball gives an upper bound
on the extended diameter, even if the generating set contains the identity. -/
theorem cayleyGraph_ediam_le
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hc : ∀ g ∈ alternatingGroup V, g ∈ ball (S ∪ S⁻¹) W) :
    (cayleyGraph S).ediam ≤ W :=
  ediam_le_of_edist_le fun x y =>
    cayleyGraph_edist_le_of_mem_ball hS x y (hc _ (x⁻¹ * y).property)

theorem cayleyGraph_connected_diam_le
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hc : ∀ g ∈ alternatingGroup V, g ∈ ball (S ∪ S⁻¹) W) :
    (cayleyGraph S).Connected ∧ (cayleyGraph S).diam ≤ W := by
  have he := cayleyGraph_ediam_le hS hc
  refine ⟨connected_of_ediam_ne_top ((he.trans_lt (ENat.natCast_lt_top W)).ne),?_⟩
  simpa only [SimpleGraph.diam, ENat.toNat_natCast] using ENat.toNat_le_toNat he (by simp)

end WordBall

end

-- CayleyGraphMetric.lean
section

/-! # Word balls and metric balls coincide -/
namespace WordBall
open Equiv SimpleGraph
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ} {x y : alternatingGroup V}

theorem walk_mem (p : (cayleyGraph S).Walk x y) :
    x.val⁻¹ * y.val ∈ ball (S ∪ S⁻¹) p.length := by
  induction p with
  | nil =>
    rw [inv_mul_cancel]
    exact one_mem _ _
  | @cons x z y h p ih =>
    have hs : x.val⁻¹ * z.val ∈ ball (S ∪ S⁻¹) 1 := by
      have ha := ((cayleyGraph_adj _ _).mp h).2
      refine mem_ball.mpr ⟨[x.val⁻¹ * z.val],?_, le_rfl, by simp⟩
      intro a ha'
      rwa [List.mem_singleton.mp ha']
    have ht := mul_mem hs ih
    rw [mul_assoc, mul_inv_cancel_left] at ht
    rw [Walk.length_cons, add_comm]
    exact ht

theorem cayleyGraph_mem_ball_of_edist_le
    (h : (cayleyGraph S).edist x y ≤ W) : x.val⁻¹ * y.val ∈ ball (S ∪ S⁻¹) W := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne
  have hl : p.length ≤ W := Nat.cast_le.mp (hp.trans_le h)
  obtain ⟨l, ha, hw, he⟩ := mem_ball.mp (walk_mem p)
  exact mem_ball.mpr ⟨l, ha, hw.trans hl, he⟩

theorem cayleyGraph_coverage_iff
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V) :
    (∀ g ∈ alternatingGroup V, g ∈ ball (S ∪ S⁻¹) W) ↔
      (cayleyGraph S).Connected ∧ (cayleyGraph S).diam ≤ W := by
  refine ⟨cayleyGraph_connected_diam_le hS,?_⟩
  rintro ⟨hc, hd⟩ g hg
  have he : (cayleyGraph S).ediam ≤ W := by
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hc)]
    exact Nat.cast_le.mpr hd
  have ht : (cayleyGraph S).edist 1 ⟨g, hg⟩ ≤ W := edist_le_ediam.trans he
  have hh : (1 : Perm V)⁻¹ * g ∈ ball (S ∪ S⁻¹) W := cayleyGraph_mem_ball_of_edist_le ht
  simpa only [inv_one, one_mul] using hh

end WordBall

end

-- GroupBall.lean
section

/-! # Spelling words in a finite group

The left regular action embeds the original group in a symmetric group.
Taking the image commutes with forming a word ball of any radius. -/
namespace GroupGrowth
open Finset Equiv
noncomputable section
variable {G : Type*} [Group G]

/-- The left data in the group growth construction. -/
def left : G →* Perm G where
  toFun := Equiv.mulLeft
  map_one' := by ext x; exact one_mul x
  map_mul' g h := by ext x; exact mul_assoc g h x

@[simp] lemma left_apply (g x : G) : left g x = g * x := rfl

theorem left_injective : Function.Injective (left : G →* Perm G) := by
  intro g h he
  simpa using congrArg (fun p : Perm G => p 1) he

/-- The existence condition `∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.length ≤ W ∧ l.prod = g`. -/
def spells (S : Finset G) (W : ℕ) (g : G) : Prop :=
  ∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.length ≤ W ∧ l.prod = g

variable [Fintype G]

/-- The filtered set `by classical exact univ.filter (spells S W)` used by `GroupGrowth`. -/
def words (S : Finset G) (W : ℕ) : Finset G := by
  classical
  exact univ.filter (spells S W)

variable {S : Finset G} {g : G} {W : ℕ}

@[simp] theorem mem_words : g ∈ words S W ↔ spells S W g := by
  classical
  simp [words]

theorem words_mono {R : ℕ} (h : W ≤ R) : words S W ⊆ words S R := by
  intro x hx
  obtain ⟨l, hl, hw, he⟩ := mem_words.mp hx
  exact mem_words.mpr ⟨l, hl, hw.trans h, he⟩

variable [DecidableEq G]

/-- The t given by `S.image left`. -/
def T (S : Finset G) : Finset (Perm G) := S.image left

theorem symmetric (hs : ∀ g ∈ S, g⁻¹ ∈ S) : ∀ p ∈ T S, p⁻¹ ∈ T S := by
  intro p hp
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨g⁻¹, hs g hg, map_inv left g⟩

lemma lift_letters (l : List (Perm G)) (hl : ∀ p ∈ l, p ∈ T S) :
    ∃ u : List G, (∀ g ∈ u, g ∈ S) ∧ u.map left = l := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons p l ih =>
    obtain ⟨g, hg, rfl⟩ := mem_image.mp (hl p List.mem_cons_self)
    obtain ⟨u, hu, rfl⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    refine ⟨g::u,?_, rfl⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hg
    · exact hu a ha

theorem image_words (S : Finset G) (W : ℕ) :
    (words S W).image left = WordBall.ball (T S) W := by
  ext p
  constructor
  · intro hp
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hp
    obtain ⟨l, hl, hk, rfl⟩ := mem_words.mp hg
    refine WordBall.mem_ball.mpr ⟨l.map left,?_, by simpa using hk, (map_list_prod left l).symm⟩
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact mem_image_of_mem _ (hl x hx)
  · intro hp
    obtain ⟨l, hl, hk, rfl⟩ := WordBall.mem_ball.mp hp
    obtain ⟨u, hu, rfl⟩ := lift_letters l hl
    exact mem_image.mpr ⟨u.prod, mem_words.mpr ⟨u, hu, by simpa using hk, rfl⟩,
      map_list_prod left u⟩

theorem left_mem_ball : left g ∈ WordBall.ball (T S) W ↔ g ∈ words S W := by
  rw [← image_words]
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := mem_image.mp h
    rwa [← left_injective he]
  · exact mem_image_of_mem _

end
end GroupGrowth

end

-- GroupBallPath.lean
section

/-! # The regular subgroup and the bound on shortest paths

A single point determines an element of the left regular subgroup.
Consequently it suffices to apply the tuple path bound with one label. -/
namespace GroupGrowth
open Finset Equiv LowDegree
noncomputable section
variable {G : Type*} [Group G]

/-- The h functions of type `(left : G →* Perm G).range`. -/
abbrev H (G : Type*) [Group G] := (left : G →* Perm G).range

lemma mem_H {p : Perm G} : p ∈ H G ↔ ∃ g, left g = p := MonoidHom.mem_range

lemma left_mem_H (g : G) : left g ∈ H G := mem_H.mpr ⟨g, rfl⟩

/-- The regular equiv data in the group growth construction. -/
def regularEquiv (G : Type*) [Group G] : G ≃ ↥(H G) where
  toFun g := ⟨left g, left_mem_H g⟩
  invFun p := p.val 1
  left_inv g := by simp
  right_inv p := by
    obtain ⟨g, hg⟩ := mem_H.mp p.property
    apply Subtype.ext
    change left (p.val 1) = p.val
    rw [← hg, left_apply, mul_one]

variable [Fintype G] [DecidableEq G] {S : Finset G} {W : ℕ} {p : Perm G}

lemma closure_T (hg : Subgroup.closure (S : Set G) = ⊤) :
    Subgroup.closure (T S : Set (Perm G)) = H G := by
  rw [T, coe_image,← MonoidHom.map_closure, hg, H, MonoidHom.range_eq_map]

lemma ball_mem_H (hp : p ∈ WordBall.ball (T S) W) : p ∈ H G := by
  rw [← image_words] at hp
  obtain ⟨g, _, rfl⟩ := mem_image.mp hp
  exact left_mem_H g

lemma ball_iff_H (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤) :
    p ∈ WordBall.ball (T S) (Fintype.card G) ↔ p ∈ H G := by
  refine ⟨ball_mem_H,?_⟩
  intro hp
  have hc : p ∈ Subgroup.closure (T S : Set (Perm G)) := by rwa [closure_T hg]
  let e : Tuple G 1 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨a, ha, he⟩ := Sixteen.short_path (symmetric hs) e p hc
  have he' : a 1 = p 1 := DFunLike.congr_fun he 0
  have hap : a = p := by
    obtain ⟨x, hx⟩ := mem_H.mp (ball_mem_H ha)
    obtain ⟨y, hy⟩ := mem_H.mp hp
    rw [← hx,← hy, left_apply, left_apply, mul_one, mul_one] at he'
    rw [← hx,← hy, he']
  rw [hap, WordBall.label_card, Nat.descFactorial_one] at ha
  exact ha

omit [DecidableEq G] in
theorem short (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    (g : G) : g ∈ words S (Fintype.card G) := by
  classical
  exact left_mem_ball.mp ((ball_iff_H hs hg).mpr (left_mem_H g))

end
end GroupGrowth

end

-- GroupBallDiameter.lean
section

/-! # Diameter and support in the left regular action -/
namespace GroupGrowth
open Finset Equiv
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Finset G}

/-- The least radius covering the group, with zero used when no radius works. -/
def diameter (S : Finset G) : ℕ := by
  classical
  exact if h : ∃ r, ∀ x : G, x ∈ words S r then Nat.find h else 0

theorem diameter_le_iff (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    {r : ℕ} : diameter S ≤ r ↔ ∀ x : G, x ∈ words S r := by
  classical
  have he : ∃ r, ∀ x : G, x ∈ words S r := ⟨Fintype.card G, short hs hg⟩
  rw [diameter, dite_eq_left he]
  exact ⟨fun hr x => words_mono hr (Nat.find_spec he x), Nat.find_min' he⟩

end
end GroupGrowth

end

end BabaiDiameter

namespace BabaiDiameter

-- ConditionBlock.lean
section

/-! # Conditioning the walk on the two tests in (25) -/
namespace Twenty.Tail
open Finset Real
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D d : ℕ} {h u : ℝ}

theorem inv_pow (D k : ℕ) : (D : ℝ) ^ (-(k : ℝ)) = 1 / (D : ℝ) ^ k := by
  rw [rpow_neg (by positivity), rpow_natCast, one_div]

end Twenty.Tail

end

-- GroupCayleyMetric.lean
section

/-! # The word metric on a finite group

Mathlib uses right multiplication for the edges of a multiplicative Cayley
graph. The product spelling a walk from x to y is therefore x⁻¹ * y.
We first use extended distance so that the comparison of balls makes sense
even when the generators lie in a proper subgroup. -/
namespace GroupGrowth
open SimpleGraph
variable {G : Type*} [Group G] {S : Finset G} {x y : G} {r : ℕ}

theorem prod_edist (x : G) (l : List G) (hl : ∀ a ∈ l, a ∈ S) :
    (mulCayley (S : Set G)).edist x (x * l.prod) ≤ l.length := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    have h : (mulCayley (S : Set G)).edist x (x * a) ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq]
      exact or_iff_not_imp_right.mpr fun hne =>
        (mulCayley_adj' _ _ _).mpr ⟨hne, a, hl a List.mem_cons_self, Or.inl rfl⟩
    rw [List.prod_cons,← mul_assoc, List.length_cons, Nat.cast_succ, add_comm]
    exact (SimpleGraph.edist_triangle (v := x * a)).trans
      (add_le_add h (ih _ fun c hc => hl c (List.mem_cons_of_mem a hc)))

theorem walk_spells (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (p : (mulCayley (S : Set G)).Walk x y) : spells S p.length (x⁻¹ * y) := by
  induction p with
  | nil => exact ⟨[], by simp⟩
  | @cons x z y h p ih =>
    have hz : x⁻¹ * z ∈ S := by
      rcases ((mulCayley_adj _ _ _).mp h).2 with ha|ha
      · exact ha
      · simpa only [mul_inv_rev, inv_inv] using hs _ ha
    obtain ⟨l, hl, hk, he⟩ := ih
    refine ⟨x⁻¹ * z :: l,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hz
      · exact hl a ha
    · rw [List.length_cons, Walk.length_cons]
      exact Nat.succ_le_succ hk
    · rw [List.prod_cons, he, mul_assoc, mul_inv_cancel_left]

variable [Fintype G]

/-- Extended distance exactly detects membership in a translated word ball. -/
theorem cayley_edist_le_iff (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x y : G) :
    (mulCayley (S : Set G)).edist x y ≤ r ↔ x⁻¹ * y ∈ words S r := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne
    exact words_mono (Nat.cast_le.mp (hp.trans_le h)) (mem_words.mpr (walk_spells hs p))
  · intro h
    obtain ⟨l, hl, hk, he⟩ := mem_words.mp h
    have hu := prod_edist x l hl
    rw [he, mul_inv_cancel_left] at hu
    exact hu.trans (Nat.cast_le.mpr hk)

variable [DecidableEq G]

omit [DecidableEq G] [Fintype G] in
theorem cayley_connected [Finite G] (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) : (mulCayley (S : Set G)).Connected := by
  classical
  let := Fintype.ofFinite G
  have h : (mulCayley (S : Set G)).ediam ≤ Fintype.card G :=
    ediam_le_of_edist_le fun x y => (cayley_edist_le_iff hs x y).mpr (short hs hg _)
  exact connected_of_ediam_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne

omit [DecidableEq G] in
theorem cayley_dist_le_iff (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) (x y : G) :
    (mulCayley (S : Set G)).dist x y ≤ r ↔ x⁻¹ * y ∈ words S r := by
  classical
  rw [← cayley_edist_le_iff hs,← (cayley_connected hs hg x y).coe_dist_eq_edist,
    Nat.cast_le]

omit [DecidableEq G] in
theorem mem_words_iff_dist (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) {g : G} :
    g ∈ words S r ↔ (mulCayley (S : Set G)).dist 1 g ≤ r := by
  classical
  rw [cayley_dist_le_iff hs hg, inv_one, one_mul]

theorem diameter_eq_cayley_diam (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) :
    diameter S = (mulCayley (S : Set G)).diam := by
  apply le_antisymm
  · apply (diameter_le_iff hs hg).mpr
    intro g
    exact (mem_words_iff_dist hs hg).mpr
      (dist_le_diam (connected_iff_ediam_ne_top.mp (cayley_connected hs hg)))
  · obtain ⟨x, y, h⟩ := exists_dist_eq_diam (G := mulCayley (S : Set G))
    rw [← h, cayley_dist_le_iff hs hg]
    exact (diameter_le_iff hs hg).mp le_rfl _

end GroupGrowth

end

-- LemmaSeven.lean
section

/-! # Decomposition on injective tuples

The construction used for the mixing estimate allows a prescribed prefix
and an arbitrary enumeration of each set of positions. Taking the empty
prefix, sorting the positions and rescaling gives the paper's statement.
-/

namespace Decompose
open Finset LowDegree PrefixMixing MatrixTransfer Conjugation HarmonicFill
variable {V : Type*} [Fintype V] [DecidableEq V] {r s : ℕ}

/-- The subtuple given by `(S.orderEmbOfFin rfl).toEmbedding.trans x`. -/
def subtuple (x : Tuple V r) (S : Finset (Fin r)) : Tuple V S.card :=
  (S.orderEmbOfFin rfl).toEmbedding.trans x

/-- The indices given by `(order S).trans (S.orderIsoOfFin rfl).toEquiv.symm`. -/
noncomputable def indices (S : Finset (Fin r)) : Equiv.Perm (Fin S.card) :=
  (order S).trans (S.orderIsoOfFin rfl).toEquiv.symm

end Decompose

end

-- HexBatchUnion.lean
section

/-! # Superposing the graphs

Form a single graph by taking the union. The loss is bounded by
ordered pairs of coincident edges. After this step the ordinary
two-point estimate for a single graph suffices. -/
namespace Hexagon.Batch
open Finset Five Four Four.Grow
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]

/-- The edges type represented by `Finset (V × V)`. -/
abbrev Edges (V : Type) := Finset (V × V)

/-- The join given by `univ.biUnion A`. -/
def join (A : I → Edges V) : Edges V := univ.biUnion A

omit [Fintype V] [DecidableEq I] in
lemma join_upper (A : I → Edges V) (e : V × V) :
    bit (join A) e ≤ ∑ i, bit (A i) e := by
  by_cases h : e ∈ join A
  · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    rw [show bit (join A) e = bit (A i) e by simp [bit, h, hi]]
    exact single_le_sum (f:=fun j => bit (A j) e)
      (fun j _ => by unfold bit; split <;> norm_num) (mem_univ i)
  · rw [show bit (join A) e = 0 by simp [bit, h]]
    exact sum_nonneg fun _ _ => by unfold bit; split <;> norm_num

/-- The sum over `e` of `bit A e * bit B e`. -/
def hit (A B : Edges V) : ℝ := ∑ e, bit A e * bit B e

omit [Fintype V] in
lemma pair_le (A : I → Edges V) (e : V × V) :
    ∑ i, bit (A i) e ≤ bit (join A) e +
      ∑ i, ∑ j, if i = j then 0 else bit (A i) e * bit (A j) e := by
  let B := univ.filter fun i => e ∈ A i
  have hB : ∑ i, bit (A i) e = (B.card : ℝ) := by simp [B, bit]
  have h₂ (i j : I) :
      (if i = j then 0 else bit (A i) e * bit (A j) e) =
        bit (A i) e * bit (A j) e - (if i = j then bit (A i) e else 0) := by
    by_cases h : i = j
    · subst j
      unfold bit
      split_ifs <;> norm_num
    · simp [h]
  simp only [h₂, sum_sub_distrib, sum_ite_eq, mem_univ,↓reduceIte,← mul_sum,← sum_mul, hB]
  by_cases h : e ∈ join A
  · rw [show bit (join A) e = 1 by simp [bit, h]]
    linarith only [sq_nonneg ((B.card : ℝ)-1)]
  · have hb : B = ∅ := eq_empty_of_forall_notMem (fun i hi => h
      (mem_biUnion.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩))
    simp [bit, h, hb]

theorem join_lower (A : I → Edges V) :
    ∑ i, ((A i).card : ℝ) ≤ (join A).card + (∑ i, ∑ j, if i = j then 0 else hit (A i) (A j)) := by
  have h := sum_le_sum (s:=univ) fun e => fun _ => pair_le A e
  rw [sum_comm, sum_add_distrib, bit_sum] at h
  simp only [bit_sum] at h
  refine h.trans_eq ?_
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hh : i = j <;> simp [hh, hit]

omit [Fintype V] [DecidableEq I] in
lemma join_lipschitz (A B : I → Edges V) (e f : V × V) :
    |bit (join A) e - bit (join B) f| ≤ ∑ i, |bit (A i) e - bit (B i) f| := by
  have h (C D : I → Edges V) (a b : V × V) :
      bit (join C) a - bit (join D) b ≤ ∑ i, |bit (C i) a-bit (D i) b| := by
    by_cases hb : b ∈ join D
    · refine le_trans ?_ (sum_nonneg (fun _ _ => abs_nonneg _))
      rw [show bit (join D) b = 1 by simp [bit, hb]]
      unfold bit
      split <;> norm_num
    · have hn (i : I) : b ∉ D i := fun hi => hb (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
      rw [show bit (join D) b = 0 by simp [bit, hb], sub_zero]
      refine (join_upper C a).trans (sum_le_sum fun i _ => ?_)
      rw [show bit (D i) b = 0 by simp [bit, hn], sub_zero]
      exact le_abs_self _
  apply abs_sub_le_iff.mpr
  exact ⟨h A B e f, by simpa only [abs_sub_comm] using h B A f e⟩

omit [DecidableEq I] in
lemma join_degrees (A : I → Edges V) {D : ℝ}
    (hr : ∀ i, rowBound (A i) D) (hc : ∀ i x, col (A i) x ≤ D) :
    rowBound (join A) (Fintype.card I * D) ∧ ∀ x, col (join A) x ≤ Fintype.card I * D := by
  constructor
  · intro z
    have h := sum_le_sum (s:=univ) fun x _ => join_upper A (z, x)
    rw [sum_comm (f:=fun x i => bit (A i) (z, x))] at h
    have hh (i : I) : ∑ x, bit (A i) (z, x) ≤ D := by simpa [bit] using hr i z
    simpa [bit] using h.trans (sum_le_sum (s:=univ) fun i _ => hh i)
  · intro x
    have h := sum_le_sum (s:=univ) fun z _ => join_upper A (z, x)
    rw [sum_comm (f:=fun z i => bit (A i) (z, x))] at h
    simpa [col] using h.trans (sum_le_sum (s:=univ) fun i _ => hc i x)

end
end Hexagon.Batch

end

-- HexBlockSample.lean
section

/-! # A single family of graphs at each step

A block of labels determines the union graph. Its common degree cap
d, including the number of lists, is used as the exact multiplier of
the target size. In particular all realised sets stay below target.
-/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

/-- The average given by `(Fintype.card I : ℝ)⁻¹*∑ i, f i`. -/
def avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ := (Fintype.card I : ℝ)⁻¹*∑ i, f i

section
variable {I K : Type} [Fintype I] [Fintype K]

lemma avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

lemma avg_const [Nonempty I] (c : ℝ) : avg (fun _ : I => c) = c := by
  have hi : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [avg, sum_const, card_univ, nsmul_eq_mul,← mul_assoc, inv_mul_cancel₀ hi, one_mul]

lemma avg_add (f g : I → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg, avg, avg, sum_add_distrib, mul_add]

lemma avg_sub (f g : I → ℝ) : avg (fun i => f i-g i) = avg f-avg g := by
  rw [avg, avg, avg, sum_sub_distrib, mul_sub]

lemma avg_mul (c : ℝ) (f : I → ℝ) : avg (fun i => c * f i) = c * avg f := by
  rw [avg, avg,← mul_sum, mul_left_comm]

lemma avg_sum (f : I → K → ℝ) : avg (fun i => ∑ k, f i k) = ∑ k, avg (fun i => f i k) := by
  simp only [avg,← mul_sum]
  rw [sum_comm]

lemma avg_upper [Nonempty I] {c : ℝ} {f : I → ℝ} (h : (∑ i, f i) ≤ c * Fintype.card I) :
    avg f ≤ c := by
  rw [avg, inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact h

end
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

/-- The disturbance given by `avg fun P => p.E fun g => ∑ z, rowChange (A P) (A (g ∘ P)) g z`. -/
def disturbance (A : (J → V) → Finset (V × V)) (p : Prob V) :=
  avg fun P => p.E fun g => ∑ z, rowChange (A P) (A (g ∘ P)) g z

/-- The quality data used by `Block`, carrying `row`, `col`, `mass`, `low`, `high`. -/
structure Quality (A : (J → V) → Finset (V × V)) (a d : ℝ) (ξ ν : Prob V) : Prop where
  row : ∀ P, rowBound (A P) d
  col : ∀ P x, Grow.col (A P) x ≤ d
  mass : (1-10 * a) * Fintype.card V * d - 4 * d ^ 2 ≤ avg fun P => ((A P).card : ℝ)
  low : disturbance A ξ ≤ 1000 * a ^ 9 * Fintype.card V * d
  high : disturbance A ν ≤ 1000 * a ^ 9 * Fintype.card V * d

/-- The nb given by `expandSet U G ∅`. -/
def nb (U : Finset V) (G : Finset (V × V)) := expandSet U G ∅

/-- The numerical advance used in the block estimate. -/
def advance [Nonempty V] (S : Scheme V) (A : (J → V) → Finset (V × V)) : Scheme V where
  I := S.I × (J → V)
  K := S.K ⊕ J
  w i := S.w i.1 * (Fintype.card (J → V) : ℝ)⁻¹
  nn i := mul_nonneg (S.nn _) (by positivity)
  total := by
    have hp : (Fintype.card (J → V) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_left_comm (Fintype.card (J → V) : ℝ),
      mul_inv_cancel₀ hp, mul_one, S.total]
  P i := Sum.elim (S.P i.1) i.2
  R Y := nb (S.R (Y ∘ Sum.inl)) (A (Y ∘ Sum.inr))
  U i := nb (S.U i.1) (A i.2)
  W i g := nb (S.W i.1 g) (A (g ∘ i.2))
  decode i g := by
    change nb (S.W i.1 g) (A (g ∘ i.2)) = nb (S.R (g ∘ S.P i.1)) (A (g ∘ i.2))
    rw [S.decode]
  action g := by
    obtain ⟨e, he⟩ := S.action g
    refine ⟨e.prodCongr (Equiv.arrowCongr (Equiv.refl J) g), fun i => ?_⟩
    exact ⟨congrArg (· * (Fintype.card (J → V) : ℝ)⁻¹) (he i.1).1,
      congrArg (fun U => nb U (A (g ∘ i.2))) (he i.1).2⟩

end
end Hexagon.Block

end

-- HexBounds.lean
section

/-! # Radius arithmetic for the improved estimate -/
namespace Hexagon
open Diameter Real WordBall Sixteen Seventeen Equiv
noncomputable section

/-- The gain given by `log (2 + log (log n))`. -/
def gain (n : ℕ) := log (2 + log (log n))
/-- The budget given by `exp (C * log n * gain n)`. -/
def budget (n : ℕ) (C : ℝ) := exp (C * log n * gain n)
/-- The reach given by `⌊(R : ℝ) * budget n C⌋₊`. -/
def reach (n R : ℕ) (C : ℝ) := ⌊(R : ℝ) * budget n C⌋₊

variable {n N b : ℕ} {A C : ℝ}

end
end Hexagon

end

-- HexCondition.lean
section

/-! # Conditioning with separate trace and directional parameters -/
namespace Twenty.Tail.Wide
open Twenty.Tail
open Finset
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D h k : ℝ} {d : ℕ}

theorem conditional (g : I → Prop) [DecidablePred g] (w b : I → ℝ) (Y Z : I → E)
    (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h * D) (hk : h ≤ k)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hY : ∀ i, ‖Y i‖ ≤ b i) (hZ : ∀ i, ‖Z i‖ ≤ b i)
    (htail : (∑ i, if g i then 0 else w i * (1 + b i ^ 2)) ≤ D ^ (-9 : ℝ))
    (hm : ‖∑ i, w i • Y i‖ ≤ D ^ (-10 : ℝ))
    (hv : (d : ℝ) * h / 2 - 3 * D ^ (-10 : ℝ) ≤ ∑ i, w i * ‖Z i‖ ^ 2)
    (hu : ∀ x : E, (∑ i, w i * ⟪x, Y i⟫^2) ≤ (6 * k + 3 * D ^ (-10 : ℝ))*‖x‖^2) :
    ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
        (∀ i, v i ≠ 0 → g i) ∧ ‖∑ i, v i • Y i‖ ≤ D ^ (-8 : ℝ) ∧
        2 / 5 * ((d : ℝ) * h) ≤ ∑ i, v i * ‖Z i‖^2 ∧
        ∀ x : E, (∑ i, v i * ⟪x, Y i⟫^2) ≤ 7 * k*‖x‖^2 := by
  let s := univ.filter g
  let m := ∑ i ∈ s, w i
  let v := fun i => if g i then m⁻¹ * w i else 0
  obtain ⟨h₁, h₂⟩ := retained_mass g hw ht b htail
  obtain ⟨hm₀, hm', hv', _⟩ := loss hd hD hh (m := m) h₁
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hk (by linarith only [hD]))
  have hu' := (loss hd hD hh' (m := m) h₁).2.2.2
  have he (a : I → ℝ) : ∑ i, v i * a i = m⁻¹ * (∑ i ∈ s, w i * a i) := by
    unfold v s
    simp only [ite_mul, zero_mul, mul_assoc,← sum_filter, mul_sum]
  refine ⟨v,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold v
    split
    · exact mul_nonneg (inv_nonneg.mpr hm₀.le) (hw i)
    · exact le_rfl
  · change (∑ i, if g i then m⁻¹ * w i else 0) = 1
    rw [← sum_filter,← mul_sum]
    exact inv_mul_cancel₀ hm₀.ne'
  · intro i hi
    exact Classical.byContradiction fun h => hi (ite_eq_right h)
  · have hy : ∑ i, v i • Y i = m⁻¹ • (∑ i ∈ s, w i • Y i) := by
      unfold v s
      simp only [ite_smul, zero_smul, mul_smul,← sum_filter, smul_sum]
    rw [hy, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hm₀]
    exact (retained_mean g b Y hw hY htail hm).trans hm'
  · rw [he (fun i => ‖Z i‖^2), le_inv_mul_iff₀ hm₀]
    have hpos : 0 < h := pos_of_mul_pos_left (zero_lt_one.trans_le hh) (by positivity)
    have hb : m * (2 / 5 * ((d : ℝ) * h)) ≤ 2 / 5 * ((d : ℝ) * h) := mul_le_of_le_one_left
      (by positivity) h₂
    refine hb.trans ?_
    exact le_of_add_le_add_right (hv'.trans (hv.trans (retained_second g b Z hw hZ htail)))
  · intro x
    rw [he (fun i => ⟪x, Y i⟫^2), inv_mul_le_iff₀ hm₀,← mul_assoc]
    refine le_trans ?_ ((hu x).trans (mul_le_mul_of_nonneg_right hu' (sq_nonneg _)))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))

end Twenty.Tail.Wide

/-! # Conditional moments on the subtype of allowed words -/
namespace Twenty.Tail.Wide
open Twenty.Tail
open Finset
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D u h k : ℝ} {d : ℕ}

theorem restricted_sum {F : Type*} [AddCommMonoid F] (g : I → Prop)
    [DecidablePred g] (f : I → F) (hf : ∀ i, ¬g i → f i = 0) :
    ∑ i : univ.filter g, f i.val = ∑ i, f i := by
  rw [sum_coe_sort, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rfl
  · rename_i h
    exact (hf i h).symm

theorem condition (w C : I → ℝ) (Y : I → E) (P : E →L[ℝ] E)
    (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h * D) (hk : h ≤ k)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hp : ∀ x, ‖P x‖ ≤ ‖x‖)
    (htail : (∑ i, if C i ≤ D ^ (-400 : ℝ) ∧ ‖Y i‖ ≤ u then 0 else w i * (1 + ‖Y i‖ ^ 2)) ≤
      D ^ (-9 : ℝ))
    (hm : ‖∑ i, w i • Y i‖ ≤ D ^ (-10 : ℝ))
    (hv : (d : ℝ) * h / 2 - 3 * D ^ (-10 : ℝ) ≤ ∑ i, w i * ‖P (Y i)‖ ^ 2)
    (hu : ∀ x : E, (∑ i, w i * ⟪x, P (Y i)⟫^2) ≤ (6 * k + 3 * D ^ (-10 : ℝ))*‖x‖^2) :
    ∃ (s : Finset I) (v : s → ℝ), (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1 ∧
        (∀ a : s, ‖Y a.val‖ ≤ u) ∧ (∀ a : s, C a.val ≤ D ^ (-400 : ℝ)) ∧
        ‖∑ a, v a • P (Y a.val)‖ ≤ D ^ (-8 : ℝ) ∧
        2 / 5 * ((d : ℝ) * h) ≤ ∑ a, v a * ‖P (Y a.val)‖^2 ∧
        ∀ x : E, (∑ a, v a * ⟪x, P (Y a.val)⟫^2) ≤ 7 * k*‖x‖^2 := by
  let g := fun i => C i ≤ D ^ (-400 : ℝ) ∧ ‖Y i‖ ≤ u
  have hm' : ‖∑ i, w i • P (Y i)‖ ≤ D ^ (-10 : ℝ) := by
    simpa only [map_sum, map_smul] using (hp _).trans hm
  obtain ⟨v, hn, h₁, h₂, h₃, h₄, h₅⟩ := conditional g w (fun i => ‖Y i‖)
    (fun i => P (Y i)) (fun i => P (Y i)) hd hD hh hk hw ht
    (fun i => hp (Y i)) (fun i => hp (Y i)) htail hm' hv hu
  have hz (i) (hi : ¬g i) : v i = 0 := not_ne_iff.mp fun hv => hi (h₂ i hv)
  refine ⟨univ.filter g, fun a => v a.val, fun a => hn a.val,
    (restricted_sum g v hz).trans h₁,?_,?_,?_,?_,?_⟩
  · intro a
    exact (mem_filter.mp a.property).2.2
  · intro a
    exact (mem_filter.mp a.property).2.1
  · rw [restricted_sum g (fun i => v i • P (Y i)) (fun i hi => by rw [hz i hi, zero_smul])]
    exact h₃
  · rw [restricted_sum g (fun i => v i * ‖P (Y i)‖^2) (fun i hi => by rw [hz i hi, zero_mul])]
    exact h₄
  · intro x
    rw [restricted_sum g (fun i => v i * ⟪x, P (Y i)⟫^2) (fun i hi => by rw [hz i hi, zero_mul])]
    exact h₅ x

end Twenty.Tail.Wide

end

-- HexInputs.lean
section

/-! # Three sufficient inputs for the improved diameter theorem

All statements are specialized to the alternating group. Only the
growth implication, one polynomial time scale for the large-order
alternative, and one return estimate at that scale are needed.
-/

namespace Hexagon
open Real Diameter WordBall Equiv Sixteen Seventeen
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The ready data used by `Hexagon`, carrying `symm`, `gen`, `few`, `nine`, `degree`. -/
structure Ready (S : Finset (Perm V)) : Prop where
  symm : ∀ g ∈ S, g⁻¹ ∈ S
  gen : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V
  few : S.card ≤ (Fintype.card V) ^ 3
  nine : Nine S
  degree : 10 ^ 16 ≤ Fintype.card V
  large : 100000000 ≤ log (Fintype.card V)

/-- The existence condition
`∃ g ∈ ball S W, g ≠ 1 ∧ 100 * g.supportFinset.card ≤ 51 * Fintype.card V`. -/
def Small (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∃ g ∈ ball S W, g ≠ 1 ∧ 100 * g.supportFinset.card ≤ 51 * Fintype.card V

/-- The part of Proposition 6 needed in the final application. -/
def Volume (H A : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ∀ R : ℕ, 1 ≤ R → H * log n ≤ exponent S R →
      Covers S (reach n R A)

/-- Proposition 7 is used at one tuple size only. -/
def LargeOrder (C : ℝ) (b n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ∀ R : ℕ, 1 ≤ R →
    ∀ g ∈ ball S R, n ^ 2 < orderOf g →
      Small S (R * n ^ b) ∨ Routes S ⌈C * log n⌉₊ (R * n ^ b)

/-- It suffices to prove the bounded-order estimate in Proposition 8
for balls that miss a point even at the expanded radius. -/
def BoundedOrder (H : ℝ) (b n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ¬ Covers S ((n ^ b) ^ 40) →
    (∀ g ∈ ball S (n ^ b), orderOf g ≤ n ^ 2) →
      H * (log n) ^ 2 ≤ log (ball S (n ^ b)).card

theorem small_covers {S : Finset (Perm V)} (h : Ready S) {R : ℕ}
    (hr : 1 ≤ R) (ha : Small S R) : Covers S (R * (Fintype.card V) ^ 400) := by
  obtain ⟨a, ha, hne, hsize⟩ := ha
  exact proposition_three h.symm h.nine h.degree R hr a ha hne hsize

theorem routes_give_volume {n : ℕ} {S : Finset (Perm V)} {H : ℝ}
    (hn : n = Fintype.card V) (h : Ready S) (hp : 0 < H)
    (hc : 2 * H + 3 ≤ log n) {W : ℕ}
    (ht : Routes S ⌈(2 * H + 2) * log n⌉₊ W) :
    H * log n ≤ exponent S W := by
  subst n
  have hl := h.large
  have hn := h.degree
  have hroom := tuple_room hl (by linarith only [hp] : 0 < 2 * H + 2) (by linarith only [hc])
  let k := ⌈(2 * H + 2) * log (Fintype.card V)⌉₊
  have hkn : 2 * k ≤ Fintype.card V :=
    (Nat.mul_le_mul_left 2 (show k ≤ k ^ 2 by nlinarith)).trans hroom
  exact ht.exponent_lower (by omega) hkn (Nat.le_ceil _)

end Hexagon

end

-- HexLastCap.lean
section

/-! # Cap on the volume when support is large -/
namespace Hexagon.Last
open Equiv WordBall LowDegree RestrictedQuotient Finset Real
variable {V : Type} [Fintype V] [DecidableEq V]
  {S : Finset (Perm V)} {R : ℕ}

/-- Distinct words as permutations have different values on any fixed
ordered list of `⌈0.49 n⌉` distinct points. -/
theorem cap (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 2 ≤ Fintype.card V)
    (h : ¬ Small S (12 * R)) :
    exponent S R ≤ (((49 * Fintype.card V + 99) / 100 : ℕ) : ℝ) := by
  let m := (49 * Fintype.card V + 99) / 100
  have hm : m ≤ Fintype.card V := by unfold m; omega
  have hns : NoSmall S R := by
    intro g hg hne
    by_contra! he
    apply h
    refine ⟨g, ball_mono (by omega : 2 * R ≤ 12 * R) hg, hne,?_⟩
    rwa [show g.supportFinset = univ.filter (fun x => g x ≠ x) by ext; simp]
  obtain ⟨P⟩ : Nonempty (Tuple V m) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hm)
  have hi : Function.Injective (fun a : ↥(ball S R) => onTuple m a.val P) := by
    intro a b hab
    by_contra hne
    have hb := agreements_lt hs hns a b hne
    have hr : univ.image P ⊆ agreements a.val b.val := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact mem_agreements.mpr (congrArg (fun t : Tuple V m => t i) hab)
    have hu := card_le_card hr
    rw [card_image_of_injective _ P.injective, card_univ, Fintype.card_fin] at hu
    unfold m at hu
    omega
  have hu := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe, label_card] at hu
  have hb : ((ball S R).card : ℝ) ≤ (Fintype.card V : ℝ) ^ m := by
    exact_mod_cast hu.trans (Nat.descFactorial_le_pow _ _)
  have hp : 0 < ((ball S R).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1, one_mem S R⟩)
  have hn' : (1 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 1 < Fintype.card V)
  apply (div_le_iff₀ (log_pos hn')).mpr
  simpa only [log_pow] using log_le_log hp hb

end Hexagon.Last

end

-- HexLastIteration.lean
section

/-! # The last range in Proposition 5

With `T = log |B| / L`, a volume gain of `1 + c * (log T / L)` in the
exponent of `|B|` increases `log (log T)` by at least `c / (2+c) / L`.
This gives the stopping bound without a uniform positive lower bound on
`log T / L` independent of the initial scale.
-/
namespace Hexagon.Last
open Real

variable {c L δ T U : ℝ}

/-- The elementary one-step estimate works for every positive gain constant. -/
theorem loglog_gain (hc : 0 < c) (hL : 1 ≤ L) (ht : 0 < log T)
    (hp : 0 < T) (hu : log T ≤ L) (hg : T * (1 + c * (log T / L)) ≤ U) :
    log (log T) + c / (2 + c) / L ≤ log (log U) := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  let r := c / (2 + c)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity : 0 < 2 + c)).mpr (by linarith)
  let z := c * (log T / L)
  have hz : 0 < z := by unfold z; positivity
  have hzc : z ≤ c := mul_le_of_le_one_right hc.le ((div_le_one hl).mpr hu)
  have hx : 2 * r * (log T / L) ≤ log (1 + z) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg hz.le)
    calc
      _ = 2 * z / (c + 2) := by unfold z r; rw [add_comm c]; ring
      _ ≤ 2 * z / (z + 2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add_left hzc _)
  have h₁ : log T * (1 + 2 * r / L) ≤ log U := by
    have h := log_le_log (show 0 < T * (1 + z) by positivity) hg
    rw [log_mul hp.ne' (by positivity)] at h
    calc
      _ = log T + 2 * r * (log T / L) := by ring
      _ ≤ _ := (add_le_add_right hx _).trans h
  have h₂ : r / L ≤ log (1 + 2 * r / L) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg (by positivity : 0 ≤ 2 * r / L))
    have hm : 2 * r / L ≤ 2 := (div_le_iff₀ hl).mpr (by linarith only [hr', hL])
    calc
      _ = 2 * (2 * r / L) / 4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith only [hm])
  have h := log_le_log (by positivity) h₁
  rw [log_mul ht.ne' (by positivity)] at h
  exact (add_le_add_right h₂ _).trans h

/-- A stopping rule for arbitrary sequences. The growth assumption is needed
only where the initial volume threshold has been met and we have not stopped. -/
theorem stop (hc : 0 < c) (hL : 1 ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1)
    (T : ℕ → ℝ) (Done : ℕ → Prop)
    (h₀ : exp (δ * L) ≤ T 0) (hu : ∀ j, T j ≤ exp L)
    (step : ∀ j, exp (δ * L) ≤ T j → ¬ Done j →
      T j * (1 + c * (log (T j) / L)) ≤ T (j + 1)) :
    ∃ j : ℕ, (j : ℝ) ≤ ((2 + c) / c) * L * log (1 / δ) ∧ Done j := by
  let B := ((2 + c) / c) * L * log (1 / δ)
  let r := c / (2 + c) / L
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := by unfold r; positivity
  have hb : 0 ≤ B := by
    have h := log_nonneg ((one_le_div hd).mpr hd')
    unfold B
    positivity
  have hid : log (δ * L) + B * r = log L := by
    unfold B r
    rw [log_mul hd.ne' hl.ne', one_div, log_inv]
    field_simp
    ring
  by_contra! h
  have bound (j : ℕ) (hj : j ≤ ⌊B⌋₊ + 1) :
      exp (δ * L) ≤ T j ∧ log (δ * L) + (j : ℝ) * r ≤ log (log (T j)) := by
    induction j with
    | zero =>
      refine ⟨h₀,?_⟩
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact log_le_log (by positivity) ((le_log_iff_exp_le ((exp_pos _).trans_le h₀)).mpr h₀)
    | succ j ih =>
      obtain ⟨ht, hx⟩ := ih (by omega)
      have hp := (exp_pos _).trans_le ht
      have ht' : 0 < log (T j) :=
        (show 0 < δ * L by positivity).trans_le ((le_log_iff_exp_le hp).mpr ht)
      have hj' : (j : ℝ) ≤ B :=
        (Nat.cast_le.mpr (by omega : j ≤ ⌊B⌋₊)).trans (Nat.floor_le hb)
      have hg := step j ht (h j hj')
      refine ⟨ht.trans ((le_mul_of_one_le_right hp.le (by
        exact le_add_of_nonneg_right (by positivity))).trans hg),?_⟩
      have hu' := (log_le_iff_le_exp hp).mpr (hu j)
      have hgain : log (log (T j)) + r ≤ log (log (T (j + 1))) :=
        loglog_gain hc hL ht' hp hu' hg
      rw [Nat.cast_succ, add_mul, one_mul,← add_assoc]
      exact (add_le_add_left hx _).trans hgain
  obtain ⟨ht, hx⟩ := bound (⌊B⌋₊ + 1) le_rfl
  have hp := (exp_pos _).trans_le ht
  have ht' := (show 0 < δ * L by positivity).trans_le ((le_log_iff_exp_le hp).mpr ht)
  have hupper := hx.trans (log_le_log ht' ((log_le_iff_le_exp hp).mpr (hu _)))
  have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one B) hr
  rw [Nat.cast_add, Nat.cast_one] at hupper
  exact (add_lt_add_right hlt (log (δ * L))).not_ge (hupper.trans_eq hid.symm)

end Hexagon.Last

end

-- HexLastLabels.lean
section

/-! # Labeling ordered images of a prefix

For each underlying set, fix a base image of the prefix. Quotienting each
representative by the corresponding base word gives a word preserving the
prefix setwise. Its conjugates of prefix stabilizers thus fix the prefix.
-/
namespace Hexagon.Last
open Equiv Finset LowDegree WordBall Eleven
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {k R : ℕ}

/-- The filtered set `(ball S (16 * R)).filter (fun g => onTuple k g P = P)` used by `Last`. -/
def stab (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) :=
  (ball S (16 * R)).filter (fun g => onTuple k g P = P)

/-- The short stabilizer can be multiplied by representatives of all the
images of the prefix. -/
theorem product_bound (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) :
    (imagesOf S (3 * R) P).card * (stab S R P).card ≤ (ball S (19 * R)).card := by
  let Y := imagesOf S (3 * R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S (3 * R), onTuple k g P = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥(stab S R P) → ↥(ball S (19 * R)) :=
    fun p => ⟨g p.1 * p.2.val, ball_mono (by omega : 3 * R + 16 * R ≤ 19 * R)
      (WordBall.mul_mem (hg p.1) (mem_filter.mp p.2.property).1)⟩
  have hf (p : ↥Y × ↥(stab S R P)) : onTuple k (f p).val P = p.1.val := by
    change onTuple k (g p.1 * p.2.val) P = _
    rw [onTuple_mul, (mem_filter.mp p.2.property).2, he]
  have hi : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    have hxy : x = y := Subtype.ext ((hf (x, a)).symm.trans
      ((congrArg (fun t => onTuple k t.val P) h).trans (hf (y, b))))
    subst y
    have hh : g x * a.val = g x * b.val := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hh))
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem representatives (hs : ∀ g ∈ S, g⁻¹ ∈ S) (R : ℕ) (P : Tuple V k) :
    ∃ (Q : ↥(imagesOf S (3 * R) P) → ↥((univ : Finset V).powersetCard k))
      (v : ↥(imagesOf S (3 * R) P) → Perm V),
      (∀ a, v a ∈ ball S (6 * R)) ∧
      (∀ a b, Q a = Q b → v a = v b → a = b) ∧
      ∀ a h, h ∈ ball S (4 * R) → (∀ i, h (P i) = P i) → v a * h * (v a)⁻¹ ∈ stab S R P := by
  let Y := imagesOf S (3 * R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S (3 * R), onTuple k g P = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let Q : ↥Y → ↥((univ : Finset V).powersetCard k) := fun y =>
    ⟨univ.image y.val, mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_image_of_injective _ y.val.injective, card_univ, Fintype.card_fin]⟩⟩
  let base (A : Set.range Q) : ↥Y := Classical.choose A.property
  let B (y : ↥Y) := base ⟨Q y, Set.mem_range_self y⟩
  have hB (y : ↥Y) : Q (B y) = Q y :=
    Classical.choose_spec (show Q y ∈ Set.range Q from Set.mem_range_self y)
  let v (y : ↥Y) := (g (B y))⁻¹ * g y
  have hv (y : ↥Y) : v y ∈ ball S (6 * R) :=
    ball_mono (by omega : 2 * (3 * R) ≤ 6 * R) (quotient_mem hs (hg y) (hg (B y)))
  refine ⟨Q, v, hv,?_,?_⟩
  · intro a b hab h
    have hh : B a = B b := congrArg base (Subtype.ext hab)
    unfold v at h
    rw [hh] at h
    exact Subtype.ext ((he a).symm.trans ((congrArg (fun t => onTuple k t P)
      (mul_left_cancel h)).trans (he b)))
  · intro a h hh hfix
    refine mem_filter.mpr ⟨ball_mono (by omega : 6 * R + 4 * R + 6 * R ≤ 16 * R)
      (WordBall.mul_mem (WordBall.mul_mem (hv a) hh) (WordBall.inv_mem hs (hv a))),?_⟩
    refine Function.Embedding.ext fun i => ?_
    have hset : univ.image (B a).val = univ.image a.val := congrArg Subtype.val (hB a)
    have hmem : (B a).val i ∈ univ.image a.val := hset ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem
    rw [← he a,← he (B a)] at hj
    have hi : v a (P j) = P i := by
      change (g (B a)).symm (g a (P j)) = P i
      exact (g (B a)).symm_apply_eq.mpr hj
    change v a (h ((v a).symm (P i))) = P i
    rw [← hi, (v a).symm_apply_apply, hfix]

end
end Hexagon.Last

end

-- HexLastLoop.lean
section

/-! # Paying for accuracy increments in the second range

An extension by a fixed factor in the tuple length is enough. Both the
logarithm of the required accuracy degree and that of the volume parameter
are bounded by `L / log L`. Thus charges of order `log L` per increment
still give a total charge of order `L`.
-/
namespace Hexagon.Middle
open Real Finset

theorem loop {L : ℝ} {W D : ℕ} (T : ℕ → ℝ) (Good : ℕ → ℕ → Prop) (Done : ℕ → Prop)
    (hL : 100000000 ≤ L) (hW : 1 ≤ W) (hinit : Good W D)
    (bounds : ∀ R d, W ≤ R → Good R d →
      1 ≤ T R ∧ 1 ≤ d ∧ (d : ℝ) ≤ exp (L / log L))
    (finish : ∀ R, W ≤ R → exp (L / log L) ≤ T R → Done R)
    (next : ∀ R d, W ≤ R → Good R d → T R ≤ exp (L / log L) →
      (∃ U : ℕ, R ≤ U ∧ log U ≤ log R + 200 * log L ∧ Done U) ∨
      ∃ U e : ℕ, R < U ∧ log U ≤ log R + 200 * log L ∧ Good U e ∧
        log (T R) + log d + 1 / 10 ^ 22 ≤ log (T U) + log e) :
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10 ^ 26 * L ∧ Done R := by
  classical
  have ha : 0 < log L := log_pos (by linarith only [hL])
  let B := log W + 10 ^ 26 * L
  let fee (R d : ℕ) := 10 ^ 25 * log L * (log (T R) + log d)
  let P (R : ℕ) := W ≤ R ∧ ∃ d, Good R d ∧ log R ≤ log W + fee R d
  by_contra! he
  have base : P W := by
    obtain ⟨ht, hd, _⟩ := bounds W D le_rfl hinit
    have ht' := log_nonneg ht
    have hd' := log_nonneg (by exact_mod_cast hd : (1 : ℝ) ≤ D)
    exact ⟨le_rfl, D, hinit, le_add_of_nonneg_right (by unfold fee; positivity)⟩
  let F := (range (⌊exp B⌋₊ + 1)).filter P
  have mem (R : ℕ) (h : P R) (hb : log R ≤ B) : R ∈ F := by
    have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (hW.trans h.1)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor ((log_le_iff_le_exp hp).mp hb))), h⟩
  obtain ⟨R, hR, hmax⟩ := F.exists_max_image id
    ⟨W, mem W base (by unfold B; linarith only [hL])⟩
  obtain ⟨hr, d, hd, hcost⟩ := (mem_filter.mp hR).2
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (hW.trans hr)
  have hb : log R ≤ B := by
    have hm : R ≤ ⌊exp B⌋₊ := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hR).1)
    exact (log_le_iff_le_exp hp).mpr
      ((Nat.cast_le.mpr hm).trans (Nat.floor_le (exp_pos _).le))
  have ht : T R ≤ exp (L / log L) :=
    le_of_not_ge (fun h => he R hr hb (finish R hr h))
  have hroom : log R + 200 * log L ≤ B := by
    obtain ⟨ht₀, hd₀, hdu⟩ := bounds R d hr hd
    have hh := add_le_add ((log_le_iff_le_exp (zero_lt_one.trans_le ht₀)).mpr ht)
      ((log_le_iff_le_exp (Nat.cast_pos.mpr hd₀)).mpr hdu)
    have hx := mul_le_mul_of_nonneg_left hh ha.le
    rw [mul_add, mul_add, mul_div_cancel₀ _ ha.ne'] at hx
    unfold fee at hcost
    unfold B
    linarith only [hx, hcost, hL, log_le_sub_one_of_pos (by linarith only [hL] : 0 < L)]
  rcases next R d hr hd ht with ⟨U, hu, hlog, hs⟩ | ⟨U, e, hu, hlog, hg, hinc⟩
  · exact he U (hr.trans hu) (hlog.trans hroom) hs
  have hpaid : log U ≤ log W + fee U e := by
    have h := mul_le_mul_of_nonneg_left hinc ha.le
    unfold fee at hcost ⊢
    linarith only [h, hlog, hcost, ha]
  exact hu.not_ge (hmax U (mem U ⟨hr.trans hu.le, e, hg, hpaid⟩ (hlog.trans hroom)))

end Hexagon.Middle

end

-- HexLastMass.lean
section

/-! # Lemma 10. A deterministic consequence of the two moments

Test the mass deficit and the squared row norm together. Each passing row
forces its own orbit to have at least `n / A` points, so at most `A` orbits
are needed. This bypasses the separate classification by the fraction of
exceptional points in each orbit.
-/
namespace Hexagon.Last
open Finset Twelve
variable {V : Type} [Fintype V] {A : ℝ} {E : Setoid V} {P : V → V → ℝ}

/-- The row cost given by `A * (1 - ∑ y, p y) ^ 2 + (Fintype.card V : ℝ) * (∑ y, (p y) ^ 2)`. -/
noncomputable def rowCost (A : ℝ) (p : V → ℝ) : ℝ :=
  A * (1 - ∑ y, p y) ^ 2 + (Fintype.card V : ℝ) * (∑ y, (p y) ^ 2)

end Hexagon.Last

end

end BabaiDiameter
