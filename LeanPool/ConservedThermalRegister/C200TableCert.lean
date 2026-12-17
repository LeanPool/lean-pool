/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200MaximalInner

/-! # Total-variation certification by a shared dominated digit law -/

@[expose] public section

namespace C200.Coding
open C200.Physical Finset
open scoped ENNReal
noncomputable section

/-- Native blank/read product for any collection of digit laws. -/
def rawProduct {X : Type*} (R n : ℕ) (p : Fin R → X → ℝ≥0∞) (x : Fin n → Fin R → X) :=
  ∏ i, ∏ j, p j (x i j)

/-- Normalization of the simultaneous independent raw draw, without treating
the projected reports as independent. Also holds for subprobabilities. -/
theorem rawProduct_mass {X : Type*} (R n : ℕ) (p : Fin R → X → ℝ≥0∞) :
    (∑' x, rawProduct R n p x) = (∏ i, ∑' a, p i a) ^ n :=
  by
  unfold rawProduct; rw [raw_grid_factor n (fun _ (y : Fin R → X) => ∏ j, p j (y j))]
  simp [raw_grid_factor R p]

/-- Pushforward preserves pointwise submeasure domination. -/
theorem image_le {X Y : Type*} {a b : X → ℝ≥0∞} (h : ∀ x, a x ≤ b x) (f : X → Y) (y : Y) :
    epush a f y ≤ epush b f y := by
  classical unfold epush; apply tsum_le_tsum; intro x; by_cases e : f x = y <;> simp [e, h]

/-- Exact shared-mass L¹ bound for arbitrary correlated joint outputs. -/
theorem common_l1 {Y : Type*} [Fintype Y] (p q w : Y → ℝ) (wp : ∀ y, w y ≤ p y)
    (wq : ∀ y, w y ≤ q y) (pn : ∑ y, p y = 1) (qn : ∑ y, q y = 1) :
    (∑ y, |q y - p y|) ≤ 2 * (1 - ∑ y, w y) := by
  calc
    _ ≤ ∑ y, (q y - w y + (p y - w y)) :=
      by
      apply sum_le_sum; intro y _
      exact abs_le.mpr ⟨by linarith [wq y], by linarith [wp y]⟩
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, pn, qn]; ring

/-- Independent single-coordinate approximations with an explicit shared
subprobability imply a certified L¹ bound after any joint deterministic map,
including the original shared-blank differences. Only the actually lost mass is
charged; no factor equal to the number of possible output tuples appears. -/
theorem native_table_cert {X Y : Type*} [Fintype Y] (R n : ℕ) (p q w : Fin R → X → ℝ≥0∞)
    (pn : ∀ i, ∑' x, p i x = 1) (qn : ∀ i, ∑' x, q i x = 1) (wp : ∀ i x, w i x ≤ p i x)
    (wq : ∀ i x, w i x ≤ q i x) (f : (Fin n → Fin R → X) → Y) :
    (∑ y, |(epush (rawProduct R n q) f y).toReal - (epush (rawProduct R n p) f y).toReal|) ≤
      2 * (1 - ((∏ i, ∑' a, w i a) ^ n).toReal) :=
  by
  let P := epush (rawProduct R n p) f
  let Q := epush (rawProduct R n q) f
  let W := epush (rawProduct R n w) f
  have mass (a : Fin R → X → ℝ≥0∞) :
    (∑ y, epush (rawProduct R n a) f y) = (∏ i, ∑' x, a i x) ^ n :=
    by
    have h := epush_eval (rawProduct R n a) f (fun _ => 1)
    simpa only [mul_one, rawProduct_mass, tsum_fintype] using h
  have p1 : (∑ y, P y) = 1 := by unfold P; rw [mass]; simp only [pn, prod_const_one, one_pow]
  have q1 : (∑ y, Q y) = 1 := by unfold Q; rw [mass]; simp only [qn, prod_const_one, one_pow]
  have pfin y : P y ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((single_le_sum (f := P) (fun _ _ => zero_le) (mem_univ y)).trans_eq p1)
  have qfin y : Q y ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((single_le_sum (f := Q) (fun _ _ => zero_le) (mem_univ y)).trans_eq q1)
  have ord (a b : Fin R → X → ℝ≥0∞) (h : ∀ i x, a i x ≤ b i x) (y) :
    epush (rawProduct R n a) f y ≤ epush (rawProduct R n b) f y :=
    image_le (fun x => prod_le_prod (fun _ _ => prod_le_prod (fun i _ => h i _))) f y
  have r :=
    common_l1 (fun y => (P y).toReal) (fun y => (Q y).toReal) (fun y => (W y).toReal)
      (fun y => ENNReal.toReal_mono (pfin y) (ord w p wp y))
      (fun y => ENNReal.toReal_mono (qfin y) (ord w q wq y))
      (by rw [← ENNReal.toReal_sum (fun i _ => pfin i), p1, ENNReal.toReal_one])
      (by rw [← ENNReal.toReal_sum (fun i _ => qfin i), q1, ENNReal.toReal_one])
  have wf y : W y ≠ ∞ := ne_top_of_le_ne_top (pfin y) (ord w p wp y)
  rw [← ENNReal.toReal_sum (fun i _ => wf i)] at r
  exact r.trans_eq (by rw [show (∑ i, W i) = (∏ i, ∑' a, w i a) ^ n from mass w])

end
end C200.Coding
