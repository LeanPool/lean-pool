/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerInterval
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Lower bound on total kernel mass

After centering each window, the residual scalar contribution of interpolation
is the variance of the two adjacent window lengths divided by the grid size.
-/

@[expose] public section

noncomputable section
namespace Twist.Lower
variable {n : ℕ} [NeZero n] {P ι : Type*} [AddCommGroup P] [Fintype P]
variable {f : P → ℝ} {t : ℝ}

private theorem blend {N t k v x y : ℝ} (hN : 0 < N) (ht : 0 < t)
    (h : N * t * v = (k + 1 - N * t) * x + (N * t - k) * y) :
    v - t = (N * t)⁻¹ * ((k + 1 - N * t) * (x - k ^ 2 / N) +
        (N * t - k) * (y - (k + 1) ^ 2 / N) + ((k + 1 - N * t) * (N * t - k) / N)) := by
  rw [← div_eq_inv_mul, eq_div_iff (mul_pos hN ht).ne', mul_comm (v - t), mul_sub, h]
  field_simp
  ring

/-- A triangular factor minus its continuous mean preserves kernel positivity
when pulled back along any homomorphism. -/
theorem PosKernel.mul_tent_sub (hf : PosKernel f) (φ : P →+ ZMod n)
    (ht : 0 < t) (ht' : t < 1 / 2) :
    PosKernel (fun p => f p * (tent t (φ p) - t)) := by
  let b := (n : ℝ) * t
  let k := ⌊b⌋₊
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hk : (k : ℝ) ≤ b := Nat.floor_le (mul_pos hn ht).le
  have hk' : b < k + (1 : ℝ) := Nat.lt_floor_add_one b
  have hkn : k < n := by
    have h : (k : ℝ) < n := by unfold b at hk; nlinarith
    exact_mod_cast h
  let c (L : ℕ) (z : ZMod n) := window L z - L / (n : ℝ)
  have hc (L : ℕ) (hL : L ≤ n) (a : ZMod n) :
      corr (c L) a = corr (window L) a - (L : ℝ) ^ 2 / n := centered_window_corr hL a
  have hu : 0 ≤ (k : ℝ) + 1 - b := sub_nonneg.mpr hk'.le
  have hv : 0 ≤ b - k := sub_nonneg.mpr hk
  have h := ((((hf.mul_corr φ (c k)).scale hu).add ((hf.mul_corr φ (c (k + 1))).scale hv)).add
    (hf.scale (div_nonneg (mul_nonneg hu hv) hn.le))).scale (inv_nonneg.mpr (mul_pos hn ht).le)
  convert h using 1
  funext p
  rw [hc k hkn.le, hc (k + 1) hkn, Nat.cast_add, Nat.cast_one]
  have he := blend (k := (k : ℝ)) (v := tent t (φ p)) (x := corr (window k) (φ p))
    (y := corr (window (k + 1)) (φ p)) hn ht (tent_interp ht ht' (φ p))
  rw [he]
  unfold b
  ring

theorem PosKernel.mul_tent (hf : PosKernel f) (φ : P →+ ZMod n)
    (ht : 0 < t) (ht' : t < 1 / 2) :
    PosKernel (fun p => f p * tent t (φ p)) := by
  convert (hf.mul_tent_sub φ ht ht').add (hf.scale ht.le) using 1
  funext p
  ring

/-- Each new coordinate retains at least a fraction t of the old mass. -/
theorem PosKernel.mass_mul_tent (hf : PosKernel f) (φ : P →+ ZMod n)
    (ht : 0 < t) (ht' : t < 1 / 2) :
    t * (∑ p, f p) ≤ ∑ p, f p * tent t (φ p) := by
  have h := (hf.mul_tent_sub φ ht ht').sum_nonneg
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  rw [mul_comm]
  exact sub_nonneg.mp h

variable (φ : ι → P →+ ZMod n)

theorem weight_kernel (ht : 0 < t) (ht' : t < 1 / 2) (s : Finset ι) :
    PosKernel (weight φ t s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show weight φ t ∅ = fun _ => 1 from funext (fun _ => Finset.prod_empty)]
    exact posKernel_one (P := P)
  | @insert i s hi ih =>
    convert ih.mul_tent (φ i) ht ht' using 1
    funext p
    rw [weight, Finset.prod_insert hi, mul_comm]
    rfl

/-- Adding any disjoint family of coordinates costs at most t to that power
as a factor in the lower bound on mass. -/
theorem mass_extend [DecidableEq ι] (ht : 0 < t) (ht' : t < 1 / 2)
    (s I : Finset ι) (hi : Disjoint I s) :
    t ^ I.card * (∑ p, weight φ t s p) ≤ ∑ p, weight φ t (I ∪ s) p := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hnot ih =>
    obtain ⟨his, hi'⟩ := Finset.disjoint_insert_left.mp hi
    have hm := (weight_kernel φ ht ht' (I ∪ s)).mass_mul_tent (φ i) ht ht'
    rw [Finset.card_insert_of_notMem hnot, pow_succ', mul_assoc, Finset.insert_union]
    refine (mul_le_mul_of_nonneg_left (ih hi') ht.le).trans ?_
    have hni : i ∉ I ∪ s := by simp [hnot, his]
    simpa only [weight, Finset.prod_insert hni, mul_comm] using hm

theorem mass_lower (ht : 0 < t) (ht' : t < 1 / 2) (s : Finset ι) :
    (Fintype.card P : ℝ) * t ^ s.card ≤ ∑ p, weight φ t s p := by
  classical
  simpa only [weight, Finset.prod_empty, Finset.union_empty, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, mul_comm] using mass_extend φ ht ht' ∅ s (by simp)

end Twist.Lower
