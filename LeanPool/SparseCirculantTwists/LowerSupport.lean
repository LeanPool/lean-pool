/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerProbability
public import Mathlib.Analysis.MeanInequalities

/-! Lower-tail estimates for a fixed Fourier mode, by AM–GM on its large coordinates. -/

@[expose] public section

noncomputable section
namespace Twist.Lower

variable {n : ℕ} [NeZero n] {P ι : Type*} [AddCommGroup P] [Fintype P]
variable (φ : ι → P →+ ZMod n) {t R : ℝ} {s J : Finset ι} {w : ι → ℝ}

/-- Contribution of a mode with coordinate weights w. -/
def budget (t : ℝ) (s : Finset ι) (w : ι → ℝ) (p : P) : ℝ :=
  ∑ i ∈ s, w i * tent t (φ i p)

/-- Total unnormalized mass of the event that a mode has small budget. -/
def badMass (t : ℝ) (s : Finset ι) (w : ι → ℝ) (R : ℝ) : ℝ :=
  ∑ p with budget φ t s w p ≤ R, weight φ t s p

/-- Cost when only the large coordinates are used. -/
def lowCost (R : ℝ) (j : ℕ) : ℝ := 4 ^ j * (4 * R / j) ^ j

/-- Cost when a further coordinate outside the large set can be used. -/
def highCost (R : ℝ) (j : ℕ) : ℝ :=
  4 ^ (j + 1) * ((8 * R * 25 ^ j) * (4 * R / j) ^ j)

private theorem amgm_pow {f : ι → ℝ} (hne : J.Nonempty)
    (hf : ∀ i ∈ J, 0 ≤ f i) (hu : ∑ i ∈ J, f i ≤ R) :
    ∏ i ∈ J, f i ≤ (R / J.card) ^ J.card := by
  have hj : 0 < J.card := Finset.card_pos.mpr hne
  have h := Real.geom_mean_le_arith_mean J (fun _ => 1) f
    (fun _ _ => zero_le_one) (by simpa using hj) hf
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h0 := Finset.prod_nonneg hf
  have he := pow_le_pow_left₀ (Real.rpow_nonneg h0 _)
    (h.trans (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _))) J.card
  rwa [Real.rpow_inv_natCast_pow h0 hj.ne'] at he

omit [NeZero n] [Fintype P] in
theorem weight_le_of_budget (hJ : J ⊆ s) (hne : J.Nonempty)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hbig : ∀ i ∈ J, 1 / 4 ≤ w i)
    {p : P} (hp : budget φ t s w p ≤ R) :
    weight φ t J p ≤ (4 * R / J.card) ^ J.card := by
  have ht (i : ι) : 0 ≤ tent t (φ i p) := le_max_right _ _
  refine amgm_pow hne (fun i _ => ht i) ?_
  calc
    _ ≤ ∑ i ∈ J, 4 * (w i * tent t (φ i p)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (ht i) (by linarith [hbig i hi])
    _ ≤ 4 * R := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hp) (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg hJ (fun i hi _ => mul_nonneg (hw i hi) (ht i))

omit [NeZero n] [Fintype P] in
theorem extra_le_of_budget (hw : ∀ i ∈ s, 0 ≤ w i) {i : ι} (hi : i ∈ s)
    {j : ℕ} (he : 1 / (8 * 25 ^ j) ≤ w i)
    {p : P} (hp : budget φ t s w p ≤ R) :
    tent t (φ i p) ≤ 8 * R * 25 ^ j := by
  have h₀ : (1 / (8 * 25 ^ j)) * tent t (φ i p) ≤ R := by
    refine (mul_le_mul_of_nonneg_right he (le_max_right _ _)).trans ?_
    exact (Finset.single_le_sum
      (f := fun a => w a * tent t (φ a p))
      (fun a ha => mul_nonneg (hw a ha) (le_max_right _ _)) hi).trans hp
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at h₀
  linarith only [h₀]

private theorem badMass_le_of_imp (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2) (hJ : J ⊆ s)
    {u : ℝ} (hu : 0 ≤ u) (h : ∀ p, budget φ t s w p ≤ R → weight φ t J p ≤ u) :
    badMass φ t s w R ≤ 4 ^ J.card * u * ∑ p, weight φ t s p := by
  apply le_trans _ (mass_small φ ht ht' hJ hu)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h p (Finset.mem_filter.mp hp).2⟩
  · exact fun _ _ _ => weight_nonneg φ _ _ _

theorem badMass_low (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2) (hR : 0 ≤ R)
    (hJ : J ⊆ s) (hne : J.Nonempty)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hbig : ∀ i ∈ J, 1 / 4 ≤ w i) :
    badMass φ t s w R ≤ lowCost R J.card * ∑ p, weight φ t s p :=
  badMass_le_of_imp φ ht ht' hJ (by positivity : 0 ≤ (4 * R / J.card) ^ J.card)
    (fun _ => weight_le_of_budget φ hJ hne hw hbig)

theorem badMass_high (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2) (hR : 0 ≤ R)
    (hJ : J ⊆ s) (hne : J.Nonempty)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hbig : ∀ i ∈ J, 1 / 4 ≤ w i)
    (hex : ∃ i ∈ s, i ∉ J ∧ 1 / (8 * 25 ^ J.card) ≤ w i) :
    badMass φ t s w R ≤ highCost R J.card * ∑ p, weight φ t s p := by
  classical
  obtain ⟨i, hi, hnot, he⟩ := hex
  unfold highCost
  rw [← Finset.card_insert_of_notMem hnot]
  apply badMass_le_of_imp φ ht ht' (Finset.insert_subset hi hJ) (by positivity)
  intro p hp
  rw [weight, Finset.prod_insert hnot]
  exact mul_le_mul (extra_le_of_budget φ hw hi he hp) (weight_le_of_budget φ hJ hne hw hbig hp)
    (weight_nonneg φ _ _ _) (by positivity)

end Twist.Lower
