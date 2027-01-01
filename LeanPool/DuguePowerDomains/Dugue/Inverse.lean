/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Amplify

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-!
# From an inverse coefficient to a positive multiplicative test

The inverse test is supported on one finite lower box. Hence its expectations
under every translation are controlled by finitely many continuous functions.
-/

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
open Finset Filter Topology MvPowerSeries

namespace Dugue.Amplify

variable {X : Type}

private theorem finite_part {P : X → ℝ} {a : ℝ} (hp : ∀ x, 0 ≤ P x)
    (hP : HasSum P a) (L : Finset X) : ∑ x ∈ L, P x ≤ a :=
  (hP.summable.sum_le_tsum L (fun x _ => hp x)).trans_eq hP.tsum_eq

/-- Strict additive separation on a finite box implies a positive test for products. -/
theorem make_test {P : X → ℝ} (hp : ∀ x, 0 ≤ P x) (hP : HasSum P 1)
    (L : Finset X) (f : X → ℝ) (hf : ∀ x ∉ L, f x = 0)
    {δ : ℝ} (hd : 0 < δ) (hl : (∑ x ∈ L, P x * f x) < -δ) :
    ∃ T : Test P, ∀ Q : X → ℝ, (∀ x, 0 ≤ Q x) → HasSum Q 1 →
      -δ ≤ (∑ x ∈ L, Q x * f x) → T.controls Q := by
  let u (c : ℝ) (x : X) := 1 - c * f x
  let g (c : ℝ) := ∑ x ∈ L, P x * f x / u c x
  have hg : ContinuousAt g 0 := by
    unfold ContinuousAt g
    apply tendsto_finsetSum
    intro x _
    exact continuousAt_const.div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by simp [u])
  have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x ∈ L, 0 < u c x := by
    rw [Filter.eventually_all_finset]
    intro x _
    have hu : Continuous fun c => u c x := continuous_const.sub (continuous_id.mul continuous_const)
    exact ((hu.continuousAt (x := 0)).eventually (lt_mem_nhds
      (show 0 < u 0 x by simp [u]))).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), (1 + c * δ) * g c < -δ := by
    have hcont : ContinuousAt (fun c => (1 + c * δ) * g c) 0 :=
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).mul hg
    exact (hcont.eventually (gt_mem_nhds (by simpa [g, u] using hl))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨c, hc, ha, hb⟩ := (eventually_mem_nhdsWithin.and (h1.and h2)).exists
  change 0 < c at hc
  have hu (x : X) : 0 < u c x := by
    by_cases hx : x ∈ L
    · exact ha x hx
    · simp [u, hf x hx]
  let D := 1 + c * δ
  have hD : 0 < D := by unfold D; positivity
  let w (x : X) := u c x / D
  have hw (x : X) : 0 < w x := div_pos (hu x) hD
  have hsum : HasSum (fun x => P x / w x) (D * (1 + c * g c)) := by
    have hfin : HasSum (fun x => P x * f x / u c x) (g c) :=
      hasSum_sum_of_ne_finset_zero fun x hx => by simp [hf x hx]
    refine ((hP.add (hfin.mul_left c)).mul_left D).congr_fun fun x => ?_
    unfold w
    rw [div_div_eq_mul_div]
    field_simp [ne_of_gt (hu x)]
    unfold u
    ring
  have hnn (x : X) : 0 ≤ P x / w x := div_nonneg (hp x) (hw x).le
  refine ⟨⟨w, hw, _, (finite_part hnn hsum ∅).trans' (by simp), ?_, finite_part hnn hsum⟩, ?_⟩
  · change D * g c < -δ at hb
    have he : D * (1 + c * g c) = 1 + c * (δ + D * g c) := by unfold D; ring
    rw [he]
    linarith [mul_neg_of_pos_of_neg hc (by linarith : δ + D * g c < 0)]
  intro Q hq hQ he L'
  have hfin : HasSum (fun x => Q x * f x) (∑ x ∈ L, Q x * f x) :=
    hasSum_sum_of_ne_finset_zero fun x hx => by simp [hf x hx]
  have hs : HasSum (fun x => Q x * w x) ((1 - c * ∑ x ∈ L, Q x * f x) / D) := by
    refine ((hQ.sub (hfin.mul_left c)).div_const D).congr_fun fun x => ?_
    simp only [w, u, ← mul_div_assoc]
    ring
  apply (finite_part (fun x => mul_nonneg (hq x) (hw x).le) hs L').trans
  rw [div_le_iff₀ hD, one_mul]
  unfold D
  linarith [mul_le_mul_of_nonneg_left he hc.le]

variable {σ : Type} {d : ℕ}
local notation "D" => σ →₀ ℕ
local notation "E" => Fin d → ℝ

/-- Internal component of the Dugué power-domain formalization. -/
def shifted (A : MvPowerSeries σ ℝ) (z x : D) : ℝ :=
  if z ≤ x then coeff (x-z) A else 0

theorem shifted_nn {A : MvPowerSeries σ ℝ} (ha : CoeffNonneg A) (z x : D) :
    0 ≤ shifted A z x := by
  unfold shifted
  split <;> [apply ha; exact le_rfl]

theorem shifted_sum {A : MvPowerSeries σ ℝ} (hm : HasSum (fun x => coeff x A) 1)
    (z : D) : HasSum (shifted A z) 1 := by
  have hi : Function.Injective (fun x : D => x + z) := fun _ _ h => add_right_cancel h
  rw [← hi.hasSum_iff]
  · simpa [Function.comp_def, shifted, show ∀ x : D, z ≤ x+z from fun _ => le_add_left le_rfl]
      using hm
  · intro x hx
    exact ite_eq_right (fun hz => hx ⟨x-z, tsub_add_cancel_of_le hz⟩)

/-- Internal component of the Dugué power-domain formalization. -/
def inverse (A : MvPowerSeries σ ℝ) (b x : D) : ℝ :=
  if x ≤ b then coeff (b-x) A else 0

theorem test_mean (A W : MvPowerSeries σ ℝ) (b z : D) :
    ∑ x ∈ lowerBox b, shifted A z x * inverse W b x =
      if z ≤ b then coeff (b-z) (A * W) else 0 := by
  by_cases hz : z ≤ b
  · rw [ite_eq_left hz, coeff_mul]
    simp only [shifted, ite_mul, zero_mul, ← sum_filter]
    refine sum_bij' (fun x _ => (x-z,b-x)) (fun p _ => p.1+z) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h, hx⟩ := mem_filter.mp hx
      rw [mem_antidiagonal]
      have := mem_lowerBox.mp h
      apply add_right_cancel (b := z)
      rw [tsub_add_cancel_of_le hz, add_right_comm,
        tsub_add_cancel_of_le hx, add_tsub_cancel_of_le this]
    · intro p hp
      rw [mem_filter, mem_lowerBox]
      refine ⟨(le_tsub_iff_right hz).mp ?_, le_add_left le_rfl⟩
      rw [← mem_antidiagonal.mp hp]
      exact le_add_right le_rfl
    · exact fun x hx => tsub_add_cancel_of_le (mem_filter.mp hx).2
    · intro p hp
      simp only [add_tsub_cancel_right]
      rw [add_comm, ← tsub_tsub, ← mem_antidiagonal.mp hp, add_tsub_cancel_left]
    · intro x hx
      rw [inverse, ite_eq_left (mem_lowerBox.mp (mem_filter.mp hx).1)]
  · rw [ite_eq_right hz]
    exact sum_eq_zero fun x hx => by
      rw [shifted, ite_eq_right (fun h => hz (h.trans (mem_lowerBox.mp hx))), zero_mul]


variable (F : Block d σ)

/-- One test works for all shifts and all parameters in a neighborhood. -/
theorem near_test {p s : Fin d → ℝ} (hp : p ∈ F.pass) (hs : p - s ∉ F.pass) :
    ∃ T : Test (fun x => coeff x (F.a p)), ∃ W : Set E, IsOpen W ∧ s ∈ W ∧
      ∀ q ∈ W, q ∈ F.pass → ∀ z, T.controls (shifted (F.a q) z) := by
  change ¬ ∀ b, 0 ≤ coeff b (F.a (p-s)) at hs
  push Not at hs
  obtain ⟨b, hb⟩ := hs
  obtain ⟨δ, hd, hd'⟩ := exists_between (neg_pos.mpr hb)
  let f := inverse (F.a (-s)) b
  have he (q : E) (z : D) : ∑ x ∈ lowerBox b, shifted (F.a q) z x * f x =
      if z ≤ b then coeff (b-z) (F.a (q-s)) else 0 := by
    rw [test_mean, sub_eq_add_neg, F.add]
  have hl : (∑ x ∈ lowerBox b, coeff x (F.a p) * f x) < -δ := by
    have hh :
        (∑ x ∈ lowerBox b, coeff x (F.a p) * f x) = coeff b (F.a (p - s)) := by
      simpa [shifted] using he p 0
    rw [hh]
    linarith
  obtain ⟨T, ht⟩ := make_test (P := fun x => coeff x (F.a p)) hp (F.mass p) (lowerBox b)
    f (fun x hx => ite_eq_right (mt mem_lowerBox.mpr hx)) hd hl
  let W := ⋂ z ∈ lowerBox b, {q : E | -δ < coeff (b-z) (F.a (q-s))}
  refine ⟨T, W, isOpen_biInter_finset (fun z _ => isOpen_lt continuous_const
    ((F.cont _).comp (continuous_id.sub continuous_const))), ?_, ?_⟩
  · refine Set.mem_iInter₂.mpr fun z _ => ?_
    change -δ < coeff (b-z) (F.a (s-s))
    rw [sub_self, F.zero, coeff_one]
    split <;> linarith
  intro q hq hpass z
  apply ht _ (shifted_nn hpass z) (shifted_sum (F.mass q) z)
  rw [he]
  split
  · exact le_of_lt (Set.mem_iInter₂.mp hq _ (mem_lowerBox.mpr ‹_›))
  · exact neg_nonpos.mpr hd.le

theorem finite_tests {p : Fin d → ℝ} {K : Set E} (hk : IsCompact K) (hkf : K ⊆ F.pass)
    (hp : p ∈ F.pass) (hs : ∀ s ∈ K, p - s ∉ F.pass) :
    ∃ J : Finset (Test (fun x => coeff x (F.a p))),
      ∀ q ∈ K, ∃ T ∈ J, ∀ z, T.controls (shifted (F.a q) z) := by
  choose T W ho hw ht using fun s : K => near_test F hp (hs s s.property)
  obtain ⟨L, hL⟩ := hk.elim_finite_subcover W ho
    (fun s h => Set.mem_iUnion.mpr ⟨⟨s,h⟩, hw _⟩)
  refine ⟨L.image T, fun q hq => ?_⟩
  obtain ⟨i, hi, hqi⟩ := Set.mem_iUnion₂.mp (hL hq)
  exact ⟨T i, mem_image_of_mem T hi, ht i q hqi (hkf hq)⟩

theorem separating_event {p : Fin d → ℝ} {K : Set E} (hk : IsCompact K) (hkf : K ⊆ F.pass)
    (hp : p ∈ F.pass) (hs : ∀ s ∈ K, p - s ∉ F.pass) {c : ℝ} (hc : c < 1) :
    ∃ n : ℕ, ∃ B : Finset (Fin n → D),
      c < (∑ x ∈ B, ∏ i, coeff (x i) (F.a p)) ∧
      ∀ q ∈ K, ∀ z : Fin n → D, (∑ x ∈ B, ∏ i, shifted (F.a q) (z i) (x i)) ≤ 1/4 := by
  obtain ⟨J, hj⟩ := finite_tests F hk hkf hp hs
  obtain ⟨n, B, hB, ha⟩ := amplify J hp (F.mass p) hc
  refine ⟨n, B, hB, fun q hq z => ?_⟩
  obtain ⟨T, ht, hT⟩ := hj q hq
  exact ha (fun i => shifted (F.a q) (z i)) (fun _ => shifted_nn (hkf hq) _)
    ⟨T, ht, fun i => hT _⟩

end Dugue.Amplify
