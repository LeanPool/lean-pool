/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DilationAux

/-!
# Lemma `remove-dilation` (Hajłasz–Koskela chain argument)

Abstract form, in a metric measure space with the "geodesic step" property `hgeo`.
From a dilated local Poincaré inequality on small balls (hypothesis `hPI`, dilation `λ`),
a doubling-type comparison (`hV`, `hD`) and Lebesgue differentiation along chains of balls
(`hLeb`) we derive the non-dilated inequality on `B = B(o,r)`:
`∫_B |f - f_B|^p ≤ (8 C r)^p M D ∫_B g^p`.

References: P. Hajłasz, P. Koskela, *Sobolev met Poincaré*, Mem. AMS 688 (2000), §9;
D. Jerison, Duke Math. J. 53 (1986); the paper, Lemma `remove-dilation`.
The chain `x_j` is built inductively (`exists_chain`), avoiding any measurable selection:
only the pointwise bound is proved along the chain, and the integrated quantities
`F_j` are measurable by Tonelli.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau



variable {α : Type*} [MetricSpace α] [MeasurableSpace α]

/-- `a⁻¹ ≤ M b⁻¹` from `b ≤ M a`. -/
theorem inv_le_of_le_mul' {a b M : ℝ≥0∞} (ha0 : a ≠ 0) (haT : a ≠ ⊤) (hb0 : b ≠ 0)
    (hbT : b ≠ ⊤) (h : b ≤ M * a) : a⁻¹ ≤ M * b⁻¹ := by
  calc a⁻¹ = a⁻¹ * b * b⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hb0 hbT, mul_one]
    _ ≤ a⁻¹ * (M * a) * b⁻¹ := mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
    _ = M * b⁻¹ := by rw [mul_comm M, ← mul_assoc, ENNReal.inv_mul_cancel ha0 haT, one_mul]

/-- Weighted Hölder for series: if `e_j^p ≤ c_j^p b_j` then
`(Σ e_j)^p ≤ (Σ c_j)^{p-1} Σ c_j b_j`. -/
theorem weighted_holder_tsum (e c b : ℕ → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p)
    (h : ∀ j, e j ^ p ≤ c j ^ p * b j) :
    (∑' j, e j) ^ p ≤ (∑' j, c j) ^ (p - 1) * ∑' j, c j * b j := by
  have hp0 : 0 < p := by linarith
  have he : ∀ j, e j ≤ c j * b j ^ p⁻¹ := by
    intro j
    have := ENNReal.rpow_le_rpow (h j) (inv_nonneg.mpr hp0.le)
    rwa [ENNReal.rpow_rpow_inv hp0.ne', ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le),
      ENNReal.rpow_rpow_inv hp0.ne'] at this
  set X := (∑' j, c j) ^ (p - 1) * ∑' j, c j * b j with hX
  have hn : ∀ n, ∑ j ∈ Finset.range n, e j ≤ X ^ p⁻¹ := by
    intro n
    rw [ENNReal.le_rpow_inv_iff hp0]
    calc (∑ j ∈ Finset.range n, e j) ^ p
        ≤ (∑ j ∈ Finset.range n, c j * b j ^ p⁻¹) ^ p :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ => he j) hp0.le
      _ ≤ (∑ j ∈ Finset.range n, c j) ^ (p - 1) *
            ∑ j ∈ Finset.range n, c j * (b j ^ p⁻¹) ^ p :=
          finite_holder _ _ (fun j => b j ^ p⁻¹) hp
      _ ≤ X := by
          simp only [ENNReal.rpow_inv_rpow hp0.ne']
          exact mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum _) (by linarith))
            (sum_le_tsum _)
  have := ENNReal.tsum_le_of_sum_range_le hn
  calc (∑' j, e j) ^ p ≤ (X ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow this hp0.le
    _ = X := ENNReal.rpow_inv_rpow hp0.ne' X

omit [MeasurableSpace α] in
/-- Inductive construction of the chain of centres. -/
theorem exists_chain
    (hgeo : ∀ y x : α, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {o x : α} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : dist o x < r) :
    ∃ w : ℕ → α, w 0 = o ∧ ∀ j, dist o (w j) ≤ r - r * (1 - ε) ^ j ∧
      dist (w j) x ≤ r * (1 - ε) ^ j ∧ dist (w j) (w (j + 1)) ≤ ε * (r * (1 - ε) ^ j) := by
  have hstep : ∀ (y : α) (j : ℕ), ∃ z, dist y z ≤ ε * (r * (1 - ε) ^ j) ∧
      dist z x ≤ max (dist y x - ε * (r * (1 - ε) ^ j)) 0 := fun y j =>
    hgeo y x _ (mul_nonneg hε.le (mul_nonneg hr.le (pow_nonneg (by linarith) j)))
  choose F hF1 hF2 using hstep
  obtain ⟨w, hw0, hws⟩ : ∃ w : ℕ → α, w 0 = o ∧ ∀ j, w (j + 1) = F (w j) j :=
    ⟨fun j => Nat.rec o (fun j y => F y j) j, rfl, fun j => rfl⟩
  have hrec : ∀ j : ℕ, r * (1 - ε) ^ (j + 1) = r * (1 - ε) ^ j - ε * (r * (1 - ε) ^ j) := by
    intro j; rw [pow_succ]; ring
  have hinv : ∀ j, dist o (w j) ≤ r - r * (1 - ε) ^ j ∧ dist (w j) x ≤ r * (1 - ε) ^ j := by
    intro j
    induction j with
    | zero =>
      rw [hw0]; simp only [pow_zero, mul_one, sub_self, dist_self]; exact ⟨le_rfl, hx.le⟩
    | succ j ih =>
      have hρ0 : 0 ≤ r * (1 - ε) ^ (j + 1) := mul_nonneg hr.le (pow_nonneg (by linarith) _)
      rw [hws, hrec]
      refine ⟨?_, ?_⟩
      · calc dist o (F (w j) j) ≤ dist o (w j) + dist (w j) (F (w j) j) := dist_triangle _ _ _
          _ ≤ _ := by linarith [ih.1, hF1 (w j) j]
      · refine (hF2 (w j) j).trans (max_le (by linarith [ih.2]) ?_)
        rw [← hrec]; exact hρ0
  exact ⟨w, hw0, fun j => ⟨(hinv j).1, (hinv j).2, by rw [hws]; exact hF1 (w j) j⟩⟩

variable [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α} [SFinite μ]

omit [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] in
theorem ball_indicator_eq (h : α → ℝ≥0∞) (ρ : ℝ) (x z : α) :
    (ball x ρ).indicator h z =
      {q : α × α | dist q.1 q.2 < ρ}.indicator (fun q => h q.2) (x, z) := by
  have hiff : z ∈ ball x ρ ↔ dist x z < ρ := by rw [mem_ball, dist_comm]
  by_cases hxz : dist x z < ρ
  · rw [Set.indicator_of_mem (hiff.mpr hxz),
      Set.indicator_of_mem (show (x, z) ∈ {q : α × α | dist q.1 q.2 < ρ} from hxz)]
  · rw [Set.indicator_of_notMem (fun h' => hxz (hiff.mp h')),
      Set.indicator_of_notMem (show (x, z) ∉ {q : α × α | dist q.1 q.2 < ρ} from hxz)]

/-- Measurability of `F(x) = μ(B(x,ρ))⁻¹ ∫_{B ∩ B(x,ρ)} h`. -/
theorem measurable_F (B : Set α) (ρ : ℝ) {h : α → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun x => (μ (ball x ρ))⁻¹ * ∫⁻ z in B, (ball x ρ).indicator h z ∂μ := by
  have hs : MeasurableSet {q : α × α | dist q.1 q.2 < ρ} :=
    (isOpen_lt continuous_dist continuous_const).measurableSet
  have hk : Measurable fun q : α × α =>
      {q : α × α | dist q.1 q.2 < ρ}.indicator (fun q => h q.2) q :=
    (hh.comp measurable_snd).indicator hs
  have e : (fun x => ∫⁻ z in B, (ball x ρ).indicator h z ∂μ) =
      fun x => ∫⁻ z, {q : α × α | dist q.1 q.2 < ρ}.indicator (fun q => h q.2) (x, z)
        ∂(μ.restrict B) := by
    funext x; exact lintegral_congr fun z => ball_indicator_eq h ρ x z
  refine (measurable_measure_ball' ρ).inv.mul ?_
  rw [e]; exact hk.lintegral_prod_right'

omit [MetricSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] [SFinite μ] in
/-- Comparison of `f_B` with any constant: `∫_U |f - f_U|^p ≤ 2^p ∫_U |f - a|^p`. -/
theorem lintegral_sub_avg_le {U : Set α} (hU0 : μ U ≠ 0) (hUT : μ U ≠ ⊤) {f : α → ℝ}
    (hf : IntegrableOn f U μ) (a : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x in U, ENNReal.ofReal |f x - ⨍ y in U, f y ∂μ| ^ p ∂μ ≤
      2 ^ p * ∫⁻ x in U, ENNReal.ofReal |f x - a| ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  set m := ⨍ y in U, f y ∂μ with hm
  set Y := ENNReal.ofReal |m - a| with hY
  set J := ∫⁻ x in U, ENNReal.ofReal |f x - a| ^ p ∂μ with hJ
  have hpt : ∀ x, ENNReal.ofReal |f x - m| ^ p ≤
      2 ^ (p - 1) * (ENNReal.ofReal |f x - a| ^ p + Y ^ p) := by
    intro x
    have h1 : ENNReal.ofReal |f x - m| ≤ ENNReal.ofReal |f x - a| + Y := by
      rw [hY, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := abs_sub_le (f x) a m
      rw [abs_sub_comm a m] at this; exact this
    exact (ENNReal.rpow_le_rpow h1 hp0.le).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
  have hYJ : Y ^ p * μ U ≤ J := by
    have := avg_sub_rpow_le (μ := μ) hU0 hUT hf a hp
    calc Y ^ p * μ U ≤ (μ U)⁻¹ * J * μ U := mul_le_mul' this le_rfl
      _ = J := by rw [mul_comm _ J, mul_assoc, ENNReal.inv_mul_cancel hU0 hUT, mul_one]
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg (x := 2) (p - 1) 1 (by linarith) zero_le_one, ENNReal.rpow_one]
  calc ∫⁻ x in U, ENNReal.ofReal |f x - m| ^ p ∂μ
      ≤ ∫⁻ x in U, 2 ^ (p - 1) * (ENNReal.ofReal |f x - a| ^ p + Y ^ p) ∂μ :=
        lintegral_mono hpt
    _ = 2 ^ (p - 1) * (J + Y ^ p * μ U) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          (by simp)), lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ 2 ^ (p - 1) * (J + J) := mul_le_mul' le_rfl (add_le_add le_rfl hYJ)
    _ = 2 ^ p * J := by rw [← two_mul, ← mul_assoc, h2]

omit [SecondCountableTopology α] [SFinite μ] in
/-- One step of the chain: comparison of a small closed-ball average with the average on `W`. -/
theorem term_bound {o x c w : α} {r ε lam C ρ ρ' s : ℝ} {M : ℝ≥0∞} {f : α → ℝ}
    {g : α → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) (hlam : 1 ≤ lam)
    (hpos : ∀ z ρ, 0 < ρ → μ (ball z ρ) ≠ 0) (hfin : ∀ z ρ, μ (ball z ρ) ≠ ⊤)
    (hV : ∀ z ρ, 0 < ρ → ρ ≤ r → μ (ball z (3 * ρ)) ≤ M * μ (ball z (ε * ρ)))
    (hf : IntegrableOn f (ball o r) μ)
    (hPI : ∀ c s, 0 < s → s ≤ 2 * ε * r → closedBall c (lam * s) ⊆ ball o r →
      ∫⁻ x in ball c s, ENNReal.ofReal |f x - ⨍ y in ball c s, f y ∂μ| ^ p ∂μ ≤
        ENNReal.ofReal (C * s) ^ p * ∫⁻ z in ball c (lam * s), g z ^ p ∂μ)
    (hε : 0 < ε) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hcx : dist c x ≤ ρ) (hρ'0 : 0 < ρ')
    (hρ' : ρ' ≤ ρ) (hs0 : 0 < s) (hs : s ≤ 2 * ε * r) (hUW : closedBall c (ε * ρ) ⊆ ball w s)
    (hWB : closedBall w (lam * s) ⊆ ball o r) (hWV : ball w (lam * s) ⊆ ball x (2 * ρ')) :
    ENNReal.ofReal |(⨍ y in closedBall c (ε * ρ), f y ∂μ) - ⨍ y in ball w s, f y ∂μ| ^ p ≤
      ENNReal.ofReal (C * s) ^ p * (M * ((μ (ball x (2 * ρ')))⁻¹ *
        ∫⁻ z in ball o r, (ball x (2 * ρ')).indicator (fun z => g z ^ p) z ∂μ)) := by
  have hWsub : ball w s ⊆ ball o r := fun z hz =>
    hWB (mem_closedBall.mpr ((mem_ball.mp hz).le.trans (le_mul_of_one_le_left hs0.le hlam)))
  have hUB : closedBall c (ε * ρ) ⊆ ball o r := hUW.trans hWsub
  have hερ : 0 < ε * ρ := mul_pos hε hρ
  have hU0 : μ (closedBall c (ε * ρ)) ≠ 0 := fun h0 =>
    hpos c _ hερ (measure_mono_null ball_subset_closedBall h0)
  have hUT : μ (closedBall c (ε * ρ)) ≠ ⊤ := ne_top_of_le_ne_top (hfin w s) (measure_mono hUW)
  have h1 := avg_sub_rpow_le (μ := μ) hU0 hUT (hf.mono_set hUB) (⨍ y in ball w s, f y ∂μ) hp
  have h2 : ∫⁻ y in closedBall c (ε * ρ),
        ENNReal.ofReal |f y - ⨍ y in ball w s, f y ∂μ| ^ p ∂μ ≤
      ∫⁻ y in ball w s, ENNReal.ofReal |f y - ⨍ y in ball w s, f y ∂μ| ^ p ∂μ :=
    lintegral_mono_set hUW
  have h3 := hPI w s hs0 hs hWB
  have h4 : ∫⁻ z in ball w (lam * s), g z ^ p ∂μ ≤
      ∫⁻ z in ball o r, (ball x (2 * ρ')).indicator (fun z => g z ^ p) z ∂μ := by
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
    exact lintegral_mono_set (subset_inter hWV (fun z hz => hWB (ball_subset_closedBall hz)))
  have hsub : ball x (2 * ρ') ⊆ ball c (3 * ρ) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    calc dist z c ≤ dist z x + dist x c := dist_triangle _ _ _
      _ < 3 * ρ := by rw [dist_comm x c]; linarith
  have h5 : (μ (closedBall c (ε * ρ)))⁻¹ ≤ M * (μ (ball x (2 * ρ')))⁻¹ :=
    inv_le_of_le_mul' hU0 hUT (hpos x _ (by linarith)) (hfin x _)
      ((measure_mono hsub).trans ((hV c ρ hρ hρr).trans
        (mul_le_mul' le_rfl (measure_mono ball_subset_closedBall))))
  calc ENNReal.ofReal |(⨍ y in closedBall c (ε * ρ), f y ∂μ) - ⨍ y in ball w s, f y ∂μ| ^ p
      ≤ (μ (closedBall c (ε * ρ)))⁻¹ * ∫⁻ y in closedBall c (ε * ρ),
          ENNReal.ofReal |f y - ⨍ y in ball w s, f y ∂μ| ^ p ∂μ := h1
    _ ≤ (μ (closedBall c (ε * ρ)))⁻¹ *
          (ENNReal.ofReal (C * s) ^ p * ∫⁻ z in ball w (lam * s), g z ^ p ∂μ) :=
        mul_le_mul' le_rfl (h2.trans h3)
    _ ≤ (M * (μ (ball x (2 * ρ')))⁻¹) * (ENNReal.ofReal (C * s) ^ p *
          ∫⁻ z in ball o r, (ball x (2 * ρ')).indicator (fun z => g z ^ p) z ∂μ) :=
        mul_le_mul' h5 (mul_le_mul' le_rfl h4)
    _ = _ := by ring

end LiYau
