/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import LeanPool.MandelbrotLocalConnectivity.AreaMap
public import LeanPool.MandelbrotLocalConnectivity.Cusps
public import LeanPool.MandelbrotLocalConnectivity.Delay
public import LeanPool.MandelbrotLocalConnectivity.Koebe
public import LeanPool.MandelbrotLocalConnectivity.PrimitiveSize

/-! # Charts and rays on the approach to a satellite component

This part of [Jas26b, Section 10] develops the estimates at a changing parameter and
continues the marked rays on the parent side of a parabolic root.
-/

@[expose] public section

section
open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Centers

/-- `τ = ⌈B₀ (log (2K) + log L)⌉` of Proposition 9.5 -/
noncomputable def tau (B₀ L K : ℝ) : ℕ := ⌈B₀ * (Real.log (2 * K) + Real.log L)⌉₊

lemma tau_le {B₀ L K : ℝ} (hB : 0 ≤ B₀) (hL : 1 ≤ L) (hK : 2 ≤ K) (hLK : L ≤ K) :
    2 * (tau B₀ L K : ℝ) + 1 ≤ (6 * B₀ + 5) * Real.log K := by
  have hK0 : 0 < K := by linarith
  have h1 : Real.log 2 ≤ Real.log K := Real.log_le_log two_pos hK
  have h2 : Real.log L ≤ Real.log K := Real.log_le_log (by linarith) hLK
  have h3 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h4 := Real.log_two_gt_d9
  have h5 : Real.log (2 * K) = Real.log 2 + Real.log K := Real.log_mul two_ne_zero hK0.ne'
  have h6 : (tau B₀ L K : ℝ) < B₀ * (Real.log (2 * K) + Real.log L) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hB (by rw [h5]; linarith))
  have h7 : B₀ * (Real.log (2 * K) + Real.log L) ≤ B₀ * (3 * Real.log K) :=
      mul_le_mul_of_nonneg_left (by linarith) hB
  nlinarith

/-- The choice of `D_⋆`: for `K > D_⋆ L` the bound (9.5) is at most `max (D_⋆ L) (K^{3/4})`. -/
lemma shorten_le {C L K : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L) (hK : (2 * C) ^ 4 * L < K) :
    C * (L + Real.sqrt K) ≤ max ((2 * C) ^ 4 * L) (Real.exp (3 / 4 * Real.log K)) := by
  set q := Real.exp (1 / 4 * Real.log K) with hq
  have h1 : (1 : ℝ) ≤ (2 * C) ^ 4 := one_le_pow₀ (by linarith)
  have hK0 : 0 < K := by nlinarith
  have hq0 : 0 < q := Real.exp_pos _
  have h4 : q ^ 4 = K := by rw [hq,
      ← Real.exp_natCast_mul]; push_cast; ring_nf; rw [Real.exp_log hK0]
  have h3 : Real.exp (3 / 4 * Real.log K) = q ^ 3 := by
    rw [hq, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have h2 : Real.sqrt K = q ^ 2 := by rw [← h4, show q ^ 4 = (q ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have h5 : 2 * C ≤ q := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq0.le ?_
    rw [h4]; nlinarith
  rw [h3, h2]
  have h6 : C * q ^ 2 ≤ q ^ 3 / 2 := by
    nlinarith [sq_nonneg q, mul_le_mul_of_nonneg_right h5 (sq_nonneg q)]
  have h8 : 2 * C ≤ (2 * C) ^ 4 := by nlinarith [one_le_pow₀ (n := 3) (by linarith : (1 : ℝ)
      ≤ 2 * C)]
  have h7 : C * L ≤ (2 * C) ^ 4 * L / 2 := by nlinarith
  have := le_max_left ((2 * C) ^ 4 * L) (q ^ 3)
  have := le_max_right ((2 * C) ^ 4 * L) (q ^ 3)
  nlinarith

/-- **The iteration in the proof of Proposition 10.7.** `Bd K x₁` stands for "every pair has
length at most `K` at every depth
between `n x₁` and `n x`". The turns discarded are at most `4 (6 B₀ + 5)` times the logarithm of
the first bound. -/
lemma iterate {C B₀ L x : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B₀) (hL : 1 ≤ L) {Bd : ℝ → ℝ → Prop}
    (hstep : ∀ K x₁ : ℝ, 2 ≤ K → 0 ≤ x₁ → x₁ < x → Bd K x₁ → Bd (C * (L + Real.sqrt K))
        (x₁ + 2 * tau B₀ L K + 1))
    (hmono : ∀ K K' x₁ : ℝ, K ≤ K' → Bd K x₁ → Bd K' x₁) (m : ℕ) :
    ∀ K x₁ : ℝ, 0 < K → 0 ≤ x₁ → Bd K x₁ → Real.log K ≤ (4 / 3) ^ m * Real.log 2 →
      x₁ + 4 * (6 * B₀ + 5) * max 0 (Real.log K) < x →
      ∃ x₂, x₁ ≤ x₂ ∧ x₂ ≤ x₁ + 4 * (6 * B₀ + 5) * max 0 (Real.log K) ∧ Bd ((2 * C) ^ 4 * L) x₂ :=
          by
  have hD : (16 : ℝ) ≤ (2 * C) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (2 * C) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hDL : 16 ≤ (2 * C) ^ 4 * L := by nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  induction m with
  | zero =>
    intro K x₁ hK hx hB1 hm hs
    refine ⟨x₁, le_rfl, by have := le_max_left 0 (Real.log K); nlinarith, hmono _ _ _ ?_ hB1⟩
    have : K ≤ 2 := (Real.log_le_log_iff hK two_pos).1 (by simpa using hm)
    linarith
  | succ m ih =>
    intro K x₁ hK hx hB1 hm hs
    rcases le_or_gt K ((2 * C) ^ 4 * L) with h | h
    · exact ⟨x₁, le_rfl, by have := le_max_left 0 (Real.log K); nlinarith, hmono _ _ _ h hB1⟩
    have hK2 : 2 ≤ K := by linarith
    have hLK : L ≤ K := by nlinarith
    have hT : 0 < Real.log K := Real.log_pos (by linarith)
    rw [max_eq_right hT.le] at hs ⊢
    have ht := tau_le hB hL hK2 hLK
    have hx1 : x₁ < x := by nlinarith
    have h2 := hstep K x₁ hK2 hx hx1 hB1
    have hτ0 : (0 : ℝ) ≤ tau B₀ L K := Nat.cast_nonneg _
    rcases le_total (Real.exp (3 / 4 * Real.log K)) ((2 * C) ^ 4 * L) with h3 | h3
    · refine ⟨_, by linarith, ?_, hmono _ _ _ ((shorten_le hC hL h).trans (max_le le_rfl h3)) h2⟩
      nlinarith
    · obtain ⟨x₂, h4, h5, h6⟩ := ih (Real.exp (3 / 4 * Real.log K)) _ (Real.exp_pos _) (by linarith)
        (hmono _ _ _ ((shorten_le hC hL h).trans (max_le h3 le_rfl)) h2) (by
          rw [Real.log_exp]; rw [pow_succ] at hm; linarith) (by
          rw [Real.log_exp, max_eq_right (by positivity)]; nlinarith)
      rw [Real.log_exp, max_eq_right (by positivity)] at h5
      exact ⟨x₂, by linarith, by nlinarith, h6⟩

/-- `x` survives: `1 + L²/2 + A (L + log (2 + x)) < x` for all `x ≥ L²` if `L` is large. -/
lemma survives (A : ℝ) (hA : 0 ≤ A) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L x : ℝ, L₀ ≤ L → L ^ 2 ≤ x →
    1 + L ^ 2 / 2 + A * (L + Real.log (2 + x)) < x := by
  refine ⟨100 * (A + 1), by linarith, fun L x hL hx => ?_⟩
  have hL0 : 100 ≤ L := by linarith
  have hx0 : 0 < 2 + x := by nlinarith
  -- `log (2 + x) ≤ 2 sqrt (2 + x)`
  set s := Real.sqrt (2 + x) with hs
  have hs2 : s ^ 2 = 2 + x := Real.sq_sqrt hx0.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hLs : L ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hlog : Real.log (2 + x) ≤ 2 * s := by
    rw [← hs2, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    push_cast; linarith
  have h1 : A * (L + Real.log (2 + x)) ≤ A * (3 * s) := mul_le_mul_of_nonneg_left (by linarith) hA
  have h2 : A * (3 * s) ≤ s ^ 2 / 25 := by nlinarith
  nlinarith

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers

/-! ## Lengths -/

/-- The length of `γ` between the times `a` and `b` for the length element `ρ |dz|`. It is used
for locally Lipschitz `γ`: a
rectifiable path has such a parametrization, by arc length. -/
noncomputable def len (ρ : ℂ → ℝ) (γ : ℝ → ℂ) (a b : ℝ) : ℝ≥0∞ := ∫⁻ t in Icc a b,
    ENNReal.ofReal (ρ (γ t)) * ‖deriv γ t‖ₑ

/-- `1 / dist (z, E)`, the length element of Section 10.4 -/
noncomputable def ed (E : Set ℂ) (z : ℂ) : ℝ := (infDist z E)⁻¹

lemma ed_nonneg (E : Set ℂ) (z : ℂ) : 0 ≤ ed E z := inv_nonneg.2 infDist_nonneg

lemma measurable_ed (E : Set ℂ) : Measurable (ed E) := (continuous_infDist_pt E).measurable.inv

lemma len_split (ρ : ℂ → ℝ) (γ : ℝ → ℂ) {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : len ρ γ a c ≤ len
    ρ γ a b + len ρ γ b c := by
  unfold len
  rw [← Icc_union_Icc_eq_Icc h1 h2]
  exact lintegral_union_le _ _ _

lemma len_sub (ρ : ℂ → ℝ) (γ : ℝ → ℂ) {a b c d : ℝ} (h1 : a ≤ c) (h2 : d ≤ b) : len ρ γ c d ≤ len
    ρ γ a b :=
  lintegral_mono_set (Icc_subset_Icc h1 h2)

lemma len_mono {ρ ρ' : ℂ → ℝ} {γ : ℝ → ℂ} {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ t ∈ Icc a b, ρ' (γ t)
    ≤ C * ρ (γ t)) :
    len ρ' γ a b ≤ ENNReal.ofReal C * len ρ γ a b := by
  unfold len
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun t ht => ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
  gcongr
  exact h t ht

lemma ae_diff {γ : ℝ → ℂ} (h : LocallyLipschitz γ) : ∀ᵐ t, DifferentiableAt ℝ γ t := by
  have h1 : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioo (-(n : ℝ)) n → DifferentiableAt ℝ γ t := fun n => by
    obtain ⟨K, hK⟩ := (h.locallyLipschitzOn (s := Icc (-(n : ℝ))
        n)).exists_lipschitzOnWith_of_compact isCompact_Icc
    filter_upwards [(hK.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_of_mem] with t ht hm
    exact (ht hm).differentiableAt (isOpen_Ioo.mem_nhds hm)
  filter_upwards [ae_all_iff.2 h1] with t ht
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  exact ht n (abs_lt.1 hn)

/-- the fundamental theorem of calculus as an inequality -/
lemma ftc {u : ℝ → ℝ} (h : LocallyLipschitz u) {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ≥0∞}
    (hu : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ u t → ENNReal.ofReal (deriv u t) ≤ g t) :
    ENNReal.ofReal (u b - u a) ≤ ∫⁻ t in Icc a b, g t := by
  obtain ⟨K, hK⟩ := (h.locallyLipschitzOn (s := uIcc a b)).exists_lipschitzOnWith_of_compact
      isCompact_uIcc
  have hac := hK.absolutelyContinuousOnInterval
  rw [← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab]
  have hi : IntegrableOn (deriv u) (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le
      hab).1 hac.intervalIntegrable_deriv
  calc ENNReal.ofReal (∫ t in Ioc a b, deriv u t) ≤ ENNReal.ofReal (∫ t in Ioc a b,
      max (deriv u t) 0) :=
        ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part fun t => le_max_left _ _)
    _ = ∫⁻ t in Ioc a b, ENNReal.ofReal (max (deriv u t) 0) :=
        ofReal_integral_eq_lintegral_ofReal hi.pos_part (Eventually.of_forall fun t =>
            le_max_right _ _)
    _ = ∫⁻ t in Ioo a b, ENNReal.ofReal (max (deriv u t) 0) := setLIntegral_congr Ioo_ae_eq_Ioc.symm
    _ ≤ ∫⁻ t in Ioo a b, g t := by
        refine setLIntegral_mono_ae' measurableSet_Ioo ?_
        filter_upwards [hac.ae_differentiableAt, hu] with t ht1 hut ht
        have := hut ht (ht1 (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self ht))
        rwa [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    _ ≤ _ := lintegral_mono_set Ioo_subset_Icc_self

lemma norm_sub_le_len {γ : ℝ → ℂ} (h : LocallyLipschitz γ) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal ‖γ b - γ a‖ ≤ ∫⁻ t in Icc a b, ‖deriv γ t‖ₑ := by
  set w := γ b - γ a with hw
  rcases eq_or_ne w 0 with h0 | h0
  · simp [h0]
  set v := (starRingEnd ℂ) w / ‖w‖ with hv
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_div, RCLike.norm_conj, norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 h0)]
  let φ : ℂ →L[ℝ] ℝ := reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) v)
  have hφ : ∀ z, φ z = (v * z).re := fun z => rfl
  have h1 : ‖w‖ = φ (γ b) - φ (γ a) := by
    rw [← map_sub, ← hw, hφ, hv, div_mul_eq_mul_div, mul_comm, mul_conj, normSq_eq_norm_sq]
    have : ((‖w‖ ^ 2 : ℝ) : ℂ) / ‖w‖ = (‖w‖ : ℂ) := by push_cast; field_simp
    rw [this, ofReal_re]
  rw [h1]
  refine ftc (u := fun t => φ (γ t)) (φ.lipschitzWith.locallyLipschitz.comp h) hab ?_
  filter_upwards [ae_diff h] with t hγ _ _
  · have h2 : deriv (fun t => φ (γ t)) t = φ (deriv γ t) := (φ.hasFDerivAt.comp_hasDerivAt t
      hγ.hasDerivAt).deriv
    rw [h2, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hφ]
    refine (re_le_norm _).trans ?_
    rw [norm_mul, hv1, one_mul]

/-- a path that is short relative to a ball stays in the ball -/
lemma stay {ρ : ℂ → ℝ} {γ : ℝ → ℂ} (h : LocallyLipschitz γ) {a b d m : ℝ} (hm : 0 < m)
    (hρ : ∀ z ∈ ball (γ a) d, m ≤ ρ z) (hl : len ρ γ a b < ENNReal.ofReal (m * d))
        : ∀ t ∈ Icc a b, γ t ∈ ball (γ a) d := by
  by_contra! hcon
  obtain ⟨t, ht, htd⟩ := hcon
  have hcl : IsCompact {s | s ∈ Icc a b ∧ γ s ∉ ball (γ a) d} :=
    isCompact_Icc.inter_right (isOpen_ball.preimage h.continuous).isClosed_compl
  obtain ⟨s, ⟨hs, hsd⟩, hmin⟩ := hcl.exists_isMinOn ⟨t, ht, htd⟩ continuousOn_id
  have h1 : ∀ r ∈ Ioo a s, γ r ∈ ball (γ a) d := fun r hr => by
    by_contra h2
    have := hmin (show r ∈ _ from ⟨⟨hr.1.le, hr.2.le.trans hs.2⟩, h2⟩)
    simp only [id] at this
    exact absurd hr.2 (not_lt.2 this)
  have h2 := norm_sub_le_len h hs.1
  have h3 : ENNReal.ofReal m * ∫⁻ t in Icc a s, ‖deriv γ t‖ₑ ≤ len ρ γ a b := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_congr (Ioo_ae_eq_Icc (a
        := a) (b := s))]
    refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r hr => ?_)).trans
      (lintegral_mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))
    gcongr
    exact hρ _ (h1 r hr)
  have h4 : ENNReal.ofReal (m * d) ≤ ENNReal.ofReal m * ENNReal.ofReal ‖γ s - γ a‖ := by
    rw [← ENNReal.ofReal_mul hm.le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hm.le)
    simpa [dist_eq_norm] using hsd
  exact absurd (h4.trans ((mul_le_mul_right h2 _).trans h3)) (not_le.2 hl)

/-- a path of length `ℓ` can be cut into `1 + ℓ/δ` pieces of length at most `δ` -/
lemma subdivide {ρ : ℂ → ℝ} (hρ : Measurable ρ) {γ : ℝ → ℂ} (h : LocallyLipschitz γ)
    {ℓ δ : ℝ} (hℓ : 0 ≤ ℓ) (hδ : 0 < δ) (hl : len ρ γ 0 1 ≤ ENNReal.ofReal ℓ) :
    ∃ N : ℕ,
      (N : ℝ) ≤ ℓ / δ + 1 ∧
        ∃ t : ℕ → ℝ,
          Monotone t ∧
            t 0 = 0 ∧ t N = 1 ∧ ∀ i, len ρ γ (t i) (t (i + 1)) ≤ ENNReal.ofReal δ :=
  by
  set F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (ρ (γ t)) * ‖deriv γ t‖ₑ with hF
  have hFm : Measurable F :=
    ((hρ.comp h.continuous.measurable).ennreal_ofReal).mul (measurable_deriv γ).eNorm
  have hfin : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → len ρ γ a b ≠ ⊤ := fun a b ha hb =>
    ((len_sub ρ γ ha hb).trans hl).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hint : IntegrableOn (fun t => (F t).toReal) (Icc 0 1) :=
    integrable_toReal_of_lintegral_ne_top hFm.aemeasurable (hfin 0 1 le_rfl le_rfl)
  have hval :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (len ρ γ a b).toReal = ∫ t in a..b, (F t).toReal :=
    fun a b ha hab hb =>
    by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      integral_toReal hFm.aemeasurable]
    · rfl
    · refine ae_lt_top hFm ?_
      exact hfin a b ha hb
  have hcont : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, (F t).toReal) (Icc 0 1) :=
    by
    have :=
      intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun t =>
        (F t).toReal) (a := 0) (b := 1) (by rwa [uIcc_of_le zero_le_one])
    rwa [uIcc_of_le zero_le_one] at this
  set Φ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, (F t).toReal with hΦ
  have hii :
    ∀ a b : ℝ,
      a ∈ Icc (0 : ℝ) 1 →
        b ∈ Icc (0 : ℝ) 1 → IntervalIntegrable (fun t => (F t).toReal) volume a b :=
    fun a b ha hb => by
    rw [intervalIntegrable_iff]
    refine hint.mono_set (uIoc_subset_uIcc.trans ?_)
    exact uIcc_subset_Icc ha hb
  have hdiff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (len ρ γ a b).toReal = Φ b - Φ a :=
    fun a b ha hab hb => by
    rw [hval a b ha hab hb, hΦ]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    exact
      (intervalIntegral.integral_interval_sub_left (hii 0 b h0 ⟨ha.trans hab, hb⟩)
          (hii 0 a h0 ⟨ha, hab.trans hb⟩)).symm
  have hnext :
    ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 → ∃ b ∈ Icc a 1, Φ b - Φ a ≤ δ ∧ (b = 1 ∨ Φ b - Φ a = δ) :=
    fun a ha => by
    rcases le_or_gt (Φ 1 - Φ a) δ with h1 | h1
    · exact ⟨1, ⟨ha.2, le_rfl⟩, h1, .inl rfl⟩
    · obtain ⟨b, hb, hb'⟩ :=
        intermediate_value_Icc ha.2 (hcont.mono (Icc_subset_Icc_left ha.1))
          (show Φ a + δ ∈ Icc (Φ a) (Φ 1) from ⟨by linarith, by linarith⟩)
      have hb'' : Φ b = Φ a + δ := hb'
      exact ⟨b, hb, by linarith, .inr (by linarith)⟩
  choose! nx h1 h2 h3 using hnext
  let t : ℕ → ℝ := fun i => nx^[i] 0
  have ht : ∀ i, t (i + 1) = nx (t i) := fun i => Function.iterate_succ_apply' _ _ _
  have hmem : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i => by
    induction i with
    | zero => simp [t]
    | succ i ih => rw [ht]; exact ⟨ih.1.trans (h1 _ ih).1, (h1 _ ih).2⟩
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have hprog : ∀ i : ℕ, t i = 1 ∨ Φ (t i) = i * δ := fun i => by
    induction i with
    | zero => right; simp [t, hΦ0]
    | succ i ih =>
      rcases ih with h4 | h4
      · left; rw [ht, h4]; have := h1 1 (by simp); exact le_antisymm this.2 this.1
      · rcases h3 _ (hmem i) with h5 | h5
        · left; rw [ht]; exact h5
        · right; rw [ht]; push_cast; linarith
  have hΦle : ∀ i, Φ (t i) ≤ ℓ := fun i =>
    by
    have h4 := hdiff 0 (t i) le_rfl (hmem i).1 (hmem i).2
    rw [hΦ0, sub_zero] at h4
    rw [← h4]
    exact ENNReal.toReal_le_of_le_ofReal hℓ ((len_sub ρ γ le_rfl (hmem i).2).trans hl)
  refine
    ⟨⌊ℓ / δ⌋₊ + 1, by push_cast; linarith [Nat.floor_le (div_nonneg hℓ hδ.le)], t,
      monotone_nat_of_le_succ fun i => ?_, rfl, ?_, fun i => ?_⟩
  · rw [ht]; exact (h1 _ (hmem i)).1
  · rcases hprog (⌊ℓ / δ⌋₊ + 1) with h4 | h4
    · exact h4
    · have h5 := hΦle (⌊ℓ / δ⌋₊ + 1)
      rw [h4] at h5
      have h6 := Nat.lt_floor_add_one (ℓ / δ)
      rw [div_lt_iff₀ hδ] at h6
      push_cast at h5; linarith
  · rw [← ENNReal.ofReal_toReal (hfin _ _ (hmem i).1 (hmem (i + 1)).2)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hdiff _ _ (hmem i).1 (by rw [ht]; exact (h1 _ (hmem i)).1) (hmem (i + 1)).2, ht]
    exact h2 _ (hmem i)

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers

/-! ## Homotopy classes in a subset of the plane -/

variable {x y z : ℂ} {U V : Set ℂ}

/-- `γ` and `γ'` are homotopic in `U` with fixed endpoints -/
def HomIn (U : Set ℂ) {x y : ℂ} (γ γ' : Path x y) : Prop := ∃ F : γ.Homotopy γ', ∀ p, F p ∈ U

lemma HomIn.refl {γ : Path x y} (h : ∀ t, γ t ∈ U) : HomIn U γ γ := ⟨Path.Homotopy.refl γ,
    fun p => h p.2⟩

lemma HomIn.symm {γ γ' : Path x y} (h : HomIn U γ γ') : HomIn U γ' γ := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F.symm, fun p => hF (σ p.1, p.2)⟩

lemma HomIn.trans {γ γ' γ'' : Path x y} (h : HomIn U γ γ') (h' : HomIn U γ' γ'') : HomIn U γ γ''
    := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := h'
  refine ⟨F.trans G, fun p => ?_⟩
  rw [Path.Homotopy.trans_apply]
  split_ifs
  exacts [hF _, hG _]

lemma HomIn.mono {γ γ' : Path x y} (h : HomIn U γ γ') (hUV : U ⊆ V) : HomIn V γ γ' := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun p => hUV (hF p)⟩

lemma HomIn.left {γ γ' : Path x y} (h : HomIn U γ γ') (t : I) : γ t ∈ U := by
  obtain ⟨F, hF⟩ := h
  have := hF (0, t)
  rwa [F.apply_zero] at this

lemma HomIn.right {γ γ' : Path x y} (h : HomIn U γ γ') (t : I) : γ' t ∈ U := h.symm.left t

lemma HomIn.hcomp {γ₀ γ₁ : Path x y} {γ₀' γ₁' : Path y z} (h : HomIn U γ₀ γ₁) (h' : HomIn U γ₀'
    γ₁') :
    HomIn U (γ₀.trans γ₀') (γ₁.trans γ₁') := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := h'
  refine ⟨F.hcomp G, fun p => ?_⟩
  rw [Path.Homotopy.hcomp_apply]
  split_ifs
  exacts [hF _, hG _]

/-- a homotopy from a continuous family of paths with fixed endpoints -/
lemma HomIn.of_family {γ γ' : Path x y} (G : I × I → ℂ) (hG : Continuous G) (h0 : ∀ t, G (0, t) =
    γ t)
    (h1 : ∀ t, G (1, t) = γ' t) (hx : ∀ s, G (s, 0) = x) (hy : ∀ s, G (s, 1) = y) (hU : ∀ p,
        G p ∈ U) : HomIn U γ γ' :=
  ⟨{ toFun := G
     continuous_toFun := hG
     map_zero_left := h0
     map_one_left := h1
     prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · simp [hx]
      · simp [hy] }, hU⟩

/-- the image of a homotopy under a map that is continuous on the set in which it lies -/
lemma HomIn.image {γ γ' : Path x y} (h : HomIn U γ γ') {g : ℂ → ℂ} (hg : ContinuousOn g U)
    (hV : MapsTo g U V) {x' y' : ℂ}
    {δ δ' : Path x' y'} (h1 : ∀ t, δ t = g (γ t)) (h2 : ∀ t, δ' t = g (γ' t)) : HomIn V δ δ' := by
  obtain ⟨F, hF⟩ := h
  refine HomIn.of_family (fun p => g (F p)) (hg.comp_continuous F.continuous hF) (fun t => ?_)
      (fun t => ?_)
    (fun s => ?_) (fun s => ?_) fun p => hV (hF p)
  · rw [F.apply_zero, h1]; rfl
  · rw [F.apply_one, h2]; rfl
  · rw [F.source, ← γ.source, ← h1, δ.source]
  · rw [F.target, ← γ.target, ← h1, δ.target]

/-- the affine homotopy -/
lemma HomIn.of_segment {γ γ' : Path x y} (h : ∀ t, segment ℝ (γ t) (γ' t) ⊆ U) : HomIn U γ γ' := by
  refine HomIn.of_family (fun p => (1 - (p.1 : ℝ)) • γ p.2 + (p.1 : ℝ) • γ' p.2) (by fun_prop)
      (fun t => by simp) (fun t => by simp)
    (fun s => by simp only [γ.source, γ'.source, ← add_smul, sub_add_cancel, one_smul])
    (fun s => by simp only [γ.target, γ'.target, ← add_smul, sub_add_cancel, one_smul]) fun p => ?_
  exact h p.2 ⟨1 - p.1, p.1, by linarith [p.1.property.2], p.1.property.1, by ring, rfl⟩

/-! ## Short representatives -/

/-- `γ` is homotopic in `U`, with fixed endpoints, to a rectifiable path of `ρ`-length at most
`ℓ`. -/
def Short (U : Set ℂ) (ρ : ℂ → ℝ) {x y : ℂ} (γ : Path x y) (ℓ : ℝ) : Prop :=
  ∃ γ' : Path x y, LocallyLipschitz γ'.extend ∧ HomIn U γ γ' ∧ len ρ γ'.extend 0 1 ≤
      ENNReal.ofReal ℓ

variable {ρ : ℂ → ℝ}

lemma Short.congr {γ γ' : Path x y} {ℓ : ℝ} (h : Short U ρ γ ℓ) (h' : HomIn U γ' γ)
    : Short U ρ γ' ℓ := by
  obtain ⟨δ, h1, h2, h3⟩ := h
  exact ⟨δ, h1, h'.trans h2, h3⟩

lemma Short.mono {γ : Path x y} {ℓ ℓ' : ℝ} (h : Short U ρ γ ℓ) (h' : ℓ ≤ ℓ') : Short U ρ γ ℓ' := by
  obtain ⟨δ, h1, h2, h3⟩ := h
  exact ⟨δ, h1, h2, h3.trans (ENNReal.ofReal_le_ofReal h')⟩

lemma extend_trans (γ : Path x y) (γ' : Path y z) (t : ℝ) :
    (γ.trans γ').extend t = if t ≤ 1 / 2 then γ.extend (2 * t) else γ'.extend (2 * t - 1) := by
  rcases le_or_gt t 0 with h0 | h0
  · rw [Path.extend_of_le_zero _ h0, ite_eq_left (by linarith), Path.extend_of_le_zero _ (by
      linarith)]
  rcases le_or_gt 1 t with h1 | h1
  · rw [Path.extend_of_one_le _ h1, ite_eq_right (by linarith), Path.extend_of_one_le _ (by
      linarith)]
  · rw [Path.extend_apply _ ⟨h0.le, h1.le⟩, Path.trans_apply]
    split_ifs with h
    · rw [Path.extend_apply]
    · rw [Path.extend_apply]

lemma locallyLipschitz_trans {γ : Path x y} {γ' : Path y z} (h : LocallyLipschitz γ.extend)
    (h' : LocallyLipschitz γ'.extend) :
    LocallyLipschitz (γ.trans γ').extend := by
  -- `γ (min (2t) 1) + γ' (max (2t-1) 0) - y`
  have h1 : (γ.trans γ').extend = fun t => γ.extend (2 * t) + γ'.extend (2 * t - 1) - y := by
    funext t
    rw [extend_trans]
    split_ifs with h
    · rw [Path.extend_of_le_zero γ' (by linarith)]; ring
    · rw [Path.extend_of_one_le γ (by linarith)]; ring
  rw [h1]
  have h2 : LocallyLipschitz fun t : ℝ => 2 * t := (contDiff_const.mul contDiff_id : ContDiff ℝ 1
      _).locallyLipschitz
  have h3 : LocallyLipschitz fun t : ℝ => 2 * t - 1 :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const : ContDiff ℝ 1 _).locallyLipschitz
  exact ((h.comp h2).add (h'.comp h3)).sub (LocallyLipschitz.const y)

lemma len_affine (ρ : ℂ → ℝ) (γ : ℝ → ℂ) (b c d : ℝ) :
    len ρ (fun t => γ (2 * t + b)) c d = len ρ γ (2 * c + b) (2 * d + b) := by
  unfold len
  have himg : (fun t : ℝ => 2 * t + b) '' Icc c d = Icc (2 * c + b) (2 * d + b) := by
    have h1 := image_affine_Icc (show (0 : ℝ) < 2 by norm_num) b c d
    exact h1
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc (f' := fun _ => 2)
    (fun t _ => by simpa using (((hasDerivAt_id t).const_mul 2).add_const b).hasDerivWithinAt)
    (fun s _ t _ h => by simpa using h)]
  refine lintegral_congr fun t => ?_
  have h2 : deriv (fun t => γ (2 * t + b)) t = (2 : ℝ) • deriv γ (2 * t + b) := by
    have h3 := deriv_comp_mul_left (2 : ℝ) (fun s => γ (s + b)) t
    rw [h3, deriv_comp_add_const]
  rw [h2, eNorm_smul, abs_two]
  have : ‖(2 : ℝ)‖ₑ = ENNReal.ofReal 2 := by rw [← ofReal_norm]; norm_num
  rw [this]; ring

lemma len_trans (ρ : ℂ → ℝ) (γ : Path x y) (γ' : Path y z) :
    len ρ (γ.trans γ').extend 0 1 ≤ len ρ γ.extend 0 1 + len ρ γ'.extend 0 1 := by
  refine (len_split ρ _ (b := 1 / 2) (by norm_num) (by norm_num)).trans (add_le_add (le_of_eq ?_)
      (le_of_eq ?_))
  · have h1 := len_affine ρ γ.extend 0 0 (1 / 2)
    norm_num at h1
    rw [← h1]
    unfold len
    rw [← setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1 / 2)), ← setLIntegral_congr
        (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1 / 2))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h2 : (γ.trans γ').extend =ᶠ[𝓝 t] fun t => γ.extend (2 * t) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [extend_trans, ite_eq_left (by have := hs.2; norm_num at this ⊢; linarith)]
    simp only [h2.deriv_eq, h2.eq_of_nhds]
  · have h1 := len_affine ρ γ'.extend (-1) (1 / 2) 1
    norm_num at h1
    rw [← h1]
    unfold len
    rw [← setLIntegral_congr (Ioo_ae_eq_Icc (a := (1 / 2 : ℝ)) (b := 1)), ← setLIntegral_congr
        (Ioo_ae_eq_Icc (a := (1 / 2 : ℝ)) (b := 1))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h2 : (γ.trans γ').extend =ᶠ[𝓝 t] fun t => γ'.extend (2 * t + -1) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [extend_trans, ite_eq_right (by have := hs.1; norm_num at this ⊢; linarith),
          sub_eq_add_neg]
    simp only [h2.deriv_eq, h2.eq_of_nhds]

lemma Short.trans {γ : Path x y} {γ' : Path y z} {ℓ ℓ' : ℝ} (h : Short U ρ γ ℓ) (h' : Short U ρ γ'
    ℓ') (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    Short U ρ (γ.trans γ') (ℓ + ℓ') := by
  obtain ⟨δ, h1, h2, h3⟩ := h
  obtain ⟨δ', h1', h2', h3'⟩ := h'
  refine ⟨δ.trans δ', locallyLipschitz_trans h1 h1', h2.hcomp h2', (len_trans ρ δ δ').trans ?_⟩
  rw [ENNReal.ofReal_add hℓ hℓ']
  exact add_le_add h3 h3'

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
variable {x y z : ℂ} {U V : Set ℂ} {ρ : ℂ → ℝ}

/-- `0` before `a`, `1` after `b`, affine between -/
noncomputable def ramp (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

lemma ramp_lip (a b : ℝ) : LocallyLipschitz (ramp a b) := by
  have h : LocallyLipschitz fun t : ℝ => (t - a) / (b - a) :=
    ((contDiff_id.sub contDiff_const).div_const _ : ContDiff ℝ 1 _).locallyLipschitz
  exact (h.const_min 1).const_max 0

lemma ramp_mem (a b t : ℝ) : ramp a b t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one
    (min_le_left _ _)⟩

lemma ramp_before {a b t : ℝ} (hab : a ≤ b) (h : t ≤ a) : ramp a b t = 0 := by
  rw [ramp, max_eq_left]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma ramp_after {a b t : ℝ} (hab : a < b) (h : b ≤ t) : ramp a b t = 1 := by
  rw [ramp, min_eq_left, max_eq_right zero_le_one]
  rw [one_le_div (by linarith)]; linarith

lemma ramp_mid {a b t : ℝ} (hab : a < b) (h : t ∈ Icc a b) : ramp a b t = (t - a) / (b - a) := by
  have h1 : 0 < b - a := by linarith
  rw [ramp, min_eq_right, max_eq_right]
  · exact div_nonneg (by linarith [h.1]) h1.le
  · rw [div_le_one h1]; linarith [h.2]

/-- the polygon through the points `g (t 0), …, g (t N)` -/
noncomputable def poly (g : ℝ → ℂ) (t : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℂ :=
  g (t 0) + ∑ i ∈ Finset.range N, ((ramp (t i) (t (i + 1)) s : ℝ) : ℂ) * (g (t (i + 1)) - g (t i))

lemma poly_lip (g : ℝ → ℂ) (t : ℕ → ℝ) (N : ℕ) : LocallyLipschitz (poly g t N) := by
  induction N with
  | zero =>
    have h1 : poly g t 0 = fun _ => g (t 0) := by funext s; simp [poly]
    rw [h1]; exact LocallyLipschitz.const _
  | succ N ih =>
    have h1 : poly g t (N + 1) = fun s => poly g t N s + ((ramp (t N) (t (N + 1)) s : ℝ) : ℂ)
        * (g (t (N + 1)) - g (t N)) := by
      funext s; simp only [poly, Finset.sum_range_succ, add_assoc]
    rw [h1]
    have h2 : LocallyLipschitz fun r : ℝ => (r : ℂ) * (g (t (N + 1)) - g (t N)) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const : ContDiff ℝ 1 _).locallyLipschitz
    exact ih.add (h2.comp (ramp_lip _ _))

lemma poly_eq (g : ℝ → ℂ) {t : ℕ → ℝ} (ht : Monotone t) {N j : ℕ} (hj : j < N) {s : ℝ}
    (hs : s ∈ Icc (t j) (t (j + 1))) :
    poly g t N s = g (t j) + ((ramp (t j) (t (j + 1)) s : ℝ) : ℂ) * (g (t (j + 1)) - g (t j)) := by
  have h1 : ∀ m ≤ j, g (t 0) + ∑ i ∈ Finset.range m, ((ramp (t i) (t (i + 1)) s : ℝ) : ℂ)
      * (g (t (i + 1)) - g (t i)) = g (t m) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih (by omega)]
      rcases (ht (Nat.le_succ m)).eq_or_lt with h2 | h2
      · rw [← h2]; ring
      · rw [ramp_after h2 ((ht hm).trans hs.1)]; push_cast; ring
  have h2 : ∀ m, j + 1 ≤ m → g (t 0) + ∑ i ∈ Finset.range m, ((ramp (t i) (t (i + 1)) s : ℝ) : ℂ)
      * (g (t (i + 1)) - g (t i)) =
      g (t j) + ((ramp (t j) (t (j + 1)) s : ℝ) : ℂ) * (g (t (j + 1)) - g (t j)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [Finset.sum_range_succ, ← add_assoc, h1 j le_rfl]
    | succ m hm ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, ramp_before (ht (Nat.le_succ m))
          (hs.2.trans (ht hm))]
      push_cast; ring
  exact h2 N hj

lemma len_poly_piece {g : ℝ → ℂ} {t : ℕ → ℝ} (ht : Monotone t) {N j : ℕ} (hj : j < N) {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ w ∈ segment ℝ (g (t j)) (g (t (j + 1))), ρ w ≤ M) :
    len ρ (poly g t N) (t j) (t (j + 1)) ≤ ENNReal.ofReal (M * ‖g (t (j + 1)) - g (t j)‖) := by
  rcases (ht (Nat.le_succ j)).eq_or_lt with h2 | h2
  · rw [← h2, len, Icc_self, setLIntegral_measure_zero _ _ (by simp)]; exact zero_le
  have h0 : 0 < t (j + 1) - t j := by linarith
  set Δ := g (t (j + 1)) - g (t j)
  have h3 : ∀ s ∈ Ioo (t j) (t (j + 1)), ENNReal.ofReal (ρ (poly g t N s)) * ‖deriv (poly g t N)
      s‖ₑ ≤
      ENNReal.ofReal (M * (‖Δ‖ / (t (j + 1) - t j))) := fun s hs => by
    have h4 : HasDerivAt (poly g t N) (((1 / (t (j + 1) - t j) : ℝ) : ℂ) * Δ) s := by
      have h5 : HasDerivAt (fun s : ℝ => g (t j) + (((s - t j) / (t (j + 1) - t j) : ℝ) : ℂ) * Δ)
          (((1 / (t (j + 1) - t j) : ℝ) : ℂ) * Δ) s :=
        ((((hasDerivAt_id s).sub_const _).div_const _).ofReal_comp.mul_const Δ).const_add _
      refine h5.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      rw [poly_eq g ht hj (Ioo_subset_Icc_self hr), ramp_mid h2 (Ioo_subset_Icc_self hr)]
    rw [h4.deriv, ENNReal.ofReal_mul hM]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (h _ ?_)) (le_of_eq ?_)
    · rw [poly_eq g ht hj (Ioo_subset_Icc_self hs)]
      obtain ⟨h6, h7⟩ := ramp_mem (t j) (t (j + 1)) s
      refine ⟨1 - ramp (t j) (t (j + 1)) s, ramp (t j) (t (j + 1)) s, by linarith, h6, by ring, ?_⟩
      simp only [real_smul]; push_cast; ring
    · rw [← ofReal_norm, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; congr 1; ring
  unfold len
  rw [← setLIntegral_congr (Ioo_ae_eq_Icc (a := t j) (b := t (j + 1)))]
  refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall h3)).trans ?_
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

lemma len_sum (ρ : ℂ → ℝ) (γ : ℝ → ℂ) {t : ℕ → ℝ} (ht : Monotone t) (N : ℕ) :
    len ρ γ (t 0) (t N) ≤ ∑ i ∈ Finset.range N, len ρ γ (t i) (t (i + 1)) := by
  induction N with
  | zero => rw [len, Icc_self, setLIntegral_measure_zero _ _ (by simp)]; exact zero_le
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact (len_split ρ γ (ht (Nat.zero_le N)) (ht (Nat.le_succ N))).trans (add_le_add_left ih _)

/-- a time between `0` and `1` lies in one of the intervals of the partition -/
lemma exists_piece {t : ℕ → ℝ} {N : ℕ} (h0 : t 0 = 0) (h1 : t N = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ)
    1) (hN : 0 < N) :
    ∃ j < N, s ∈ Icc (t j) (t (j + 1)) := by
  by_contra! hcon
  have h2 : ∀ j ≤ N, t j ≤ s := fun j hj => by
    induction j with
    | zero => rw [h0]; exact hs.1
    | succ j ih =>
      by_contra h3
      exact hcon j (by omega) ⟨ih (by omega), (not_le.1 h3).le⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact hcon m (by omega) ⟨h2 m (by omega), by rw [h1]; exact hs.2⟩

/--
**Replacement by a polygon.** A path that runs through `N` disks of `U`, with `ρ ≤ M / radius`
on each, is homotopic in `U`
to a path of `ρ`-length at most `2 M N`. -/
lemma short_of_balls (γ : Path x y) {t : ℕ → ℝ} {N : ℕ} (ht : Monotone t) (h0 : t 0 = 0)
    (h1 : t N = 1) {c : ℕ → ℂ} {r : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ i < N, ball (c i) (r i) ⊆ U)
    (hρ : ∀ i < N, ∀ w ∈ ball (c i) (r i), ρ w ≤ M / r i)
    (hγ : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)), γ.extend s ∈ ball (c i) (r i)) :
    Short U ρ γ (2 * M * N) :=
  by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by rw [h, h0] at h1; exact zero_ne_one h1
  set g := γ.extend with hg
  have hp0 : poly g t N 0 = x :=
    by
    rw [poly_eq g ht hN ⟨h0.le, h0 ▸ ht (Nat.zero_le _)⟩,
      ramp_before (ht (Nat.zero_le _)) h0.ge, h0, hg, γ.extend_zero]
    push_cast; ring
  have hseg :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ j < N,
        s ∈ Icc (t j) (t (j + 1)) ∧ poly g t N s ∈ segment ℝ (g (t j)) (g (t (j + 1))) :=
    fun s hs => by
    obtain ⟨j, hj, hs'⟩ := exists_piece h0 h1 hs hN
    refine ⟨j, hj, hs', ?_⟩
    rw [poly_eq g ht hj hs']
    obtain ⟨h6, h7⟩ := ramp_mem (t j) (t (j + 1)) s
    refine
      ⟨1 - ramp (t j) (t (j + 1)) s, ramp (t j) (t (j + 1)) s, by linarith, h6, by ring, ?_⟩
    simp only [real_smul]; push_cast; ring
  have hball : ∀ j < N, segment ℝ (g (t j)) (g (t (j + 1))) ⊆ ball (c j) (r j) :=
    fun j hj =>
    (convex_ball _ _).segment_subset (hγ j hj _ ⟨le_rfl, ht (Nat.le_succ j)⟩)
      (hγ j hj _ ⟨ht (Nat.le_succ j), le_rfl⟩)
  have hp1 : poly g t N 1 = y :=
    by
    have h2 : ∀ m, g (t 0) + ∑ i ∈ Finset.range m, (g (t (i + 1)) - g (t i)) = g (t m) :=
      fun m => by rw [Finset.sum_range_sub (fun i => g (t i))]; ring
    have h3 : poly g t N 1 = g (t N) :=
      by
      rw [← h2 N, poly]; congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases (ht (Nat.le_succ i)).eq_or_lt with h4 | h4
      · rw [← h4]; ring
      · rw [ramp_after h4
            (by rw [← h1]; exact ht (by have := Finset.mem_range.1 hi; omega))];
        push_cast; ring
    rw [h3, h1, hg, γ.extend_one]
  have hc : Continuous (poly g t N) := (poly_lip g t N).continuous
  let p : Path x y :=
    ⟨⟨fun s => poly g t N s, by fun_prop⟩, by simpa using hp0, by simpa using hp1⟩
  have hpe : ∀ s ∈ Icc (0 : ℝ) 1, p.extend s = poly g t N s := fun s hs => by
    rw [Path.extend_apply _ hs]; rfl
  refine ⟨p, ?_, HomIn.of_segment fun s => ?_, ?_⟩
  · have h2 : p.extend = fun s => poly g t N (max 0 (min 1 s)) :=
      by
      funext s
      have h3 : max 0 (min 1 s) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rcases le_or_gt s 0 with h4 | h4
      · rw [p.extend_of_le_zero h4, min_eq_right (by linarith), max_eq_left h4, hp0]
      rcases le_or_gt 1 s with h5 | h5
      · rw [p.extend_of_one_le h5, min_eq_left h5, max_eq_right zero_le_one, hp1]
      · rw [min_eq_right h5.le, max_eq_right h4.le, hpe _ ⟨h4.le, h5.le⟩]
    rw [h2]
    exact (poly_lip g t N).comp ((LocallyLipschitz.id.const_min 1).const_max 0)
  · obtain ⟨j, hj, hs, h2⟩ := hseg s s.property
    have h3 : γ s = g s := by rw [hg, Path.extend_apply _ s.property]
    rw [h3]
    exact ((convex_ball _ _).segment_subset (hγ j hj s hs) (hball j hj h2)).trans (hU j hj)
  · have h2 : len ρ p.extend 0 1 = len ρ (poly g t N) (t 0) (t N) :=
      by
      rw [h0, h1]
      unfold len
      rw [← setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)), ←
        setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have h3 : p.extend =ᶠ[𝓝 s] poly g t N := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using
          hpe r (Ioo_subset_Icc_self hr)
      simp only [h3.deriv_eq, h3.eq_of_nhds]
    rw [h2]
    refine (len_sum ρ _ ht N).trans ?_
    have h3 :
      ∀ i ∈ Finset.range N, len ρ (poly g t N) (t i) (t (i + 1)) ≤ ENNReal.ofReal (2 * M) :=
      fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have h4 := hγ i hi' _ ⟨le_rfl, ht (Nat.le_succ i)⟩
      have h5 := hγ i hi' _ ⟨ht (Nat.le_succ i), le_rfl⟩
      have hr : 0 < r i := nonempty_ball.1 ⟨_, h4⟩
      refine
        (len_poly_piece ht hi' (M := M / r i) (by positivity) fun w hw =>
              hρ i hi' w (hball i hi' hw)).trans
          (ENNReal.ofReal_le_ofReal ?_)
      have h6 : ‖g (t (i + 1)) - g (t i)‖ ≤ 2 * r i :=
        by
        rw [← dist_eq_norm]
        have := dist_triangle_right (g (t (i + 1))) (g (t i)) (c i)
        rw [mem_ball] at h4 h5; linarith
      calc
        M / r i * ‖g (t (i + 1)) - g (t i)‖ ≤ M / r i * (2 * r i) := by gcongr
        _ = 2 * M := by field_simp
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ←
      ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
variable {x y z : ℂ} {U V : Set ℂ} {ρ : ℂ → ℝ}

/-! ## 10.4 Lengths under a motion -/

/-- `h` is a homeomorphism of the plane with dilatation at most `K`: it changes the modulus of a
ring domain at most by the
factor `K`. (Geometric definition, [Lehto-Virtanen, Section I.7].) -/
def Qc (K : ℝ) (h : ℂ ≃ₜ ℂ) : Prop := ∀ (R R' : ℝ) (e e' : ℂ → ℂ), 1 < R → 1 < R' →
    DifferentiableOn ℂ e (Koebe.ann 1 R) →
  InjOn e (Koebe.ann 1 R) → DifferentiableOn ℂ e' (Koebe.ann 1 R') → InjOn e' (Koebe.ann 1 R') →
  h '' (e '' Koebe.ann 1 R) = e' '' Koebe.ann 1 R' → Real.log R ≤ K * Real.log R' ∧ Real.log R' ≤
      K * Real.log R

lemma Qc.symm {K : ℝ} {h : ℂ ≃ₜ ℂ} (H : Qc K h) : Qc K h.symm := fun R R' e e' h1 h2 h3 h4 h5 h6
    h7 => by
  refine (H R' R e' e h2 h1 h5 h6 h3 h4 ?_).symm
  rw [← h7, ← image_comp]; simp

/-- **PROVED** (`QcCompo.qSmall`; uniform quasisymmetry of quasiconformal maps of the plane,
[Lehto-Virtanen, Section II.7]; from the
extremality of the Teichmüller ring). The smallest form that the proof of Lemma 10.5(a) uses, for
dilatation `3`. -/
def QSmall : Prop := ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ h : ℂ ≃ₜ ℂ, Qc 3 h → ∀ a b z : ℂ,
    ‖z - a‖ ≤ δ * ‖b - a‖ →
  ‖h z - h a‖ ≤ ‖h b - h a‖ / 2

/-- **PROVED** (`Slod.motionExt`; [Sło91], extension of holomorphic motions, and [BR86, Theorem
1], the dilatation `(1+t)/(1-t)` at the
relative distance `t`; joint continuity is part of the λ-lemma). -/
def MotionExt : Prop := ∀ (A : Set ℂ) (μ₀ : ℂ) (R : ℝ) (F : ℂ → ℂ → ℂ), 0 < R →
  (∀ a ∈ A, DifferentiableOn ℂ (fun μ => F μ a) (ball μ₀ R)) → (∀ μ ∈ ball μ₀ R, InjOn (F μ) A)
      → (∀ a ∈ A, F μ₀ a = a) →
  ∃ H : ℂ → ℂ ≃ₜ ℂ, (∀ a ∈ A, ∀ μ ∈ ball μ₀ R, H μ a = F μ a) ∧ H μ₀ = Homeomorph.refl ℂ ∧
    ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (ball μ₀ R ×ˢ univ) ∧
    ContinuousOn (fun p : ℂ × ℂ => (H p.1).symm p.2) (ball μ₀ R ×ˢ univ) ∧ ∀ μ : ℂ,
        ‖μ - μ₀‖ ≤ R / 2 → Qc 3 (H μ)

lemma ed_le_of_ball {E : Set ℂ} {c w : ℂ} (h : w ∈ ball c (3 / 4 * infDist c E)) :
    ed E w ≤ 3 / (3 / 4 * infDist c E) := by
  rw [mem_ball] at h
  have h1 := infDist_le_infDist_add_dist (s := E) (x := c) (y := w)
  rw [dist_comm] at h1
  have h0 : 0 < infDist c E := by by_contra h2; have := dist_nonneg (x := w) (y := c); linarith
  rw [ed, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- **Lemma 10.5(a)** of [Jas26b]. `ϖ` is a rectifiable path in `ℂ \\ E` (parametrized as a
locally Lipschitz function), and
`h(ϖ)` is homotopic in `ℂ \\ h(E)` to a path of `h(E)`-length at most `C (1 + ℓ_E(ϖ))`; `C` is
absolute. -/
theorem lemma_10_5_a (hQ : QSmall) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : ℂ ≃ₜ ℂ), Qc 3 h → ∀ E : Set ℂ,
    E.Finite → E.Nonempty →
    ∀ (x y : ℂ) (ϖ : Path x y), LocallyLipschitz ϖ.extend → (∀ t, ϖ t ∉ E) → ∀ ℓ : ℝ, 0 ≤ ℓ →
      len (ed E) ϖ.extend 0 1 ≤ ENNReal.ofReal ℓ → Short (h '' E)ᶜ (ed (h '' E)) (ϖ.map
          h.continuous) (C * (1 + ℓ)) := by
  obtain ⟨δ, hδ, hδ1, hq⟩ := hQ
  refine ⟨24 / δ, by rw [le_div_iff₀ hδ]; linarith, fun h hh E hEf hE x y ϖ hϖ hav ℓ hℓ hl => ?_⟩
  obtain ⟨N, hN, t, ht, h0, h1, hp⟩ := subdivide (measurable_ed E) hϖ hℓ (show 0 < δ / 4 by
      positivity) hl
  have hav' : ∀ s, ϖ.extend s ∉ E := fun s hs => by
    obtain ⟨r, hr⟩ : ϖ.extend s ∈ range ϖ := by rw [← ϖ.extend_range]; exact mem_range_self s
    exact hav r (hr ▸ hs)
  have hE' : (h '' E).Nonempty := hE.image h
  have hd0 : ∀ z, z ∉ E → 0 < infDist z E := fun z hz => (hEf.isClosed.notMem_iff_infDist_pos
      hE).1 hz
  have hd0' : ∀ z, z ∉ E → 0 < infDist (h z) (h '' E) := fun z hz =>
    ((hEf.image h).isClosed.notMem_iff_infDist_pos hE').1 (by rwa [h.injective.mem_set_image])
  have key := short_of_balls (U := (h '' E)ᶜ) (ρ := ed (h '' E)) (ϖ.map h.continuous) ht h0 h1
    (c := fun i => h (ϖ.extend (t i))) (r := fun i => 3 / 4 * infDist (h (ϖ.extend (t i)))
        (h '' E)) (M := 3) (by norm_num)
    (fun i _ w hw hwE => ?_) (fun i _ w hw => ed_le_of_ball hw) (fun i _ s hs => ?_)
  · refine key.mono ?_
    have h2 : ℓ / (δ / 4) + 1 ≤ 4 / δ * (1 + ℓ) := by
      rw [div_div_eq_mul_div, div_add_one hδ.ne', div_mul_eq_mul_div]
      gcongr; linarith
    calc 2 * 3 * (N : ℝ) ≤ 6 * (4 / δ * (1 + ℓ)) := by linarith
      _ = 24 / δ * (1 + ℓ) := by ring
  · have h2 := infDist_le_dist_of_mem hwE (x := h (ϖ.extend (t i)))
    rw [mem_ball, dist_comm] at hw
    have := hd0' _ (hav' (t i)); linarith
  · have h2 : (ϖ.map h.continuous).extend s = h (ϖ.extend s) := by
      simp only [Path.extend, IccExtend]; rfl
    rw [h2]
    set a := ϖ.extend (t i)
    set d := infDist a E with hd
    have hdp : 0 < d := hd0 _ (hav' _)
    have h3 := stay hϖ (a := t i) (b := t (i + 1)) (d := δ * d) (m := 1 / (2 * d)) (ρ := ed E)
        (by positivity)
      (fun w hw => ?_) ((hp i).trans_lt ?_) s hs
    · rw [mem_ball, dist_eq_norm] at h3 ⊢
      have h4 : ‖h (ϖ.extend s) - h a‖ ≤ infDist (h a) (h '' E) / 2 := by
        rw [le_div_iff₀ two_pos, le_infDist hE']
        rintro _ ⟨b, hb, rfl⟩
        have h5 := hq h hh a b (ϖ.extend s) (h3.le.trans (by
          have := infDist_le_dist_of_mem hb (x := a)
          rw [dist_comm, dist_eq_norm] at this
          gcongr))
        rw [dist_comm, dist_eq_norm]; linarith
      have := hd0' _ (hav' (t i)); change _ < 3 / 4 * infDist (h a) (h '' E); have : 0 < infDist
          (h a) (h '' E) := this; linarith
    · rw [mem_ball] at hw
      have h5 := infDist_le_infDist_add_dist (s := E) (x := w) (y := a)
      have h6 : infDist w E ≤ 2 * d := by nlinarith
      have h7 := infDist_le_infDist_add_dist (s := E) (x := a) (y := w)
      rw [dist_comm] at h7
      rw [ed, inv_eq_one_div]
      rcases eq_or_lt_of_le hδ1 with h8 | h8
      · exact one_div_le_one_div_of_le (by nlinarith) h6
      · exact one_div_le_one_div_of_le (by nlinarith) h6
    · refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      rw [show 1 / (2 * d) * (δ * d) = δ / 2 by field_simp]; linarith

/-- `Short` for a path given as a function: it is homotopic in `U`, with fixed endpoints, to a
path of `ρ`-length at most `ℓ`. -/
def Cls (U : Set ℂ) (ρ : ℂ → ℝ) (g : I → ℂ) (ℓ : ℝ) : Prop := ∃ γ : Path (g 0) (g 1), (∀ t, γ t =
    g t) ∧ Short U ρ γ ℓ

lemma short_cast {x' y' : ℂ} (γ : Path x y) (hx : x' = x) (hy : y' = y) {ℓ : ℝ} :
    Short U ρ (γ.cast hx hy) ℓ ↔ Short U ρ γ ℓ := by subst hx hy; exact Iff.rfl

lemma cls_iff {g : I → ℂ} {ℓ : ℝ} (γ : Path x y) (h : ∀ t, γ t = g t) : Cls U ρ g ℓ ↔ Short U ρ γ
    ℓ := by
  have hx : g 0 = x := by rw [← h, γ.source]
  have hy : g 1 = y := by rw [← h, γ.target]
  have key : ∀ γ' : Path (g 0) (g 1), (∀ t, γ' t = g t) → γ' = γ.cast hx hy := fun γ' h' => by
    ext t; rw [h', Path.cast_coe, h]
  constructor
  · rintro ⟨γ', h1, h2⟩
    rwa [key γ' h1, short_cast] at h2
  · intro h2
    exact ⟨γ.cast hx hy, fun t => by rw [Path.cast_coe, h], (short_cast _ _ _).2 h2⟩

lemma Cls.mono {g : I → ℂ} {ℓ ℓ' : ℝ} (h : Cls U ρ g ℓ) (h' : ℓ ≤ ℓ') : Cls U ρ g ℓ' := by
  obtain ⟨γ, h1, h2⟩ := h
  exact ⟨γ, h1, h2.mono h'⟩

/-- The set of the values at `μ` of a finite family of points -/
def pts {ι : Type} (e : ι → ℂ → ℂ) (μ : ℂ) : Set ℂ := range fun i => e i μ

/-- **Lemma 10.5(b)**, in the form in which it is applied in Section 10.5: the parameter runs
along any path `m` in
`D(μ₀, R)` that starts at the center and ends in `D(μ₀, R/2)`. The segment is the case of the
paper, `lemma_10_5_b`. -/
theorem transport (hQ : QSmall) (hM : MotionExt) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι : Type) [Finite ι]
    [Nonempty ι] (e : ι → ℂ → ℂ)
    (x y : ℂ → ℂ) (μ₀ : ℂ) (R : ℝ), 0 < R → (∀ i, DifferentiableOn ℂ (e i) (ball μ₀ R))
        → DifferentiableOn ℂ x (ball μ₀ R) →
    DifferentiableOn ℂ y (ball μ₀ R) → (∀ μ ∈ ball μ₀ R, Function.Injective (fun i => e i μ)
        ∧ x μ ∉ pts e μ ∧ y μ ∉ pts e μ ∧
      x μ ≠ y μ) → ∀ (m : I → ℂ), Continuous m → (∀ s, m s ∈ ball μ₀ R) → m 0 = μ₀ → ‖m 1 - μ₀‖ ≤
          R / 2 →
    ∀ G : I × I → ℂ, Continuous G → (∀ s, G (s, 0) = x (m s)) → (∀ s, G (s, 1) = y (m s))
        → (∀ s t, G (s, t) ∉ pts e (m s)) →
    ∀ ℓ : ℝ, 0 ≤ ℓ →
      (Cls (pts e μ₀)ᶜ (ed (pts e μ₀)) (fun t => G (0, t)) ℓ →
        Cls (pts e (m 1))ᶜ (ed (pts e (m 1))) (fun t => G (1, t)) (C * (1 + ℓ))) ∧
      (Cls (pts e (m 1))ᶜ (ed (pts e (m 1))) (fun t => G (1, t)) ℓ →
        Cls (pts e μ₀)ᶜ (ed (pts e μ₀)) (fun t => G (0, t)) (C * (1 + ℓ))) := by
  obtain ⟨C, hC, h105⟩ := lemma_10_5_a hQ
  refine ⟨C, hC, fun ι _ _ e x y μ₀ R hR he hx hy hne m hm hmb hm0 hm1 G hG hGx hGy hGe ℓ hℓ => ?_⟩
  let γ₀ : Path (x μ₀) (y μ₀) := ⟨⟨fun t => G (0, t), by fun_prop⟩, by simp [hGx, hm0],
      by simp [hGy, hm0]⟩
  let γ₁ : Path (x (m 1)) (y (m 1)) := ⟨⟨fun t => G (1, t), by fun_prop⟩, by simp [hGx],
      by simp [hGy]⟩
  have h0 : ∀ t, γ₀ t = G (0, t) := fun t => rfl
  have h1 : ∀ t, γ₁ t = G (1, t) := fun t => rfl
  rw [cls_iff γ₀ h0, cls_iff γ₀ h0, cls_iff γ₁ h1, cls_iff γ₁ h1]
  let P : Option (Option ι) → ℂ → ℂ := fun o => o.elim x fun o => o.elim y e
  have hPd : ∀ o, DifferentiableOn ℂ (P o) (ball μ₀ R) := by
    rintro (_ | _ | i)
    exacts [hx, hy, he i]
  have hPi : ∀ μ ∈ ball μ₀ R, Function.Injective fun o => P o μ := by
    intro μ hμ
    obtain ⟨h2, h3, h4, h5⟩ := hne μ hμ
    rintro (_ | _ | i) (_ | _ | j) h
    · rfl
    · exact absurd h h5
    · exact absurd ⟨j, h.symm⟩ h3
    · exact absurd h.symm h5
    · rfl
    · exact absurd ⟨j, h.symm⟩ h4
    · exact absurd ⟨i, h⟩ h3
    · exact absurd ⟨i, h⟩ h4
    · rw [h2 h]
  have hμ₀ : μ₀ ∈ ball μ₀ R := mem_ball_self hR
  have hinv : ∀ o, Function.invFun (fun o => P o μ₀) (P o μ₀) = o := Function.leftInverse_invFun
      (hPi μ₀ hμ₀)
  obtain ⟨H, hH, hH0, hHc, hHs, hHq⟩ := hM (range fun o => P o μ₀) μ₀ R (fun μ a => P
      (Function.invFun (fun o => P o μ₀) a) μ) hR
    (by rintro _ ⟨o, rfl⟩; simp only [hinv]; exact hPd o)
    (by rintro μ hμ _ ⟨o, rfl⟩ _ ⟨o', rfl⟩ h; simp only [hinv] at h; rw [hPi μ hμ h])
    (by rintro _ ⟨o, rfl⟩; simp only [hinv])
  have hHP : ∀ o, ∀ μ ∈ ball μ₀ R, H μ (P o μ₀) = P o μ := fun o μ hμ => by
    rw [hH _ ⟨o, rfl⟩ μ hμ]; simp only [hinv]
  have hHE : ∀ μ ∈ ball μ₀ R, H μ '' pts e μ₀ = pts e μ := fun μ hμ => by
    unfold pts; rw [← range_comp]; congr 1; funext i; exact hHP (some (some i)) μ hμ
  have hfin : ∀ μ, (pts e μ).Finite := fun μ => finite_range _
  have hnon : ∀ μ, (pts e μ).Nonempty := fun μ => range_nonempty _
  have hb1 := hmb 1
  -- the homotopy in the plane at the parameter `μ₀`
  have hHx : ∀ s, (H (m s)).symm (x (m s)) = x μ₀ := fun s => by
    rw [Homeomorph.symm_apply_eq]; exact (hHP none _ (hmb s)).symm
  have hHy : ∀ s, (H (m s)).symm (y (m s)) = y μ₀ := fun s => by
    rw [Homeomorph.symm_apply_eq]; exact (hHP (some none) _ (hmb s)).symm
  let δ : Path (x μ₀) (y μ₀) := (γ₁.map (H (m 1)).symm.continuous).cast (hHx 1).symm (hHy 1).symm
  have hhom : HomIn (pts e μ₀)ᶜ γ₀ δ := by
    refine HomIn.of_family (fun p => (H (m p.1)).symm (G p)) ?_ (fun t => ?_) (fun t => ?_)
        (fun s => ?_) (fun s => ?_) fun p hp => ?_
    · exact hHs.comp_continuous (f := fun p : I × I => (m p.1, G p)) (by fun_prop)
        fun p => ⟨hmb _, mem_univ _⟩
    · simp only [hm0, hH0, h0]; rfl
    · simp only [δ, Path.cast_coe, Path.map_coe, Function.comp_apply, h1]
    · simp only [hGx, hHx]
    · simp only [hGy, hHy]
    · have h2 : H (m p.1) ((H (m p.1)).symm (G p)) ∈ H (m p.1) '' pts e μ₀ := mem_image_of_mem _ hp
      rw [Homeomorph.apply_symm_apply, hHE _ (hmb _)] at h2
      exact hGe p.1 p.2 h2
  have hmap : ∀ t, H (m 1) (δ t) = γ₁ t := fun t => by
    simp only [δ, Path.cast_coe, Path.map_coe, Function.comp_apply, Homeomorph.apply_symm_apply]
  constructor
  · rintro ⟨γ', h2, h3, h4⟩
    have h5 := h105 _ (hHq _ hm1) _ (hfin _) (hnon _) _ _ γ' h2 (fun t => h3.right t) ℓ hℓ h4
    rw [hHE _ hb1] at h5
    obtain ⟨γ'', h6, h7, h8⟩ := h5
    have ex : H (m 1) (x μ₀) = x (m 1) := hHP none _ hb1
    have ey : H (m 1) (y μ₀) = y (m 1) := hHP (some none) _ hb1
    refine ⟨γ''.cast ex.symm ey.symm, h6, ?_, h8⟩
    have h9 : HomIn (pts e (m 1))ᶜ γ₁ ((γ'.map (H (m 1)).continuous).cast ex.symm ey.symm) := by
      refine (hhom.symm.trans h3).image (V := (pts e (m 1))ᶜ) (g := H (m 1)) (H (m
          1)).continuous.continuousOn (fun w hw hw' => ?_)
        (fun t => (hmap t).symm) (fun t => rfl)
      rw [← hHE _ hb1, (H (m 1)).injective.mem_set_image] at hw'
      exact hw hw'
    refine h9.trans ?_
    exact h7.image (g := id) continuousOn_id (fun w hw => hw) (fun t => rfl) (fun t => rfl)
  · rintro ⟨γ', h2, h3, h4⟩
    have h5 := h105 _ (hHq _ hm1).symm _ (hfin _) (hnon _) _ _ γ' h2 (fun t => h3.right t) ℓ hℓ h4
    have h50 : (H (m 1)).symm '' pts e (m 1) = pts e μ₀ := by rw [← hHE _ hb1, ← image_comp]; simp
    rw [h50] at h5
    obtain ⟨γ'', h6, h7, h8⟩ := h5
    refine ⟨γ''.cast (hHx 1).symm (hHy 1).symm, h6, ?_, h8⟩
    have h9 : HomIn (pts e μ₀)ᶜ δ ((γ'.map (H (m 1)).symm.continuous).cast (hHx 1).symm (hHy
        1).symm) := by
      refine h3.image (V := (pts e μ₀)ᶜ) (g := (H (m 1)).symm) (H (m
          1)).symm.continuous.continuousOn (fun w hw hw' => ?_)
        (fun t => rfl) (fun t => rfl)
      rw [← h50, (H (m 1)).symm.injective.mem_set_image] at hw'
      exact hw hw'
    refine (hhom.trans h9).trans ?_
    exact h7.image (g := id) continuousOn_id (fun w hw => hw) (fun t => rfl) (fun t => rfl)

/-- **Lemma 10.5(b)** of [Jas26b]: `E(μ)`, `x(μ)`, `y(μ)` are holomorphic on `D(μ₀, R)` with
different values at each `μ`,
`|μ₁ - μ₀| ≤ R/2`, and `Γ_μ`, `μ ∈ [μ₀, μ₁]`, is a continuous family of paths from `x(μ)` to
`y(μ)` in `ℂ \\ E(μ)`
(`G (s, ·)` is `Γ_μ` for `μ = μ₀ + s (μ₁ - μ₀)`). A bound `ℓ` for the class at one end gives `C (1
+ ℓ)` at the other. -/
theorem lemma_10_5_b (hQ : QSmall) (hM : MotionExt) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι : Type) [Finite ι]
    [Nonempty ι] (e : ι → ℂ → ℂ)
    (x y : ℂ → ℂ) (μ₀ μ₁ : ℂ) (R : ℝ), 0 < R → (∀ i, DifferentiableOn ℂ (e i) (ball μ₀ R))
        → DifferentiableOn ℂ x (ball μ₀ R) →
    DifferentiableOn ℂ y (ball μ₀ R) → (∀ μ ∈ ball μ₀ R, Function.Injective (fun i => e i μ)
        ∧ x μ ∉ pts e μ ∧ y μ ∉ pts e μ ∧
      x μ ≠ y μ) → ‖μ₁ - μ₀‖ ≤ R / 2 →
    ∀ G : I × I → ℂ, Continuous G → (∀ s : I, G (s, 0) = x (μ₀ + (s : ℝ) * (μ₁ - μ₀))) →
    (∀ s : I, G (s, 1) = y (μ₀ + (s : ℝ) * (μ₁ - μ₀))) → (∀ s t : I, G (s, t) ∉ pts e (μ₀ + (s :
        ℝ) * (μ₁ - μ₀))) →
    ∀ ℓ : ℝ, 0 ≤ ℓ →
      (Cls (pts e μ₀)ᶜ (ed (pts e μ₀)) (fun t => G (0, t)) ℓ → Cls (pts e μ₁)ᶜ (ed (pts e μ₁))
          (fun t => G (1, t)) (C * (1 + ℓ))) ∧
      (Cls (pts e μ₁)ᶜ (ed (pts e μ₁)) (fun t => G (1, t)) ℓ → Cls (pts e μ₀)ᶜ (ed (pts e μ₀))
          (fun t => G (0, t)) (C * (1 + ℓ))) := by
  obtain ⟨C, hC, h⟩ := transport hQ hM
  refine ⟨C, hC, fun ι _ _ e x y μ₀ μ₁ R hR he hx hy hne h1 G hG hGx hGy hGe ℓ hℓ => ?_⟩
  have e1 : μ₀ + (((1 : I) : ℝ) : ℂ) * (μ₁ - μ₀) = μ₁ := by simp
  have := h ι e x y μ₀ R hR he hx hy hne (fun s => μ₀ + (s : ℝ) * (μ₁ - μ₀)) (by fun_prop)
      (fun s => ?_) (by simp) (by rwa [e1])
    G hG hGx hGy hGe ℓ hℓ
  · rwa [e1] at this
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
        Real.norm_of_nonneg s.property.1]
    have := s.property.2
    have := norm_nonneg (μ₁ - μ₀)
    nlinarith [s.property.1]

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal

namespace MLC.Centers

/-! ## Lemma 10.4(a) -/

/-- `Q_r (b) = b (r - b) / (1 - r b)` -/
noncomputable def Qr (r : ℝ) (b : ℂ) : ℂ := b * (r - b) / (1 - r * b)

/-- `r = (1 - s²) / (1 + s²)` -/
noncomputable def rs (q : ℝ) : ℝ := (1 - q ^ 2) / (1 + q ^ 2)

/-- `b(0) = (1 - |s|) / (1 + |s|)` -/
noncomputable def b0 (q : ℝ) : ℝ := (1 - q) / (1 + q)

/-- `χ` as a function of `b`: `v = i (1 - b) / (|s| (1 + b))`, `χ = (v - i) / (v + i)` -/
noncomputable def chi (q : ℝ) (b : ℂ) : ℂ := ((1 - b) - q * (1 + b)) / ((1 - b) + q * (1 + b))

lemma Qr_b0 {q : ℝ} (h0 : 0 < q) : Qr (rs q) (b0 q) = ((b0 q ^ 2 : ℝ) : ℂ) := by
  have h : Qr (rs q) (b0 q) = ((b0 q * (rs q - b0 q) / (1 - rs q * b0 q) : ℝ) : ℂ) :=
      by rw [Qr]; push_cast; ring
  rw [h]; congr 1
  have h1 : 1 + q ≠ 0 := by positivity
  have h2 : 1 + q ^ 2 ≠ 0 := by positivity
  have h3 : 1 - rs q * b0 q = 2 * q / (1 + q ^ 2) := by rw [rs, b0]; field_simp; ring
  have h4 : rs q - b0 q = 2 * q * (1 - q) / ((1 + q ^ 2) * (1 + q)) :=
      by rw [rs, b0]; field_simp; ring
  rw [h3, h4, b0]; field_simp

/-- distinct `k`-th roots of unity are at distance at least `4/k` -/
lemma root_dist {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) {j : ℕ} (hj : 0 < j) (hjk : j < k)
    : 4 / (k : ℝ) ≤ ‖1 - ξ ^ j‖ := by
  have hk : 0 < k := by omega
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have : NeZero k := ⟨hk.ne'⟩
  have h1 : (ξ ^ j) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
  have h2 : ξ ^ j ≠ 1 := hξ.pow_ne_one_of_pos_of_lt hj.ne' hjk
  obtain ⟨a, ha, h3⟩ := (Complex.isPrimitiveRoot_exp k hk.ne').eq_pow_of_pow_eq_one h1
  have ha0 : a ≠ 0 := by rintro rfl; exact h2 (by rw [← h3, pow_zero])
  have h4 : ξ ^ j = exp (Complex.I * ((2 * (π * a / k) : ℝ) : ℂ)) := by
    rw [← h3, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hpi := Real.pi_pos
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha0
  have ha2 : (a : ℝ) + 1 ≤ k := by exact_mod_cast ha
  rw [h4, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, show 2 * (π * a /
      k) / 2 = π * a / k by ring]
  refine le_trans ?_ (le_abs_self _)
  have h5 : 2 / (k : ℝ) ≤ Real.sin (π * a / k) := by
    rcases le_total (π * a / k) (π / 2) with h6 | h6
    · refine le_trans ?_ (Real.mul_le_sin (by positivity) h6)
      rw [show 2 / π * (π * a / k) = 2 * a / k by field_simp]; gcongr; linarith
    · rw [← Real.sin_pi_sub]
      have h7 : π - π * a / k = π * (k - a) / k := by field_simp
      refine le_trans ?_ (Real.mul_le_sin (by rw [h7]; have : 0 ≤ (k : ℝ) - a := by linarith
                                              positivity) (by linarith))
      rw [h7, show 2 / π * (π * (k - a) / k) = 2 * (k - a) / k by field_simp]; gcongr; linarith
  calc 4 / (k : ℝ) = 2 * (2 / k) := by ring
    _ ≤ _ := by linarith

lemma norm_sub_le_one_sub {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) : ‖(r : ℂ)
    - b‖ ≤ ‖1 - r * b‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  rw [Complex.sq_norm, normSq_apply] at h2
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im,
      mul_re, mul_im]
  nlinarith [mul_nonneg (show 0 ≤ 1 - r ^ 2 by nlinarith) (show 0 ≤ 1 - (b.re * b.re + b.im *
      b.im) by linarith)]

lemma norm_Qr_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) : ‖Qr r b‖ ≤ ‖b‖ := by
  rw [Qr, norm_div, norm_mul, mul_div_assoc]
  exact mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ (norm_sub_le_one_sub h0 h1 hb)
      (norm_nonneg _))

lemma Qr_sub {r : ℝ} {b : ℂ} (h : 1 - r * b ≠ 0) : Qr r b = b + -(b * ((1 - r : ℝ) : ℂ) * (1 + b)
    / (1 - r * b)) := by
  rw [Qr, ← neg_div, ← sub_eq_iff_eq_add', div_sub' h, div_left_inj₀ h]; push_cast; ring

lemma chi_sub_one {q : ℝ} {b : ℂ} (h : (1 - b) + q * (1 + b) ≠ 0) :
    chi q b - 1 = -(2 * q * (1 + b)) / ((1 - b) + q * (1 + b)) := by rw [chi]; field_simp; ring

/-- the bound for `|χ - 1|` in the proof of Lemma 10.4(a) -/
lemma chi_near_one {k : ℝ} (hk : 2 ≤ k) {q : ℝ} (h0 : 0 < q) (hq : q * k ≤ 1 / 200) {b : ℂ}
    (hb : ‖b‖ ≤ 1) (h : 3 / k ≤ ‖1 - b‖) :
    ‖chi q b - 1‖ ≤ 2 * k * q := by
  have hkp : 0 < k := by linarith
  have h1 : ‖1 + b‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h2 : 2 / k ≤ ‖(1 - b) + q * (1 + b)‖ := by
    have h3 := norm_sub_le ((1 - b) + q * (1 + b)) (q * (1 + b))
    rw [add_sub_cancel_right, norm_mul, norm_real, Real.norm_of_nonneg h0.le] at h3
    have h4 : q * ‖1 + b‖ ≤ 1 / k := by
      rw [le_div_iff₀ hkp]
      nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
    have : 3 / k = 2 / k + 1 / k := by ring
    linarith
  have hne : (1 - b) + q * (1 + b) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h2)
  rw [chi_sub_one hne, norm_div, norm_neg, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg
      h0.le, Complex.norm_two]
  calc 2 * q * ‖1 + b‖ / ‖(1 - b) + q * (1 + b)‖ ≤ 2 * q * 2 / (2 / k) := by gcongr
    _ = 2 * k * q := by field_simp

/-- `χ` near `β₁ = b(0)²` -/
lemma chi_zn {q : ℝ} (h0 : 0 < q) (hq1 : q ≤ 1 / 400) {e : ℂ} (h2 : ‖e‖ ≤ q / 50) :
    ‖chi q ((b0 q ^ 2 : ℝ) + e) - 1 / 3‖ ≤ 1 / 50 := by
  set β : ℝ := b0 q ^ 2 with hβ
  have hβ1 : 1 - β = 4 * q / (1 + q) ^ 2 := by rw [hβ, b0]; field_simp; ring
  have hβ2 : 1 + β = 2 * (1 + q ^ 2) / (1 + q) ^ 2 := by rw [hβ, b0]; field_simp; ring
  set D : ℝ := (1 - β) + q * (1 + β) with hD
  have hq2 : (1 + q) ^ 2 ≤ 11 / 10 := by nlinarith
  have hD1 : 4 * q ≤ D := by
    have h3 : 4 * q * (1 + q) ^ 2 ≤ 4 * q + q * (2 * (1 + q ^ 2)) := by nlinarith
    have : D = (4 * q + q * (2 * (1 + q ^ 2))) / (1 + q) ^ 2 := by rw [hD, hβ1, hβ2]; ring
    rw [this, le_div_iff₀ (by positivity)]; exact h3
  have hDb : 3 * q ≤ ‖(1 - (β + e)) + q * (1 + (β + e))‖ := by
    have h3 : (1 - (β + e)) + q * (1 + (β + e)) = (D : ℂ) - ((1 - q : ℝ) : ℂ) * e :=
        by rw [hD]; push_cast; ring
    rw [h3]
    have h4 := norm_sub_norm_le (D : ℂ) (((1 - q : ℝ) : ℂ) * e)
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by
        linarith)] at h4
    have : (1 - q) * ‖e‖ ≤ 1 * (q / 50) := by gcongr; linarith
    linarith
  have hDne : (1 - (β + e)) + q * (1 + (β + e)) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by
      positivity) hDb)
  have hDne' : (D : ℂ) ≠ 0 := by exact_mod_cast (by linarith : D ≠ 0)
  have h6 : chi q ((β + e)) - 1 / 3 = -(4 * q ^ 2 / (3 * (3 + q ^ 2)) : ℝ) - 4 * q * e / (((1 - (β
      + e)) + q * (1 + (β + e))) * D) := by
    have h7 : (D : ℝ) * (1 + q) ^ 2 = 2 * q * (3 + q ^ 2) := by
      rw [hD, hβ1, hβ2]; field_simp; ring
    have h8 : ((1 - β) - q * (1 + β)) * (1 + q) ^ 2 = 2 * q * (1 - q ^ 2) := by
      rw [hβ1, hβ2]; field_simp; ring
    have h9 : ((1 - β) - q * (1 + β)) / D - 1 / 3 = -(4 * q ^ 2 / (3 * (3 + q ^ 2))) := by
      have h10 : ((1 - β) - q * (1 + β)) / D = (1 - q ^ 2) / (3 + q ^ 2) := by
        rw [div_eq_div_iff (by linarith) (by positivity)]
        have h11 : (0 : ℝ) < (1 + q) ^ 2 := by positivity
        have h12 : (((1 - β) - q * (1 + β)) * (3 + q ^ 2)) * (1 + q) ^ 2 = ((1 - q ^ 2) * D)
            * (1 + q) ^ 2 := by
          linear_combination (3 + q ^ 2) * h8 - (1 - q ^ 2) * h7
        exact mul_right_cancel₀ h11.ne' h12
      rw [h10]; field_simp; ring
    have h10 : chi q (β + e) = (((1 - β) - q * (1 + β) : ℝ) : ℂ) / D - 4 * q * e / (((1 - (β + e))
        + q * (1 + (β + e))) * D) := by
      rw [chi, div_sub_div _ _ hDne' (mul_ne_zero hDne hDne'), div_eq_div_iff hDne (mul_ne_zero
          hDne' (mul_ne_zero hDne hDne'))]
      rw [hD]; push_cast; ring
    rw [h10, ← ofReal_neg, ← h9]; push_cast; ring
  rw [h6]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_real, Real.norm_of_nonneg (by positivity), norm_div, norm_mul, norm_mul,
      norm_mul, norm_real, norm_real,
    Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (by linarith : 0 ≤ D), Complex.norm_ofNat]
  have h7 : 4 * q * ‖e‖ / (‖(1 - (β + e)) + q * (1 + (β + e))‖ * D) ≤ 4 * q * (q / 50)
      / (3 * q * (4 * q)) := by gcongr
  have h8 : 4 * q * (q / 50) / (3 * q * (4 * q)) = 1 / 150 := by field_simp; norm_num
  have h9 : 4 * q ^ 2 / (3 * (3 + q ^ 2)) ≤ 1 / 100 :=
    by rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

theorem lemma_10_4_a_neg {k : ℕ} (hk : 2 ≤ k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) {q : ℝ}
    (h0 : 0 < q)
    (hq : q ≤ 1 / (100 * k ^ 2)) {b : ℕ → ℂ} (hb0 : b 0 = b0 q) (hb : ∀ j, b (j + 1) =
        ξ * Qr (rs q) (b j)) :
    (∀ j, 1 ≤ j → j ≤ k → ‖(ξ ^ j)⁻¹ * b j - (b0 q ^ 2 : ℝ)‖ ≤ 2 * k * (j - 1) * q ^ 2) ∧
    ‖chi q (b k) - 1 / 3‖ ≤ 1 / 50 ∧
    (∀ j, 0 < j → j < k → ‖chi q (b j) - 1‖ ≤ 2 * k * q) ∧ ‖chi q ξ⁻¹ - 1‖ ≤ 2 * k * q ∧ 2 * k * q
        ≤ 1 / 50 := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hqk : q * (100 * k ^ 2) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hq
  have hk4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hq1 : q ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left hk4 h0.le]
  have hqk1 : q * k ≤ 1 / 200 := by nlinarith
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (by omega)
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have hξj : ∀ j : ℕ, ‖ξ ^ j‖ = 1 := fun j => by rw [norm_pow, hξ1, one_pow]
  set β : ℝ := b0 q ^ 2 with hβ
  have hb01 : 0 ≤ b0 q := by rw [b0]; exact div_nonneg (by linarith) (by linarith)
  have hβ1 : 1 - β = 4 * q / (1 + q) ^ 2 := by rw [hβ, b0]; field_simp; ring
  have hβ2 : 1 + β = 2 * (1 + q ^ 2) / (1 + q) ^ 2 := by rw [hβ, b0]; field_simp; ring
  have hβ3 : 1 - β ≤ 4 * q := by rw [hβ1]; exact div_le_self (by positivity) (by nlinarith)
  have hβ4 : 0 ≤ 1 - β := by rw [hβ1]; positivity
  have hr1 : 1 - rs q = 2 * q ^ 2 / (1 + q ^ 2) := by rw [rs]; field_simp; ring
  have hr2 : 1 - rs q ≤ 2 * q ^ 2 := by rw [hr1]; exact div_le_self (by positivity) (by nlinarith)
  have hr3 : 0 ≤ 1 - rs q := by rw [hr1]; positivity
  have hr4 : 0 ≤ rs q := by nlinarith
  have hle : ∀ j, ‖b j‖ ≤ 1 := fun j => by
    induction j with
    | zero =>
      rw [hb0, norm_real, Real.norm_of_nonneg hb01, b0]; exact div_le_one_of_le₀ (by linarith)
          (by linarith)
    | succ j ih => rw [hb, norm_mul, hξ1, one_mul]; exact (norm_Qr_le hr4 (by linarith) ih).trans ih
  have hroot : ∀ j, 0 < j → j < k → 4 / (k : ℝ) ≤ ‖1 - ξ ^ j‖ := fun j => root_dist hξ
  -- distance of `b j` from `ξ ^ j`
  have hnear : ∀ j : ℕ, 1 ≤ j → j ≤ k → ‖(ξ ^ j)⁻¹ * b j - (β : ℝ)‖ ≤ 2 * k * (j - 1) * q ^ 2 →
      ‖b j - ξ ^ j‖ ≤ 1 / k := fun j h1 h2 h3 => by
    have h4 : b j - ξ ^ j = ξ ^ j * ((ξ ^ j)⁻¹ * b j - (β : ℝ) - ((1 - β : ℝ) : ℂ)) := by
      have := pow_ne_zero j hξ0
      push_cast; field_simp; ring
    have h5 : ‖b j - ξ ^ j‖ ≤ 1 / k := by
      rw [h4, norm_mul, hξj, one_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_real, Real.norm_of_nonneg hβ4, le_div_iff₀ hkp]
      have hj : (j : ℝ) - 1 ≤ k := by have : (j : ℝ) ≤ k := by exact_mod_cast h2
                                      linarith
      have h6 : 2 * k * ((j : ℝ) - 1) * q ^ 2 ≤ 2 * k * k * q ^ 2 := by gcongr
      have h7 : 2 * k * k * q ^ 2 ≤ q / 50 := by nlinarith
      nlinarith
    exact h5
  have hfar : ∀ j : ℕ, 1 ≤ j → j < k → ‖b j - ξ ^ j‖ ≤ 1 / k → 3 / (k : ℝ) ≤ ‖1 - b j‖ :=
      fun j h1 h2 h3 => by
    have h4 := hroot j h1 h2
    have h5 := norm_sub_le (1 - b j) (-(b j - ξ ^ j))
    rw [show 1 - b j - -(b j - ξ ^ j) = 1 - ξ ^ j by ring, norm_neg] at h5
    have : 4 / (k : ℝ) = 3 / k + 1 / k := by ring
    linarith
  have hest : ∀ j, 1 ≤ j → j ≤ k → ‖(ξ ^ j)⁻¹ * b j - (β : ℝ)‖ ≤ 2 * k * (j - 1) * q ^ 2 := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base =>
      intro _
      rw [hb, hb0, Qr_b0 h0, pow_one, inv_mul_cancel_left₀ hξ0, sub_self]; simp
    | succ j h1 ih =>
      intro h2
      have h3 := ih (by omega)
      have h4 := hnear j h1 (by omega) h3
      have h6 := hfar j h1 (by omega) h4
      have hbj := hle j
      have hk1 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk0
      -- `|1 - r b| ≥ 2/k`
      have h7 : 2 / (k : ℝ) ≤ ‖1 - rs q * b j‖ := by
        have h8 := norm_sub_le (1 - rs q * b j) (((1 - rs q : ℝ) : ℂ) * b j)
        rw [show 1 - (rs q : ℂ) * b j - ((1 - rs q : ℝ) : ℂ) * b j = 1 - b j by push_cast; ring,
            norm_mul, norm_real,
          Real.norm_of_nonneg hr3] at h8
        have h9 : (1 - rs q) * ‖b j‖ ≤ 1 / k := by
          rw [le_div_iff₀ hkp]
          have : (1 - rs q) * ‖b j‖ ≤ 2 * q ^ 2 * 2 := by gcongr; linarith
          nlinarith
        have : 3 / (k : ℝ) = 2 / k + 1 / k := by ring
        linarith
      have hne : 1 - rs q * b j ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h7)
      have h8 : (ξ ^ (j + 1))⁻¹ * b (j + 1) - (β : ℝ) = ((ξ ^ j)⁻¹ * b j - (β : ℝ)) +
          (ξ ^ j)⁻¹ * (-(b j * ((1 - rs q : ℝ) : ℂ) * (1 + b j) / (1 - rs q * b j))) := by
        rw [hb, Qr_sub hne, pow_succ, mul_inv, mul_assoc, inv_mul_cancel_left₀ hξ0]
        push_cast; ring
      rw [h8]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_inv, hξj, inv_one, one_mul, norm_neg, norm_div, norm_mul, norm_mul,
          norm_real, Real.norm_of_nonneg hr3]
      have h9 : ‖b j‖ * (1 - rs q) * ‖1 + b j‖ / ‖1 - rs q * b j‖ ≤ 2 * k * q ^ 2 := by
        have h10 : ‖1 + b j‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
        calc ‖b j‖ * (1 - rs q) * ‖1 + b j‖ / ‖1 - rs q * b j‖ ≤ 1 * (2 * q ^ 2) * 2 / (2 / k) :=
            by gcongr
          _ = 2 * k * q ^ 2 := by field_simp
      push_cast; linarith
  refine ⟨hest, ?_, fun j h1 h2 => ?_, ?_, by nlinarith⟩
  · -- `χ(z_n)`
    have h1 := hest k (by omega) le_rfl
    rw [hξ.pow_eq_one, inv_one, one_mul] at h1
    set e := b k - (β : ℝ) with he
    have h2 : ‖e‖ ≤ q / 50 := by
      refine h1.trans ?_
      have : 2 * k * ((k : ℝ) - 1) * q ^ 2 ≤ 2 * k * k * q ^ 2 := by gcongr; linarith
      nlinarith
    have hb' : b k = β + e := by rw [he]; ring
    rw [hb']
    exact chi_zn h0 hq1 h2
  · refine chi_near_one hk0 h0 hqk1 (hle j) (hfar j h1 h2 (hnear j h1 h2.le (hest j h1 h2.le)))
  · refine chi_near_one hk0 h0 hqk1 (by rw [norm_inv, hξ1, inv_one]) ?_
    have h1 := hroot (k - 1) (by omega) (by omega)
    have h2 : ξ⁻¹ = ξ ^ (k - 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hξ.pow_eq_one]
    rw [h2]
    refine le_trans ?_ h1
    gcongr; norm_num

theorem lemma_10_4_a_pos {q : ℝ} (h0 : 0 < q) (hq : q ≤ 1 / Real.sqrt 3) :
    chi q (Qr (rs q) (b0 q)) = (((1 - q ^ 2) / (3 + q ^ 2) : ℝ) : ℂ) ∧ 1 / 5 ≤ (1 - q ^ 2)
        / (3 + q ^ 2) ∧
      (1 - q ^ 2) / (3 + q ^ 2) ≤ 1 / 3 := by
  have h3 : q ^ 2 ≤ 1 / 3 := by
    have := pow_le_pow_left₀ h0.le hq 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [Qr_b0 h0]
    have h : chi q ((b0 q ^ 2 : ℝ) : ℂ) = (((1 - b0 q ^ 2 - q * (1 + b0 q ^ 2)) / (1 - b0 q ^ 2 +
        q * (1 + b0 q ^ 2)) : ℝ) : ℂ) := by
      rw [chi]; push_cast; ring
    rw [h]; congr 1
    have h1 : 1 - b0 q ^ 2 = 4 * q / (1 + q) ^ 2 := by rw [b0]; field_simp; ring
    have h2 : 1 + b0 q ^ 2 = 2 * (1 + q ^ 2) / (1 + q) ^ 2 := by rw [b0]; field_simp; ring
    rw [h1, h2, show 4 * q / (1 + q) ^ 2 - q * (2 * (1 + q ^ 2) / (1 + q) ^ 2) = 2 * q * (1 - q ^
        2) / (1 + q) ^ 2 by ring,
      show 4 * q / (1 + q) ^ 2 + q * (2 * (1 + q ^ 2) / (1 + q) ^ 2) = 2 * q * (3 + q ^ 2)
          / (1 + q) ^ 2 by ring]
    field_simp
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal

namespace MLC.Centers
open MLC.Cusp MLC.Delay

/-! ## From the hyperbolic length to the `W`-length -/

lemma ll_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → E}
    (hg : LocallyLipschitz g) {φ : E → F} (hφ : ∀ t, ContDiffAt ℝ 1 φ (g t)) : LocallyLipschitz
        fun t => φ (g t) := by
  intro t
  obtain ⟨K, s, hs, hK⟩ := (hφ t).exists_lipschitzOnWith
  obtain ⟨K', s', hs', hK'⟩ := hg t
  exact ⟨K * K', s' ∩ g ⁻¹' s, inter_mem hs' (hg.continuous.continuousAt.preimage_mem_nhds hs),
    hK.comp (hK'.mono inter_subset_left) fun x hx => hx.2⟩

/-- comparison of derivatives by comparison of increments -/
lemma norm_deriv_le_of {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup
    F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : ℝ → F} {t M : ℝ} (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (h : ∀ᶠ s in 𝓝 t, ‖g s - g t‖ ≤ M * ‖f s - f t‖) : ‖deriv g t‖ ≤ M * ‖deriv f t‖ := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf.hasDerivAt).norm.const_mul M
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt).norm
  refine le_of_tendsto_of_tendsto h2 h1 ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
  rw [slope_def_module, slope_def_module, norm_smul, norm_smul, mul_left_comm]
  gcongr

/-- the constant of Hempel's bound -/
noncomputable def A0 : ℝ := open Classical in if h : HempelBound then h.choose else 1

lemma A0_pos : 0 < A0 := by
  unfold A0; split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

lemma A0_spec (h : HempelBound) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : 1 / (‖z‖ * (A0 + |Real.log
    ‖z‖|)) ≤ lam {0, 1}ᶜ z := by
  rw [A0, dite_eq_left h]; exact h.choose_spec.2 z h0 h1

variable {W : Set ℂ} {w w' z : ℂ}

/-- the density of `ℂ \\ W` is at least that of the plane without two points of `W`, with Hempel's
bound -/
lemma lam_lower (hH : HempelBound) (hW : W.Finite) (hw : w ∈ W) (hw' : w' ∈ W) (hne : w' ≠ w)
    (hz : z ∉ W) :
    1 / ‖z - w‖ ≤ (A0 + |Real.log ‖(z - w) / (w' - w)‖|) * lam Wᶜ z := by
  have hd : w' - w ≠ 0 := sub_ne_zero.2 hne
  have hzw : z - w ≠ 0 := sub_ne_zero.2 fun h => hz (h ▸ hw)
  have hzw' : z ≠ w' := fun h => hz (h ▸ hw')
  have hm : MapsTo (fun z => (z - w) / (w' - w)) Wᶜ ({0, 1} : Set ℂ)ᶜ := by
    intro x hx h
    rcases h with h | h
    · rw [div_eq_zero_iff] at h
      rcases h with h | h
      · exact hx (by rw [sub_eq_zero.1 h]; exact hw)
      · exact hd h
    · rw [mem_singleton_iff, div_eq_one_iff_eq hd] at h
      exact hx (by rw [sub_left_inj.1 h]; exact hw')
  have h1 := lam_comp_le hW.isClosed.isOpen_compl (h := fun z => (z - w) / (w' - w)) (by fun_prop)
      hm (z := z) hz
  have h2 : deriv (fun z => (z - w) / (w' - w)) z = 1 / (w' - w) := by
    simp
  have h3 := A0_spec hH (z := (z - w) / (w' - w)) (div_ne_zero hzw hd) (fun h => hzw'
      (sub_left_inj.1 ((div_eq_one_iff_eq hd).1 h)))
  rw [h2] at h1
  have hA := A0_pos
  have hzp := norm_pos_iff.2 hzw
  have hdp := norm_pos_iff.2 hd
  set y := A0 + |Real.log ‖(z - w) / (w' - w)‖| with hy
  have hy0 : 0 < y := by have := abs_nonneg (Real.log ‖(z - w) / (w' - w)‖); linarith
  have h4 : 1 / (‖(z - w) / (w' - w)‖ * y) * ‖1 / (w' - w)‖ ≤ lam Wᶜ z :=
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h1
  have h5 : 1 / (‖(z - w) / (w' - w)‖ * y) * ‖1 / (w' - w)‖ = 1 / ‖z - w‖ / y := by
    rw [norm_div, norm_div, norm_one]; field_simp
  rw [h5, div_le_iff₀ hy0] at h4
  linarith

/-- **(2.8) along a path**: `A₀ + |log |g||` for `g = (z - w)/(w' - w)` grows at most by the
factor `e^ℓ` along a path of
hyperbolic length `ℓ` in `ℂ \\ W`. -/
lemma growth_log (hH : HempelBound) (hW : W.Finite) (hw : w ∈ W) (hw' : w' ∈ W) (hne : w' ≠ w)
    {γ : ℝ → ℂ}
    (hγ : LocallyLipschitz γ) (hav : ∀ t, γ t ∉ W) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hl : len (lam Wᶜ)
        γ 0 1 ≤ ENNReal.ofReal ℓ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    A0 + |Real.log ‖(γ t - w) / (w' - w)‖| ≤ Real.exp ℓ * (A0 + |Real.log ‖(γ 0 - w) / (w' - w)‖|)
        := by
  have hd : w' - w ≠ 0 := sub_ne_zero.2 hne
  have hγw : ∀ s, γ s - w ≠ 0 := fun s h => hav s (by rw [sub_eq_zero.1 h]; exact hw)
  have hA := A0_pos
  set v : ℝ → ℝ := fun s => Real.log ‖(γ s - w) / (w' - w)‖ with hv
  set y : ℝ → ℝ := fun s => A0 + |v s| with hy
  have hy0 : ∀ s, 0 < y s := fun s => by have := abs_nonneg (v s); simp only [hy]; linarith
  have hvl : LocallyLipschitz v := by
    refine ll_comp (φ := fun z => Real.log ‖(z - w) / (w' - w)‖) hγ fun s => ?_
    have h1 : ContDiffAt ℝ 1 (fun z : ℂ => (z - w) / (w' - w)) (γ s) := by fun_prop
    have h2 := div_ne_zero (hγw s) hd
    exact (h1.norm ℝ h2).log (norm_ne_zero_iff.2 h2)
  have hyl : LocallyLipschitz y := by
    have h1 : LocallyLipschitz fun s => |v s| := (lipschitzWith_one_norm (E :=
        ℝ)).locallyLipschitz.comp hvl
    exact (LocallyLipschitz.const A0).add h1
  have hul : LocallyLipschitz fun s => Real.log (y s) :=
    ll_comp (φ := Real.log) hyl fun s => Real.contDiffAt_log.2 (hy0 s).ne'
  have hvd : ∀ᵐ s, DifferentiableAt ℝ v s := by
    filter_upwards [ae_diff (Complex.ofRealCLM.lipschitzWith.locallyLipschitz.comp hvl)] with s hs
    exact (Complex.reCLM.differentiableAt.comp s hs : DifferentiableAt ℝ (fun r => (((v r : ℝ)
        : ℂ)).re) s)
  have hyd : ∀ᵐ s, DifferentiableAt ℝ y s := by
    filter_upwards [ae_diff (Complex.ofRealCLM.lipschitzWith.locallyLipschitz.comp hyl)] with s hs
    exact (Complex.reCLM.differentiableAt.comp s hs : DifferentiableAt ℝ (fun r => (((y r : ℝ)
        : ℂ)).re) s)
  have h1 := ftc hul ht.1 (g := fun s => ENNReal.ofReal (lam Wᶜ (γ s)) * ‖deriv γ s‖ₑ) (by
    filter_upwards [ae_diff hγ, hvd, hyd] with s hs hvs hys _ _
    have h2 : |deriv y s| ≤ |deriv v s| := by
      have := norm_deriv_le_of (M := 1) hvs hys (Eventually.of_forall fun r => by
        simp only [hy, add_sub_add_left_eq_sub, one_mul, Real.norm_eq_abs]; exact
            abs_abs_sub_abs_le _ _)
      simpa using this
    have h3 : |deriv v s| ≤ ‖deriv γ s‖ / ‖γ s - w‖ := by
      have h4 : HasDerivAt (fun r => (γ r - w) / (w' - w)) (deriv γ s / (w' - w)) s :=
          (hs.hasDerivAt.sub_const w).div_const _
      have h5 := div_ne_zero (hγw s) hd
      have h6 : v = fun r => Real.log (‖(γ r - w) / (w' - w)‖ ^ 2) / 2 := by
        funext r; rw [Real.log_pow]; push_cast; ring
      have h7 := (h4.norm_sq.log (by positivity)).div_const 2
      rw [← h6] at h7
      rw [h7.deriv]
      have h8 := abs_real_inner_le_norm ((γ s - w) / (w' - w)) (deriv γ s / (w' - w))
      rw [abs_div, abs_div, abs_mul, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖(γ s - w)
          / (w' - w)‖ ^ 2)]
      have h9 := norm_pos_iff.2 (hγw s)
      have h10 := norm_pos_iff.2 hd
      calc _ ≤ 2 * (‖(γ s - w) / (w' - w)‖ * ‖deriv γ s / (w' - w)‖) / ‖(γ s - w)
          / (w' - w)‖ ^ 2 / 2 := by gcongr
        _ = ‖deriv γ s‖ / ‖γ s - w‖ := by rw [norm_div, norm_div]; field_simp
    rw [(hys.hasDerivAt.log (hy0 s).ne').deriv, ← ofReal_norm, ← ENNReal.ofReal_mul (lam_nonneg _
        _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (hy0 s)]
    have h4 := lam_lower hH hW hw hw' hne (hav s)
    calc deriv y s ≤ |deriv y s| := le_abs_self _
      _ ≤ 1 / ‖γ s - w‖ * ‖deriv γ s‖ := by rw [one_div_mul_eq_div]; exact h2.trans h3
      _ ≤ (y s * lam Wᶜ (γ s)) * ‖deriv γ s‖ := by gcongr
      _ = _ := by ring)
  have h2 : Real.log (y t) - Real.log (y 0) ≤ ℓ := by
    have h3 := h1.trans ((len_sub (lam Wᶜ) γ le_rfl ht.2).trans hl)
    exact (ENNReal.ofReal_le_ofReal_iff hℓ).1 h3
  change y t ≤ Real.exp ℓ * y 0
  rw [← Real.log_le_log_iff (hy0 t) (mul_pos (Real.exp_pos _) (hy0 0)), Real.log_mul (Real.exp_pos
      _).ne' (hy0 0).ne', Real.log_exp]
  linarith

/-- the starting point has a bounded position with respect to each point of `W` -/
def St (W : Set ℂ) (C : ℝ) (z : ℂ) : Prop := ∀ w ∈ W, ∃ w' ∈ W, w' ≠ w ∧ |Real.log ‖(z - w)
    / (w' - w)‖| ≤ C

/--
**First step of Section 10.5**: from the hyperbolic length `ℓ` in `ℂ \\ W` to the `W`-length,
at most `C e^{2ℓ}`. -/
theorem W_length (hH : HempelBound) (hW : W.Finite) (hW0 : W.Nonempty) {C : ℝ} (hC : 0 ≤ C)
    {γ : ℝ → ℂ} (hγ : LocallyLipschitz γ) (hav : ∀ t, γ t ∉ W) (h0 : St W C (γ 0)) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hl : len (lam Wᶜ) γ 0 1 ≤ ENNReal.ofReal ℓ) :
    len (ed W) γ 0 1 ≤ ENNReal.ofReal ((A0 + C) * Real.exp (2 * ℓ)) :=
  by
  have hA := A0_pos
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ed W (γ t) ≤ (Real.exp ℓ * (A0 + C)) * lam Wᶜ (γ t) :=
    fun t ht =>
    by
    obtain ⟨w, hw, hwd⟩ := hW.isClosed.exists_infDist_eq_dist hW0 (γ t)
    obtain ⟨w', hw', hne, h2⟩ := h0 w hw
    rw [ed, hwd, dist_eq_norm, inv_eq_one_div]
    refine
      (lam_lower hH hW hw hw' hne (hav t)).trans
        (mul_le_mul_of_nonneg_right ?_ (lam_nonneg _ _))
    refine (growth_log hH hW hw hw' hne hγ hav hℓ hl ht).trans ?_
    gcongr
  refine (len_mono (by positivity) h1).trans ?_
  refine (mul_le_mul_right hl _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ℓ ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp ℓ]
  calc
    Real.exp ℓ * (A0 + C) * ℓ ≤ Real.exp ℓ * (A0 + C) * Real.exp ℓ := by gcongr
    _ = (A0 + C) * Real.exp (2 * ℓ) := by rw [two_mul, Real.exp_add]; ring

/-- a point outside the image of a disk is not close to the image of its center -/
lemma koebe_out {B : ℂ → ℂ} (hd : DifferentiableOn ℂ B (ball 0 1)) (hi : InjOn B (ball 0 1))
    {a : ℂ} {r : ℝ} (hr : 0 < r)
    (har : ball a r ⊆ ball 0 1) {x : ℂ} (hx : ∀ b ∈ ball a r, B b ≠ x) : r * ‖deriv B a‖ / 4 ≤ ‖x
        - B a‖ := by
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := quarter' hr (hd.mono har) (hi.mono har) (mem_ball_iff_norm.2 h)
  exact hx b hb hb'

/-- the circle of internal modulus `1/2` in the critical basin; the bound `σ₀ ≤ 128 r₀` is Lemma
6.1(a), `Delay.lemma_6_1a` -/
lemma start_bound {B : ℂ → ℂ} (hd : DifferentiableOn ℂ B (ball 0 1)) (hi : InjOn B (ball 0 1))
    {W : Set ℂ} (h0 : B 0 ∈ W)
    (hW : ∀ m ∈ ball (0 : ℂ) 1, B m ∈ W → m = 0) (hs : ∃ w ∈ W, w ≠ B 0 ∧ ‖w - B 0‖ ≤ 128 * ‖deriv
        B 0‖) {b : ℂ} (hb : ‖b‖ = 1 / 2) :
    St W 8 (B b) := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hb1 : b ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hb]; norm_num
  set r := ‖deriv B 0‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi h00)
  -- distances from `B b`
  have h1 : ‖B b - B 0‖ ≤ 2 * r := by
    refine (Koebe.growth hd hi (by rw [hb]; norm_num)).trans (le_of_eq ?_)
    rw [hb]; ring
  have h2 : r / 8 ≤ ‖B b - B 0‖ := by
    have := koebe_out hd hi (a := 0) (r := 1 / 2) (x := B b) (by norm_num) (ball_subset_ball (by
        norm_num)) fun m hm h => by
      rw [hi (ball_subset_ball (by norm_num) hm) hb1 h, mem_ball_zero_iff, hb] at hm; exact
          lt_irrefl _ hm
    linarith
  have hsub : ball b (1 / 2) ⊆ ball (0 : ℂ) 1 := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right, hb]; norm_num
  have h0b : ∀ m ∈ ball b (1 / 2), m ≠ 0 := by
    rintro m hm rfl; rw [mem_ball, dist_zero_left, hb] at hm; exact lt_irrefl _ hm
  have h3 : ∀ w ∈ W, w ≠ B 0 → r / 54 ≤ ‖B b - w‖ := fun w hw _ => by
    have h4 := koebe_out hd hi (a := b) (r := 1 / 2) (x := w) (by norm_num) hsub fun m hm h =>
      h0b m hm (hW m (hsub hm) (h ▸ hw))
    have h5 := (Koebe.distortion hd hi (z := b) (by rw [hb]; norm_num)).2
    rw [hb] at h5
    rw [norm_sub_rev]
    norm_num at h5
    linarith
  have h4 : ∀ w ∈ W, w ≠ B 0 → r / 4 ≤ ‖w - B 0‖ := fun w hw hne => by
    have := koebe_out hd hi (a := 0) (r := 1) (x := w) one_pos subset_rfl fun m hm h => by
      rw [← h] at hw; exact hne (by rw [← h, hW m hm hw])
    linarith
  -- logarithms
  have hlog : ∀ x : ℝ, 1 / 1024 ≤ x → x ≤ 1024 → |Real.log x| ≤ 8 := fun x hx1 hx2 => by
    have h5 : Real.log 1024 ≤ 8 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; linarith
          [Real.log_two_lt_d9]
    have hx0 : 0 < x := by linarith
    rw [abs_le]
    constructor
    · have h6 := Real.log_le_log (by norm_num) hx1
      rw [one_div, Real.log_inv] at h6; linarith
    · exact (Real.log_le_log hx0 hx2).trans h5
  intro w hw
  rcases eq_or_ne w (B 0) with rfl | hne
  · obtain ⟨w', hw', hne', h5⟩ := hs
    refine ⟨w', hw', hne', hlog _ ?_ ?_⟩
    · have h6 := h4 w' hw' hne'
      rw [norm_div, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · have h6 := h4 w' hw' hne'
      rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  · have h6 := h4 w hw hne
    refine ⟨B 0, h0, hne.symm, hlog _ ?_ ?_⟩
    · rw [norm_div, norm_sub_rev (B 0) w, div_le_div_iff₀ (by norm_num) (by linarith)]
      have h7 := h3 w hw hne
      have h8 := norm_sub_le (B b - B 0) (B b - w)
      rw [show B b - B 0 - (B b - w) = w - B 0 by ring] at h8
      linarith
    · rw [norm_div, norm_sub_rev (B 0) w, div_le_iff₀ (by linarith)]
      have h8 := norm_sub_le (B b - B 0) (w - B 0)
      rw [show B b - B 0 - (w - B 0) = B b - w by ring] at h8
      linarith

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Cusp MLC.Delay

variable {x y z : ℂ} {U V : Set ℂ} {ρ : ℂ → ℝ}

/-! ## Retractions -/

/-- the image of a path in `U` under a map that is continuous on `U` -/
def mapOn (γ : Path x y) {g : ℂ → ℂ} (hg : ContinuousOn g U) (h : ∀ t, γ t ∈ U) : Path (g x) (g y)
    :=
  ⟨⟨fun t => g (γ t), hg.comp_continuous γ.continuous h⟩, by simp, by simp⟩

lemma mapOn_extend (γ : Path x y) {g : ℂ → ℂ} (hg : ContinuousOn g U) (h : ∀ t, γ t ∈ U) (s : ℝ) :
    (mapOn γ hg h).extend s = g (γ.extend s) := rfl

lemma extend_mem {γ : Path x y} (h : ∀ t, γ t ∈ U) (s : ℝ) : γ.extend s ∈ U := h _

/-- `Short`, with a representative all of whose points lie in `A` -/
def ShortA (U A : Set ℂ) (ρ : ℂ → ℝ) {x y : ℂ} (γ : Path x y) (ℓ : ℝ) : Prop :=
  ∃ γ' : Path x y, LocallyLipschitz γ'.extend ∧ HomIn U γ γ' ∧ (∀ t, γ' t ∈ A) ∧ len ρ γ'.extend 0
      1 ≤ ENNReal.ofReal ℓ

/-- a map that is Lipschitz near each point, with a constant that compares the length elements -/
lemma retract {W E A A' : Set ℂ} {R : ℂ → ℂ} {ρ ρ' : ℂ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hρ' : ∀ z, 0 ≤ ρ' z)
    (hR : ∀ z ∉ W, ∃ M : ℝ≥0, (∃ s ∈ 𝓝 z, LipschitzOnWith M R s) ∧ M * ρ' (R z) ≤ K * ρ z)
    (hE : MapsTo R Wᶜ Eᶜ) (hA : ∀ z ∈ A, z ∉ W → R z ∈ A') (hc : ContinuousOn R Wᶜ)
        {γ : Path x y} (hγ : ∀ t, γ t ∈ Wᶜ) {ℓ : ℝ}
    (h : ShortA Wᶜ A ρ γ ℓ) : ShortA Eᶜ A' ρ' (mapOn γ hc hγ) (K * ℓ) := by
  obtain ⟨γ', h1, h2, h3, h4⟩ := h
  have h5 : ∀ t, γ' t ∈ Wᶜ := fun t => h2.right t
  refine ⟨mapOn γ' hc h5, ?_, h2.image hc hE (fun t => rfl) (fun t => rfl),
      fun t => hA _ (h3 t) (h5 t), ?_⟩
  · intro t
    obtain ⟨M, ⟨s, hs, hM⟩, -⟩ := hR _ (extend_mem h5 t)
    obtain ⟨K', s', hs', hK'⟩ := h1 t
    exact ⟨M * K', s' ∩ γ'.extend ⁻¹' s, inter_mem hs'
        (h1.continuous.continuousAt.preimage_mem_nhds hs),
      hM.comp (hK'.mono inter_subset_left) fun x hx => hx.2⟩
  · rw [ENNReal.ofReal_mul hK]
    refine le_trans ?_ (mul_le_mul_right h4 _)
    unfold len
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Icc ?_
    filter_upwards [ae_diff h1] with t ht _
    obtain ⟨M, ⟨s, hs, hM⟩, h6⟩ := hR _ (extend_mem h5 t)
    have h7 : ‖deriv (mapOn γ' hc h5).extend t‖ ≤ M * ‖deriv γ'.extend t‖ := by
      by_cases hd : DifferentiableAt ℝ (mapOn γ' hc h5).extend t
      · refine norm_deriv_le_of ht hd ?_
        filter_upwards [h1.continuous.continuousAt.preimage_mem_nhds hs] with r hr
        have := hM.dist_le_mul _ hr _ (mem_of_mem_nhds hs)
        rwa [dist_eq_norm, dist_eq_norm] at this
      · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]; positivity
    rw [mapOn_extend, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hρ' _)]
    rcases le_or_gt 0 (ρ (γ'.extend t)) with h8 | h8
    · rw [← ENNReal.ofReal_mul h8, ← ENNReal.ofReal_mul hK]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ ρ' (R (γ'.extend t)) * (M * ‖deriv γ'.extend t‖) :=
          mul_le_mul_of_nonneg_left h7 (hρ' _)
        _ = (M * ρ' (R (γ'.extend t))) * ‖deriv γ'.extend t‖ := by ring
        _ ≤ (K * ρ (γ'.extend t)) * ‖deriv γ'.extend t‖ := by gcongr
        _ = _ := by ring
    · have h9 : ρ' (R (γ'.extend t)) * ‖deriv (mapOn γ' hc h5).extend t‖ ≤ 0 := by
        calc _ ≤ ρ' (R (γ'.extend t)) * (M * ‖deriv γ'.extend t‖) :=
            mul_le_mul_of_nonneg_left h7 (hρ' _)
          _ = (M * ρ' (R (γ'.extend t))) * ‖deriv γ'.extend t‖ := by ring
          _ ≤ (K * ρ (γ'.extend t)) * ‖deriv γ'.extend t‖ := by gcongr
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hK
              h8.le) (norm_nonneg _)
      rw [ENNReal.ofReal_of_nonpos h9]; exact zero_le

/-- a map given in a chart -/
lemma chart_lip {Ψ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hd : DifferentiableOn ℂ Ψ Ω)
    (hi : InjOn Ψ Ω) {cl : ℂ → ℂ} {b : ℂ} (hb : b ∈ Ω)
    (hcb : cl b ∈ Ω) {N : ℝ≥0} (hcl : ∃ s ∈ 𝓝 b, LipschitzOnWith N cl s) {R : ℂ → ℂ}
        (hR : ∀ᶠ b' in 𝓝 b, R (Ψ b') = Ψ (cl b')) :
    ∃ s ∈ 𝓝 (Ψ b), LipschitzOnWith (2 * ‖deriv Ψ (cl b)‖₊ * (N * (2 * ‖deriv Ψ b‖₊⁻¹))) R s := by
  have h1 := Koebe.deriv_ne_zero_of_injOn hΩ hd hi hb
  have h2 := Koebe.deriv_ne_zero_of_injOn hΩ hd hi hcb
  have hs := (hd.analyticAt (hΩ.mem_nhds hb)).hasStrictDerivAt
  have hs' := (hd.analyticAt (hΩ.mem_nhds hcb)).hasStrictDerivAt
  set g := hs.localInverse Ψ _ b h1
  have hg0 : g (Ψ b) = b := (hs.hasStrictFDerivAt_equiv h1).localInverse_apply_image
  have hg : HasStrictDerivAt g (deriv Ψ b)⁻¹ (Ψ b) := hs.to_localInverse h1
  have hgr : ∀ᶠ z in 𝓝 (Ψ b), Ψ (g z) = z := (hs.hasStrictFDerivAt_equiv
      h1).eventually_right_inverse
  have hgt : Tendsto g (𝓝 (Ψ b)) (𝓝 b) := by have := hg.hasDerivAt.continuousAt.tendsto; rwa [hg0]
      at this
  have hp : 0 < ‖deriv Ψ b‖₊ := nnNorm_pos.2 h1
  have hp' : 0 < ‖deriv Ψ (cl b)‖₊ := nnNorm_pos.2 h2
  obtain ⟨s1, hs1, hL1⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnNorm_lt (2 * ‖deriv Ψ
      b‖₊⁻¹) (by
    have : ‖ContinuousLinearMap.toSpanSingleton ℂ (deriv Ψ b)⁻¹‖₊ = ‖deriv Ψ b‖₊⁻¹ := by
      rw [ContinuousLinearMap.nnNorm_toSpanSingleton, nnNorm_inv]
    rw [this]
    have h3 : 0 < ‖deriv Ψ b‖₊⁻¹ := inv_pos.2 hp
    rw [two_mul]; exact lt_add_of_pos_left _ h3)
  obtain ⟨s2, hs2, hL2⟩ := hs'.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnNorm_lt (2 * ‖deriv Ψ
      (cl b)‖₊) (by
    rw [ContinuousLinearMap.nnNorm_toSpanSingleton, two_mul]; exact lt_add_of_pos_left _ hp')
  obtain ⟨s3, hs3, hL3⟩ := hcl
  have hclc : ContinuousAt cl b := (hL3.continuousOn).continuousAt hs3
  refine ⟨s1 ∩ g ⁻¹' (s3 ∩ cl ⁻¹' s2) ∩ {z | Ψ (g z) = z} ∩ g ⁻¹' {b' | R (Ψ b') = Ψ (cl b')},
    inter_mem (inter_mem (inter_mem hs1 (hgt (inter_mem hs3 (hclc.preimage_mem_nhds hs2)))) hgr)
        (hgt hR), ?_⟩
  have h3 : LipschitzOnWith (2 * ‖deriv Ψ (cl b)‖₊ * (N * (2 * ‖deriv Ψ b‖₊⁻¹))) (Ψ ∘ (cl ∘ g))
      (s1 ∩ g ⁻¹' (s3 ∩ cl ⁻¹' s2) ∩ {z | Ψ (g z) = z} ∩ g ⁻¹' {b' | R (Ψ b') = Ψ (cl b')}) :=
    hL2.comp (hL3.comp (hL1.mono fun z hz => hz.1.1.1) fun z hz => hz.1.1.2.1) fun z hz =>
        hz.1.1.2.2
  have h5 : ∀ z ∈ s1 ∩ g ⁻¹' (s3 ∩ cl ⁻¹' s2) ∩ {z | Ψ (g z) = z} ∩ g ⁻¹' {b' | R (Ψ b') =
      Ψ (cl b')}, R z = (Ψ ∘ (cl ∘ g)) z :=
    fun z hz => by
      have h4 : R (Ψ (g z)) = Ψ (cl (g z)) := hz.2
      rw [show Ψ (g z) = z from hz.1.2] at h4
      exact h4
  intro z hz z' hz'
  rw [h5 z hz, h5 z' hz']
  exact h3 hz hz'

/-- the point of modulus `ρ` on the radius of `b` -/
noncomputable def rad' (ρ : ℝ) (b : ℂ) : ℂ := ((ρ / ‖b‖ : ℝ) : ℂ) * b

lemma norm_rad' {ρ : ℝ} (hρ : 0 ≤ ρ) {b : ℂ} (hb : b ≠ 0) : ‖rad' ρ b‖ = ρ := by
  have := norm_pos_iff.2 hb
  rw [rad', norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; field_simp

lemma rad'_sub {ρ : ℝ} (hρ : 0 ≤ ρ) {b b' : ℂ} (hb : b ≠ 0) (hb' : b' ≠ 0) : ‖rad' ρ b - rad' ρ
    b'‖ ≤ 2 * ρ / ‖b‖ * ‖b - b'‖ := by
  have h1 := norm_pos_iff.2 hb
  have h2 := norm_pos_iff.2 hb'
  have h3 : rad' ρ b - rad' ρ b' = ((ρ / ‖b‖ : ℝ) : ℂ) * (b - b') + ((ρ * (‖b'‖ - ‖b‖)
      / (‖b‖ * ‖b'‖) : ℝ) : ℂ) * b' := by
    have h1' : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    have h2' : (‖b'‖ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    rw [rad', rad']; push_cast; field_simp; ring
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg hρ, abs_of_pos (mul_pos h1 h2)]
  have h4 := abs_norm_sub_norm_le b' b
  rw [norm_sub_rev] at h4
  have h5 : ρ * |‖b'‖ - ‖b‖| / (‖b‖ * ‖b'‖) * ‖b'‖ = ρ / ‖b‖ * |‖b'‖ - ‖b‖| := by field_simp
  rw [h5]
  have h6 : ρ / ‖b‖ * |‖b'‖ - ‖b‖| ≤ ρ / ‖b‖ * ‖b - b'‖ := by gcongr
  calc _ ≤ ρ / ‖b‖ * ‖b - b'‖ + ρ / ‖b‖ * ‖b - b'‖ := by linarith
    _ = _ := by ring

open Classical in
/-- radial retraction to the outside of the disk of radius `ρ` -/
noncomputable def cout (ρ : ℝ) (b : ℂ) : ℂ := if ‖b‖ < ρ then rad' ρ b else b

lemma cout_lip {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {b : ℂ} (hb : b ≠ 0) (hb1 : ‖b‖ ≤ 1) :
    ∃ s ∈ 𝓝 b, LipschitzOnWith (4 / ‖b‖₊) (cout ρ) s := by
  have hp := norm_pos_iff.2 hb
  have key : ∀ b1 b2 : ℂ, ‖b‖ / 2 < ‖b1‖ → ‖b‖ / 2 < ‖b2‖ → ‖b1‖ ≤ ‖b2‖ → ‖cout ρ b1 - cout ρ
      b2‖ ≤ 4 / ‖b‖ * ‖b1 - b2‖ := by
    intro b1 b2 h2 h3 h4
    have h5 : b1 ≠ 0 := norm_pos_iff.1 (by linarith)
    have h6 : b2 ≠ 0 := norm_pos_iff.1 (by linarith)
    have h7 : (4 : ℝ) ≤ 4 / ‖b‖ := by rw [le_div_iff₀ hp]; linarith
    have hn := norm_nonneg (b1 - b2)
    unfold cout
    split_ifs with h8 h9 h9
    · refine (rad'_sub h0 h5 h6).trans ?_
      have : 2 * ρ / ‖b1‖ ≤ 4 / ‖b‖ := by
        rw [div_le_div_iff₀ (norm_pos_iff.2 h5) hp]; nlinarith
      gcongr
    · have h10 : ‖rad' ρ b1 - b1‖ = ρ - ‖b1‖ := by
        have h11 : rad' ρ b1 - b1 = (((ρ - ‖b1‖) / ‖b1‖ : ℝ) : ℂ) * b1 := by
          have : (‖b1‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h5).ne'
          rw [rad']; push_cast; field_simp
        have := norm_pos_iff.2 h5
        rw [h11, norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg (by linarith)
            (norm_nonneg _)),
          div_mul_cancel₀ _ this.ne']
      have h12 := norm_add_le (rad' ρ b1 - b1) (b1 - b2)
      rw [sub_add_sub_cancel, h10] at h12
      have h13 := norm_sub_norm_le b2 b1
      rw [norm_sub_rev] at h13
      nlinarith
    · linarith
    · nlinarith
  refine ⟨{b' | ‖b‖ / 2 < ‖b'‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds (by
      simp only [mem_ofPred_eq]; linarith),
    LipschitzOnWith.of_dist_le_mul fun b1 h2 b2 h3 => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; push_cast
  rcases le_total ‖b1‖ ‖b2‖ with h | h
  · exact key b1 b2 h2 h3 h
  · rw [norm_sub_rev, norm_sub_rev b1]; exact key b2 b1 h3 h2 h

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Cusp MLC.Delay

variable {x y z : ℂ} {U V : Set ℂ} {ρ : ℂ → ℝ}

/-- The closed immediate basins of a cycle, `D_i = B_i(𝔻)`, `i < m`, with coordinates that extend
continuously to the circle. -/
structure Sys (m : ℕ) (B : ℕ → ℂ → ℂ) : Prop where
  pos : 0 < m
  diff : ∀ i < m, DifferentiableOn ℂ (B i) (ball 0 1)
  cont : ∀ i < m, ContinuousOn (B i) (closedBall 0 1)
  inj : ∀ i < m, InjOn (B i) (ball 0 1)
  disj : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (B i '' ball 0 1) (B j '' ball 0 1)

namespace Sys
variable {m : ℕ} {B : ℕ → ℂ → ℂ} (S : Sys m B)
include S

lemma eq_of_eq {i j : ℕ} (hi : i < m) (hj : j < m) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (h : B i a = B j b) : i = j ∧ a = b := by
  have ha' : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  have hb' : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hb
  by_cases hij : i = j
  · subst hij; exact ⟨rfl, S.inj i hi ha' hb' h⟩
  · exact absurd ⟨_, hb', h.symm⟩ (disjoint_left.1 (S.disj i hi j hj hij) (mem_image_of_mem _ ha'))

omit S in
open Classical in
/-- the radial retraction of the basins without their marked points to internal moduli at least
`ρ` -/
noncomputable def R (m : ℕ) (B : ℕ → ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  if h : ∃ p : ℕ × ℂ, p.1 < m ∧ ‖p.2‖ < ρ ∧ B p.1 p.2 = z then B h.choose.1 (rad' ρ h.choose.2)
      else z

lemma R_chart {ρ : ℝ} (hρ : ρ ≤ 1) {i : ℕ} (hi : i < m) {b : ℂ} (hb : ‖b‖ < 1) : R m B ρ (B i b) =
    B i (cout ρ b) := by
  unfold R cout
  split_ifs with h h' h'
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    obtain ⟨h4, h5⟩ := S.eq_of_eq h1 hi (h2.trans_le hρ) hb h3
    rw [h4, h5]
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    obtain ⟨h4, h5⟩ := S.eq_of_eq h1 hi (h2.trans_le hρ) hb h3
    exact absurd (h5 ▸ h2) h'
  · exact absurd ⟨(i, b), hi, h', rfl⟩ h
  · rfl

omit S in
lemma R_out {ρ : ℝ} {z : ℂ} (h : ∀ i < m, ∀ b : ℂ, ‖b‖ < ρ → B i b ≠ z) : R m B ρ z = z := by
  unfold R
  rw [dite_eq_right]
  rintro ⟨p, h1, h2, h3⟩
  exact h _ h1 _ h2 h3

omit S in
/-- the marked points of the cycle -/
def marks (m : ℕ) (B : ℕ → ℂ → ℂ) : Set ℂ := {z | ∃ i < m, z = B i 0}

/-- outside the disks `{|b_i| < ρ}` the distance to the cycle is bounded by the distance to the
marks `E` -/
lemma far {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) {E : Set ℂ} (hEn : E.Nonempty)
    (hE : ∀ e ∈ E, ∃ i < m, ∃ b : ℂ, ‖b‖ ≤ 1 - 2 * η ∧ B i b = e) {z : ℂ} (hz : ∀ i < m, ∀ b : ℂ,
        ‖b‖ < 1 - η → B i b ≠ z)
    (hzE : z ∉ E) (hEf : E.Finite) : ed E z ≤ 5 / η ^ 4 * ed (marks m B) z := by
  have h2 : infDist z (marks m B) ≤ 5 / η ^ 4 * infDist z E := by
    rw [← div_le_iff₀' (by positivity), le_infDist hEn]
    rintro e he
    obtain ⟨i, hi, b, hb, rfl⟩ := hE e he
    rw [div_le_iff₀' (by positivity)]
    have hb1 : ‖b‖ < 1 := by linarith
    have hr0 : 0 < ‖deriv (B i) 0‖ := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball
        (S.diff i hi) (S.inj i hi)
      (mem_ball_self one_pos))
    have h3 := koebe_out (S.diff i hi) (S.inj i hi) (a := b) (r := η) (x := z) h0
        (ball_subset_ball' (by rw [dist_zero_right]; linarith))
      fun b' hb' => hz i hi b' (by
        have := norm_add_le (b' - b) b
        rw [sub_add_cancel] at this
        rw [mem_ball_iff_norm] at hb'; linarith)
    have h4 := Koebe.growth (S.diff i hi) (S.inj i hi) hb1
    have h5 := (Koebe.distortion (S.diff i hi) (S.inj i hi) hb1).2
    have hn := norm_nonneg b
    set r := ‖deriv (B i) 0‖
    set d := ‖deriv (B i) b‖
    have h6 : r * η / 4 ≤ d := by
      refine le_trans ?_ h5
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h7 : (1 + ‖b‖) ^ 3 ≤ 2 ^ 3 := by gcongr; linarith
      calc r * η * (1 + ‖b‖) ^ 3 ≤ r * η * 2 ^ 3 := by gcongr
        _ = r * (2 * η) * 4 := by ring
        _ ≤ r * (1 - ‖b‖) * 4 := by gcongr; linarith
    have h7 : ‖B i b - B i 0‖ ≤ r / (4 * η ^ 2) := by
      refine h4.trans ?_
      have h8 : (2 * η) ^ 2 ≤ (1 - ‖b‖) ^ 2 := by gcongr; linarith
      calc r * ‖b‖ / (1 - ‖b‖) ^ 2 ≤ r * 1 / (2 * η) ^ 2 := by gcongr
        _ = _ := by ring
    have h8 : r / (4 * η ^ 2) ≤ 4 / η ^ 4 * ‖z - B i b‖ := by
      have h9 : η * (r * η / 4) / 4 ≤ ‖z - B i b‖ := le_trans (by gcongr) h3
      calc r / (4 * η ^ 2) = 4 / η ^ 4 * (η * (r * η / 4) / 4) := by field_simp
        _ ≤ _ := by gcongr
    have h9 : infDist z (marks m B) ≤ ‖z - B i 0‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem ⟨i, hi, rfl⟩
    have h10 := norm_add_le (z - B i b) (B i b - B i 0)
    rw [sub_add_sub_cancel] at h10
    rw [dist_eq_norm]
    have h11 : (1 : ℝ) ≤ 1 / η ^ 4 := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ h0.le (by linarith)
    calc _ ≤ ‖z - B i b‖ + 4 / η ^ 4 * ‖z - B i b‖ := by linarith
      _ ≤ 1 / η ^ 4 * ‖z - B i b‖ + 4 / η ^ 4 * ‖z - B i b‖ := by nlinarith [norm_nonneg (z - B i
          b)]
      _ = _ := by ring
  have h3 : 0 < infDist z E := (hEf.isClosed.notMem_iff_infDist_pos hEn).1 hzE
  unfold ed
  rcases (infDist_nonneg (x := z) (s := marks m B)).eq_or_lt with h4 | h4
  · -- the point lies on the cycle: excluded, as `z` is outside the disks
    exfalso
    have hW : (marks m B).Finite := by
      refine ((Finset.range m).finite_toSet.image fun i => B i 0).subset ?_
      rintro _ ⟨i, hi, rfl⟩; exact ⟨i, by simpa using hi, rfl⟩
    have hWn : (marks m B).Nonempty := ⟨_, 0, S.pos, rfl⟩
    obtain ⟨i, hi, h5⟩ := (hW.isClosed.mem_iff_infDist_zero hWn).2 h4.symm
    exact hz i hi 0 (by rw [norm_zero]; linarith) h5.symm
  · rw [inv_le_comm₀ h3 (by positivity), mul_inv, inv_inv, ← div_eq_inv_mul, div_le_iff₀' (by
      positivity)]
    exact h2

/-- **The retraction at `s = -s₀`** (and at the center of `H`), Section 10.5. The marks `E` have
internal moduli at most `1 - 2η`; the
retraction to moduli at least `1 - η` increases the lengths at most by the factor `512/η⁴`. -/
lemma R_local {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) {E : Set ℂ} (hEn : E.Nonempty)
    (hE : ∀ e ∈ E, ∃ i < m, ∃ b : ℂ, ‖b‖ ≤ 1 - 2 * η ∧ B i b = e) (hEf : E.Finite) {z : ℂ}
        (hz : z ∉ marks m B) :
    (∃ M : ℝ≥0, (∃ s ∈ 𝓝 z, LipschitzOnWith M (R m B (1 - η)) s) ∧
      M * ed E (R m B (1 - η) z) ≤ 512 / η ^ 4 * ed (marks m B) z) ∧
    ∀ i < m, ∀ b : ℂ, ‖b‖ < 1 - η → B i b ≠ R m B (1 - η) z := by
  have hρ : 1 - η ≤ 1 := by linarith
  have hEout : ∀ z, (∀ i < m, ∀ b : ℂ, ‖b‖ < 1 - η → B i b ≠ z) → z ∉ E := fun z hz he => by
    obtain ⟨i, hi, b, hb, h2⟩ := hE z he
    exact hz i hi b (by linarith) h2
  have hedW := ed_nonneg (marks m B) z
  have h45 : 5 / η ^ 4 ≤ 160 / η ^ 4 := by gcongr; norm_num
  by_cases hzi : ∃ i < m, ∃ b : ℂ, ‖b‖ < 1 ∧ B i b = z
  · obtain ⟨i, hi, b, hb, rfl⟩ := hzi
    have hb0 : b ≠ 0 := by rintro rfl; exact hz ⟨i, hi, rfl⟩
    have hbp := norm_pos_iff.2 hb0
    have hbB : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hb
    have hc1 : ‖cout (1 - η) b‖ < 1 := by
      unfold cout; split_ifs
      · rw [norm_rad' (by linarith) hb0]; linarith
      · exact hb
    have hcρ : 1 - η ≤ ‖cout (1 - η) b‖ := by
      unfold cout; split_ifs with h
      · rw [norm_rad' (by linarith) hb0]
      · exact not_lt.1 h
    have hcB : cout (1 - η) b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hc1
    have hRz : R m B (1 - η) (B i b) = B i (cout (1 - η) b) := S.R_chart hρ hi hb
    have hout : ∀ j < m, ∀ b' : ℂ, ‖b'‖ < 1 - η → B j b' ≠ R m B (1 - η) (B i b) := by
      intro j hj b' hb' h2
      rw [hRz] at h2
      have := (S.eq_of_eq hj hi (hb'.trans_le hρ) hc1 h2).2
      rw [← this] at hcρ; linarith
    refine ⟨?_, hout⟩
    have hL := chart_lip isOpen_ball (S.diff i hi) (S.inj i hi) hbB hcB (cout_lip (by linarith)
        hρ hb0 hb.le) (R := R m B (1 - η)) (by
      filter_upwards [isOpen_ball.mem_nhds hbB] with b' hb'
      exact S.R_chart hρ hi (mem_ball_zero_iff.1 hb'))
    refine ⟨_, hL, ?_⟩
    have hd := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball (S.diff i hi) (S.inj i hi)
        hbB)
    have hdc := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball (S.diff i hi)
        (S.inj i hi) hcB)
    push_cast
    rcases lt_or_ge ‖b‖ (1 - η) with h2 | h2
    · -- inside
      have hcn : ‖cout (1 - η) b‖ = 1 - η := by unfold cout; rw [ite_eq_left h2, norm_rad' (by
          linarith) hb0]
      set c := cout (1 - η) b
      have h3 : ed E (B i c) ≤ 4 / (η * ‖deriv (B i) c‖) := by
        rw [ed, inv_le_comm₀ ((hEf.isClosed.notMem_iff_infDist_pos hEn).1 (hRz ▸ hEout _ hout))
            (by positivity), inv_div, le_infDist hEn]
        intro e he
        obtain ⟨j, hj, a, ha, h4⟩ := hE e he
        rw [dist_comm, dist_eq_norm]
        refine koebe_out (S.diff i hi) (S.inj i hi) h0 (ball_subset_ball' (by
            rw [dist_zero_right, hcn]; linarith)) fun b' hb' h5 => ?_
        have hb1 : ‖b' - c‖ < η := mem_ball_iff_norm.1 hb'
        have hb2 : ‖b'‖ < 1 := by
          have := norm_add_le (b' - c) c
          rw [sub_add_cancel, hcn] at this; linarith
        have h6 := (S.eq_of_eq hi hj hb2 (by linarith) (h5.trans h4.symm)).2
        have := norm_sub_norm_le c b'
        rw [norm_sub_rev, h6, hcn] at this
        rw [h6] at hb1; linarith
      have h4 := Koebe.growth (S.diff i hi) (S.inj i hi) hb
      have h5 := (Koebe.distortion (S.diff i hi) (S.inj i hi) hb).2
      set r := ‖deriv (B i) 0‖
      have hr0 : 0 < r := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball (S.diff i hi)
          (S.inj i hi) (mem_ball_self one_pos))
      have h6 : r * η / 8 ≤ ‖deriv (B i) b‖ := by
        refine le_trans ?_ h5
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have h7 : (1 + ‖b‖) ^ 3 ≤ 2 ^ 3 := by gcongr; linarith
        calc r * η * (1 + ‖b‖) ^ 3 ≤ r * η * 2 ^ 3 := by gcongr
          _ = r * η * 8 := by ring
          _ ≤ r * (1 - ‖b‖) * 8 := by gcongr; linarith
      have h7 : infDist (B i b) (marks m B) ≤ r * ‖b‖ / η ^ 2 := by
        refine (infDist_le_dist_of_mem (show B i 0 ∈ marks m B from ⟨i, hi, rfl⟩)).trans ?_
        rw [dist_eq_norm]
        refine h4.trans ?_
        have h8 : η ^ 2 ≤ (1 - ‖b‖) ^ 2 := by gcongr; linarith
        gcongr
      have h8 : 0 < infDist (B i b) (marks m B) := by
        have hW : (marks m B).Finite := by
          refine ((Finset.range m).finite_toSet.image fun i => B i 0).subset ?_
          rintro _ ⟨i, hi, rfl⟩; exact ⟨i, by simpa using hi, rfl⟩
        exact (hW.isClosed.notMem_iff_infDist_pos ⟨_, 0, S.pos, rfl⟩).1 hz
      have h9 : η ^ 2 / (r * ‖b‖) ≤ ed (marks m B) (B i b) := by
        rw [ed, le_inv_comm₀ (by positivity) h8, inv_div]; exact h7
      rw [hRz]
      calc 2 * ‖deriv (B i) c‖ * (4 / ‖b‖ * (2 * ‖deriv (B i) b‖⁻¹)) * ed E (B i c)
          ≤ 2 * ‖deriv (B i) c‖ * (4 / ‖b‖ * (2 * (r * η / 8)⁻¹)) * (4 / (η * ‖deriv (B i) c‖)) :=
              by
            have := ed_nonneg E (B i c); gcongr
        _ = 512 / η ^ 4 * (η ^ 2 / (r * ‖b‖)) := by field_simp; ring
        _ ≤ _ := by gcongr
    · -- in the collar
      have hcn : cout (1 - η) b = b := by unfold cout; rw [ite_eq_right (not_lt.2 h2)]
      rw [hRz, hcn]
      have h3 := S.far h0 h1 hEn hE (z := B i b) (fun j hj b' hb' h => by
        have := (S.eq_of_eq hj hi (by linarith) hb h).2
        rw [this] at hb'; linarith) (hEout _ (by rw [hRz, hcn] at hout; exact hout)) hEf
      have h4 : 4 / ‖b‖ ≤ 8 := by rw [div_le_iff₀ hbp]; linarith
      calc 2 * ‖deriv (B i) b‖ * (4 / ‖b‖ * (2 * ‖deriv (B i) b‖⁻¹)) * ed E (B i b)
          = 4 * (4 / ‖b‖) * ed E (B i b) := by field_simp; ring
        _ ≤ 4 * 8 * (5 / η ^ 4 * ed (marks m B) (B i b)) := by gcongr; exact ed_nonneg _ _
        _ = 160 / η ^ 4 * ed (marks m B) (B i b) := by ring
        _ ≤ _ := by gcongr; norm_num
  · push Not at hzi
    have hout : ∀ i < m, ∀ b : ℂ, ‖b‖ < 1 - η → B i b ≠ z := fun i hi b hb => hzi i hi b (by
        linarith)
    rw [R_out hout]
    have hcl : IsClosed (⋃ i ∈ Finset.range m, B i '' closedBall 0 (1 - η)) :=
      isClosed_biUnion_finset fun i hi => ((isCompact_closedBall _ _).image_of_continuousOn
        ((S.cont i (Finset.mem_range.1 hi)).mono (closedBall_subset_closedBall hρ))).isClosed
    refine ⟨⟨1, ⟨_, hcl.isOpen_compl.mem_nhds ?_, ?_⟩, ?_⟩, hout⟩
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      rintro i hi ⟨b, hb, h2⟩
      exact hzi i (Finset.mem_range.1 hi) b (by rw [mem_closedBall_zero_iff] at hb; linarith) h2
    · have h2 : ∀ w ∈ (⋃ i ∈ Finset.range m, B i '' closedBall 0 (1 - η))ᶜ, R m B (1 - η) w = w :=
        fun w hw => by
        refine R_out fun i hi b hb h3 => hw ?_
        simp only [mem_iUnion]
        exact ⟨i, Finset.mem_range.2 hi, b, mem_closedBall_zero_iff.2 hb.le, h3⟩
      intro w hw w' hw'
      rw [h2 w hw, h2 w' hw', ENNReal.coe_one, one_mul]
    · have h2 := S.far h0 h1 hEn hE hout (hEout z hout) hEf
      rw [NNReal.coe_one, one_mul]
      refine h2.trans ?_
      gcongr; norm_num

end Sys

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers

variable {x y z x' : ℂ} {U V : Set ℂ} {ρ : ℂ → ℝ}

/-! ## Algebra of short paths -/

/-- a path in `U`, as a path in the subspace `U` -/
def res (γ : Path x y) (h : ∀ t, γ t ∈ U) : Path (⟨x, γ.source ▸ h 0⟩ : U) ⟨y, γ.target ▸ h 1⟩ :=
  ⟨⟨fun t => ⟨γ t, h t⟩, by fun_prop⟩, by simp, by simp⟩

lemma homIn_of_sub {x y : U} {α β : Path x y} (h : α.Homotopic β) :
    HomIn U (α.map continuous_subtypeVal) (β.map continuous_subtypeVal) := by
  obtain ⟨F⟩ := h
  exact ⟨F.map ⟨_, continuous_subtypeVal⟩, fun p => (F p).property⟩

/-- `(α κ) (κ⁻¹ β) ~ α β` in `U` -/
lemma homIn_insert {α : Path x y} {β : Path y z} {κ : Path y x'} (h₁ : ∀ t, α t ∈ U) (h₂ : ∀ t,
    β t ∈ U) (h₃ : ∀ t, κ t ∈ U) :
    HomIn U (α.trans β) ((α.trans κ).trans (κ.symm.trans β)) := by
  have h : ((res α h₁).trans (res β h₂)).Homotopic (((res α h₁).trans (res κ h₃)).trans ((res κ
      h₃).symm.trans (res β h₂))) := by
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
        (Path.Homotopic.Quotient.mk (res κ h₃)),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have h3 := homIn_of_sub h
  simp only [Path.map_trans] at h3
  exact h3

lemma len_neg (ρ : ℂ → ℝ) (γ : ℝ → ℂ) : len ρ (fun t => γ (1 - t)) 0 1 = len ρ γ 0 1 := by
  unfold len
  have himg : (fun t : ℝ => 1 - t) '' Icc 0 1 = Icc 0 1 := by simp
  conv_rhs => rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc (f' :=
      fun _ => -1)
    (fun t _ => by simpa using ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt) (fun s _ t _ h =>
        by simpa using h)]
  refine lintegral_congr fun t => ?_
  rw [deriv_comp_const_sub, eNorm_neg]; simp

lemma Short.symm {γ : Path x y} {ℓ : ℝ} (h : Short U ρ γ ℓ) : Short U ρ γ.symm ℓ := by
  obtain ⟨δ, h1, ⟨F, hF⟩, h3⟩ := h
  refine ⟨δ.symm, ?_, ⟨F.symm₂, fun p => hF (p.1, σ p.2)⟩, ?_⟩
  · rw [Path.extend_symm]
    exact h1.comp ((contDiff_const.sub contDiff_id : ContDiff ℝ 1 fun t : ℝ => 1 -
        t).locallyLipschitz)
  · rw [Path.extend_symm, len_neg]; exact h3

lemma Short.mem {γ : Path x y} {ℓ : ℝ} (h : Short U ρ γ ℓ) (t : I) : γ t ∈ U := by
  obtain ⟨δ, -, h2, -⟩ := h; exact h2.left t

/-- the image under a holomorphic map -/
lemma Short.image {γ : Path x y} {ℓ : ℝ} {Ω : Set ℂ} (h : Short U ρ γ ℓ) (hΩ : IsOpen Ω)
    (hU : U ⊆ Ω) {Ψ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Ψ Ω) (hV : MapsTo Ψ U V) {ρ' : ℂ → ℝ} (hρ' : ∀ z, 0 ≤ ρ' z)
        (hρ : ∀ b ∈ U, ρ' (Ψ b) * ‖deriv Ψ b‖ ≤ ρ b) :
    Short V ρ' (mapOn γ (hd.continuousOn.mono hU) h.mem) ℓ := by
  obtain ⟨δ, h1, h2, h3⟩ := h
  have h5 : ∀ t, δ t ∈ U := h2.right
  refine ⟨mapOn δ (hd.continuousOn.mono hU) h5, ?_, h2.image (hd.continuousOn.mono hU)
      hV (fun t => rfl) (fun t => rfl), le_trans ?_ h3⟩
  · exact ll_comp (φ := Ψ) h1 fun t => ((hd.analyticAt (hΩ.mem_nhds (hU (extend_mem h5
      t)))).contDiffAt.restrict_scalars ℝ)
  · unfold len
    refine setLIntegral_mono_ae' measurableSet_Icc ?_
    filter_upwards [ae_diff h1] with t ht _
    have h6 := extend_mem h5 t
    have h7 : HasDerivAt (mapOn δ (hd.continuousOn.mono hU) h5).extend (deriv δ.extend t • deriv Ψ
        (δ.extend t)) t :=
      (hd.differentiableAt (hΩ.mem_nhds (hU h6))).hasDerivAt.scomp t ht.hasDerivAt
    rw [mapOn_extend, h7.deriv, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hρ' _),
      ← ENNReal.ofReal_mul ((mul_nonneg (hρ' _) (norm_nonneg _)).trans (hρ _ h6)), norm_smul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = ρ' (Ψ (δ.extend t)) * ‖deriv Ψ (δ.extend t)‖ * ‖deriv δ.extend t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hρ _ h6) (norm_nonneg _)

/-- the initial part of a path can be changed: `α β` against `α' β` -/
lemma homIn_change {α : Path x y} {α' : Path x' y} {β : Path y z} (h₁ : ∀ t, α t ∈ U) (h₂ : ∀ t,
    α' t ∈ U) (h₃ : ∀ t, β t ∈ U) :
    HomIn U (α.trans β) ((α.trans α'.symm).trans (α'.trans β)) := by
  have := homIn_insert (α := α) (β := β) (κ := α'.symm) h₁ h₃ fun t => h₂ _
  rwa [Path.symm_symm] at this

lemma Short.change {α : Path x y} {α' : Path x' y} {β : Path y z} {a b : ℝ} (h : Short U ρ
    (α.trans α'.symm) a) (h' : Short U ρ (α'.trans β) b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : ∀ t, α t ∈ U) (h₂ : ∀ t, α' t ∈ U) (h₃ : ∀ t, β t ∈ U)
        : Short U ρ (α.trans β) (a + b) :=
  (h.trans h' ha hb).congr (homIn_change h₁ h₂ h₃)

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers

variable {x y z x' : ℂ} {U V : Set ℂ} {ρ : ℂ → ℝ}

/-! ## Bounded corrections in a coordinate disk -/

/-- Koebe: if `Ψ` is univalent on `D(b, r)` and its image contains no point of `E`, the length
element `|dz|/dist(z, E)` at the center
is at most `4 |db| / r`. -/
lemma dens {Ψ : ℂ → ℂ} {E : Set ℂ} (hE : E.Nonempty) {b : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ Ψ (ball b r))
    (hi : InjOn Ψ (ball b r)) (hav : ∀ w ∈ ball b r, Ψ w ∉ E) : ed E (Ψ b) * ‖deriv Ψ b‖ ≤ 4 / r
        := by
  have h0 := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi (mem_ball_self hr))
  have h1 : r * ‖deriv Ψ b‖ / 4 ≤ infDist (Ψ b) E := by
    rw [le_infDist hE]
    intro e he
    by_contra! h
    obtain ⟨w, hw, rfl⟩ := Cusp.quarter' hr hd hi (mem_ball.2 (by rwa [dist_comm]))
    exact hav w hw he
  have h2 : 0 < infDist (Ψ b) E := lt_of_lt_of_le (by positivity) h1
  rw [ed, ← div_eq_inv_mul, div_le_div_iff₀ h2 hr]
  linarith

open Classical in
/-- radial projection to the disk of radius `ρ` -/
noncomputable def cin (ρ : ℝ) (b : ℂ) : ℂ := if ρ < ‖b‖ then rad' ρ b else b

lemma cin_eq {ρ : ℝ} (hρ : 0 < ρ) (b : ℂ) : cin ρ b = ((ρ / max ρ ‖b‖ : ℝ) : ℂ) * b := by
  unfold cin rad'
  split_ifs with h
  · rw [max_eq_right h.le]
  · rw [max_eq_left (not_lt.1 h), div_self hρ.ne']; simp

lemma continuous_cin {ρ : ℝ} (hρ : 0 < ρ) : Continuous (cin ρ) := by
  have : cin ρ = fun b => ((ρ / max ρ ‖b‖ : ℝ) : ℂ) * b := funext (cin_eq hρ)
  rw [this]
  have h1 : ∀ b : ℂ, max ρ ‖b‖ ≠ 0 := fun b => (lt_of_lt_of_le hρ (le_max_left _ _)).ne'
  exact (continuous_ofReal.comp (continuous_const.div (continuous_const.max continuous_norm)
      h1)).mul continuous_id

lemma cin_norm {ρ : ℝ} (hρ : 0 < ρ) (b : ℂ) : ‖cin ρ b‖ ≤ ρ := by
  unfold cin
  split_ifs with h
  · rw [norm_rad' hρ.le (norm_pos_iff.1 (hρ.trans h))]
  · exact not_lt.1 h

lemma cin_sub {ρ : ℝ} (hρ : 0 < ρ) {b : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hb : ‖b‖ ≤ ρ + δ)
    : ‖cin ρ b - b‖ ≤ δ := by
  unfold cin
  split_ifs with h
  · have hb0 : 0 < ‖b‖ := hρ.trans h
    have h11 : rad' ρ b - b = (((ρ - ‖b‖) / ‖b‖ : ℝ) : ℂ) * b := by
      have : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
      rw [rad']; push_cast; field_simp
    rw [h11, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hb0, div_mul_cancel₀ _
        hb0.ne', abs_le]
    constructor <;> linarith
  · simpa using hδ

/--
**Bounded correction** (proofs of Lemma 10.6 and of Section 10.5). A path in the closed
coordinate disk that stays at distance `η` from
the marks `P`, has its ends in `|b| ≤ 1 - η`, and consists of `N` arcs of diameter at most `η/64`,
costs at most `16 N`. -/
theorem disk_short {Ψ : ℂ → ℂ} (hc : ContinuousOn Ψ (closedBall 0 1))
    (hd : DifferentiableOn ℂ Ψ (ball 0 1)) (hi : InjOn Ψ (ball 0 1)) {E : Set ℂ}
    (hE : E.Nonempty) {P : Set ℂ}
    (hp : ∀ b ∈ closedBall (0 : ℂ) 1, b ∉ P → Ψ b ∉ E) {a b : ℂ} (κ : Path a b)
    (hκ : ∀ t, κ t ∈ closedBall (0 : ℂ) 1 \ P) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hκη : ∀ t, ∀ p ∈ P, η ≤ ‖κ t - p‖) (ha : ‖a‖ ≤ 1 - η / 2)
    (hb : ‖b‖ ≤ 1 - η / 2) {t : ℕ → ℝ} {N : ℕ} (ht : Monotone t) (h0 : t 0 = 0)
    (h1 : t N = 1)
    (hs :
      ∀ i < N,
        ∀ s ∈ Icc (t i) (t (i + 1)), ‖κ.extend s - κ.extend (t i)‖ ≤ η / 64) :
    Short Eᶜ (ed E) (mapOn κ (hc.mono sdiff_subset) hκ) (16 * N) :=
  by
  set ρ := 1 - η / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  have e1 : cin ρ a = a := by unfold cin; rw [ite_eq_right (not_lt.2 ha)]
  have e2 : cin ρ b = b := by unfold cin; rw [ite_eq_right (not_lt.2 hb)]
  let κ' : Path a b := (κ.map (continuous_cin hρ0)).cast e1.symm e2.symm
  have hκ' : ∀ s : ℝ, κ'.extend s = cin ρ (κ.extend s) := fun s => rfl
  have hκ1 : ∀ t : I, ‖κ t‖ ≤ 1 := fun t => mem_closedBall_zero_iff.1 (hκ t).1
  have hκs : ∀ s : ℝ, ‖κ.extend s‖ ≤ 1 := fun s => hκ1 _
  have hκp : ∀ s : ℝ, ∀ p ∈ P, η ≤ ‖κ.extend s - p‖ := fun s => hκη _
  have hmv : ∀ s : ℝ, ‖κ'.extend s - κ.extend s‖ ≤ η / 2 := fun s => by
    rw [hκ']; exact cin_sub hρ0 (by linarith) (by have := hκs s; linarith)
  have hV : MapsTo Ψ (closedBall 0 1 \ P) Eᶜ := fun w hw => hp w hw.1 hw.2
  have hh : HomIn (closedBall (0 : ℂ) 1 \ P) κ κ' :=
    by
    refine HomIn.of_segment fun s w hw => ⟨?_, ?_⟩
    · refine (convex_closedBall (0 : ℂ) 1).segment_subset (hκ s).1 ?_ hw
      rw [mem_closedBall_zero_iff]; exact (cin_norm hρ0 _).trans (by linarith)
    · intro hwP
      have h2 : ‖w - κ s‖ ≤ ‖κ' s - κ s‖ :=
        by
        obtain ⟨u, v, hu, hv, huv, rfl⟩ := hw
        have : u • κ s + v • κ' s - κ s = v • (κ' s - κ s) := by
          rw [smul_sub, show u = 1 - v by linarith, sub_smul, one_smul]; ring
        rw [this, norm_smul, Real.norm_of_nonneg hv]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have h3 := hκη s w hwP
      have h4 := hmv s
      rw [Path.extend_apply _ s.property, Path.extend_apply _ s.property] at h4
      rw [norm_sub_rev] at h2
      change η ≤ _ at h3
      have h5 : ‖κ' s - κ s‖ ≤ η / 2 := h4
      linarith
        -- the pushed path runs through `N` disks of radius `η/8`
  have hdist :
    ∀ s : ℝ, ∀ w, ‖w - κ'.extend s‖ < η / 4 → w ∈ ball (0 : ℂ) 1 \ P :=
    fun s w hw => by
    constructor
    · rw [mem_ball_zero_iff]
      have h2 := norm_add_le (w - κ'.extend s) (κ'.extend s)
      rw [sub_add_cancel] at h2
      have h3 : ‖κ'.extend s‖ ≤ ρ := cin_norm hρ0 _
      linarith
    · intro hwP
      have h2 := hκp s w hwP
      have h3 := norm_sub_le_norm_sub_add_norm_sub (κ.extend s) (κ'.extend s) w
      have h4 := hmv s
      rw [norm_sub_rev] at h4 hw
      linarith
  have hlip :
    ∀ u v : ℂ, ‖v‖ ≤ 1 → ‖u‖ ≤ 1 → ‖cin ρ u - cin ρ v‖ ≤ 4 * ‖u - v‖ :=
    by
    intro u v hv hu
    have hn := norm_nonneg (u - v)
    have key :
      ∀ u v : ℂ, ‖u‖ ≤ ρ → ρ < ‖v‖ → ‖v‖ ≤ 1 → ‖u - rad' ρ v‖ ≤ 4 * ‖u - v‖ :=
      fun u v h2 h3 h4 =>
      by
      have h5 := cin_sub hρ0 (b := v) (δ := ‖v‖ - ρ) (by linarith) (by linarith)
      unfold cin at h5; rw [ite_eq_left h3] at h5
      have h6 := norm_sub_le_norm_sub_add_norm_sub u v (rad' ρ v)
      have h7 := norm_sub_norm_le v u
      rw [norm_sub_rev] at h5; rw [norm_sub_rev v u] at h7
      linarith [norm_nonneg (u - v)]
    unfold cin
    split_ifs with h2 h3 h3
    · refine
        (rad'_sub hρ0.le (norm_pos_iff.1 (hρ0.trans h2))
              (norm_pos_iff.1 (hρ0.trans h3))).trans
          ?_
      have : 2 * ρ / ‖u‖ ≤ 4 := by rw [div_le_iff₀ (hρ0.trans h2)]; linarith
      gcongr
    · rw [norm_sub_rev, norm_sub_rev u]; exact key v u (not_lt.1 h3) h2 hu
    · exact key u v (not_lt.1 h2) h3 hv
    · linarith
  have hS :
    Short (ball (0 : ℂ) 1 \ P) (fun b => ed E (Ψ b) * ‖deriv Ψ b‖) κ'
      (2 * 8 * N) :=
    by
    -- the density is only used on the balls
    refine
      short_of_balls κ' ht h0 h1 (c := fun i => κ'.extend (t i)) (r := fun _ =>
        η / 8) (by norm_num) (fun i _ w hw => ?_) (fun i _ w hw => ?_)
        fun i hi' s hs' => ?_
    · exact hdist (t i) w (by rw [mem_ball_iff_norm] at hw; linarith)
    · have hsub : ball w (η / 8) ⊆ ball (0 : ℂ) 1 \ P := fun v hv =>
        hdist (t i) v
          (by
            rw [mem_ball_iff_norm] at hw hv
            have := norm_sub_le_norm_sub_add_norm_sub v w (κ'.extend (t i))
            linarith)
      refine
        (dens hE (by linarith) (hd.mono fun v hv => (hsub hv).1)
              (hi.mono fun v hv => (hsub hv).1) fun v hv =>
              hV ⟨ball_subset_closedBall (hsub hv).1, (hsub hv).2⟩).trans
          ?_
      gcongr; norm_num
    · rw [mem_ball_iff_norm, hκ', hκ']
      refine (hlip _ _ (hκs _) (hκs _)).trans_lt ?_
      have := hs i hi' s hs'
      linarith
  have h9 :=
    hS.image (V := Eᶜ) (ρ' := ed E) isOpen_ball sdiff_subset hd
      (fun w hw => hV ⟨ball_subset_closedBall hw.1, hw.2⟩) (ed_nonneg E)
      fun b _ => le_rfl
  have h10 :
    HomIn Eᶜ (mapOn κ (hc.mono sdiff_subset) hκ)
      (mapOn κ' (hd.continuousOn.mono sdiff_subset) hS.mem) :=
    hh.image (hc.mono sdiff_subset) hV (fun t => rfl) fun t => rfl
  exact (h9.congr h10).mono (by linarith)

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers

variable {x y z x' y' : ℂ} {U V : Set ℂ} {ρ : ℂ → ℝ}

/-! ## Lemma 10.6: the geometric core -/

lemma short_of_eq {γ : Path x y} {γ' : Path x' y'} {ℓ : ℝ} (h : ∀ t, γ t = γ' t) (hs : Short U ρ γ
    ℓ) : Short U ρ γ' ℓ :=
  (cls_iff (g := fun t => γ' t) γ' fun _ => rfl).1 ((cls_iff (g := fun t => γ' t) γ h).2 hs)

lemma symm_ap (γ : Path x y) (s : I) : γ.symm s = γ (σ s) := rfl

lemma clip_sub (s s' : ℝ) : |max 0 (min 1 s) - max 0 (min 1 s')| ≤ |s - s'| := by
  rw [max_def, max_def, min_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (s - s') <;> linarith

/-- the partition `i/N` -/
noncomputable def unif (N : ℕ) (i : ℕ) : ℝ := min 1 (i / N)

lemma unif_mono (N : ℕ) : Monotone (unif N) := fun i j h => by
  unfold unif; gcongr

lemma unif_zero (N : ℕ) : unif N 0 = 0 := by simp [unif]

lemma unif_self {N : ℕ} (hN : 0 < N) : unif N N = 1 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [unif, this]

lemma unif_diff {N : ℕ} (hN : 0 < N) (i : ℕ) {s : ℝ} (hs : s ∈ Icc (unif N i) (unif N (i + 1)))
    : |s - unif N i| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_of_nonneg (by linarith [hs.1])]
  have h1 := hs.2
  have h2 : unif N (i + 1) ≤ unif N i + 1 / N := by
    unfold unif
    rw [min_add]
    refine le_min ((min_le_left _ _).trans (by have : 0 ≤ 1 / (N : ℝ) := by positivity
                                               linarith)) ((min_le_right _ _).trans (le_of_eq ?_))
    push_cast; ring
  linarith

/-- modulus of continuity of a concatenation -/
lemma trans_mod (γ : Path x y) (γ' : Path y z) {δ ω : ℝ} (h : ∀ s s' : ℝ, |s - s'| ≤ 2 * δ →
    ‖γ.extend s - γ.extend s'‖ ≤ ω)
    (h' : ∀ s s' : ℝ, |s - s'| ≤ 2 * δ → ‖γ'.extend s - γ'.extend s'‖ ≤ ω) (s s' : ℝ)
        (hs : |s - s'| ≤ δ) :
    ‖(γ.trans γ').extend s - (γ.trans γ').extend s'‖ ≤ 2 * ω := by
  have h1 : (γ.trans γ').extend = fun t => γ.extend (2 * t) + γ'.extend (2 * t - 1) - y := by
    funext t
    rw [extend_trans]
    split_ifs with h
    · rw [Path.extend_of_le_zero γ' (by linarith)]; ring
    · rw [Path.extend_of_one_le γ (by linarith)]; ring
  have e : ∀ a : ℝ, |2 * s - a - (2 * s' - a)| ≤ 2 * δ := fun a => by
    rw [show 2 * s - a - (2 * s' - a) = 2 * (s - s') by ring, abs_mul, abs_two]; linarith
  have h2 := h (2 * s) (2 * s') (by simpa using e 0)
  have h3 := h' (2 * s - 1) (2 * s' - 1) (e 1)
  rw [h1]
  calc _ = ‖(γ.extend (2 * s) - γ.extend (2 * s')) + (γ'.extend (2 * s - 1) - γ'.extend (2 * s' -
      1))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- `Ψ` is a conformal map of the disk onto a Jordan domain, extended to the closed disk -/
structure JordanChart (Ψ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Ψ (closedBall 0 1)
  inj : InjOn Ψ (closedBall 0 1)
  diff : DifferentiableOn ℂ Ψ (ball 0 1)

lemma JordanChart.inj' {Ψ : ℂ → ℂ} (h : JordanChart Ψ) : InjOn Ψ (ball 0 1) := h.inj.mono
    ball_subset_closedBall

/-- **PROVED** (`Mori.qcDisk`; Mori's theorem: normalized `K`-quasiconformal maps of the disk are
uniformly Hölder continuous,
[Lehto-Virtanen, Theorem II.3.2]; [Ahlfors, Lectures, Section III.C]; conformal invariance of the
dilatation; and compactness for the
normalization with points of modulus at most `1/3` instead of `0`). This is the "compact family"
in the proof of Lemma 10.6. -/
def QcDisk : Prop := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℂ ≃ₜ ℂ, Qc 3 h → ∀ Ψ Ψ' : ℂ → ℂ,
    JordanChart Ψ → JordanChart Ψ' →
  h '' (Ψ '' closedBall 0 1) = Ψ' '' closedBall 0 1 → ∀ p p' : ℂ, ‖p‖ ≤ 1 / 3 → ‖p'‖ ≤ 1 / 3 → h
      (Ψ p) = Ψ' p' →
    ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1, ∀ a' ∈ closedBall (0 : ℂ) 1,
        ∀ b' ∈ closedBall (0 : ℂ) 1,
      h (Ψ a) = Ψ' a' → h (Ψ b) = Ψ' b' → ‖a - b‖ ≤ δ → ‖a' - b'‖ ≤ ε

/-- the radius of argument `u` from modulus `q` to modulus `1` -/
noncomputable def rd (q : ℝ) (u : ℂ) (t : ℝ) : ℂ := ((q + (1 - q) * t : ℝ) : ℂ) * u

lemma rd_zero (q : ℝ) (u : ℂ) : rd q u 0 = q * u := by simp [rd]
lemma rd_one (q : ℝ) (u : ℂ) : rd q u 1 = u := by simp [rd]

lemma rd_norm {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Icc
    (0 : ℝ) 1) : q ≤ ‖rd q u t‖ ∧ ‖rd q u t‖ ≤ 1 := by
  have h1 : 0 ≤ (1 - q) * t := mul_nonneg (by linarith) ht.1
  rw [rd, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  exact ⟨by linarith, by nlinarith [ht.2]⟩

lemma rd_mem {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) (t : I) : rd q u t ∈
    closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (rd_norm hq hq1 hu t.property).2

lemma rd_sub {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) (s s' : ℝ)
    : ‖rd q u s - rd q u s'‖ ≤ |s - s'| := by
  have : rd q u s - rd q u s' = (((1 - q) * (s - s') : ℝ) : ℂ) * u :=
      by simp only [rd]; push_cast; ring
  rw [this, norm_mul, hu, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by
      linarith : 0 ≤ 1 - q)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- the image of a radius in the closed chart -/
noncomputable def JordanChart.rad {Ψ : ℂ → ℂ} (h : JordanChart Ψ) {q : ℝ} (hq : 0 ≤ q)
    (hq1 : q ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) :
    Path (Ψ (q * u)) (Ψ u) :=
  ⟨⟨fun t => Ψ (rd q u t), h.cont.comp_continuous (by unfold rd; fun_prop) (rd_mem hq hq1 hu)⟩,
      by simp [rd_zero], by simp [rd_one]⟩

/-- **Lemma 10.6, geometric core.** `h` has dilatation at most `3` and takes the closed chart `Ψ'`
to the closed chart `Ψ''`, the marks `E` to
`h(E)`, the only mark `Ψ'(p')` in the first chart to `Ψ''(p'')`, `|p'|, |p''| ≤ 1/3`, and the
landing point to the landing point. -/
theorem core_10_6 (hQ : QSmall) (hD : QcDisk) : ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℂ ≃ₜ ℂ, Qc 3 h → ∀ (Ψ Ψ' :
    ℂ → ℂ) (hΨ : JordanChart Ψ)
    (hΨ' : JordanChart Ψ'), h '' (Ψ '' ball 0 1) = Ψ' '' ball 0 1 → h '' (Ψ '' closedBall 0 1) =
        Ψ' '' closedBall 0 1 →
    ∀ p p' : ℂ, ‖p‖ ≤ 1 / 3 → ‖p'‖ ≤ 1 / 3 → h (Ψ p) = Ψ' p' → ∀ E : Set ℂ, E.Finite → Ψ p ∈ E →
    (∀ b ∈ closedBall (0 : ℂ) 1, b ≠ p → Ψ b ∉ E) → ∀ (u u' : ℂ) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1),
        h (Ψ u) = Ψ' u' →
    ∀ (y : ℂ) (R : Path (Ψ u) y) (R' : Path (Ψ' u') (h y)), (∀ t, R' t = h (R t)) → (∀ t, R t ∉ E)
        → ∀ ℓ : ℝ, 0 ≤ ℓ →
      Short Eᶜ (ed E) ((hΨ.rad (q := 1 / 2) (by norm_num) (by norm_num) hu).trans R) ℓ →
        Short (h '' E)ᶜ (ed (h '' E)) ((hΨ'.rad (q := 1 / 2) (by norm_num) (by norm_num)
            hu').trans R') (C * (1 + ℓ)) := by
  obtain ⟨C, hC, h105⟩ := lemma_10_5_a hQ
  obtain ⟨δ₀, hδ₀, hm0⟩ := hD (1 / 7) (by norm_num)
  set η := min δ₀ (1 / 6) with hη
  have hη0 : 0 < η := by positivity
  have hη6 : η ≤ 1 / 6 := min_le_right _ _
  have hηδ : η ≤ δ₀ := min_le_left _ _
  obtain ⟨δ₁, hδ₁, hm1⟩ := hD (η / 128) (by positivity)
  set δ := min δ₁ (η / 128) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN' : 0 < N := by exact_mod_cast hN0
  have hNδ : 2 * (1 / (N : ℝ)) ≤ δ := by rw [div_lt_iff₀ hδ0] at hN; rw
          [mul_one_div, div_le_iff₀ hN0]; linarith
  refine ⟨16 * N + C, by linarith, ?_⟩
  intro h hh Ψ Ψ' hΨ hΨ' hb hcb p p' hp hp' hpp E hEf hpE hE u u' hu hu' huu y R R' hR hRE ℓ hℓ hS
  have hE'n : (h '' E).Nonempty := ⟨_, mem_image_of_mem h hpE⟩
  have hp1 : p ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
  have hp1' : p' ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
  -- the map `g` in the charts
  have hg : ∀ b, ∃ b', b ∈ closedBall (0 : ℂ) 1 → b' ∈ closedBall (0 : ℂ) 1 ∧ h (Ψ b) = Ψ' b' :=
      fun b => by
    by_cases hb1 : b ∈ closedBall (0 : ℂ) 1
    · have : h (Ψ b) ∈ Ψ' '' closedBall 0 1 := hcb ▸ mem_image_of_mem h (mem_image_of_mem Ψ hb1)
      obtain ⟨b', h1, h2⟩ := this
      exact ⟨b', fun _ => ⟨h1, h2.symm⟩⟩
    · exact ⟨0, fun h => absurd h hb1⟩
  choose g hg using hg
  have hgm := fun b hb => (hg b hb).1
  have hge := fun b hb => (hg b hb).2
  have hu1 : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hu.le
  have hgu : g u = u' := hΨ'.inj (hgm u hu1) (mem_closedBall_zero_iff.2 hu'.le) (by rw [← hge u
      hu1, huu])
  have hmod : ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1, ‖a - b‖ ≤ δ₁ → ‖g a - g b‖ ≤
      η / 128 := fun a ha b hb' =>
    hm1 h hh Ψ Ψ' hΨ hΨ' hcb p p' hp hp' hpp a ha b hb' _ (hgm a ha) _ (hgm b hb') (hge a ha)
        (hge b hb')
  have hcb' : h.symm '' (Ψ' '' closedBall 0 1) = Ψ '' closedBall 0 1 :=
      by rw [← hcb, ← image_comp]; simp
  have hinv : ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1, ∀ a' ∈ closedBall (0 : ℂ) 1,
      ∀ b' ∈ closedBall (0 : ℂ) 1,
      h (Ψ a) = Ψ' a' → h (Ψ b) = Ψ' b' → ‖a' - b'‖ ≤ δ₀ → ‖a - b‖ ≤ 1 / 7 := fun a ha b hb' a'
          ha' b'' hb'' h1 h2 h3 =>
    hm0 h.symm hh.symm Ψ' Ψ hΨ' hΨ hcb' p' p hp' hp (by rw [← hpp]; simp) a' ha' b'' hb'' a ha b
        hb' (by rw [← h1]; simp)
      (by rw [← h2]; simp) h3
  have hgc : ContinuousOn g (closedBall 0 1) := by
    refine Metric.continuousOn_iff.2 fun b hb' ε hε => ?_
    obtain ⟨δ', hδ', h1⟩ := hD (ε / 2) (by positivity)
    refine ⟨δ', hδ', fun a ha hab => ?_⟩
    rw [dist_eq_norm] at hab ⊢
    have := h1 h hh Ψ Ψ' hΨ hΨ' hcb p p' hp hp' hpp a ha b hb' _ (hgm a ha) _ (hgm b hb')
        (hge a ha) (hge b hb') hab.le
    linarith
  have hq0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  -- the correction in the second chart
  let κ₁ : Path (((1 / 2 : ℝ) : ℂ) * u') u' := ⟨⟨fun t => rd (1 / 2) u' t,
      by unfold rd; fun_prop⟩, by simp [rd_zero], by simp [rd_one]⟩
  let κ₂ : Path (g (((1 / 2 : ℝ) : ℂ) * u)) u' := ⟨⟨fun t => g (rd (1 / 2) u t),
    hgc.comp_continuous (by unfold rd; fun_prop) (rd_mem hq0 hq1 hu)⟩, by simp [rd_zero],
        by simp [rd_one, hgu]⟩
  have hκ₁ : ∀ t : I, κ₁ t = rd (1 / 2) u' t := fun t => rfl
  have hκ₂ : ∀ t : I, κ₂ t = g (rd (1 / 2) u t) := fun t => rfl
  have hfar : ∀ q ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖q‖ → η ≤ ‖g q - p'‖ := fun q hq hq2 => by
    by_contra! hcon
    have h1 := hinv q hq p hp1 _ (hgm q hq) _ hp1' (hge q hq) hpp (hcon.le.trans hηδ)
    have h2 := norm_sub_norm_le q p
    linarith
  have hκm : ∀ t, η ≤ ‖(κ₁.trans κ₂.symm) t - p'‖ ∧ (κ₁.trans κ₂.symm) t ∈ closedBall (0 : ℂ) 1 :=
      fun t => by
    rw [Path.trans_apply]
    split_ifs with h1
    · rw [hκ₁]
      refine ⟨?_, rd_mem hq0 hq1 hu' _⟩
      have h2 := (rd_norm hq0 hq1 hu' (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff two_pos).2
          ⟨t.property.1, h1⟩⟩ : I).property).1
      have h3 := norm_sub_norm_le (rd (1 / 2) u' (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff
          two_pos).2 ⟨t.property.1, h1⟩⟩ : I)) p'
      linarith
    · rw [symm_ap, hκ₂]
      exact ⟨hfar _ (rd_mem hq0 hq1 hu _) (rd_norm hq0 hq1 hu (σ _).property).1,
          hgm _ (rd_mem hq0 hq1 hu
          _)⟩
  have hκm' : ∀ t, (κ₁.trans κ₂.symm) t ∈ closedBall (0 : ℂ) 1 \ {p'} := fun t => ⟨(hκm t).2,
      fun h1 => by
    have h2 := (hκm t).1
    rw [mem_singleton_iff.1 h1, sub_self, norm_zero] at h2; linarith⟩
  have hhalf : ((1 / 2 : ℝ) : ℂ) * u ∈ closedBall (0 : ℂ) 1 := by
    have := rd_mem hq0 hq1 hu 0; rwa [Icc.coe_zero, rd_zero] at this
  have hend : ‖g (((1 / 2 : ℝ) : ℂ) * u)‖ ≤ 1 - η / 2 := by
    by_contra! hcon
    set q := g (((1 / 2 : ℝ) : ℂ) * u) with hq
    have hq2 : 0 < ‖q‖ := by linarith
    have hqm : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.1 (hgm _ hhalf)
    -- the point of the circle on the radius of `q`
    have hv1 : ‖rad' 1 q‖ = 1 := norm_rad' zero_le_one (norm_pos_iff.1 hq2)
    have hv2 : ‖q - rad' 1 q‖ ≤ δ₀ := by
      have h1 : q - rad' 1 q = (((‖q‖ - 1) / ‖q‖ : ℝ) : ℂ) * q := by
        have : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast hq2.ne'
        rw [rad']; push_cast; field_simp
      rw [h1, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hq2, div_mul_cancel₀ _
          hq2.ne', abs_of_nonpos (by linarith)]
      linarith
    have hv3 : rad' 1 q ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hv1.le
    have h2 : Ψ' (rad' 1 q) ∈ h '' (Ψ '' closedBall 0 1) :=
      by rw [hcb]; exact mem_image_of_mem _ hv3
    obtain ⟨_, ⟨v, hv, rfl⟩, h3⟩ := h2
    have hvn : 1 ≤ ‖v‖ := by
      by_contra! h4
      have h5 : Ψ' (rad' 1 q) ∈ Ψ' '' ball 0 1 := by
        rw [← hb, ← h3]; exact mem_image_of_mem h (mem_image_of_mem Ψ (mem_ball_zero_iff.2 h4))
      obtain ⟨v', hv', h6⟩ := h5
      rw [hΨ'.inj (ball_subset_closedBall hv') hv3 h6, mem_ball_zero_iff, hv1] at hv'
      exact lt_irrefl _ hv'
    have h7 := hinv _ hhalf v hv _ (hgm _ hhalf) _ hv3 (hge _ hhalf) h3 hv2
    have h8 := norm_sub_norm_le v (((1 / 2 : ℝ) : ℂ) * u)
    rw [norm_mul, hu, norm_real, norm_sub_rev] at h8
    norm_num at h8
    norm_num at h7
    linarith
  have hproj : ∀ s : ℝ, ∃ t : I, (∀ (a b : ℂ) (γ : Path a b), γ.extend s = γ t) ∧ (t : ℝ) =
      max 0 (min 1 s) := fun s =>
    ⟨projIcc 0 1 zero_le_one s, fun a b γ => rfl, rfl⟩
  have hprojd := clip_sub
  have hmod' := trans_mod κ₁ κ₂.symm (δ := 1 / N) (ω := η / 128) (fun s s' hs => by
      obtain ⟨t, h1, h2⟩ := hproj s
      obtain ⟨t', h1', h2'⟩ := hproj s'
      rw [h1, h1', hκ₁, hκ₁]
      refine (rd_sub hq0 hq1 hu' _ _).trans ?_
      rw [h2, h2']
      exact (hprojd s s').trans (hs.trans (hNδ.trans (min_le_right _ _)))) (fun s s' hs => by
      rw [Path.extend_symm_apply, Path.extend_symm_apply]
      obtain ⟨t, h1, h2⟩ := hproj (1 - s)
      obtain ⟨t', h1', h2'⟩ := hproj (1 - s')
      rw [h1, h1', hκ₂, hκ₂]
      refine hmod _ (rd_mem hq0 hq1 hu _) _ (rd_mem hq0 hq1 hu _) ((rd_sub hq0 hq1 hu _ _).trans ?_)
      rw [h2, h2']
      refine (hprojd _ _).trans (le_trans (le_of_eq ?_) (hs.trans (hNδ.trans (min_le_left _ _))))
      rw [show 1 - s - (1 - s') = -(s - s') by ring, abs_neg])
  have hEE : ∀ b ∈ closedBall (0 : ℂ) 1, b ≠ p' → Ψ' b ∉ h '' E := by
    rintro b hb' hbp ⟨e, he, h1⟩
    have h2 : h e ∈ h '' (Ψ '' closedBall 0 1) := by rw [hcb, h1]; exact mem_image_of_mem _ hb'
    obtain ⟨_, ⟨q, hq, rfl⟩, h3⟩ := h2
    have h4 := h.injective h3
    by_cases hqp : q = p
    · subst hqp
      exact hbp (hΨ'.inj hb' hp1' (by rw [← h1, ← h3, hpp]))
    · exact hE q hq hqp (h4 ▸ he)
  have key := disk_short hΨ'.cont hΨ'.diff hΨ'.inj' hE'n (P := {p'}) hEE (κ₁.trans κ₂.symm)
      hκm' hη0 (by linarith)
    (by rintro t _ rfl; exact (hκm t).1)
    (by rw [norm_mul, hu', norm_real]; norm_num; linarith) hend (unif_mono N) (unif_zero N)
        (unif_self hN') fun i _ s hs => by
      have := hmod' s (unif N i) (unif_diff hN' i hs); linarith
  -- the image of the first path
  let α : Path (h (Ψ (((1 / 2 : ℝ) : ℂ) * u))) (Ψ' u') := ((hΨ.rad hq0 hq1 hu).map
      h.continuous).cast rfl huu.symm
  have hα : ∀ t, α t = h (Ψ (rd (1 / 2) u t)) := fun t => rfl
  have key2 : Short (h '' E)ᶜ (ed (h '' E)) ((hΨ'.rad hq0 hq1 hu').trans α.symm) (16 * N) := by
    refine short_of_eq (fun t => ?_) key
    change Ψ' ((κ₁.trans κ₂.symm) t) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h1
    · rfl
    · rw [symm_ap, symm_ap, hκ₂, hα, hge _ (rd_mem hq0 hq1 hu _)]
  have hmap : ∀ t, ((hΨ.rad hq0 hq1 hu).trans R).map h.continuous t = α.trans R' t := fun t => by
    rw [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · rw [hR]
  have hmaps : MapsTo h Eᶜ (h '' E)ᶜ := fun w hw hw' => hw (h.injective.mem_set_image.1 hw')
  have key3 : Short (h '' E)ᶜ (ed (h '' E)) (α.trans R') (C * (1 + ℓ)) := by
    obtain ⟨ϖ, h1, h2, h3⟩ := hS
    refine short_of_eq hmap ((h105 h hh E hEf ⟨_, hpE⟩ _ _ ϖ h1 h2.right ℓ hℓ h3).congr ?_)
    exact h2.image h.continuous.continuousOn hmaps (fun t => rfl) fun t => rfl
  have hav1 : ∀ t : I, Ψ (rd (1 / 2) u t) ∉ E := fun t => hE _ (rd_mem hq0 hq1 hu t) fun h1 => by
    have := (rd_norm hq0 hq1 hu t.property).1; rw [h1] at this; linarith
  refine (key2.change key3 (by positivity) (by positivity) (fun t => ?_) (fun t => hmaps (hav1 t))
      fun t => ?_).mono ?_
  · refine hEE _ (rd_mem hq0 hq1 hu' t) fun h1 => ?_
    have := (rd_norm hq0 hq1 hu' t.property).1; rw [h1] at this; linarith
  · rw [hR]; exact hmaps (hRE t)
  · nlinarith

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The Böttcher coordinate at infinity and Lemma 10.6 -/

/-- **PROVED where used** (`Btt.ext`): facts on the Böttcher coordinate at `∞` ([Mil90, 6.7, 17.3
and Section 18]; Douady-Hubbard), as in `Delay.BoettcherMotion`: `Y w c`
is the point of `f_c` with Böttcher coordinate `w`; it is defined for `1 < |w|`, `G_c(0) < log
|w|`. These properties
determine `Y` there. -/
structure Ext (Y : ℂ → ℂ → ℂ) : Prop where
  diff : ∀ w c : ℂ, 1 < ‖w‖ → Gr c 0 < Real.log ‖w‖ → DifferentiableAt ℂ (Y w) c
  diffw : ∀ w c : ℂ, 1 < ‖w‖ → Gr c 0 < Real.log ‖w‖ → DifferentiableAt ℂ (fun w => Y w c) w
  gr : ∀ w c : ℂ, 1 < ‖w‖ → Gr c 0 < Real.log ‖w‖ → Gr c (Y w c) = Real.log ‖w‖
  dyn : ∀ w c : ℂ, 1 < ‖w‖ → Gr c 0 < Real.log ‖w‖ → f c (Y w c) = Y (w ^ 2) c
  inj : ∀ w w' c : ℂ, 1 < ‖w‖ → Gr c 0 < Real.log ‖w‖ → 1 < ‖w'‖ → Gr c 0 < Real.log ‖w'‖ → Y w c
      = Y w' c → w = w'
  surj : ∀ c z : ℂ, Gr c 0 < Gr c z → ∃ w : ℂ, 1 < ‖w‖ ∧ Y w c = z
  norm : ∀ c : ℂ, Tendsto (fun w => Y w c / w) (Bornology.cobounded ℂ) (𝓝 1)
  cont : ContinuousOn (fun q : ℂ × ℂ => Y q.1 q.2) {q | 1 < ‖q.1‖ ∧ Gr q.2 0 < Real.log ‖q.1‖}

/-- holomorphic motions given by an indexed family -/
theorem motion_idx (hM : MotionExt) {J : Type} [Nonempty J] (P : J → ℂ → ℂ) {μ₀ : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hd : ∀ o, DifferentiableOn ℂ (P o) (ball μ₀ R)) (hi : ∀ μ ∈ ball μ₀ R, Function.Injective fun
        o => P o μ) :
    ∃ H : ℂ → ℂ ≃ₜ ℂ, (∀ o, ∀ μ ∈ ball μ₀ R, H μ (P o μ₀) = P o μ) ∧ ∀ μ : ℂ, ‖μ - μ₀‖ ≤ R / 2 →
        Qc 3 (H μ) := by
  have hinv : ∀ o, Function.invFun (fun o => P o μ₀) (P o μ₀) = o := Function.leftInverse_invFun
      (hi μ₀ (mem_ball_self hR))
  obtain ⟨H, hH, -, -, -, hHq⟩ := hM (range fun o => P o μ₀) μ₀ R (fun μ a => P (Function.invFun
      (fun o => P o μ₀) a) μ) hR
    (by rintro _ ⟨o, rfl⟩; simp only [hinv]; exact hd o)
    (by rintro μ hμ _ ⟨o, rfl⟩ _ ⟨o', rfl⟩ h; simp only [hinv] at h; rw [hi μ hμ h])
    (by rintro _ ⟨o, rfl⟩; simp only [hinv])
  exact ⟨H, fun o μ hμ => by rw [hH _ ⟨o, rfl⟩ μ hμ]; simp only [hinv], hHq⟩

/-- the interior of the filled Julia set -/
noncomputable def intK (c : ℂ) : Set ℂ := interior {z | Gr c z = 0}

/-- **The situation of Lemma 10.6 at one parameter** `c`: `Ψ` is the closed chart of the immediate
basin of `0`, `E` the set of marks, of which
exactly one, `Ψ(p)`, lies in the basin, with `|p| ≤ 1/3`; `Ψ(u)` is the landing point of the
external ray and `R` runs along this ray from `Ψ(u)` to
its point `y`; `w t` is the Böttcher coordinate of `R t`. -/
structure Lay (Y : ℂ → ℂ → ℂ) (c : ℂ) (E : Set ℂ) (w : I → ℂ) (Ψ : ℂ → ℂ) (p u y : ℂ)
    (R : Path (Ψ u) y) : Prop where
  chart : JordanChart Ψ
  img : Ψ '' ball 0 1 = basin c 0
  hp : ‖p‖ ≤ 1 / 3
  pE : Ψ p ∈ E
  fin : E.Finite
  int : E ⊆ intK c
  only : ∀ e ∈ E, e ∈ basin c 0 → e = Ψ p
  hu : ‖u‖ = 1
  ray : ∀ t : I, 0 < t → R t = Y (w t) c

/-- the class of `β_c` has a representative of `E`-length at most `ℓ` -/
def Lay.S {Y : ℂ → ℂ → ℂ} {c : ℂ} {E : Set ℂ} {w : I → ℂ} {Ψ : ℂ → ℂ} {p u y : ℂ} {R : Path (Ψ u)
    y} (L : Lay Y c E w Ψ p u y R) (ℓ : ℝ) : Prop :=
  Short Eᶜ (ed E) ((L.chart.rad (q := 1 / 2) (by norm_num) (by norm_num) L.hu).trans R) ℓ

namespace Lay
variable {Y : ℂ → ℂ → ℂ} {c : ℂ} {E : Set ℂ} {w : I → ℂ} {Ψ : ℂ → ℂ} {p u y : ℂ} {R : Path (Ψ u) y}

lemma closed_img (L : Lay Y c E w Ψ p u y R) : Ψ '' closedBall 0 1 = closure (Ψ '' ball 0 1) := by
  refine Subset.antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image_of_continuousOn L.chart.cont).isClosed)
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact ContinuousOn.image_closure (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact L.chart.cont)

/-- the interior of the filled Julia set meets the closed basin only in the basin -/
lemma mem_ball_of (L : Lay Y c E w Ψ p u y R) {b : ℂ} (hb : b ∈ closedBall (0 : ℂ) 1)
    (h : Ψ b ∈ intK c) : b ∈ ball (0 : ℂ) 1 := by
  have h0 : basin c 0 = connectedComponentIn (intK c) (Ψ p) := by
    have hpb : Ψ p ∈ basin c 0 := by
      rw [← L.img]; exact mem_image_of_mem _ (mem_ball_zero_iff.2 (by linarith [L.hp]))
    exact connectedComponentIn_eq hpb
  have hpb : p ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith [L.hp])
  have h1 : IsPreconnected (insert (Ψ b) (Ψ '' ball 0 1)) := by
    refine IsPreconnected.subset_closure (s := Ψ '' ball 0 1) ?_ (subset_insert _ _)
        (insert_subset ?_ subset_closure)
    · exact ((convex_ball (0 : ℂ) 1).isPreconnected).image _ L.chart.diff.continuousOn
    · rw [← L.closed_img]; exact mem_image_of_mem _ hb
  have h2 : insert (Ψ b) (Ψ '' ball 0 1) ⊆ connectedComponentIn (intK c) (Ψ p) :=
    h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_image_of_mem _ hpb))
      (insert_subset h (by rw [L.img, h0]; exact connectedComponentIn_subset _ _))
  have h3 := h2 (mem_insert _ _)
  rw [← h0, ← L.img] at h3
  obtain ⟨b', hb', h4⟩ := h3
  rwa [← L.chart.inj (ball_subset_closedBall hb') hb h4]

lemma marks_only (L : Lay Y c E w Ψ p u y R) {b : ℂ} (hb : b ∈ closedBall (0 : ℂ) 1) (hbp : b ≠ p)
    : Ψ b ∉ E := fun h => by
  have h1 := L.mem_ball_of hb (L.int h)
  have h2 := L.only _ h (by rw [← L.img]; exact mem_image_of_mem _ h1)
  exact hbp (L.chart.inj hb (mem_closedBall_zero_iff.2 (by linarith [L.hp])) h2)

lemma ray_notMem (L : Lay Y c E w Ψ p u y R) (hY : Ext Y) (h0 : Gr c 0 = 0) (hw : ∀ t : I,
    0 < t → 1 < ‖w t‖) (t : I) : R t ∉ E := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [R.source]
    refine L.marks_only (mem_closedBall_zero_iff.2 L.hu.le) fun h => ?_
    have := L.hp; rw [← h, L.hu] at this; norm_num at this
  · have ht' : 0 < t := lt_of_le_of_ne unitInterval.nonneg' ht.symm
    intro h
    have h1 : Gr c (R t) = 0 := interior_subset (L.int h)
    have h2 := Real.log_pos (hw t ht')
    rw [L.ray t ht', hY.gr _ _ (hw t ht') (by rw [h0]; exact h2)] at h1
    linarith

end Lay

/-- the step of Lemma 10.6 in one direction -/
lemma transfer (hQ : QSmall) (hD : QcDisk) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ (h : ℂ
    ≃ₜ ℂ), Qc 3 h → ∀ (c c' : ℂ), Gr c 0 = 0 → Gr c' 0 = 0 →
    (∀ v : ℂ, 1 < ‖v‖ → h (Y v c) = Y v c') → ∀ (E : Set ℂ) (w : I → ℂ), (∀ t : I,
        0 < t → 1 < ‖w t‖) →
    ∀ (Ψ Ψ' : ℂ → ℂ) (p u y p' u' y' : ℂ) (R : Path (Ψ u) y) (R' : Path (Ψ' u') y')
        (L : Lay Y c E w Ψ p u y R)
      (L' : Lay Y c' (h '' E) w Ψ' p' u' y' R'), h (Ψ p) = Ψ' p' → ∀ ℓ : ℝ, 0 ≤ ℓ → L.S ℓ → L'.S
          (C * (1 + ℓ)) := by
  obtain ⟨C, hC, core⟩ := core_10_6 hQ hD
  refine ⟨C, hC, ?_⟩
  intro Y hY h hh c c' h0 h0' hext E w hw Ψ Ψ' p u y p' u' y' R R' L L' hpp ℓ hℓ hS
  have hlog : ∀ v : ℂ, 1 < ‖v‖ → Gr c 0 < Real.log ‖v‖ ∧ Gr c' 0 < Real.log ‖v‖ := fun v hv => by
    rw [h0, h0']; exact ⟨Real.log_pos hv, Real.log_pos hv⟩
  -- `h` maps the filled Julia set to the filled Julia set
  have hK : h '' {z | Gr c z = 0} = {z | Gr c' z = 0} := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_contra hne
      have h1 : 0 < Gr c' (h z) := lt_of_le_of_ne (Gr_nonneg _ _) (Ne.symm hne)
      obtain ⟨v, hv, h2⟩ := hY.surj c' (h z) (by rwa [h0'])
      rw [← hext v hv] at h2
      have h3 := h.injective h2
      have h4 := hY.gr v c hv (hlog v hv).1
      rw [h3, show Gr c z = 0 from hz] at h4
      linarith [Real.log_pos hv]
    · intro hz
      obtain ⟨z', rfl⟩ := h.surjective z
      refine mem_image_of_mem _ ?_
      by_contra hne
      have h1 : 0 < Gr c z' := lt_of_le_of_ne (Gr_nonneg _ _) (Ne.symm hne)
      obtain ⟨v, hv, h2⟩ := hY.surj c z' (by rwa [h0])
      have h4 := hY.gr v c' hv (hlog v hv).2
      rw [← hext v hv, h2, show Gr c' (h z') = 0 from hz] at h4
      linarith [Real.log_pos hv]
  have hI : h '' intK c = intK c' := by unfold intK; rw [h.image_interior, hK]
  have hpb : Ψ p ∈ basin c 0 := by
    rw [← L.img]; exact mem_image_of_mem _ (mem_ball_zero_iff.2 (by linarith [L.hp]))
  have hpb' : Ψ' p' ∈ basin c' 0 := by
    rw [← L'.img]; exact mem_image_of_mem _ (mem_ball_zero_iff.2 (by linarith [L'.hp]))
  have hb : h '' (Ψ '' ball 0 1) = Ψ' '' ball 0 1 := by
    rw [L.img, L'.img, show basin c 0 = connectedComponentIn (intK c) (Ψ p) from
        connectedComponentIn_eq hpb,
      show basin c' 0 = connectedComponentIn (intK c') (Ψ' p') from connectedComponentIn_eq hpb',
      h.image_connectedComponentIn (L.int L.pE), hI, hpp]
  have hcb : h '' (Ψ '' closedBall 0 1) = Ψ' '' closedBall 0 1 := by
    rw [L.closed_img, L'.closed_img, h.image_closure, hb]
  have hR : ∀ t : I, R' t = h (R t) := by
    have h1 : ∀ t : I, t ∈ Ioi (0 : I) → R' t = h (R t) := fun t ht => by rw [L'.ray t ht,
        L.ray t ht, hext _ (hw t ht)]
    have h2 : Dense (Ioi (0 : I)) := by
      intro t
      rcases eq_or_ne t 0 with rfl | ht
      · rw [closure_Ioi' ⟨1, zero_lt_one⟩]; exact self_mem_Ici
      · exact subset_closure (unitInterval.pos_iff_ne_zero.2 ht)
    exact fun t => congrFun (Continuous.ext_on h2 R'.continuous (h.continuous.comp R.continuous)
        h1) t
  have huu : h (Ψ u) = Ψ' u' := by have := hR 0; rw [R.source, R'.source] at this; exact this.symm
  have hyy : y' = h y := by have := hR 1; rwa [R.target, R'.target] at this
  subst hyy
  exact core h hh Ψ Ψ' L.chart L'.chart hb hcb p p' L.hp L'.hp hpp E L.fin L.pE (fun b hb hbp =>
      L.marks_only hb hbp) u u' L.hu L'.hu huu y R R'
    hR (L.ray_notMem hY h0 hw) ℓ hℓ hS

/-- **Lemma 10.6** of [Jas26b]. `ψ` is the chart of a hyperbolic component (`G(0) = 0` for `|μ| <
1`), `|μ₂ - μ₁| ≤ (1 - |μ₁|)/2`,
and the points `e i μ` of `E(μ)` are holomorphic on `D(μ₁, 1 - |μ₁|)`, with different values at
each `μ`, in the interior of the
filled Julia set. `L₁`, `L₂` describe `β_{c'}` and `β_{c''}`. A bound `ℓ` for one gives `C (1 +
ℓ)` for the other. -/
theorem lemma_10_6 (hQ : QSmall) (hM : MotionExt) (hD : QcDisk) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : ℂ → ℂ →
    ℂ), Ext Y → ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) →
    (∀ μ ∈ ball (0 : ℂ) 1, Gr (ψ μ) 0 = 0) → ∀ μ₁ μ₂ : ℂ, ‖μ₁‖ < 1 → ‖μ₂ - μ₁‖ ≤ (1 - ‖μ₁‖) / 2 →
    ∀ (ι : Type) (e : ι → ℂ → ℂ), (∀ i, DifferentiableOn ℂ (e i) (ball μ₁ (1 - ‖μ₁‖))) →
    (∀ μ ∈ ball μ₁ (1 - ‖μ₁‖), Function.Injective fun i => e i μ) → (∀ μ ∈ ball μ₁ (1 - ‖μ₁‖),
        ∀ i, e i μ ∈ intK (ψ μ)) →
    ∀ w : I → ℂ, (∀ t : I, 0 < t → 1 < ‖w t‖) → ∀ (Ψ₁ Ψ₂ : ℂ → ℂ) (p₁ u₁ y₁ p₂ u₂ y₂ : ℂ)
        (R₁ : Path (Ψ₁ u₁) y₁) (R₂ : Path (Ψ₂ u₂) y₂)
      (L₁ : Lay Y (ψ μ₁) (pts e μ₁) w Ψ₁ p₁ u₁ y₁ R₁) (L₂ : Lay Y (ψ μ₂) (pts e μ₂)
          w Ψ₂ p₂ u₂ y₂ R₂) (i₀ : ι),
      e i₀ μ₁ = Ψ₁ p₁ → e i₀ μ₂ = Ψ₂ p₂ → ∀ ℓ : ℝ, 0 ≤ ℓ → (L₁.S ℓ → L₂.S (C * (1 + ℓ)))
          ∧ (L₂.S ℓ → L₁.S (C * (1 + ℓ))) := by
  obtain ⟨C, hC, tr⟩ := transfer hQ hD
  refine ⟨C, hC, ?_⟩
  intro Y hY ψ hψ hG μ₁ μ₂ h1 h12 ι e he hei heK w hw Ψ₁ Ψ₂ p₁ u₁ y₁ p₂ u₂ y₂ R₁ R₂ L₁ L₂ i₀ hi1
      hi2 ℓ hℓ
  have hr : 0 < 1 - ‖μ₁‖ := by linarith
  have hsub : ball μ₁ (1 - ‖μ₁‖) ⊆ ball (0 : ℂ) 1 := ball_subset_ball'
    (by rw [dist_zero_right]; linarith)
  have hm1 : μ₁ ∈ ball μ₁ (1 - ‖μ₁‖) := mem_ball_self hr
  have hm2 : μ₂ ∈ ball μ₁ (1 - ‖μ₁‖) := by rw [mem_ball_iff_norm]; linarith
  have hlog : ∀ μ ∈ ball μ₁ (1 - ‖μ₁‖), ∀ v : ℂ, 1 < ‖v‖ → Gr (ψ μ) 0 < Real.log ‖v‖ :=
      fun μ hμ v hv => by
    rw [hG μ (hsub hμ)]; exact Real.log_pos hv
  have : Nonempty (ι ⊕ {v : ℂ // 1 < ‖v‖}) := ⟨Sum.inl i₀⟩
  obtain ⟨H, hH, hHq⟩ := motion_idx hM (J := ι ⊕ {v : ℂ // 1 < ‖v‖}) (fun o μ => Sum.elim (fun i
      => e i μ) (fun v => Y v (ψ μ)) o) hr
    (by
      rintro (i | v)
      · exact he i
      · intro μ hμ
        have h2 : DifferentiableAt ℂ ψ μ := hψ.differentiableAt (isOpen_ball.mem_nhds (hsub hμ))
        exact ((hY.diff v (ψ μ) v.property (hlog μ hμ v v.property)).comp μ
            h2).differentiableWithinAt)
    (by
      have key : ∀ μ ∈ ball μ₁ (1 - ‖μ₁‖), ∀ i, ∀ v : {v : ℂ // 1 < ‖v‖}, e i μ ≠ Y v (ψ μ) :=
          fun μ hμ i v h => by
        have h2 : Gr (ψ μ) (e i μ) = 0 := interior_subset (heK μ hμ i)
        rw [h, hY.gr _ _ v.property (hlog μ hμ v v.property)] at h2
        linarith [Real.log_pos v.property]
      rintro μ hμ (i | v) (j | v') h
      · rw [hei μ hμ h]
      · exact absurd h (key μ hμ i v')
      · exact absurd h.symm (key μ hμ j v)
      · rw [Subtype.ext (hY.inj v v' (ψ μ) v.property (hlog μ hμ v v.property) v'.property
            (hlog μ hμ v' v'.property) h)])
  have hHe : ∀ i, H μ₂ (e i μ₁) = e i μ₂ := fun i => hH (Sum.inl i) μ₂ hm2
  have hHv : ∀ v : ℂ, 1 < ‖v‖ → H μ₂ (Y v (ψ μ₁)) = Y v (ψ μ₂) := fun v hv => hH (Sum.inr ⟨v, hv⟩)
      μ₂ hm2
  have hE : H μ₂ '' pts e μ₁ = pts e μ₂ := by
    unfold pts
    rw [← range_comp]
    congr 1
    funext i
    exact hHe i
  have hE' : (H μ₂).symm '' pts e μ₂ = pts e μ₁ := by rw [← hE, ← image_comp]; simp
  have hq := hHq μ₂ h12
  have hpp : H μ₂ (Ψ₁ p₁) = Ψ₂ p₂ := by rw [← hi1, ← hi2, hHe]
  have g1 := hG μ₁ (hsub hm1)
  have g2 := hG μ₂ (hsub hm2)
  constructor
  · intro hS
    have := tr Y hY (H μ₂) hq (ψ μ₁) (ψ μ₂) g1 g2 hHv (pts e μ₁) w hw Ψ₁ Ψ₂ p₁ u₁ y₁ p₂ u₂ y₂ R₁
        R₂ L₁
    rw [hE] at this
    exact this L₂ hpp ℓ hℓ hS
  · intro hS
    have := tr Y hY (H μ₂).symm hq.symm (ψ μ₂) (ψ μ₁) g2 g1 (fun v hv => by rw
        [Homeomorph.symm_apply_eq, hHv v hv]) (pts e μ₂) w hw
      Ψ₂ Ψ₁ p₂ u₂ y₂ p₁ u₁ y₁ R₂ R₁ L₂
    rw [hE'] at this
    exact this L₁ (by rw [Homeomorph.symm_apply_eq, hpp]) ℓ hℓ hS

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## External rays -/

/-- the point of angle `φ` (in turns) on the unit circle -/
noncomputable def uc (φ : ℝ) : ℂ := exp (2 * π * Complex.I * φ)

lemma norm_uc (φ : ℝ) : ‖uc φ‖ = 1 := by
  rw [uc, show 2 * (π : ℂ) * Complex.I * φ = ((2 * π * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_exp_ofReal_mul_I]

/-- the Böttcher coordinate of the point of depth `d` (height `2^{-d}`) on the external ray of
angle `ϑ` -/
noncomputable def wd (ϑ d : ℝ) : ℂ := ((Real.exp ((2 : ℝ) ^ (-d)) : ℝ) : ℂ) * uc ϑ

lemma norm_wd (ϑ d : ℝ) : ‖wd ϑ d‖ = Real.exp ((2 : ℝ) ^ (-d)) := by
  rw [wd, norm_mul, norm_uc, mul_one, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma log_wd (ϑ d : ℝ) : Real.log ‖wd ϑ d‖ = (2 : ℝ) ^ (-d) := by rw [norm_wd, Real.log_exp]

lemma one_lt_wd (ϑ d : ℝ) : 1 < ‖wd ϑ d‖ := by
  rw [norm_wd]
  exact Real.one_lt_exp_iff.2 (Real.rpow_pos_of_pos two_pos _)

lemma continuous_wd (ϑ : ℝ) : Continuous (wd ϑ) := by
  unfold wd
  have : Continuous fun d : ℝ => (2 : ℝ) ^ (-d) := continuous_const.rpow continuous_neg fun d =>
      Or.inl two_ne_zero
  fun_prop

/-- the point of depth `d` on the external ray of angle `ϑ` of `f_c` -/
noncomputable def ray (Y : ℂ → ℂ → ℂ) (c : ℂ) (ϑ d : ℝ) : ℂ := Y (wd ϑ d) c

/-- the external ray of angle `ϑ` lands at `x` -/
def Lands (Y : ℂ → ℂ → ℂ) (c : ℂ) (ϑ : ℝ) (x : ℂ) : Prop := Tendsto (ray Y c ϑ) atTop (𝓝 x)

/-- the ray from its landing point (`t = 0`) to depth `d` (`t = 1`) -/
noncomputable def rfun (Y : ℂ → ℂ → ℂ) (c : ℂ) (ϑ d : ℝ) (x : ℂ) (t : ℝ) : ℂ := if t ≤ 0 then x
    else ray Y c ϑ (d + (1 / t - 1))

variable {Y : ℂ → ℂ → ℂ} {c x : ℂ} {ϑ d : ℝ}

lemma continuous_ray (hY : Ext Y) (h0 : Gr c 0 = 0) (ϑ : ℝ) : Continuous (ray Y c ϑ) := by
  refine hY.cont.comp_continuous (f := fun d => (wd ϑ d, c)) ((continuous_wd ϑ).prodMk
      continuous_const) fun d => ⟨one_lt_wd ϑ d, ?_⟩
  simp only [h0]; exact Real.log_pos (one_lt_wd ϑ d)

lemma continuousOn_rfun (hY : Ext Y) (h0 : Gr c 0 = 0) (hx : Lands Y c ϑ x) (d : ℝ)
    : ContinuousOn (rfun Y c ϑ d x) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht0
  · have h1 : Tendsto (rfun Y c ϑ d x) (𝓝[>] 0) (𝓝 x) := by
      have h2 : Tendsto (fun t : ℝ => d + (1 / t - 1)) (𝓝[>] 0) atTop := by
        simp only [one_div]
        exact tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _
            tendsto_inv_nhdsGT_zero)
      refine (hx.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [rfun, ite_eq_right (not_le.2 hs)]; rfl
    have h3 : ContinuousWithinAt (rfun Y c ϑ d x) (Ioi 0) 0 := by
      have : rfun Y c ϑ d x 0 = x := by simp [rfun]
      rw [ContinuousWithinAt, this]; exact h1
    have h4 := h3.insert
    rwa [insert_Ioi] at h4
  · have h1 : ContinuousAt (fun t : ℝ => ray Y c ϑ (d + (1 / t - 1))) t := by
      refine (continuous_ray hY h0 ϑ).continuousAt.comp ?_
      exact continuousAt_const.add ((continuousAt_const.div continuousAt_id ht0.ne').sub
          continuousAt_const)
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds ht0] with s hs
    rw [rfun, ite_eq_right (not_le.2 hs)]

/-- the external ray as a path from the landing point to depth `d` -/
noncomputable def rpath (hY : Ext Y) (h0 : Gr c 0 = 0) (hx : Lands Y c ϑ x) (d : ℝ)
    : Path x (ray Y c ϑ d) :=
  ⟨⟨fun t => rfun Y c ϑ d x t, (continuousOn_rfun hY h0 hx d).comp_continuous (by fun_prop)
      fun t => t.property.1⟩, by simp [rfun], by simp [rfun]⟩

/-- the Böttcher coordinate along the ray path -/
noncomputable def wt (ϑ d : ℝ) (t : I) : ℂ := wd ϑ (d + (1 / (t : ℝ) - 1))

lemma rpath_ray (hY : Ext Y) (h0 : Gr c 0 = 0) (hx : Lands Y c ϑ x) (d : ℝ) (t : I) (ht : 0 < t)
    : rpath hY h0 hx d t = Y (wt ϑ d t) c := by
  change rfun Y c ϑ d x t = _
  rw [rfun, ite_eq_right (not_le.2 (by exact_mod_cast ht))]; rfl

/-! ## The charts over a hyperbolic component -/

/-- **PROVED where used** (`ParamFacts.Charts₀.charts`): facts (Douady-Hubbard; [Mil90, Section 6,
with Böttcher's theorem 6.7]; Carathéodory; [MSS83]) on the hyperbolic component with multiplier
chart `ψ`, of
period `n`, `0 < |μ| < 1`:
`a μ` is the point of the attracting cycle in the immediate basin of `0`; `B μ i`, `0 ≤ i < n`, is
the inverse of a disk coordinate of the
immediate basin `D_i` of `f^i(0)`, a Jordan domain, extended to the closed disk, centered at the
point of the cycle; the coordinate of
`D_0` is normalized as in Section 10.2 of [Jas26b], so that the return is `b ↦ (μ/|μ|) Q_{|μ|}(b)`
and `b(0) = (1-q)/(1+q)` for
`|μ| = (1-q²)/(1+q²)`, and the others so that `f` is the identity in the coordinates from `D_1` to
`D_0`. The closed basins move continuously. -/
structure Charts (ψ : ℂ → ℂ) (n : ℕ) (a : ℂ → ℂ) (B : ℂ → ℕ → ℂ → ℂ) : Prop where
  a_diff : DifferentiableOn ℂ a (ball 0 1)
  a_cycle : ∀ μ : ℂ, ‖μ‖ < 1 → IsCycle (ψ μ) n (a μ) μ
  chart : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → ∀ i < n, JordanChart (B μ i)
  img : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → ∀ i < n, B μ i '' ball 0 1 = basin (ψ μ) i
  zero : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → ∀ i < n, B μ i 0 = (f (ψ μ))^[i] (a μ)
  a_zero : a 0 = 0
  dyn : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → ∀ i < n, ∀ b ∈ closedBall (0 : ℂ) 1,
    f (ψ μ) (B μ i b) = B μ ((i + 1) % n) (if i = 0 then μ / ‖μ‖ * Qr ‖μ‖ b else b)
  crit : ∀ μ : ℂ, ∀ q : ℝ, 0 < q → q < 1 → ‖μ‖ = rs q → B μ 0 (b0 q) = 0
  disj : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < 1 → ∀ i < n, ∀ j < n, i ≠ j → Disjoint (B μ i '' ball 0 1)
      (B μ j '' ball 0 1)
  cont : ContinuousOn (fun q : ℂ × ℂ => B q.1 0 q.2) ({μ | 0 < ‖μ‖ ∧ ‖μ‖ < 1} ×ˢ closedBall 0 1)

/-- **PROVED where used** (`ParamFacts.hasCharts`): the charts exist for the main cardioid and for
every satellite component. -/
def HasCharts : Prop := ∀ (κ : ℝ) (ψ : ℂ → ℂ) (n : ℕ), 0 < κ → Comp κ ψ n → ∃ a B, Charts ψ n a B

lemma Charts.sys {ψ : ℂ → ℂ} {n : ℕ} {a : ℂ → ℂ} {B : ℂ → ℕ → ℂ → ℂ} (h : Charts ψ n a B) {μ : ℂ}
    (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) :
    Sys n (B μ) :=
  ⟨(h.a_cycle μ h1).pos, fun i hi => (h.chart μ h0 h1 i hi).diff, fun i hi => (h.chart μ h0 h1 i
      hi).cont,
    fun i hi => (h.chart μ h0 h1 i hi).inj', h.disj μ h0 h1⟩

/-- **Coordinates at a center** `c` of period `n`: `B i` is the inverse of the internal coordinate
`b_i` of the immediate basin `D_i` of
`f^i(0)`, a Jordan domain, extended to the closed disk. The coordinates are determined by these
properties. -/
structure Coord (c : ℂ) (n : ℕ) (B : ℕ → ℂ → ℂ) : Prop where
  chart : ∀ i < n, JordanChart (B i)
  img : ∀ i < n, B i '' ball 0 1 = basin c i
  zero : ∀ i < n, B i 0 = (f c)^[i] 0
  dyn : ∀ i < n, ∀ b ∈ closedBall (0 : ℂ) 1, f c (B i b) = B ((i + 1) % n) (if i =
      0 then b ^ 2 else b)
  disj : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (B i '' ball 0 1) (B j '' ball 0 1)

/-- **PROVED** (`CoverFacts.centerCoord`; Böttcher's theorem at a superattracting cycle, [Mil90,
Theorem 6.7]; Douady-Hubbard; the Fatou components of a
hyperbolic quadratic polynomial are Jordan domains; Carathéodory). -/
def CenterCoord : Prop := ∀ (c : ℂ) (n : ℕ), IsCycle c n 0 0 → ∃ B, Coord c n B

/-! ## Half-disk steps -/

/-- iteration of steps that halve the distance to `T` -/
lemma steps {C T : ℝ} (hC : 1 ≤ C) {P : ℝ → ℝ → Prop} {r₀ r₁ : ℝ} (h01 : r₀ ≤ r₁) (h1 : r₁ < T)
    (h : ∀ ρ ρ' ℓ : ℝ, r₀ ≤ ρ → ρ ≤ ρ' → ρ' ≤ r₁ → ρ' - ρ ≤ (T - ρ) / 2 → 0 ≤ ℓ → P ρ ℓ → P ρ' (C
        * (1 + ℓ))) {J : ℕ}
    (hJ : (T - r₀) / 2 ^ J ≤ T - r₁) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h0 : P r₀ ℓ) : ∃ ℓ' : ℝ,
        0 ≤ ℓ' ∧ ℓ' ≤ (2 * C) ^ J * (1 + ℓ) ∧ P r₁ ℓ' := by
  have key : ∀ j : ℕ, ∃ ρ ℓ', r₀ ≤ ρ ∧ ρ ≤ r₁ ∧ (T - ρ ≤ (T - r₀) / 2 ^ j ∨ ρ = r₁)
      ∧ 0 ≤ ℓ' ∧ 1 + ℓ' ≤ (2 * C) ^ j * (1 + ℓ) ∧ P ρ ℓ' := by
    intro j
    induction j with
    | zero => exact ⟨r₀, ℓ, le_rfl, h01, Or.inl (by simp), hℓ, by simp, h0⟩
    | succ j ih =>
      obtain ⟨ρ, ℓ', h2, h3, h4, h5, h6, h7⟩ := ih
      refine ⟨min r₁ ((ρ + T) / 2), C * (1 + ℓ'), le_min h01 (by linarith), min_le_left _ _, ?_,
          by positivity, ?_, ?_⟩
      · rcases le_total r₁ ((ρ + T) / 2) with h8 | h8
        · right; exact min_eq_left h8
        · rcases h4 with h4 | rfl
          · left; rw [min_eq_right h8, pow_succ, ← div_div]; linarith
          · left; exfalso; linarith
      · rw [pow_succ]
        calc 1 + C * (1 + ℓ') ≤ 2 * C * (1 + ℓ') := by nlinarith
          _ ≤ 2 * C * ((2 * C) ^ j * (1 + ℓ)) := by gcongr
          _ = _ := by ring
      · refine h ρ _ ℓ' h2 (le_min h3 (by linarith)) (min_le_left _ _) ?_ h5 h7
        have := min_le_right r₁ ((ρ + T) / 2); linarith
  obtain ⟨ρ, ℓ', h2, h3, h4, h5, h6, h7⟩ := key J
  obtain rfl : ρ = r₁ := by rcases h4 with h4 | h4 <;> linarith
  exact ⟨ℓ', h5, by linarith, h7⟩

/-- the marks of the cycle `W`: `f^i(a μ)` -/
def cy (ψ a : ℂ → ℂ) (n : ℕ) (i : Fin n) (μ : ℂ) : ℂ := (f (ψ μ))^[i] (a μ)

lemma iter_diff {ψ a : ℂ → ℂ} {μ : ℂ} (h1 : DifferentiableAt ℂ ψ μ) (h2 : DifferentiableAt ℂ a μ)
    (j : ℕ) :
    DifferentiableAt ℂ (fun μ => (f (ψ μ))^[j] (a μ)) μ := by
  induction j with
  | zero => exact h2
  | succ j ih =>
    simp only [Function.iterate_succ_apply', f] at ih ⊢
    exact (ih.pow 2).add h1

/-- `β_c` as a function: the internal radius from modulus `1/2` to the landing point, and the
external ray to depth `d` -/
noncomputable def bf (Y : ℂ → ℂ → ℂ) (c : ℂ) (ϑ d : ℝ) (Ψ : ℂ → ℂ) (u : ℂ) (t : I) : ℂ :=
  if (t : ℝ) ≤ 1 / 2 then Ψ (rd (1 / 2) u (2 * t)) else rfun Y c ϑ d (Ψ u) (2 * t - 1)

lemma Lay.S_iff {E : Set ℂ} {Ψ : ℂ → ℂ} {p u : ℂ} (hY : Ext Y) (h0 : Gr c 0 = 0) (hx : Lands Y c ϑ
    (Ψ u))
    (L : Lay Y c E (wt ϑ d) Ψ p u (Centers.ray Y c ϑ d) (rpath hY h0 hx d)) (ℓ : ℝ)
        : L.S ℓ ↔ Cls Eᶜ (ed E) (bf Y c ϑ d Ψ u) ℓ := by
  unfold Lay.S
  refine (cls_iff _ fun t => ?_).symm
  rw [Path.trans_apply, bf]
  split_ifs <;> rfl

/--
**From the center of `H⁻` to a parameter `r ξ`** (Section 10.5): with `J` half-disk steps,
`2^{-J} ≤ 1 - r`, the length grows at most by the
factor `(2C)^J`, by Lemma 10.6 for the marks `W⁻`. -/
theorem stage_B (hQ : QSmall) (hM : MotionExt) (hD : QcDisk) :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (Y : ℂ → ℂ → ℂ),
          Ext Y →
            ∀ (κ : ℝ) (ψ : ℂ → ℂ) (n : ℕ),
              0 < κ →
                Comp κ ψ n →
                  (∀ μ : ℂ, ‖μ‖ < 1 → Gr (ψ μ) 0 = 0) →
                    ∀ a B,
                      Charts ψ n a B →
                        ∀ B₀,
                          Coord (ψ 0) n B₀ →
                            ∀ ξ : ℂ,
                              ‖ξ‖ = 1 →
                                ∀ (r ϑ d : ℝ) (u : ℝ → ℂ) (u₀ : ℂ),
                                  0 < r →
                                    r < 1 →
                                      ‖u₀‖ = 1 →
                                        Lands Y (ψ 0) ϑ (B₀ 0 u₀) →
                                          (∀ ρ : ℝ,
                                              0 < ρ →
                                                ρ ≤ r →
                                                  ‖u ρ‖ = 1 ∧
                                                    Lands Y (ψ (ρ * ξ)) ϑ
                                                      (B (ρ * ξ) 0 (u ρ))) →
                                            ∀ J : ℕ,
                                              1 / 2 ^ J ≤ 1 - r →
                                                ∀ ℓ : ℝ,
                                                  0 ≤ ℓ →
                                                    Cls (pts (cy ψ a n) 0)ᶜ
                                                        (ed (pts (cy ψ a n) 0))
                                                        (bf Y (ψ 0) ϑ d (B₀ 0) u₀) ℓ →
                                                      ∃ ℓ' : ℝ,
                                                        0 ≤ ℓ' ∧
                                                          ℓ' ≤ (2 * C) ^ J * (1 + ℓ) ∧
                                                            Cls (pts (cy ψ a n) (r * ξ))ᶜ
                                                              (ed (pts (cy ψ a n) (r * ξ)))
                                                              (bf Y (ψ (r * ξ)) ϑ d
                                                                (B (r * ξ) 0) (u r))
                                                              ℓ' :=
  by
  obtain ⟨C, hC, h106⟩ := lemma_10_6 hQ hM hD
  refine ⟨C, hC, ?_⟩
  intro Y hY κ ψ n hκ hcomp hG a B hB B₀ hB₀ ξ hξ r ϑ d u u₀ hr0 hr1 hu₀ hl₀ hu J hJ ℓ hℓ hS
  have hn : 0 < n := hcomp.n_pos
  have : NeZero n := ⟨hn.ne'⟩
  let Ψ : ℝ → ℂ → ℂ := fun ρ => if ρ ≤ 0 then B₀ 0 else B (ρ * ξ) 0
  let v : ℝ → ℂ := fun ρ => if ρ ≤ 0 then u₀ else u ρ
  have hnr : ∀ ρ : ℝ, 0 ≤ ρ → ‖(ρ : ℂ) * ξ‖ = ρ := fun ρ hρ => by
    rw [norm_mul, hξ, mul_one, norm_real, Real.norm_of_nonneg hρ]
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := fun μ hμ =>
    (hcomp.analytic
        (by rw [mem_ball_zero_iff] at hμ; linarith)).differentiableAt.differentiableWithinAt
  have hK : ∀ μ : ℂ, ‖μ‖ < 1 → ∀ i : Fin n, cy ψ a n i μ ∈ intK (ψ μ) := fun μ hμ i =>
    by
    rcases eq_or_ne μ 0 with rfl | h0
    · have h1 : cy ψ a n i 0 ∈ basin (ψ 0) i := by
        rw [cy, hB.a_zero, ← hB₀.zero i i.isLt, ← hB₀.img i i.isLt];
        exact mem_image_of_mem _ (mem_ball_self one_pos)
      exact connectedComponentIn_subset _ _ h1
    · have h0 := norm_pos_iff.2 h0
      have h1 : cy ψ a n i μ ∈ basin (ψ μ) i := by
        rw [cy, ← hB.zero μ h0 hμ i i.isLt, ← hB.img μ h0 hμ i i.isLt];
        exact mem_image_of_mem _ (mem_ball_self one_pos)
      exact connectedComponentIn_subset _ _ h1
  have hinj : ∀ μ : ℂ, ‖μ‖ < 1 → Function.Injective fun i => cy ψ a n i μ :=
    fun μ hμ i j hij => by
    have h1 := hB.a_cycle μ hμ
    have h2 := Function.iterate_injOn_Iio_minimalPeriod (f := f (ψ μ)) (x := a μ)
    rw [h1.per] at h2
    exact Fin.ext (h2 i.isLt j.isLt hij)
  have hLay :
    ∀ ρ : ℝ,
      0 ≤ ρ →
        ρ ≤ r →
          ∃ (h0 : Gr (ψ (ρ * ξ)) 0 = 0) (hx : Lands Y (ψ (ρ * ξ)) ϑ (Ψ ρ (v ρ))),
            Lay Y (ψ (ρ * ξ)) (pts (cy ψ a n) (ρ * ξ)) (wt ϑ d) (Ψ ρ) 0 (v ρ)
                (ray Y (ψ (ρ * ξ)) ϑ d) (rpath hY h0 hx d) ∧
              cy ψ a n 0 (ρ * ξ) = Ψ ρ 0 :=
    by
    intro ρ hρ hρr
    have hμ : ‖(ρ : ℂ) * ξ‖ < 1 := by rw [hnr ρ hρ]; linarith
    rcases hρ.eq_or_lt with rfl | hρ0
    · have e : ((0 : ℝ) : ℂ) * ξ = 0 := by simp
      rw [e] at hμ ⊢
      have e1 : Ψ 0 = B₀ 0 := ite_eq_left le_rfl
      have e2 : v 0 = u₀ := ite_eq_left le_rfl
      rw [e1, e2]
      have e3 : cy ψ a n 0 0 = B₀ 0 0 := by rw [hB₀.zero 0 hn, cy, hB.a_zero]; rfl
      refine
        ⟨hG _ hμ, hl₀,
          ⟨hB₀.chart 0 hn, hB₀.img 0 hn, by norm_num, ⟨0, e3⟩, finite_range _, ?_, ?_, hu₀,
            fun t ht => rpath_ray hY _ _ d t ht⟩,
          e3⟩
      · rintro _ ⟨i, rfl⟩; exact hK _ hμ i
      · rintro _ ⟨i, rfl⟩ h
        by_cases hi : (i : ℕ) = 0
        · rw [show i = 0 from Fin.ext hi]; exact e3
        · exfalso
          refine disjoint_left.1 (hB₀.disj i i.isLt 0 hn hi) ?_ (by rw [hB₀.img 0 hn]; exact h)
          exact
            ⟨0, mem_ball_self one_pos, by rw [hB₀.zero i i.isLt]; simp only [cy, hB.a_zero]⟩
    · have h0 : 0 < ‖(ρ : ℂ) * ξ‖ := by rw [hnr ρ hρ]; exact hρ0
      have e1 : Ψ ρ = B (ρ * ξ) 0 := ite_eq_right (not_le.2 hρ0)
      have e2 : v ρ = u ρ := ite_eq_right (not_le.2 hρ0)
      rw [e1, e2]
      obtain ⟨h2, h3⟩ := hu ρ hρ0 hρr
      have e3 : cy ψ a n 0 (ρ * ξ) = B (ρ * ξ) 0 0 := by rw [hB.zero _ h0 hμ 0 hn]; rfl
      refine
        ⟨hG _ hμ, h3,
          ⟨hB.chart _ h0 hμ 0 hn, hB.img _ h0 hμ 0 hn, by norm_num, ⟨0, e3⟩, finite_range _,
            ?_, ?_, h2, fun t ht => rpath_ray hY _ _ d t ht⟩,
          e3⟩
      · rintro _ ⟨i, rfl⟩; exact hK _ hμ i
      · rintro _ ⟨i, rfl⟩ h
        by_cases hi : (i : ℕ) = 0
        · rw [show i = 0 from Fin.ext hi]; exact e3
        · exfalso
          refine
            disjoint_left.1 (hB.disj _ h0 hμ i i.isLt 0 hn hi) ?_
              (by rw [hB.img _ h0 hμ 0 hn]; exact h)
          exact ⟨0, mem_ball_self one_pos, by rw [hB.zero _ h0 hμ i i.isLt]; rfl⟩
  have key :=
    steps (C := C) (T := 1) hC (P := fun ρ ℓ =>
      Cls (pts (cy ψ a n) (ρ * ξ))ᶜ (ed (pts (cy ψ a n) (ρ * ξ)))
        (bf Y (ψ (ρ * ξ)) ϑ d (Ψ ρ) (v ρ)) ℓ)
      (r₀ := 0) hr0.le hr1
      (fun ρ ρ' ℓ h1 h2 h3 h4 h5 h6 =>
        by
        obtain ⟨g1, x1, L1, m1⟩ := hLay ρ h1 (h2.trans h3)
        obtain ⟨g2, x2, L2, m2⟩ := hLay ρ' (h1.trans h2) h3
        have hsub : ball ((ρ : ℂ) * ξ) (1 - ‖(ρ : ℂ) * ξ‖) ⊆ ball (0 : ℂ) 1 :=
          ball_subset_ball' (by rw [dist_zero_right]; linarith)
        have hdist : ‖(ρ' : ℂ) * ξ - ρ * ξ‖ ≤ (1 - ‖(ρ : ℂ) * ξ‖) / 2 := by
          rw [hnr ρ h1,
            show (ρ' : ℂ) * ξ - ρ * ξ = ((ρ' - ρ : ℝ) : ℂ) * ξ by push_cast; ring,
            hnr _ (by linarith)];
          exact h4
        have h7 :=
          h106 Y hY ψ hψd (fun μ hμ => hG μ (mem_ball_zero_iff.1 hμ)) (ρ * ξ) (ρ' * ξ)
            (by rw [hnr ρ h1]; linarith) hdist (Fin n) (cy ψ a n)
            (fun i μ hμ =>
              (iter_diff (hψd.differentiableAt (isOpen_ball.mem_nhds (hsub hμ)))
                  (hB.a_diff.differentiableAt (isOpen_ball.mem_nhds (hsub hμ)))
                  i).differentiableWithinAt)
            (fun μ hμ => hinj μ (mem_ball_zero_iff.1 (hsub hμ)))
            (fun μ hμ i => hK μ (mem_ball_zero_iff.1 (hsub hμ)) i) (wt ϑ d)
            (fun t _ => one_lt_wd _ _) (Ψ ρ) (Ψ ρ') 0 (v ρ) _ 0 (v ρ') _ _ _ L1 L2 0 m1 m2 ℓ
            h5
        exact (L2.S_iff hY g2 x2 _).1 (h7.1 ((L1.S_iff hY g1 x1 _).2 h6)))
      (J := J) (by simpa using hJ) hℓ
      (by
        have e : ((0 : ℝ) : ℂ) * ξ = 0 := by simp
        have e1 : Ψ 0 = B₀ 0 := ite_eq_left le_rfl
        have e2 : v 0 = u₀ := ite_eq_left le_rfl
        simp only [e, e1, e2]; exact hS)
  have e1 : Ψ r = B (r * ξ) 0 := ite_eq_right (not_le.2 hr0)
  have e2 : v r = u r := ite_eq_right (not_le.2 hr0)
  simp only [e1, e2] at key
  exact key

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

variable {x y z x' : ℂ}

/-! ## The coordinate `χ` and the explicit path of Section 10.3 -/

/-- the denominator of `χ` -/
lemma chi_den {q : ℝ} (_h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) : 2 * q ≤ ‖(1 - b)
    + q * (1 + b)‖ := by
  have h2 := re_le_norm b
  have h3 : ((1 - b) + q * (1 + b)).re = (1 + q) - (1 - q) * b.re := by simp; ring
  have h4 := re_le_norm ((1 - b) + q * (1 + b))
  rw [h3] at h4
  nlinarith

lemma chi_den_ne {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) : (1 - b) + q * (1 + b)
    ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by linarith) (chi_den h0 h1 hb))

lemma chi_chi {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) : chi q (chi q b) = b := by
  have h := chi_den_ne h0 h1 hb
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  unfold chi
  set D := (1 - b) + q * (1 + b) with hD
  have e1 : 1 - (1 - b - q * (1 + b)) / D = 2 * q * (1 + b) / D :=
      by rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h, hD]; ring
  have e2 : 1 + (1 - b - q * (1 + b)) / D = 2 * (1 - b) / D :=
      by rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h, hD]; ring
  rw [e1, e2]
  have e3 : 2 * q * (1 + b) / D + q * (2 * (1 - b) / D) = 4 * q / D := by field_simp; ring
  rw [e3]
  field_simp; ring

lemma chi_sub {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b b' : ℂ} (hb : ‖b‖ ≤ 1) (hb' : ‖b'‖ ≤ 1)
    : ‖chi q b - chi q b'‖ ≤ ‖b - b'‖ / q := by
  have h := chi_den_ne h0 h1 hb
  have h' := chi_den_ne h0 h1 hb'
  have e : chi q b - chi q b' = -(4 * q) * (b - b') / (((1 - b) + q * (1 + b)) * ((1 - b')
      + q * (1 + b'))) := by
    unfold chi; field_simp; ring
  have hn : ‖(-(4 * (q : ℂ)))‖ = 4 * q := by rw [norm_neg, norm_mul,
      norm_real, Real.norm_of_nonneg h0.le]; norm_num
  rw [e, norm_div, norm_mul, norm_mul, hn, div_le_div_iff₀ (mul_pos (norm_pos_iff.2 h)
      (norm_pos_iff.2 h')) h0]
  have h2 : (2 * q) * (2 * q) ≤ ‖(1 - b) + q * (1 + b)‖ * ‖(1 - b') + q * (1 + b')‖ :=
    mul_le_mul (chi_den h0 h1 hb) (chi_den h0 h1 hb') (by positivity) (norm_nonneg _)
  nlinarith [norm_nonneg (b - b')]

lemma normSq_chi {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ‖(1 - b) + q * (1 + b)‖ ^ 2 * (1 - ‖chi q b‖ ^ 2) = 4 * q * (1 - ‖b‖ ^ 2) := by
  have h := norm_pos_iff.2 (chi_den_ne h0 h1 hb)
  rw [chi, norm_div, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply,
      normSq_apply]
  simp; ring

lemma norm_chi_le {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ‖chi q b‖ ≤ 1 := by
  have h := normSq_chi h0 h1 hb
  have h2 : 0 < ‖(1 - b) + q * (1 + b)‖ ^ 2 := by
    have := norm_pos_iff.2 (chi_den_ne h0 h1 hb); positivity
  have h3 : 0 ≤ 4 * q * (1 - ‖b‖ ^ 2) :=
    by
    have : ‖b‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
    have : 0 ≤ 1 - ‖b‖ ^ 2 := by linarith
    positivity
  rw [← h] at h3
  have h4 := nonneg_of_mul_nonneg_right h3 h2
  nlinarith [norm_nonneg (chi q b)]

lemma norm_chi_eq {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ = 1) :
    ‖chi q b‖ = 1 := by
  have h := normSq_chi h0 h1 hb.le
  have h2 : 0 < ‖(1 - b) + q * (1 + b)‖ ^ 2 := by
    have := norm_pos_iff.2 (chi_den_ne h0 h1 hb.le); positivity
  rw [hb, one_pow, sub_self, mul_zero] at h
  have h4 := (mul_eq_zero.1 h).resolve_left h2.ne'
  have h5 : ‖chi q b‖ ^ 2 = 1 := by linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5

/-- the path in the coordinate `log χ`: from `L₀` straight to `iπ`, then along the imaginary axis
to `iθ` -/
noncomputable def ell (L₀ : ℂ) (θ t : ℝ) : ℂ :=
  L₀ + ((min (2 * t) 1 : ℝ) : ℂ) * (π * Complex.I - L₀) + ((max (2 * t - 1) 0 : ℝ) : ℂ) * ((θ - π)
      * Complex.I)

lemma ell_zero (L₀ : ℂ) (θ : ℝ) : ell L₀ θ 0 = L₀ := by simp [ell]
lemma ell_one (L₀ : ℂ) (θ : ℝ) : ell L₀ θ 1 = θ * Complex.I := by
  rw [ell, min_eq_right (by norm_num), max_eq_left (by norm_num)]; push_cast; ring

lemma ell_first {L₀ : ℂ} {θ t : ℝ} (ht : t ≤ 1 / 2) : ell L₀ θ t = L₀ + ((2 * t : ℝ) : ℂ)
    * (π * Complex.I - L₀) := by
  rw [ell, min_eq_left (by linarith), max_eq_right (by linarith)]; push_cast; ring

lemma ell_second {L₀ : ℂ} {θ t : ℝ} (ht : 1 / 2 ≤ t) : ell L₀ θ t = ((π + (2 * t - 1) * (θ - π)
    : ℝ) : ℂ) * Complex.I := by
  rw [ell, min_eq_right (by linarith), max_eq_left (by linarith)]; push_cast; ring

lemma ell_re {L₀ : ℂ} (hL : L₀.re ≤ 0) {θ t : ℝ} (ht : 0 ≤ t) : L₀.re ≤ (ell L₀ θ t).re ∧ (ell L₀
    θ t).re ≤ 0 := by
  rcases le_total t (1 / 2) with h | h
  · have : (ell L₀ θ t).re = L₀.re * (1 - 2 * t) := by rw [ell_first h]; simp; ring
    rw [this]; constructor <;> nlinarith
  · have : (ell L₀ θ t).re = 0 := by rw [ell_second h]; simp
    rw [this]; exact ⟨hL, le_rfl⟩

lemma ell_sub (L₀ : ℂ) (θ s t : ℝ) : ‖ell L₀ θ s - ell L₀ θ t‖ ≤ (2 * ‖π * Complex.I - L₀‖ + 2 *
    |θ - π|) * |s - t| := by
  have e : ell L₀ θ s - ell L₀ θ t = ((min (2 * s) 1 - min (2 * t) 1 : ℝ) : ℂ) * (π * Complex.I -
      L₀) +
      ((max (2 * s - 1) 0 - max (2 * t - 1) 0 : ℝ) : ℂ) * ((θ - π) * Complex.I) := by
    unfold ell; rw [ofReal_sub, ofReal_sub]; ring
  have h1 : |min (2 * s) 1 - min (2 * t) 1| ≤ 2 * |s - t| := by
    rw [min_def, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (s - t) <;> linarith
  have h2 : |max (2 * s - 1) 0 - max (2 * t - 1) 0| ≤ 2 * |s - t| := by
    rw [max_def, max_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (s - t) <;> linarith
  have h3 : ‖((θ : ℂ) - π) * Complex.I‖ = |θ - π| := by
    rw [norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, h3]
  have := abs_nonneg (θ - π)
  have := norm_nonneg (π * Complex.I - L₀)
  nlinarith [mul_le_mul_of_nonneg_right h1 this, mul_le_mul_of_nonneg_right h2 (abs_nonneg (θ - π))]

/-- the exponential contracts the closed left half-plane -/
lemma exp_sub_le {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) : ‖exp a - exp b‖ ≤ ‖a - b‖ :=
  by
  have h :=
    (convex_halfSpace_re_le (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := exp)
      (C := 1) (x := b) (y := a) (fun z _ => Complex.differentiableAt_exp)
      (fun z hz => by rw [Complex.deriv_exp, norm_exp]; exact Real.exp_le_one_iff.2 hz) hb
      ha
  simpa using h

/-- the path of Section 10.3 in the disk coordinate `b` -/
noncomputable def kap (q : ℝ) (L₀ : ℂ) (θ t : ℝ) : ℂ := chi q (exp (ell L₀ θ t))

lemma norm_exp_le {a : ℂ} (h : a.re ≤ 0) : ‖exp a‖ ≤ 1 :=
  by rw [norm_exp]; exact Real.exp_le_one_iff.2 h

lemma kap_norm {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {L₀ : ℂ} (hL : L₀.re ≤ 0) {θ t : ℝ} (ht : 0 ≤ t)
    : ‖kap q L₀ θ t‖ ≤ 1 :=
  norm_chi_le h0 h1 (norm_exp_le (ell_re hL ht).2)

lemma kap_sub {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {L₀ : ℂ} (hL : L₀.re ≤ 0) {θ s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    ‖kap q L₀ θ s - kap q L₀ θ t‖ ≤ (2 * ‖π * Complex.I - L₀‖ + 2 * |θ - π|) / q * |s - t| := by
  have h2 := (ell_re (θ := θ) hL hs).2
  have h3 := (ell_re (θ := θ) hL ht).2
  refine (chi_sub h0 h1 (norm_exp_le h2) (norm_exp_le h3)).trans ?_
  rw [div_mul_eq_mul_div]
  gcongr
  exact (exp_sub_le h2 h3).trans (ell_sub _ _ _ _)

/-! ## Exchange of initial parts -/

/-- **Exchange of the initial part of a path.** `κ₁`, `κ₂` are paths in the closed coordinate disk
with the same end, Lipschitz with
constant `Λ`, at distance at least `η` from the marks `P`, that start in `|b| ≤ 1 - η/2`. -/
theorem swap {Ψ : ℂ → ℂ} (hΨ : JordanChart Ψ) {E : Set ℂ} (hE : E.Nonempty) {P : Set ℂ}
    (hp : ∀ b ∈ closedBall (0 : ℂ) 1, b ∉ P → Ψ b ∉ E)
    {a₁ a₂ u : ℂ} (κ₁ : Path a₁ u) (κ₂ : Path a₂ u) {η Λ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
        (hΛ : 0 ≤ Λ)
    (h1 : ∀ t, κ₁ t ∈ closedBall (0 : ℂ) 1) (h2 : ∀ t, κ₂ t ∈ closedBall (0 : ℂ) 1) (hP1 : ∀ t,
        ∀ p ∈ P, η ≤ ‖κ₁ t - p‖)
    (hP2 : ∀ t, ∀ p ∈ P, η ≤ ‖κ₂ t - p‖) (ha1 : ‖a₁‖ ≤ 1 - η / 2) (ha2 : ‖a₂‖ ≤ 1 - η / 2)
    (hL1 : ∀ s t : I, ‖κ₁ s - κ₁ t‖ ≤ Λ * |(s : ℝ) - t|) (hL2 : ∀ s t : I, ‖κ₂ s - κ₂ t‖ ≤ Λ * |(s
        : ℝ) - t|)
    {R : Path (Ψ u) y} (hR : ∀ t, R t ∉ E) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : Short Eᶜ (ed E) ((mapOn κ₂ hΨ.cont h2).trans R) ℓ) :
    Short Eᶜ (ed E) ((mapOn κ₁ hΨ.cont h1).trans R) (16 * (256 * Λ / η + 2) + ℓ) := by
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, 256 * Λ / η + 1 ≤ N ∧ (N : ℝ) ≤ 256 * Λ / η + 2 := by
    refine ⟨⌈256 * Λ / η + 1⌉₊, Nat.le_ceil _, ?_⟩
    have := Nat.ceil_lt_add_one (show 0 ≤ 256 * Λ / η + 1 by positivity)
    linarith
  have h0 : 0 ≤ 256 * Λ / η := by positivity
  have hNp : (0 : ℝ) < N := by linarith
  have hN' : 0 < N := by exact_mod_cast hNp
  have hnP1 : ∀ t, κ₁ t ∉ P := fun t ht => by
    have := hP1 t _ ht
    rw [sub_self, norm_zero] at this
    linarith
  have hnP2 : ∀ t, κ₂ t ∉ P := fun t ht => by
    have := hP2 t _ ht
    rw [sub_self, norm_zero] at this
    linarith
  have hω : Λ * (2 * (1 / N)) ≤ η / 128 := by
    have h3 : 256 * Λ / η ≤ N := by linarith
    rw [div_le_iff₀ hη] at h3
    rw [mul_one_div, mul_div_assoc', div_le_iff₀ hNp]; linarith
  have hext : ∀ {a : ℂ} (γ : Path a u), (∀ s t : I, ‖γ s - γ t‖ ≤ Λ * |(s : ℝ) - t|) → ∀ s s' : ℝ,
      |s - s'| ≤ 2 * (1 / N) →
      ‖γ.extend s - γ.extend s'‖ ≤ η / 128 := fun γ hγ s s' hs => by
    refine (hγ (projIcc 0 1 zero_le_one s) (projIcc 0 1 zero_le_one s')).trans (le_trans ?_ hω)
    gcongr
    exact (clip_sub s s').trans hs
  have hmod := trans_mod κ₁ κ₂.symm (hext κ₁ hL1) (fun s s' hs => by
    rw [Path.extend_symm_apply, Path.extend_symm_apply]
    exact hext κ₂ hL2 _ _ (by rwa [show 1 - s - (1 - s') = -(s - s') by ring, abs_neg]))
  have hall : ∀ t, (κ₁.trans κ₂.symm) t ∈ closedBall (0 : ℂ) 1 \ P ∧ ∀ p ∈ P, η ≤ ‖(κ₁.trans
      κ₂.symm) t - p‖ := fun t => by
    rw [Path.trans_apply]
    split_ifs
    · exact ⟨⟨h1 _, hnP1 _⟩, hP1 _⟩
    · rw [symm_ap]; exact ⟨⟨h2 _, hnP2 _⟩, hP2 _⟩
  have key := disk_short hΨ.cont hΨ.diff hΨ.inj' hE hp (κ₁.trans κ₂.symm) (fun t => (hall t).1)
      hη hη1 (fun t => (hall t).2) ha1 ha2
    (unif_mono N) (unif_zero N) (unif_self hN') fun i _ s hs => by
      have := hmod s (unif N i) (unif_diff hN' i hs); linarith
  have key2 : Short Eᶜ (ed E) ((mapOn κ₁ hΨ.cont h1).trans (mapOn κ₂ hΨ.cont h2).symm) (16 * N) :=
      by
    refine short_of_eq (fun t => ?_) key
    change Ψ ((κ₁.trans κ₂.symm) t) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  refine (key2.change h (by positivity) hℓ (fun t => hp _ (h1 t) (hnP1 t)) (fun t => hp _ (h2 t)
      (hnP2 t)) hR).mono ?_
  gcongr

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

variable {x y z x' : ℂ}

/-! ## The marks at the parameter `-s₀` -/

/-- the coordinates of the points `z_{j n₋}` in the critical basin of `H⁻` -/
noncomputable def bs (ξ : ℂ) (q : ℝ) : ℕ → ℂ
  | 0 => b0 q
  | j + 1 => ξ * Qr (rs q) (bs ξ q j)

/-- the marks `E = {z_0, …, z_{N-1}}` -/
def Es (c : ℂ) (N : ℕ) : Set ℂ := range fun j : Fin N => (f c)^[j] 0

lemma Es_finite (c : ℂ) (N : ℕ) : (Es c N).Finite := finite_range _

lemma norm_Qr_lt {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {b : ℂ} (hb : ‖b‖ < 1) : ‖Qr r b‖ < 1 := by
  have h2 : 0 < ‖1 - r * b‖ := by
    have h3 := norm_sub_norm_le (1 : ℂ) (r * b)
    rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg h0] at h3
    nlinarith [norm_nonneg b]
  have h3 : ‖(r : ℂ) - b‖ ^ 2 ≤ ‖1 - r * b‖ ^ 2 := by
    have : ‖1 - r * b‖ ^ 2 - ‖(r : ℂ) - b‖ ^ 2 = (1 - r ^ 2) * (1 - ‖b‖ ^ 2) := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply,
          normSq_apply, normSq_apply]
      simp; ring
    have h4 : 0 ≤ (1 - r ^ 2) * (1 - ‖b‖ ^ 2) := mul_nonneg (by nlinarith)
        (by nlinarith [norm_nonneg b])
    linarith
  have h5 : ‖(r : ℂ) - b‖ ≤ ‖1 - r * b‖ := le_of_pow_le_pow_left₀ two_ne_zero h2.le h3
  rw [Qr, norm_div, norm_mul, div_lt_one h2]
  nlinarith [norm_nonneg ((r : ℂ) - b), norm_nonneg b]

lemma rs_mem {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < rs q ∧ rs q < 1 := by
  unfold rs
  constructor
  · apply div_pos <;> nlinarith
  · rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg q, pow_pos h0 2]

lemma b0_mem {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < b0 q ∧ b0 q ≤ 1 - q := by
  unfold b0
  constructor
  · apply div_pos <;> linarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

lemma bs_lt {ξ : ℂ} (hξ : ‖ξ‖ = 1) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (j : ℕ) : ‖bs ξ q j‖ < 1 := by
  induction j with
  | zero =>
    obtain ⟨h2, h3⟩ := b0_mem h0 h1
    rw [bs, norm_real, Real.norm_of_nonneg h2.le]; linarith
  | succ j ih => rw [bs, norm_mul, hξ, one_mul]; exact
        norm_Qr_lt (rs_mem h0 h1).1.le (rs_mem h0 h1).2 ih

section
variable {ψ : ℂ → ℂ} {m : ℕ} {a : ℂ → ℂ} {B : ℂ → ℕ → ℂ → ℂ}

/-- the orbit of the critical point in the charts of `H⁻` -/
lemma orbit_pos (hB : Charts ψ m a B) {ξ : ℂ} (hξ : ‖ξ‖ = 1) {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    (hm : 0 < m) (l : ℕ) :
    ∀ i < m, (f (ψ (rs q * ξ)))^[i + l * m] 0 = B (rs q * ξ) i (if i = 0 then bs ξ q l else bs ξ q
        (l + 1)) := by
  obtain ⟨hr0, hr1⟩ := rs_mem h0 h1
  set μ : ℂ := rs q * ξ with hμ
  have hn : ‖μ‖ = rs q := by rw [hμ, norm_mul, hξ, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
  have hμ0 : 0 < ‖μ‖ := by rw [hn]; exact hr0
  have hμ1 : ‖μ‖ < 1 := by rw [hn]; exact hr1
  have hunit : μ / ‖μ‖ = ξ := by
    have : (rs q : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [hn, hμ]; field_simp
  have hc : ∀ j, bs ξ q j ∈ closedBall (0 : ℂ) 1 := fun j => mem_closedBall_zero_iff.2 (bs_lt hξ
      h0 h1 j).le
  -- one step of `f`
  have hstep : ∀ l i, i < m → (f (ψ μ))^[i + l * m] 0 = B μ i (if i = 0 then bs ξ q l else bs ξ q
      (l + 1)) →
      (f (ψ μ))^[i + 1 + l * m] 0 = B μ ((i + 1) % m) (bs ξ q (l + 1)) := fun l i hi h => by
    rw [show i + 1 + l * m = (i + l * m) + 1 by ring, Function.iterate_succ_apply', h,
        hB.dyn μ hμ0 hμ1 i hi _ (by split_ifs <;> exact hc _)]
    congr 1
    by_cases h2 : i = 0
    · simp only [h2, ite_true]; rw [hunit, hn]; rfl
    · simp only [h2, ite_false]
  have hrow : ∀ l, (f (ψ μ))^[0 + l * m] 0 = B μ 0 (bs ξ q l) → ∀ i < m,
      (f (ψ μ))^[i + l * m] 0 = B μ i (if i = 0 then bs ξ q l else bs ξ q (l + 1)) :=
          fun l h i => by
    induction i with
    | zero => intro _; simpa using h
    | succ i ih =>
      intro hi
      rw [hstep l i (by omega) (ih (by omega)), Nat.mod_eq_of_lt hi]; simp
  refine hrow l ?_
  induction l with
  | zero => simp only [zero_mul, add_zero, Function.iterate_zero, id]; exact (hB.crit μ q h0 h1
      hn).symm
  | succ l ih =>
    have h2 := hstep l (m - 1) (by omega) (hrow l ih (m - 1) (by omega))
    rw [Nat.sub_add_cancel hm, Nat.mod_self] at h2
    rw [← h2]; congr 1; ring

/-- a point of the closed basin in the interior of the filled Julia set lies in the basin -/
lemma mem_ball_of_intK {c : ℂ} {Ψ : ℂ → ℂ} {i : ℕ} (hΨ : JordanChart Ψ) (himg : Ψ '' ball 0 1 =
    basin c i) {b : ℂ}
    (hb : b ∈ closedBall (0 : ℂ) 1) (h : Ψ b ∈ intK c) : b ∈ ball (0 : ℂ) 1 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpb : Ψ 0 ∈ basin c i := by rw [← himg]; exact mem_image_of_mem _ h00
  have h0 : basin c i = connectedComponentIn (intK c) (Ψ 0) := connectedComponentIn_eq hpb
  have hcl : Ψ b ∈ closure (Ψ '' ball 0 1) := by
    have : ContinuousOn Ψ (closure (ball 0 1)) := by rw [closure_ball (0 : ℂ) one_ne_zero]; exact
        hΨ.cont
    refine this.image_closure ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_image_of_mem _ hb
  have h1 : IsPreconnected (insert (Ψ b) (Ψ '' ball 0 1)) :=
    ((convex_ball (0 : ℂ) 1).isPreconnected.image _ hΨ.diff.continuousOn).subset_closure
        (subset_insert _ _) (insert_subset hcl subset_closure)
  have h2 : insert (Ψ b) (Ψ '' ball 0 1) ⊆ connectedComponentIn (intK c) (Ψ 0) :=
    h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_image_of_mem _ h00))
      (insert_subset h (by rw [himg, h0]; exact connectedComponentIn_subset _ _))
  have h3 := h2 (mem_insert _ _)
  rw [← h0, ← himg] at h3
  obtain ⟨b', hb', h4⟩ := h3
  rwa [← hΨ.inj (ball_subset_closedBall hb') hb h4]

/-- the only marks in the closed critical basin of `H⁻` are the points `z_{j n₋}`, `0 ≤ j < k` -/
lemma marks_neg (hB : Charts ψ m a B) {ξ : ℂ} (hξ : ‖ξ‖ = 1) {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    (hm : 0 < m) {k : ℕ} :
    (∀ e ∈ Es (ψ (rs q * ξ)) (k * m), ∃ i < m, ∃ l ≤ k, B (rs q * ξ) i (bs ξ q l) = e) ∧
    ∀ b ∈ closedBall (0 : ℂ) 1, b ∉ {p | ∃ j < k, p = bs ξ q j} → B (rs q * ξ) 0 b ∉ Es (ψ (rs q *
        ξ)) (k * m) := by
  obtain ⟨hr0, hr1⟩ := rs_mem h0 h1
  have hn : ‖(rs q : ℂ) * ξ‖ = rs q := by rw [norm_mul, hξ, mul_one, norm_real,
      Real.norm_of_nonneg hr0.le]
  have hμ0 : 0 < ‖(rs q : ℂ) * ξ‖ := by rw [hn]; exact hr0
  have hμ1 : ‖(rs q : ℂ) * ξ‖ < 1 := by rw [hn]; exact hr1
  have hdec : ∀ j : Fin (k * m), ∃ i < m, ∃ l < k, (j : ℕ) = i + l * m := fun j =>
    ⟨j % m, Nat.mod_lt _ hm, j / m, (Nat.div_lt_iff_lt_mul hm).2 j.isLt, (Nat.mod_add_div' (j : ℕ)
        m).symm⟩
  constructor
  · rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi, l, hl, hj⟩ := hdec j
    simp only [hj]
    rw [orbit_pos hB hξ h0 h1 hm l i hi]
    split_ifs
    · exact ⟨i, hi, l, hl.le, rfl⟩
    · exact ⟨i, hi, l + 1, hl, rfl⟩
  · rintro b hb hbP ⟨j, hj⟩
    obtain ⟨i, hi, l, hl, hj'⟩ := hdec j
    simp only [hj'] at hj
    rw [orbit_pos hB hξ h0 h1 hm l i hi] at hj
    set b' := (if i = 0 then bs ξ q l else bs ξ q (l + 1)) with hb'
    have hb1 : b' ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hb']
      split_ifs <;> exact bs_lt hξ h0 h1 _
    have h2 : B (rs q * ξ) i b' ∈ intK (ψ (rs q * ξ)) := by
      have : B (rs q * ξ) i b' ∈ basin (ψ (rs q * ξ)) i :=
        by rw [← hB.img _ hμ0 hμ1 i hi]; exact mem_image_of_mem _ hb1
      exact connectedComponentIn_subset _ _ this
    have h3 := mem_ball_of_intK (hB.chart _ hμ0 hμ1 0 hm) (hB.img _ hμ0 hμ1 0 hm) hb (hj ▸ h2)
    obtain ⟨rfl, h4⟩ := (hB.sys hμ0 hμ1).eq_of_eq hi hm (mem_ball_zero_iff.1 hb1)
        (mem_ball_zero_iff.1 h3) hj
    exact hbP ⟨l, hl, by rw [← h4, hb']; simp⟩
end

/-! ## Distances from the marks -/

/-- `L₀` is the logarithm of `χ(z_n)`, close to `log (1/3)` -/
lemma log_facts {L₀ : ℂ} (h1 : ‖exp L₀ - 1 / 3‖ ≤ 1 / 50) (h2 : |L₀.im| ≤ π / 2) :
    L₀.re ≤ 0 ∧ 31 / 100 ≤ ‖exp L₀‖ ∧ ‖exp L₀‖ ≤ 36 / 100 ∧ ‖π * Complex.I - L₀‖ ≤ 8 := by
  have h3 := norm_sub_norm_le (1 / 3 : ℂ) (exp L₀)
  have h4 := norm_sub_norm_le (exp L₀) (1 / 3 : ℂ)
  rw [norm_sub_rev] at h3
  have h5 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  rw [h5] at h3 h4
  have h6 : 31 / 100 ≤ ‖exp L₀‖ := by linarith
  have h7 : ‖exp L₀‖ ≤ 36 / 100 := by linarith
  have h8 : L₀.re ≤ 0 := by rw [← Real.exp_le_one_iff, ← norm_exp]; linarith
  refine ⟨h8, h6, h7, ?_⟩
  have h9 : -2 ≤ L₀.re := by
    rw [norm_exp] at h6
    by_contra! h10
    have h11 : Real.exp L₀.re ≤ Real.exp (-2) := Real.exp_le_exp.2 h10.le
    have h12 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, one_div, inv_le_inv₀ (by
          positivity) (by norm_num)]
      nlinarith [Real.exp_one_gt_d9]
    linarith
  have h10 := norm_le_abs_re_add_abs_im (π * Complex.I - L₀)
  have h11 : (π * Complex.I - L₀).re = -L₀.re := by simp
  have h12 : (π * Complex.I - L₀).im = π - L₀.im := by simp
  rw [h11, h12, abs_neg] at h10
  have h13 := abs_le.1 h2
  have := Real.pi_lt_four
  have := Real.pi_pos
  have h14 : |π - L₀.im| ≤ 6 := by rw [abs_le]; constructor <;> linarith
  have h15 : |L₀.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  linarith

/-- the first leg stays away from `χ = 1` -/
lemma leg_far {L₀ : ℂ} (h1 : ‖exp L₀ - 1 / 3‖ ≤ 1 / 50) (h2 : |L₀.im| ≤ π / 2) {θ t : ℝ}
    (_h0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    28 / 100 ≤ ‖exp (ell L₀ θ t) - 1‖ := by
  obtain ⟨h3, h4, h5, -⟩ := log_facts h1 h2
  have hre : (ell L₀ θ t).re = L₀.re * (1 - 2 * t) := by rw [ell_first ht]; simp; ring
  have him : (ell L₀ θ t).im = (1 - 2 * t) * L₀.im + 2 * t * π := by rw [ell_first ht]; simp; ring
  have hpi := Real.pi_pos
  rcases le_total (2 * t) (2 / 3) with h | h
  · have h6 : ‖exp (ell L₀ θ t)‖ ^ 3 ≤ (72 / 100) ^ 3 := by
      rw [norm_exp, ← Real.exp_natCast_mul, hre]
      have : Real.exp (((3 : ℕ) : ℝ) * (L₀.re * (1 - 2 * t))) ≤ Real.exp L₀.re :=
          Real.exp_le_exp.2 (by push_cast; nlinarith)
      rw [← norm_exp] at this
      refine this.trans (h5.trans (by norm_num))
    have h7 := le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) h6
    have h8 := norm_sub_norm_le (1 : ℂ) (exp (ell L₀ θ t))
    rw [norm_one, norm_sub_rev] at h8; linarith
  · have h6 := abs_le.1 h2
    have h7 : Real.cos (ell L₀ θ t).im ≤ 0 := by
      refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_ <;> rw [him] <;> nlinarith
    have h8 : (exp (ell L₀ θ t) - 1).re ≤ -1 := by
      rw [sub_re, exp_re, one_re]; nlinarith [Real.exp_pos (ell L₀ θ t).re]
    have h9 := abs_re_le_norm (exp (ell L₀ θ t) - 1)
    have h10 := neg_abs_le (exp (ell L₀ θ t) - 1).re
    linarith

/-- distance in the disk coordinate from distance in `χ` -/
lemma chi_dist {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b p : ℂ} (hb : ‖b‖ ≤ 1) (hp : ‖p‖ ≤ 1)
    : q * ‖chi q b - chi q p‖ ≤ ‖b - p‖ := by
  have := chi_sub h0 h1 hb hp
  rwa [le_div_iff₀ h0, mul_comm] at this

lemma chi_b0 {q : ℝ} (h0 : 0 < q) : chi q (b0 q) = 0 := by
  have h1 : (1 + q : ℂ) ≠ 0 := by exact_mod_cast (show (1 + q : ℝ) ≠ 0 by positivity)
  have : (1 - (b0 q : ℂ)) - q * (1 + b0 q) = 0 := by unfold b0; push_cast; field_simp; ring
  rw [chi, this, zero_div]

/-- the path stays away from the critical point -/
lemma kap_far_zero {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {L₀ : ℂ} (hL : L₀.re ≤ 0) {δ : ℝ}
    (hδ : δ ≤ ‖exp L₀‖) {θ t : ℝ} (ht : 0 ≤ t) :
    q * δ ≤ ‖kap q L₀ θ t - b0 q‖ := by
  have h2 := ell_re (θ := θ) hL ht
  have hb := b0_mem h0 h1
  have h3 := chi_dist h0 h1.le (kap_norm h0 h1.le (θ := θ) hL ht) (p := b0 q)
      (by rw [norm_real, Real.norm_of_nonneg hb.1.le]; linarith)
  refine le_trans ?_ h3
  rw [chi_b0 h0, sub_zero, kap, chi_chi h0 h1.le (norm_exp_le h2.2), norm_exp]
  rw [norm_exp] at hδ
  gcongr
  exact hδ.trans (Real.exp_le_exp.2 h2.1)

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

variable {x y z x' : ℂ}

/-- the class of `Γ_s` as a function: the path `kap` in the critical basin, then the external ray
to depth `d` -/
noncomputable def gf (Y : ℂ → ℂ → ℂ) (c : ℂ) (ϑ d : ℝ) (Ψ : ℂ → ℂ) (q : ℝ) (L₀ : ℂ) (θ : ℝ)
    (u : ℂ) (t : I) : ℂ :=
  if (t : ℝ) ≤ 1 / 2 then Ψ (kap q L₀ θ (2 * t)) else rfun Y c ϑ d (Ψ u) (2 * t - 1)

/-- `kap` as a path -/
noncomputable def kapP {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {L₀ : ℂ} (hL : L₀.re ≤ 0) {θ : ℝ}
    {b u : ℂ} (hb : ‖b‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hbL : exp L₀ = chi q b) (hθ : exp (θ * Complex.I) = chi q u) : Path b u :=
  ⟨⟨fun t => kap q L₀ θ t, by
    have hk : ∀ s t : I, dist (kap q L₀ θ s) (kap q L₀ θ t) ≤ ((2 * ‖π * Complex.I - L₀‖ + 2 * |θ
        - π|) / q).toNNReal * dist s t := fun s t => by
      rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact kap_sub h0 h1 hL s.property.1 t.property.1
    exact (LipschitzWith.of_dist_le_mul hk).continuous⟩,
    by simp [kap, ell_zero, hbL, chi_chi h0 h1 hb], by simp [kap, ell_one, hθ, chi_chi h0 h1 hu]⟩

lemma cout_rd {ρ : ℝ} (_hρ : 0 < ρ) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    cout ρ (rd (1 / 2) u t) = ((max ρ (1 / 2 + t / 2) : ℝ) : ℂ) * u := by
  have hn : ‖rd (1 / 2) u t‖ = 1 / 2 + t / 2 := by
    rw [rd, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]; ring
  have hp : (0 : ℝ) < 1 / 2 + t / 2 := by linarith
  unfold cout
  rw [hn]
  split_ifs with h
  · rw [max_eq_left h.le, rad', hn, rd, ← mul_assoc, ← ofReal_mul]; congr 2
    rw [show 1 / 2 + (1 - 1 / 2) * t = 1 / 2 + t / 2 by ring, div_mul_cancel₀ _ hp.ne']
  · rw [max_eq_right (not_lt.1 h), rd]; congr 2; ring

/-- the radius of argument `u` from modulus `ρ`, which waits at modulus `ρ` -/
noncomputable def radP {ρ : ℝ} (h1 : ρ ≤ 1) (h2 : 1 / 2 ≤ ρ) (u : ℂ) :
    Path ((ρ : ℂ) * u) u :=
  ⟨⟨fun t => ((max ρ (1 / 2 + t / 2) : ℝ) : ℂ) * u,
      (continuous_ofReal.comp (continuous_const.max (by fun_prop))).mul continuous_const⟩,
    by simp only [Icc.coe_zero, zero_div, add_zero]; rw [max_eq_left h2], by
    simp only [Icc.coe_one]; rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, max_eq_right h1];
    simp⟩

lemma radP_apply {ρ : ℝ} (h1 : ρ ≤ 1) (h2 : 1 / 2 ≤ ρ) (u : ℂ) (t : I) : radP h1 h2 u t =
    ((max ρ (1 / 2 + (t : ℝ) / 2) : ℝ) : ℂ) * u := rfl

lemma radP_norm {ρ : ℝ} (h1 : ρ ≤ 1) (h2 : 1 / 2 ≤ ρ) {u : ℂ} (hu : ‖u‖ = 1) (t : I)
    : ρ ≤ ‖radP h1 h2 u t‖ ∧ ‖radP h1 h2 u t‖ ≤ 1 := by
  have h3 : ρ ≤ max ρ (1 / 2 + (t : ℝ) / 2) := le_max_left _ _
  rw [radP_apply, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  exact ⟨h3, max_le h1 (by linarith [t.property.2])⟩

lemma radP_sub {ρ : ℝ} (h1 : ρ ≤ 1) (h2 : 1 / 2 ≤ ρ) {u : ℂ} (hu : ‖u‖ = 1) (s t : I) :
    ‖radP h1 h2 u s - radP h1 h2 u t‖ ≤ |(s : ℝ) - t| := by
  rw [radP_apply, radP_apply, ← sub_mul, norm_mul, hu, mul_one, ← ofReal_sub, norm_real,
      Real.norm_eq_abs, max_def, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases ((s : ℝ) - t) <;> linarith

section
variable {ψ : ℂ → ℂ} {m : ℕ} {a : ℂ → ℂ} {B : ℂ → ℕ → ℂ → ℂ} {Y : ℂ → ℂ → ℂ}

/-- the marks have internal modulus at most `1 - s₀` (Section 10.5) -/
lemma bs_le {k : ℕ} (hk : 2 ≤ k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) {q : ℝ} (h0 : 0 < q)
    (hq : q ≤ 1 / (100 * k ^ 2)) {j : ℕ} (hj : j ≤ k) :
    ‖bs ξ q j‖ ≤ 1 - q := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hqk : q * (100 * k ^ 2) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hq
  have hk4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hq1 : q ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left hk4 h0.le]
  obtain ⟨hb0, hb1⟩ := b0_mem h0 (by linarith : q < 1)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [bs, norm_real, Real.norm_of_nonneg hb0.le]; exact hb1
  · have h1 := (lemma_10_4_a_neg hk hξ h0 hq (b := bs ξ q) rfl fun j => rfl).1 j hj0 hj
    have hξ1 : ‖(ξ ^ j)⁻¹‖ = 1 := by
      rw [norm_inv, norm_pow, hξ.norm'_eq_one (by omega), one_pow, inv_one]
    have h2 : ‖bs ξ q j‖ = ‖(ξ ^ j)⁻¹ * bs ξ q j‖ := by rw [norm_mul, hξ1, one_mul]
    have h3 := norm_sub_norm_le ((ξ ^ j)⁻¹ * bs ξ q j) ((b0 q ^ 2 : ℝ) : ℂ)
    have h4 : ‖((b0 q ^ 2 : ℝ) : ℂ)‖ = b0 q ^ 2 := by rw [norm_real, Real.norm_of_nonneg (by
        positivity)]
    have h5 : 2 * (k : ℝ) * (j - 1) * q ^ 2 ≤ q / 50 := by
      have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
      have : 2 * (k : ℝ) * (j - 1) * q ^ 2 ≤ 2 * k * k * q ^ 2 := by gcongr; linarith
      nlinarith
    rw [h2]
    rw [h4] at h3
    have h6 : b0 q ^ 2 ≤ (1 - q) ^ 2 := by gcongr
    nlinarith

lemma continuousOn_of_local {W : Set ℂ} {R : ℂ → ℂ} (h : ∀ z ∉ W, ∃ M : ℝ≥0, ∃ s ∈ 𝓝 z,
    LipschitzOnWith M R s) : ContinuousOn R Wᶜ := fun z hz => by
  obtain ⟨M, s, hs, hM⟩ := h z hz
  exact (hM.continuousOn.continuousAt hs).continuousWithinAt

/-- **At `s = -s₀`** (Section 10.5): from the marks `W⁻` and the path `β` to the marks `E = {z_0,
…, z_{n-1}}`, `n = k n₋`, and the path `Γ_{-s₀}`.
The cost is polynomial in `1/s₀ = 100 k²`. -/
theorem stage_C : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ (ψ : ℂ → ℂ) (m : ℕ) (a B),
    0 < m → Charts ψ m a B →
    ∀ (k : ℕ) (ξ : ℂ) (q : ℝ), 2 ≤ k → IsPrimitiveRoot ξ k → 0 < q → q ≤ 1 / (100 * k ^ 2)
        → Gr (ψ (rs q * ξ)) 0 = 0 →
    ∀ (ϑ d : ℝ) (u L₀ : ℂ) (θ : ℝ), ‖u‖ = 1 → Lands Y (ψ (rs q * ξ)) ϑ (B (rs q * ξ) 0 u) →
    exp L₀ = chi q (bs ξ q k) → |L₀.im| ≤ π / 2 → exp (θ * Complex.I) = chi q u → |θ| ≤ 10 → ∀ ℓ :
        ℝ, 0 ≤ ℓ →
      Cls (pts (cy ψ a m) (rs q * ξ))ᶜ (ed (pts (cy ψ a m) (rs q * ξ))) (bf Y (ψ (rs q * ξ))
          ϑ d (B (rs q * ξ) 0) u) ℓ →
      Cls (Es (ψ (rs q * ξ)) (k * m))ᶜ (ed (Es (ψ (rs q * ξ)) (k * m))) (gf Y (ψ (rs q * ξ))
          ϑ d (B (rs q * ξ) 0) q L₀ θ u) (C / q ^ 4 * (1 + ℓ)) := by
  refine ⟨800000, by norm_num, ?_⟩
  intro Y hY ψ m a B hm hB k ξ q hk hξ h0 hq hG ϑ d u L₀ θ hu hl hL₀ hLim hθ hθ' ℓ hℓ hS
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hqk : q * (100 * k ^ 2) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hq
  have hq1 : q ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left (show (4 : ℝ)
      ≤ (k : ℝ) ^ 2 by nlinarith) h0.le]
  have h1 : q < 1 := by linarith
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  obtain ⟨hr0, hr1⟩ := rs_mem h0 h1
  obtain ⟨-, hchik, hchij, -, hkq⟩ := lemma_10_4_a_neg hk hξ h0 hq (b := bs ξ q) rfl fun j => rfl
  obtain ⟨hEpos, hEdisk⟩ := marks_neg hB hξ1 h0 h1 hm (k := k)
  have hbk : ‖bs ξ q k‖ ≤ 1 - q := bs_le hk hξ h0 hq le_rfl
  have hn : ‖(rs q : ℂ) * ξ‖ = rs q := by rw [norm_mul, hξ1, mul_one, norm_real,
      Real.norm_of_nonneg hr0.le]
  set μ : ℂ := rs q * ξ with hμ
  have hμ0 : 0 < ‖μ‖ := by rw [hn]; exact hr0
  have hμ1 : ‖μ‖ < 1 := by rw [hn]; exact hr1
  set c := ψ μ with hc
  set E := Es c (k * m) with hE
  set P : Set ℂ := {p | ∃ j < k, p = bs ξ q j} with hP
  have hS' := hB.sys hμ0 hμ1
  have hΨ := hB.chart μ hμ0 hμ1 0 hm
  have hW : pts (cy ψ a m) μ = Sys.marks m (B μ) := by
    ext e; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, i.isLt, (hB.zero μ hμ0 hμ1 i i.isLt).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, (hB.zero μ hμ0 hμ1 i hi).symm⟩
  rw [hW] at hS
  have hEn : E.Nonempty := ⟨_, ⟨0, by positivity⟩, rfl⟩
  have hEf : E.Finite := Es_finite _ _
  have hPn : ∀ p ∈ P, ‖p‖ ≤ 1 - q := by rintro _ ⟨j, hj, rfl⟩; exact bs_le hk hξ h0 hq hj.le
  -- the retraction
  have hη0 : 0 < q / 2 := by linarith
  have hloc : ∀ z ∉ Sys.marks m (B μ), _ := fun z hz => hS'.R_local (η := q / 2) hη0 (by linarith)
      hEn (fun e he => by
    obtain ⟨i, hi, l, hl, h2⟩ := hEpos e he
    exact ⟨i, hi, _, (bs_le hk hξ h0 hq hl).trans (by linarith), h2⟩) hEf hz
  set Rr := Sys.R m (B μ) (1 - q / 2) with hRr
  have hRc : ContinuousOn Rr (Sys.marks m (B μ))ᶜ := continuousOn_of_local fun z hz => by
    obtain ⟨⟨M, h2, -⟩, -⟩ := hloc z hz; exact ⟨M, h2⟩
  have hRE : MapsTo Rr (Sys.marks m (B μ))ᶜ Eᶜ := fun z hz he => by
    obtain ⟨i, hi, l, hl, h2⟩ := hEpos _ he
    exact (hloc z hz).2 i hi _ (by have := bs_le hk hξ h0 hq hl; linarith) h2
  obtain ⟨β, hβ, γ, g1, g2, g3⟩ := hS
  have hret := retract (W := Sys.marks m (B μ)) (E := E) (A := univ) (A' := univ) (R := Rr) (K :=
      512 / (q / 2) ^ 4) (ρ := ed (Sys.marks m (B μ)))
    (ρ' := ed E) (by positivity) (ed_nonneg E) (fun z hz => (hloc z hz).1) hRE (fun _ _ _ =>
        mem_univ _) hRc (γ := β) (fun t => g2.left t)
    ⟨γ, g1, g2, fun _ => mem_univ _, g3⟩
  have hret' : Short Eᶜ (ed E) (mapOn β hRc fun t => g2.left t) (512 / (q / 2) ^ 4 * ℓ) := by
    obtain ⟨δ, e1, e2, -, e3⟩ := hret; exact ⟨δ, e1, e2, e3⟩
  -- the ray lies outside the basins
  have hK : ∀ i < m, ∀ b : ℂ, ‖b‖ < 1 → B μ i b ∈ intK c := fun i hi b hb => by
    have : B μ i b ∈ basin c i := by
      rw [← hB.img μ hμ0 hμ1 i hi]
      exact mem_image_of_mem _ (mem_ball_zero_iff.2 hb)
    exact connectedComponentIn_subset _ _ this
  have hray : ∀ t : I, ∀ i < m, ∀ b : ℂ, ‖b‖ < 1 → B μ i b ≠ rpath hY hG hl d t := by
    intro t i hi b hb h2
    rcases eq_or_ne t 0 with rfl | ht
    · rw [Path.source] at h2
      have h3 := mem_ball_of_intK hΨ (hB.img μ hμ0 hμ1 0 hm) (b := u) (mem_closedBall_zero_iff.2
          hu.le) (h2 ▸ hK i hi b hb)
      rw [mem_ball_zero_iff, hu] at h3; exact lt_irrefl _ h3
    · have ht' : 0 < t := lt_of_le_of_ne unitInterval.nonneg' ht.symm
      have h3 : Gr c (B μ i b) = 0 := interior_subset (hK i hi b hb)
      have h4 := Real.log_pos (one_lt_wd ϑ (d + (1 / (t : ℝ) - 1)))
      rw [h2, rpath_ray hY hG hl d t ht', wt, hY.gr _ _ (one_lt_wd _ _) (by rw [hG]; exact h4)]
          at h3
      linarith
  have hrE : ∀ t, rpath hY hG hl d t ∉ E := fun t he => by
    obtain ⟨i, hi, l, hl', h2⟩ := hEpos _ he
    exact hray t i hi _ (bs_lt hξ1 h0 h1 l) h2
  -- the two initial parts
  obtain ⟨hLre, hL1, hL2, hL3⟩ := log_facts (by rw [hL₀]; exact hchik) hLim
  have hq2 : 1 / 2 ≤ 1 - q / 2 := by linarith
  have hq3 : 1 - q / 2 ≤ 1 := by linarith
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  have hΛ : (2 * ‖π * Complex.I - L₀‖ + 2 * |θ - π|) / q ≤ 44 / q := by
    have h2 := abs_le.1 hθ'
    have : |θ - π| ≤ 14 := by rw [abs_le]; constructor <;> linarith
    gcongr; linarith
  have hκn : ∀ t : I, ‖kap q L₀ θ t‖ ≤ 1 := fun t => kap_norm h0 h1.le hLre t.property.1
  have key := swap hΨ hEn (P := P) hEdisk (kapP h0 h1.le hLre (by linarith) hu.le hL₀ hθ)
      (radP hq3 hq2 u) (η := q / 4) (Λ := 44 / q) (by positivity)
    (by linarith) (by positivity) (fun t => mem_closedBall_zero_iff.2 (hκn t)) (fun t =>
        mem_closedBall_zero_iff.2 (radP_norm hq3 hq2 hu t).2)
    (by
      rintro t _ ⟨j, hj, rfl⟩
      change q / 4 ≤ ‖kap q L₀ θ t - _‖
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have := kap_far_zero h0 h1 hLre hL1 (θ := θ) t.property.1
        rw [bs]; linarith
      · rcases le_total (t : ℝ) (1 / 2) with ht | ht
        · have h2 := leg_far (θ := θ) (by rw [hL₀]; exact hchik) hLim t.property.1 ht
          have h3 := hchij j hj0 hj
          have h4 := chi_dist h0 h1.le (hκn t) (bs_lt hξ1 h0 h1 j).le
          rw [kap, chi_chi h0 h1.le (norm_exp_le (ell_re hLre t.property.1).2), ← kap] at h4
          have h5 := norm_sub_le_norm_sub_add_norm_sub (exp (ell L₀ θ t)) (chi q (bs ξ q j)) 1
          have h6 : 1 / 4 ≤ ‖exp (ell L₀ θ t) - chi q (bs ξ q j)‖ := by linarith
          nlinarith
        · have h2 : ‖kap q L₀ θ t‖ = 1 := by
            rw [kap]; refine norm_chi_eq h0 h1.le ?_
            rw [ell_second ht, norm_exp_ofReal_mul_I]
          have h3 := norm_sub_norm_le (kap q L₀ θ t) (bs ξ q j)
          have h4 := bs_le hk hξ h0 hq hj.le
          linarith)
    (by
      intro t p hp
      have h2 := norm_sub_norm_le (radP hq3 hq2 u t) p
      have h3 := (radP_norm hq3 hq2 hu t).1
      have h4 := hPn p hp
      linarith)
    (by linarith) (by rw [norm_mul, hu, norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
    (fun s t => (kap_sub h0 h1.le hLre s.property.1 t.property.1).trans (by gcongr))
    (fun s t => (radP_sub hq3 hq2 hu s t).trans (le_mul_of_one_le_left (abs_nonneg _)
        (by rw [le_div_iff₀ h0]; linarith)))
    (R := rpath hY hG hl d) hrE (ℓ := 512 / (q / 2) ^ 4 * ℓ) (by positivity) (by
      refine short_of_eq (fun t => ?_) hret'
      change Rr (β t) = _
      rw [hβ, bf, Path.trans_apply]
      split_ifs with ht
      · rcases ht.eq_or_lt with ht' | ht'
        · have e : rd (1 / 2) u (2 * (t : ℝ)) = u := by rw [ht', show 2 * (1 / 2 : ℝ) =
            1 by norm_num, rd_one]
          have e' : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff two_pos).2 ⟨t.property.1,
              ht⟩⟩ : I) =
              1 := by
            ext; simp only [ht']; norm_num
          rw [e, e', Path.target, hRr, Sys.R_out]
          intro i hi b hb
          have := hray 0 i hi b (by linarith)
          rwa [Path.source] at this
        · rw [hRr, hS'.R_chart hq3 hm ?_, cout_rd (by linarith) hu (by linarith [t.property.1])]
          · rfl
          · rw [rd, norm_mul, hu, mul_one, norm_real,
                Real.norm_of_nonneg (by linarith [t.property.1])];
              linarith
      · rw [hRr, Sys.R_out]
        · rfl
        · intro i hi b hb
          exact hray ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.2, not_le.1 ht]⟩
              i hi b (by linarith))
  refine (cls_iff (g := gf Y c ϑ d (B μ 0) q L₀ θ u) _ fun t => ?_).2 (key.mono ?_)
  · rw [Path.trans_apply, gf]
    split_ifs <;> rfl
  · have e1 : 512 / (q / 2) ^ 4 * ℓ = 8192 / q ^ 4 * ℓ := by field_simp; norm_num; ring
    have e2 : 256 * (44 / q) / (q / 4) = 45056 / q ^ 2 := by field_simp; norm_num
    rw [e1, e2]
    have e3 : 45056 / q ^ 2 ≤ 45056 / q ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_of_le_one h0.le h1.le
          (by norm_num))
    have e4 : (2 : ℝ) ≤ 2 / q ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_one₀ (n := 4) h0.le h1.le
      linarith
    have e5 : 0 ≤ ℓ / q ^ 4 := by positivity
    have e6 : (800000 : ℝ) / q ^ 4 * (1 + ℓ) = 800000 / q ^ 4 + 800000 * (ℓ / q ^ 4) := by ring
    have e7 : 8192 / q ^ 4 * ℓ = 8192 * (ℓ / q ^ 4) := by ring
    rw [e6, e7]
    have e8 : 16 * (45056 / q ^ 4 + 2 / q ^ 4) ≤ 800000 / q ^ 4 :=
        by rw [← add_div, mul_div_assoc']; gcongr; norm_num
    linarith
end

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## Through the root: half-disk steps in one chart -/

/-- The situation on one side of the root. `φ` is the chart, `φ(1)` the root, `F ρ`, `r₀ ≤ ρ ≤ 1`,
the continuous family of paths from
`z_n` to the point `y` of depth `d` on the external ray, in the plane without `E = {z_0, …,
z_{n-1}}`; for `0 < |μ| < 1 + ε` the points
`z_0, …, z_n` are distinct and lower than `y` (Lemma 4.1). -/
structure Arm (Y : ℂ → ℂ → ℂ) (φ : ℂ → ℂ) (ε : ℝ) (n : ℕ) (ϑ d r₀ : ℝ) (F : ℝ → I → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ (ball 0 (1 + ε))
  inj : ∀ μ : ℂ, μ ≠ 0 → ‖μ‖ < 1 + ε → InjOn (fun i : ℕ => (f (φ μ))^[i] 0) (Iic n)
  gr : ∀ μ : ℂ, μ ≠ 0 → ‖μ‖ < 1 + ε → 2 ^ n * Gr (φ μ) 0 < (2 : ℝ) ^ (-d)
  cont : ContinuousOn (fun q : ℝ × I => F q.1 q.2) (Icc r₀ 1 ×ˢ univ)
  start : ∀ ρ ∈ Icc r₀ 1, F ρ 0 = (f (φ (ρ : ℂ)))^[n] 0
  stop : ∀ ρ ∈ Icc r₀ 1, F ρ 1 = ray Y (φ (ρ : ℂ)) ϑ d
  avoid : ∀ ρ ∈ Icc r₀ 1, ∀ t, F ρ t ∉ Es (φ (ρ : ℂ)) n

/-- the class of `F ρ` in the plane without the marks has length at most `ℓ` -/
def Arm.P (φ : ℂ → ℂ) (n : ℕ) (F : ℝ → I → ℂ) (ρ ℓ : ℝ) : Prop :=
  Cls (Es (φ (ρ : ℂ)) n)ᶜ (ed (Es (φ (ρ : ℂ)) n)) (F ρ) ℓ

/-- one step, in both directions -/
lemma arm_step (hQ : QSmall) (hM : MotionExt) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : ℂ → ℂ → ℂ),
    Ext Y → ∀ (φ : ℂ → ℂ) (ε : ℝ) (n : ℕ) (ϑ d r₀ : ℝ) (F : ℝ → I → ℂ),
    0 < n → Arm Y φ ε n ϑ d r₀ F → ∀ ρ ρ' R : ℝ, r₀ ≤ ρ → ρ ≤ ρ' → ρ' ≤ 1 → 0 < R → R ≤ ρ → R ≤ 1
        + ε - ρ → ρ' - ρ ≤ R / 2 → ∀ ℓ : ℝ, 0 ≤ ℓ →
      (Arm.P φ n F ρ ℓ → Arm.P φ n F ρ' (C * (1 + ℓ))) ∧ (Arm.P φ n F ρ' ℓ → Arm.P φ n F ρ (C * (1
          + ℓ))) := by
  obtain ⟨C, hC, tr⟩ := transport hQ hM
  refine ⟨C, hC, ?_⟩
  intro Y hY φ ε n ϑ d r₀ F hn A ρ ρ' R h1 h2 h3 hR0 hR1 hR2 h4 ℓ hℓ
  have : NeZero n := ⟨hn.ne'⟩
  have hρ : 0 < ρ := by linarith
  have hmem : ∀ μ ∈ ball (ρ : ℂ) R, μ ≠ 0 ∧ ‖μ‖ < 1 + ε := fun μ hμ => by
    rw [mem_ball_iff_norm] at hμ
    have hn1 : ‖(ρ : ℂ)‖ = ρ := by rw [norm_real, Real.norm_of_nonneg hρ.le]
    constructor
    · rintro rfl; rw [zero_sub, norm_neg, hn1] at hμ; linarith
    · have := norm_add_le (μ - ρ) (ρ : ℂ); rw [sub_add_cancel, hn1] at this; linarith
  have hφ : ∀ μ ∈ ball (ρ : ℂ) R, DifferentiableAt ℂ φ μ := fun μ hμ =>
    A.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hmem μ hμ).2))
  have hG0 : ∀ μ ∈ ball (ρ : ℂ) R, Gr (φ μ) 0 < Real.log ‖wd ϑ d‖ := fun μ hμ => by
    rw [log_wd]
    refine lt_of_le_of_lt ?_ (A.gr μ (hmem μ hμ).1 (hmem μ hμ).2)
    exact le_mul_of_one_le_left (Gr_nonneg _ _) (one_le_pow₀ one_le_two)
  have hyE : ∀ μ ∈ ball (ρ : ℂ) R, ∀ i ≤ n, (f (φ μ))^[i] 0 ≠ Y (wd ϑ d) (φ μ) :=
      fun μ hμ i hi h => by
    have h5 := hY.gr _ _ (one_lt_wd ϑ d) (hG0 μ hμ)
    rw [← h, Gr_iter, log_wd] at h5
    have h6 := A.gr μ (hmem μ hμ).1 (hmem μ hμ).2
    have h7 : (2 : ℝ) ^ i * Gr (φ μ) 0 ≤ 2 ^ n * Gr (φ μ) 0 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (Gr_nonneg _ _)
    linarith
  set m : I → ℂ := fun s => ((ρ + (s : ℝ) * (ρ' - ρ) : ℝ) : ℂ) with hm
  have hms : ∀ s : I, ρ + (s : ℝ) * (ρ' - ρ) ∈ Icc r₀ 1 := fun s =>
    ⟨by nlinarith [s.property.1], by nlinarith [s.property.2, s.property.1]⟩
  have hmb : ∀ s, m s ∈ ball (ρ : ℂ) R := fun s => by
    rw [mem_ball_iff_norm, hm]; simp only
    rw [← ofReal_sub, add_sub_cancel_left, norm_real,
        Real.norm_of_nonneg (mul_nonneg s.property.1 (by
        linarith))]
    nlinarith [s.property.2, s.property.1]
  have hEs : ∀ μ, pts (fun (i : Fin n) μ => (f (φ μ))^[i] 0) μ = Es (φ μ) n := fun μ => rfl
  have e0 : m 0 = (ρ : ℂ) := by simp [hm]
  have e1 : m 1 = (ρ' : ℂ) := by simp [hm]
  have hcG : Continuous fun q : I × I => F (ρ + (q.1 : ℝ) * (ρ' - ρ)) q.2 :=
    A.cont.comp_continuous (f := fun q : I × I => (ρ + (q.1 : ℝ) * (ρ' - ρ), q.2)) (by fun_prop)
        fun q => ⟨hms q.1, mem_univ _⟩
  have key := tr (Fin n) (fun (i : Fin n) μ => (f (φ μ))^[i] 0) (fun μ => (f (φ μ))^[n] 0)
      (fun μ => Y (wd ϑ d) (φ μ)) (ρ : ℂ) R hR0
    (fun i μ hμ => (iter_diff (ψ := φ) (a := fun _ => 0) (hφ μ hμ) (differentiableAt_const _)
        i).differentiableWithinAt)
    (fun μ hμ => (iter_diff (ψ := φ) (a := fun _ => 0) (hφ μ hμ) (differentiableAt_const _)
        n).differentiableWithinAt)
    (fun μ hμ => ((hY.diff _ _ (one_lt_wd ϑ d) (hG0 μ hμ)).comp μ (hφ μ hμ)).differentiableWithinAt)
    (fun μ hμ => by
      have hi := A.inj μ (hmem μ hμ).1 (hmem μ hμ).2
      refine ⟨fun i j hij => Fin.ext (hi (mem_Iic.2 i.isLt.le) (mem_Iic.2 j.isLt.le) hij), ?_, ?_,
          hyE μ hμ n le_rfl⟩
      · rintro ⟨i, h⟩
        have := hi (mem_Iic.2 i.isLt.le) (mem_Iic.2 le_rfl) h
        exact absurd this i.isLt.ne
      · rintro ⟨i, h⟩; exact hyE μ hμ i i.isLt.le h)
    m (by rw [hm]; fun_prop) hmb e0 (by
      rw [e1, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]; exact h4)
    (fun q => F (ρ + (q.1 : ℝ) * (ρ' - ρ)) q.2) hcG (fun s => A.start _ (hms s)) (fun s => A.stop
        _ (hms s)) (fun s t => A.avoid _ (hms s) t) ℓ hℓ
  rw [e1] at key
  have g0 : (fun t : I => F (ρ + (((0 : I) : ℝ)) * (ρ' - ρ)) t) = F ρ := by funext t; simp
  have g1 : (fun t : I => F (ρ + (((1 : I) : ℝ)) * (ρ' - ρ)) t) = F ρ' := by funext t; simp
  simp only [hEs, g0, g1] at key
  exact key

/-- **Half-disk steps up to the root and back** (Section 10.5, "Through the root"): the number of
steps is `J + 1` with
`2^{-J} ≤ ε`, `ε = ε_F/N_*²`; it does not depend on the family `F`. -/
theorem approach (hQ : QSmall) (hM : MotionExt) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : ℂ → ℂ → ℂ),
    Ext Y → ∀ (φ : ℂ → ℂ) (ε : ℝ) (n : ℕ) (ϑ d r₀ : ℝ)
    (F : ℝ → I → ℂ), 0 < n → 0 < ε → ε ≤ 1 / 2 → 1 / 2 ≤ r₀ → r₀ < 1 → Arm Y φ ε n ϑ d r₀ F → ∀ J
        : ℕ, 1 / 2 ^ J ≤ ε → ∀ ℓ : ℝ, 0 ≤ ℓ →
      (Arm.P φ n F r₀ ℓ → ∃ ℓ' : ℝ, 0 ≤ ℓ' ∧ ℓ' ≤ C ^ (J + 1) * (1 + ℓ) ∧ Arm.P φ n F 1 ℓ') ∧
      (Arm.P φ n F 1 ℓ → ∃ ℓ' : ℝ, 0 ≤ ℓ' ∧ ℓ' ≤ C ^ (J + 1) * (1 + ℓ) ∧ Arm.P φ n F r₀ ℓ') := by
  obtain ⟨C, hC, st⟩ := arm_step hQ hM
  refine ⟨8 * C, by linarith, ?_⟩
  intro Y hY φ ε n ϑ d r₀ F hn hε hε1 hr0 hr1 A J hJ ℓ hℓ
  set r := max r₀ ((1 + ε) / 2) with hr
  have h1 : r₀ ≤ r := le_max_left _ _
  have h2 : (1 + ε) / 2 ≤ r := le_max_right _ _
  have h3 : r ≤ 1 := max_le hr1.le (by linarith)
  have h4 : r - r₀ ≤ (1 / 2) / 2 := by
    rcases max_cases r₀ ((1 + ε) / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hr, h] <;> linarith
  have first := fun ℓ hℓ => st Y hY φ ε n ϑ d r₀ F hn A r₀ r (min (1 / 2) (1 + ε - r₀))
      le_rfl h1 h3 (lt_min (by norm_num) (by linarith))
    ((min_le_left _ _).trans hr0) (min_le_right _ _) (by
      rcases max_cases r₀ ((1 + ε) / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases min_cases (1 / 2)
          (1 + ε - r₀) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        rw [hr, h, h'] <;> linarith) ℓ hℓ
  have next : ∀ ρ ρ' ℓ : ℝ, r ≤ ρ → ρ ≤ ρ' → ρ' ≤ 1 → ρ' - ρ ≤ (1 + ε - ρ) / 2 → 0 ≤ ℓ → _ :=
      fun ρ ρ' ℓ g1 g2 g3 g4 g5 =>
    st Y hY φ ε n ϑ d r₀ F hn A ρ ρ' (1 + ε - ρ) (h1.trans g1) g2 g3 (by linarith) (by linarith)
        le_rfl g4 ℓ g5
  have hJ' : (1 + ε - r) / 2 ^ J ≤ 1 + ε - 1 := by
    calc (1 + ε - r) / 2 ^ J ≤ 1 / 2 ^ J := by gcongr; linarith
      _ ≤ _ := by linarith
  constructor
  · intro h
    obtain ⟨ℓ', g1, g2, g3⟩ := steps hC (P := Arm.P φ n F) h3 (by linarith : (1 : ℝ) < 1 + ε)
        (fun ρ ρ' ℓ a b c d e => (next ρ ρ' ℓ a b c d e).1) hJ'
      (show 0 ≤ C * (1 + ℓ) by positivity) ((first ℓ hℓ).1 h)
    refine ⟨ℓ', g1, g2.trans ?_, g3⟩
    calc (2 * C) ^ J * (1 + C * (1 + ℓ)) ≤ (8 * C) ^ J * (8 * C * (1 + ℓ)) := by gcongr <;>
        nlinarith
      _ = _ := by rw [pow_succ]; ring
  · intro h
    obtain ⟨M, g1, g2, g3⟩ := steps (C := 2 * C) (T := 1 + ε) (by linarith) (P :=
        fun ρ M => ∀ ℓ : ℝ, 0 ≤ ℓ → Arm.P φ n F ρ ℓ →
        ∃ ℓ' : ℝ, 0 ≤ ℓ' ∧ 1 + ℓ' ≤ (1 + M) * (1 + ℓ) ∧ Arm.P φ n F r ℓ') h3 (by linarith : (1 :
            ℝ) < 1 + ε)
      (fun ρ ρ' M a b c d e hM ℓ hℓ hP => by
        obtain ⟨ℓ', k1, k2, k3⟩ := hM _ (by positivity) ((next ρ ρ' ℓ a b c d hℓ).2 hP)
        refine ⟨ℓ', k1, k2.trans ?_, k3⟩
        have : 1 + C * (1 + ℓ) ≤ 2 * C * (1 + ℓ) := by nlinarith
        calc (1 + M) * (1 + C * (1 + ℓ)) ≤ (1 + M) * (2 * C * (1 + ℓ)) := by gcongr
          _ = (2 * C * (1 + M)) * (1 + ℓ) := by ring
          _ ≤ _ := by gcongr; linarith) hJ' (ℓ := 0) le_rfl (fun ℓ hℓ hP => ⟨ℓ, hℓ, by simp, hP⟩)
    obtain ⟨ℓ', k1, k2, k3⟩ := g3 ℓ hℓ h
    refine ⟨C * (1 + ℓ'), by positivity, ?_, (first ℓ' k1).2 k3⟩
    have hM : 1 + M ≤ 2 * (2 * (2 * C)) ^ J := by
      have : (1 : ℝ) ≤ (2 * (2 * C)) ^ J := one_le_pow₀ (by linarith)
      linarith
    calc C * (1 + ℓ') ≤ C * ((1 + M) * (1 + ℓ)) := by gcongr
      _ ≤ C * (2 * (2 * (2 * C)) ^ J * (1 + ℓ)) := by gcongr
      _ ≤ C * (8 * (8 * C) ^ J * (1 + ℓ)) := by
        have h7 : (2 * (2 * C)) ^ J ≤ (8 * C) ^ J := pow_le_pow_left₀ (by positivity)
            (by linarith) J
        have h8 : 0 ≤ (8 * C) ^ J := by positivity
        gcongr ?_ * (?_ * (1 + ℓ)); linarith
      _ = _ := by rw [pow_succ]; ring

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## Lemma 10.4(b): the continuous family of paths on one side of the root -/

/-- `χ = (v - i)/(v + i)` -/
noncomputable def cay (v : ℂ) : ℂ := (v - Complex.I) / (v + Complex.I)
/-- `v = i (1 + χ)/(1 - χ)` -/
noncomputable def cinv (χ : ℂ) : ℂ := Complex.I * (1 + χ) / (1 - χ)
/-- the branch of `log χ` with imaginary part in `(0, 2π)` -/
noncomputable def Lg (v : ℂ) : ℂ := log (-cay v) + π * Complex.I

lemma add_I_ne {v : ℂ} (hv : 0 ≤ v.im) : v + Complex.I ≠ 0 := fun h => by
  have := congrArg im h; simp at this; linarith

lemma cinv_cay {v : ℂ} (hv : 0 ≤ v.im) : cinv (cay v) = v := by
  have h := add_I_ne hv
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have e1 : 1 + cay v = 2 * v / (v + Complex.I) := by unfold cay; field_simp; ring
  have e2 : 1 - cay v = 2 * Complex.I / (v + Complex.I) := by unfold cay; field_simp; ring
  rw [cinv, e1, e2]; field_simp

lemma normSq_cay {v : ℂ} (hv : 0 ≤ v.im) : ‖v + Complex.I‖ ^ 2 * (1 - ‖cay v‖ ^ 2) = 4 * v.im := by
  have h := norm_pos_iff.2 (add_I_ne hv)
  rw [cay, norm_div, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp; ring

lemma norm_cay_le {v : ℂ} (hv : 0 ≤ v.im) : ‖cay v‖ ≤ 1 := by
  have h := normSq_cay hv
  have h2 : 0 < ‖v + Complex.I‖ ^ 2 := by have := norm_pos_iff.2 (add_I_ne hv); positivity
  have h3 : 0 ≤ 1 - ‖cay v‖ ^ 2 := nonneg_of_mul_nonneg_right (by rw [h]; linarith) h2
  nlinarith [norm_nonneg (cay v)]

lemma norm_cay_lt {v : ℂ} (hv : 0 < v.im) : ‖cay v‖ < 1 := by
  have h := normSq_cay hv.le
  have h2 : 0 < ‖v + Complex.I‖ ^ 2 := by have := norm_pos_iff.2 (add_I_ne hv.le); positivity
  have h3 : 0 < 1 - ‖cay v‖ ^ 2 := (mul_pos_iff_of_pos_left h2).1 (by rw [h]; linarith)
  nlinarith [norm_nonneg (cay v)]

lemma cinv_im {χ : ℂ} (h : ‖χ‖ < 1) : 0 < (cinv χ).im := by
  have h1 : 1 - χ ≠ 0 := fun h2 => by rw [← sub_eq_zero.1 h2, norm_one] at h; exact lt_irrefl _ h
  have h2 : 0 < normSq (1 - χ) := normSq_pos.2 h1
  have h3 : (cinv χ).im = (1 - normSq χ) / normSq (1 - χ) := by
    rw [cinv, div_im, eq_div_iff h2.ne']
    have h4 := normSq_apply (1 - χ)
    field_simp
    simp only [normSq_apply]; simp; ring
  rw [h3, normSq_eq_norm_sq]
  exact div_pos (by nlinarith [norm_nonneg χ]) h2

lemma exp_Lg {v : ℂ} (h : cay v ≠ 0) : exp (Lg v) = cay v := by
  rw [Lg, exp_add, exp_log (neg_ne_zero.2 h), exp_pi_mul_I]; ring

lemma Lg_re {v : ℂ} : (Lg v).re = Real.log ‖cay v‖ := by simp [Lg, log_re]

lemma Lg_im {v : ℂ} : (Lg v).im = arg (-cay v) + π := by simp [Lg, log_im]

/-- the path in the coordinate `log χ` that ends with the path `ϖ` of Lemma 10.3 -/
noncomputable def lhat (L₀ : ℂ) (ϖ : ℝ → ℂ) (t : ℝ) : ℂ :=
  L₀ + ((min (2 * t) 1 : ℝ) : ℂ) * (Lg (ϖ 0) - L₀) + (Lg (ϖ (max (2 * t - 1) 0)) - Lg (ϖ 0))

lemma lhat_first {L₀ : ℂ} {ϖ : ℝ → ℂ} {t : ℝ} (ht : t ≤ 1 / 2) : lhat L₀ ϖ t = (1 - ((2 * t : ℝ)
    : ℂ)) * L₀ + ((2 * t : ℝ) : ℂ) * Lg (ϖ 0) := by
  rw [lhat, min_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma lhat_second {L₀ : ℂ} {ϖ : ℝ → ℂ} {t : ℝ} (ht : 1 / 2 ≤ t) : lhat L₀ ϖ t = Lg (ϖ (2 * t - 1))
    := by
  rw [lhat, min_eq_right (by linarith), max_eq_left (by linarith)]; push_cast; ring

/-- the cut-off function: `1` for `q ≤ δ/4`, `0` for `q ≥ δ/2` -/
noncomputable def lam' (δ q : ℝ) : ℝ := max 0 (min 1 (2 - 4 * q / δ))

lemma lam'_mem (δ q : ℝ) : 0 ≤ lam' δ q ∧ lam' δ q ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one
    (min_le_left _ _)⟩

lemma lam'_one {δ q : ℝ} (hδ : 0 < δ) (h : q ≤ δ / 4) : lam' δ q = 1 := by
  have : 4 * q / δ ≤ 1 := by rw [div_le_one hδ]; linarith
  rw [lam', min_eq_left (by linarith), max_eq_right zero_le_one]

lemma lam'_zero' {δ q : ℝ} (hδ : 0 < δ) (h : δ / 2 ≤ q) : lam' δ q = 0 := by
  have : 2 ≤ 4 * q / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [lam', min_eq_right (by linarith), max_eq_left (by linarith)]

lemma lam'_zero {δ q : ℝ} (hδ : 0 < δ) (h : δ ≤ q) : lam' δ q = 0 := lam'_zero' hδ (by linarith)

lemma continuous_lam' (δ : ℝ) : Continuous (lam' δ) := by unfold lam'; fun_prop

/-- the inner part of the path at the parameter of modulus `q = |s|`. At `q = 0` it is given by
`Φ₀` and the path `ϖ` of Lemma 10.3. -/
noncomputable def Jf (δ : ℝ) (Ψ Φ : ℝ → ℂ → ℂ) (L₀ : ℝ → ℂ) (θ : ℝ → ℝ) (ϖ : ℝ → ℝ → ℂ)
    (x : ℝ → ℂ) (q t : ℝ) : ℂ :=
  if q ≤ 0 then (if t < 1 then Φ 0 (cinv (exp (lhat (L₀ 0) (ϖ 0) t))) else x 0)
  else Ψ q (chi q (exp ((1 - (lam' δ q : ℂ)) * ell (L₀ q) (θ q) t + (lam' δ q : ℂ) * lhat (L₀ q)
      (ϖ q) t)))

/-- **One side of the root**: the facts from which the continuous family is built. `q = |s|`, `c
q` is the parameter, `Ψ q` the closed chart of the
critical basin for `q > 0`, `Φ q = Ψ q ∘ χ⁻¹` in the coordinate `v`, and `Φ 0 = Φ₀`. -/
structure Side (Y : ℂ → ℂ → ℂ) (c : ℝ → ℂ) (n : ℕ) (ϑ d q₁ δ : ℝ) (Ψ Φ : ℝ → ℂ → ℂ) (L₀ : ℝ → ℂ)
    (θ : ℝ → ℝ) (ϖ : ℝ → ℝ → ℂ) (u x : ℝ → ℂ) :
    Prop where
  q₁_lt : q₁ < 1
  δ_pos : 0 < δ
  δ_le : δ ≤ q₁
  Ψ_cont : ContinuousOn (fun p : ℝ × ℂ => Ψ p.1 p.2) (Ioc 0 q₁ ×ˢ closedBall 0 1)
  ray_cont : ContinuousOn (fun p : ℝ × ℝ => rfun Y (c p.1) ϑ d (x p.1) p.2) (Icc 0 q₁ ×ˢ Icc 0 1)
  u_norm : ∀ q ∈ Ioc 0 q₁, ‖u q‖ = 1
  xu : ∀ q ∈ Ioc 0 q₁, x q = Ψ q (u q)
  L_cont : ContinuousOn L₀ (Icc 0 q₁)
  L_re : ∀ q ∈ Icc 0 q₁, (L₀ q).re < 0
  start : ∀ q ∈ Ioc 0 q₁, Ψ q (chi q (exp (L₀ q))) = (f (c q))^[n] 0
  start0 : Φ 0 (cinv (exp (L₀ 0))) = (f (c 0))^[n] 0
  θ_cont : ContinuousOn θ (Ioc 0 q₁)
  θu : ∀ q ∈ Ioc 0 q₁, exp (θ q * Complex.I) = chi q (u q)
  ϖ_cont : ContinuousOn (fun p : ℝ × ℝ => ϖ p.1 p.2) (Ico 0 δ ×ˢ Icc 0 1)
  ϖ_im : ∀ q ∈ Ico 0 δ, ∀ t ∈ Ico (0 : ℝ) 1, 0 < (ϖ q t).im
  ϖ_im1 : ∀ q ∈ Ico 0 δ, 0 ≤ (ϖ q 1).im
  ϖ_slit : ∀ q ∈ Ico 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, -cay (ϖ q t) ∈ slitPlane
  ϖ_θ : ∀ q ∈ Ioo 0 δ, Lg (ϖ q 1) = θ q * Complex.I
  Φ_cont : ContinuousOn (fun p : ℝ × ℂ => Φ p.1 p.2) (Ico 0 δ ×ˢ {v | 0 < v.im})
  Φ_eq : ∀ q ∈ Ioo 0 δ, ∀ v : ℂ, 0 < v.im → Φ q v = Ψ q (chi q (cay v))
  Φϖ_cont : ContinuousOn (fun p : ℝ × ℝ => if p.2 < 1 then Φ p.1 (ϖ p.1 p.2) else x p.1)
      (Ico 0 δ ×ˢ Icc 0 1)
  ray_avoid : ∀ q ∈ Icc 0 q₁, ∀ t ∈ Icc (0 : ℝ) 1, rfun Y (c q) ϑ d (x q) t ∉ Es (c q) n
  avoid0 : ∀ v : ℂ, 0 < v.im → v ≠ Complex.I → Φ 0 v ∉ Es (c 0) n
  avoid : ∀ q ∈ Ioc 0 q₁, ∀ t ∈ Icc (0 : ℝ) 1, Ψ q (chi q (exp ((1 - (lam' δ q : ℂ)) * ell (L₀ q)
      (θ q) t + (lam' δ q : ℂ) * lhat (L₀ q) (ϖ q) t))) ∉ Es (c q) n

namespace Side
variable {Y : ℂ → ℂ → ℂ} {c : ℝ → ℂ} {n : ℕ} {ϑ d q₁ δ : ℝ} {Ψ Φ : ℝ → ℂ → ℂ} {L₀ : ℝ → ℂ}
    {θ : ℝ → ℝ} {ϖ : ℝ → ℝ → ℂ} {u x : ℝ → ℂ}

lemma ϖ_im' (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Ico 0 δ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (ϖ q t).im := by
  rcases ht.2.eq_or_lt with rfl | h
  · exact S.ϖ_im1 q hq
  · exact (S.ϖ_im q hq t ⟨ht.1, h⟩).le

lemma cay_ne (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Ico 0 δ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : cay (ϖ q t) ≠ 0 := fun h => by
  have := slitPlane_ne_zero (S.ϖ_slit q hq t ht); rw [h, neg_zero] at this; exact this rfl

lemma Lg_cont (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) : ContinuousOn (fun p : ℝ × ℝ => Lg (ϖ p.1
    p.2)) (Ico 0 δ ×ˢ Icc 0 1) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => cay (ϖ p.1 p.2)) (Ico 0 δ ×ˢ Icc 0 1) :=
    (S.ϖ_cont.sub continuousOn_const).div (S.ϖ_cont.add continuousOn_const) fun p hp => add_I_ne
        (S.ϖ_im' hp.1 hp.2)
  exact (h1.neg.clog fun p hp => S.ϖ_slit _ hp.1 _ hp.2).add continuousOn_const

lemma Lg_re_le (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Ico 0 δ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (Lg (ϖ q t)).re ≤ 0 := by
  rw [Lg_re]; exact Real.log_nonpos (norm_nonneg _) (norm_cay_le (S.ϖ_im' hq ht))

lemma Lg_re_lt (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Ico 0 δ)
    : (Lg (ϖ q 0)).re < 0 := by
  rw [Lg_re]
  exact Real.log_neg (norm_pos_iff.2 (S.cay_ne hq ⟨le_rfl, zero_le_one⟩)) (norm_cay_lt (S.ϖ_im q
      hq 0 ⟨le_rfl, zero_lt_one⟩))

lemma mem_q (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Ico 0 δ) : q ∈ Icc 0 q₁ :=
    ⟨hq.1, hq.2.le.trans S.δ_le⟩

lemma lhat_re (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Ico 0 δ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (lhat (L₀ q) (ϖ q) t).re ≤ 0 ∧ (t ≤ 1 / 2 → (lhat (L₀ q) (ϖ q) t).re < 0) := by
  have key : t ≤ 1 / 2 → (lhat (L₀ q) (ϖ q) t).re < 0 := fun h => by
    have e : (lhat (L₀ q) (ϖ q) t).re = (1 - 2 * t) * (L₀ q).re + 2 * t * (Lg (ϖ q 0)).re :=
        by rw [lhat_first h]; simp
    rw [e]
    have h1 := S.L_re q (S.mem_q hq)
    have h2 := S.Lg_re_lt hq
    rcases ht.1.eq_or_lt with h3 | h3
    · rw [← h3]; linarith
    · nlinarith [mul_pos h3 (neg_pos.2 h2), mul_nonneg (show 0 ≤ 1 - 2 * t by linarith)
        (neg_pos.2 h1).le]
  refine ⟨?_, key⟩
  rcases le_total t (1 / 2) with h | h
  · exact (key h).le
  · rw [lhat_second h]; exact S.Lg_re_le hq ⟨by linarith, by linarith [ht.2]⟩

lemma lhat_cont (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) : ContinuousOn (fun p : ℝ × ℝ => lhat (L₀
    p.1) (ϖ p.1) p.2) (Ico 0 δ ×ˢ Icc 0 1) := by
  have hL : ContinuousOn (fun p : ℝ × ℝ => L₀ p.1) (Ico 0 δ ×ˢ Icc 0 1) :=
    S.L_cont.comp continuousOn_fst fun p hp => S.mem_q hp.1
  have h0 : ContinuousOn (fun p : ℝ × ℝ => Lg (ϖ p.1 0)) (Ico 0 δ ×ˢ Icc 0 1) :=
    S.Lg_cont.comp (f := fun p : ℝ × ℝ => (p.1, (0 : ℝ))) (by fun_prop) fun p hp => ⟨hp.1, le_rfl,
        zero_le_one⟩
  have h1 : ContinuousOn (fun p : ℝ × ℝ => Lg (ϖ p.1 (max (2 * p.2 - 1) 0))) (Ico 0 δ ×ˢ Icc 0 1) :=
    S.Lg_cont.comp (f := fun p : ℝ × ℝ => (p.1, max (2 * p.2 - 1) 0)) (by fun_prop) fun p hp =>
      ⟨hp.1, le_max_right _ _, max_le (by linarith [hp.2.2]) zero_le_one⟩
  have h2 : Continuous fun p : ℝ × ℝ => ((min (2 * p.2) 1 : ℝ) : ℂ) := continuous_ofReal.comp (by
      fun_prop)
  exact (hL.add (h2.continuousOn.mul (h0.sub hL))).add (h1.sub h0)

/-- the logarithm of `χ` along the path, for `q > 0` -/
lemma mix_re (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - (lam' δ q : ℂ)) * ell (L₀ q) (θ q) t + (lam' δ q : ℂ) * lhat (L₀ q) (ϖ q) t).re ≤ 0 := by
  have h1 := (ell_re (S.L_re q ⟨hq.1.le, hq.2⟩).le (θ := θ q) ht.1).2
  obtain ⟨h2, h3⟩ := lam'_mem δ q
  have e : ((1 - (lam' δ q : ℂ)) * ell (L₀ q) (θ q) t + (lam' δ q : ℂ) * lhat (L₀ q) (ϖ q) t).re =
      (1 - lam' δ q) * (ell (L₀ q) (θ q) t).re + lam' δ q * (lhat (L₀ q) (ϖ q) t).re := by simp
  rw [e]
  rcases lt_or_ge q δ with h | h
  · have h4 := (S.lhat_re ⟨hq.1.le, h⟩ ht).1
    nlinarith
  · rw [lam'_zero S.δ_pos h]; linarith

lemma J_one (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Icc 0 q₁) : Jf δ Ψ Φ L₀ θ ϖ
    x q 1 = x q := by
  rcases hq.1.eq_or_lt with rfl | h0
  · simp [Jf]
  · have hq' : q ∈ Ioc 0 q₁ := ⟨h0, hq.2⟩
    rw [Jf, ite_eq_right (not_le.2 h0)]
    have e : (1 - (lam' δ q : ℂ)) * ell (L₀ q) (θ q) 1 + (lam' δ q : ℂ) * lhat (L₀ q) (ϖ q) 1 =
        θ q * Complex.I := by
      rcases lt_or_ge q δ with h | h
      · rw [ell_one, lhat_second (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, S.ϖ_θ q ⟨h0,
          h⟩]; ring
      · rw [lam'_zero S.δ_pos h, ell_one]; push_cast; ring
    rw [e, S.θu q hq', chi_chi h0 (hq.2.trans S.q₁_lt.le) (S.u_norm q hq').le, S.xu q hq']

lemma J_zero (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Icc 0 q₁)
    : Jf δ Ψ Φ L₀ θ ϖ x q 0 = (f (c q))^[n] 0 := by
  have e0 : ∀ L v, lhat L v 0 = L := fun L v => by rw [lhat_first (by norm_num)]; simp
  rcases hq.1.eq_or_lt with rfl | h0
  · rw [Jf, ite_eq_left le_rfl, ite_eq_left zero_lt_one, e0, S.start0]
  · rw [Jf, ite_eq_right (not_le.2 h0), e0, ell_zero, show (1 - (lam' δ q : ℂ)) * L₀ q + (lam' δ q
      : ℂ) * L₀ q = L₀ q by ring, S.start q ⟨h0, hq.2⟩]

lemma J_avoid (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Icc 0 q₁) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Jf δ Ψ Φ L₀ θ ϖ x q t ∉ Es (c q) n := by
  rcases hq.1.eq_or_lt with rfl | h0
  · have hx := S.ray_avoid 0 hq 0 ⟨le_rfl, zero_le_one⟩
    rw [rfun, ite_eq_left le_rfl] at hx
    rw [Jf, ite_eq_left le_rfl]
    split_ifs with h
    · have h0' : (0 : ℝ) ∈ Ico 0 δ := ⟨le_rfl, S.δ_pos⟩
      have hne : ∀ w : ℂ, cinv (exp w) ≠ Complex.I := fun w h2 => by
        have h3 : 1 - exp w ≠ 0 := fun h3 => by
          rw [cinv, h3, div_zero] at h2
          exact I_ne_zero h2.symm
        rw [cinv, div_eq_iff h3] at h2
        have h4 := mul_left_cancel₀ I_ne_zero h2
        have h5 : 2 * exp w = 0 := by linear_combination h4
        exact mul_ne_zero (by norm_num) (exp_ne_zero w) h5
      refine S.avoid0 _ ?_ (hne _)
      rcases le_or_gt t (1 / 2) with h1 | h1
      · refine cinv_im ?_
        rw [norm_exp]; exact Real.exp_lt_one_iff.2 ((S.lhat_re h0' ht).2 h1)
      · rw [lhat_second h1.le, exp_Lg (S.cay_ne h0' ⟨by linarith, by linarith⟩), cinv_cay (S.ϖ_im'
          h0' ⟨by linarith, by linarith⟩)]
        exact S.ϖ_im 0 h0' _ ⟨by linarith, by linarith⟩
    · exact hx
  · rw [Jf, ite_eq_right (not_le.2 h0)]; exact S.avoid q ⟨h0, hq.2⟩ t ht

/-- near the root the inner part is given by `Φ` -/
lemma J_near (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {q : ℝ} (hq : q ∈ Ico 0 (δ / 4))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t ≤ 1 / 2 → Jf δ Ψ Φ L₀ θ ϖ x q t = Φ q (cinv (exp (lhat (L₀ q) (ϖ q) t)))) ∧
      (1 / 2 ≤ t →
        Jf δ Ψ Φ L₀ θ ϖ x q t = if 2 * t - 1 < 1 then Φ q (ϖ q (2 * t - 1)) else x q) :=
  by
  have hδ := S.δ_pos
  have hq' : q ∈ Ico 0 δ := ⟨hq.1, by linarith [hq.2]⟩
  have key :
    t < 1 →
      0 < (cinv (exp (lhat (L₀ q) (ϖ q) t))).im ∧
        Jf δ Ψ Φ L₀ θ ϖ x q t = Φ q (cinv (exp (lhat (L₀ q) (ϖ q) t))) :=
    fun h =>
    by
    have hlt : ‖exp (lhat (L₀ q) (ϖ q) t)‖ < 1 :=
      by
      rcases le_or_gt t (1 / 2) with h1 | h1
      · rw [norm_exp]; exact Real.exp_lt_one_iff.2 ((S.lhat_re hq' ht).2 h1)
      · rw [lhat_second h1.le, exp_Lg (S.cay_ne hq' ⟨by linarith, by linarith⟩)]
        exact norm_cay_lt (S.ϖ_im q hq' _ ⟨by linarith, by linarith⟩)
    refine ⟨cinv_im hlt, ?_⟩
    rcases hq.1.eq_or_lt with rfl | h0
    · rw [Jf, ite_eq_left le_rfl, ite_eq_left h]
    · rw [Jf, ite_eq_right (not_le.2 h0), lam'_one hδ hq.2.le,
        S.Φ_eq q ⟨h0, hq'.2⟩ _ (cinv_im hlt)]
      have h1 : 1 - exp (lhat (L₀ q) (ϖ q) t) ≠ 0 := fun h2 => by
        rw [← sub_eq_zero.1 h2, norm_one] at hlt; exact lt_irrefl _ hlt
      have h2 : cay (cinv (exp (lhat (L₀ q) (ϖ q) t))) = exp (lhat (L₀ q) (ϖ q) t) :=
        by
        have hI := I_ne_zero
        rw [cay, cinv, div_sub' h1, div_add' _ _ _ h1, div_div_div_cancel_right₀ h1,
          div_eq_iff]
        · ring
        · rw [show
              Complex.I * (1 + exp (lhat (L₀ q) (ϖ q) t)) +
                  Complex.I * (1 - exp (lhat (L₀ q) (ϖ q) t)) =
                2 * Complex.I
              by ring]
          exact mul_ne_zero two_ne_zero hI
      rw [h2]; push_cast; congr 3; ring
  constructor
  · exact fun h => (key (by linarith)).2
  · intro h
    split_ifs with h1
    · rw [(key (by linarith)).2, lhat_second h,
        exp_Lg (S.cay_ne hq' ⟨by linarith, by linarith⟩),
        cinv_cay (S.ϖ_im' hq' ⟨by linarith, by linarith⟩)]
    · have : t = 1 := by linarith [ht.2]
      rw [this, S.J_one (S.mem_q hq')]

lemma J_cont (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) : ContinuousOn (fun p : ℝ × ℝ => Jf δ Ψ Φ L₀
    θ ϖ x p.1 p.2) (Icc 0 q₁ ×ˢ Icc 0 1) := by
  have hδ := S.δ_pos
  rintro ⟨q, t⟩ ⟨hq, ht⟩
  simp only at hq ht
  rcases hq.1.eq_or_lt with rfl | h0
  · -- at the root
    have hsub : Ico 0 (δ / 4) ×ˢ Icc (0 : ℝ) 1 ⊆ Ico 0 δ ×ˢ Icc 0 1 := prod_mono
        (Ico_subset_Ico_right (by linarith)) subset_rfl
    have hA : ContinuousOn (fun p : ℝ × ℝ => Jf δ Ψ Φ L₀ θ ϖ x p.1 p.2) (Ico 0 (δ / 4)
        ×ˢ Icc 0 (1 / 2)) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 (cinv (exp (lhat (L₀ p.1) (ϖ p.1) p.2))))
          (Ico 0 (δ / 4) ×ˢ Icc 0 (1 / 2)) := by
        have hs2 : Ico 0 (δ / 4) ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ Ico 0 δ ×ˢ Icc 0 1 :=
          prod_mono (Ico_subset_Ico_right (by linarith)) (Icc_subset_Icc_right (by norm_num))
        have hlt : ∀ p ∈ Ico 0 (δ / 4) ×ˢ Icc (0 : ℝ) (1 / 2), ‖exp (lhat (L₀ p.1) (ϖ p.1)
            p.2)‖ < 1 := fun p hp => by
          rw [norm_exp]; exact Real.exp_lt_one_iff.2 ((S.lhat_re (hs2 hp).1 (hs2 hp).2).2 hp.2.2)
        have h2 : ContinuousOn (fun p : ℝ × ℝ => exp (lhat (L₀ p.1) (ϖ p.1) p.2)) (Ico 0 (δ / 4)
            ×ˢ Icc 0 (1 / 2)) := (S.lhat_cont.mono hs2).cexp
        have h3 : ContinuousOn (fun p : ℝ × ℝ => cinv (exp (lhat (L₀ p.1) (ϖ p.1) p.2)))
            (Ico 0 (δ / 4) ×ˢ Icc 0 (1 / 2)) :=
          (continuousOn_const.mul (continuousOn_const.add h2)).div (continuousOn_const.sub h2)
              fun p hp h4 => by
            have := hlt p hp; rw [← sub_eq_zero.1 h4, norm_one] at this; exact lt_irrefl _ this
        exact S.Φ_cont.comp (continuousOn_fst.prodMk h3) fun p hp => ⟨(hs2 hp).1,
            cinv_im (hlt p hp)⟩
      exact h1.congr fun p (hp : p ∈ Ico 0 (δ / 4) ×ˢ Icc (0 : ℝ) (1 / 2)) => (S.J_near hp.1
          ⟨hp.2.1, by linarith [hp.2.2]⟩).1 hp.2.2
    have hB : ContinuousOn (fun p : ℝ × ℝ => Jf δ Ψ Φ L₀ θ ϖ x p.1 p.2) (Ico 0 (δ / 4)
        ×ˢ Icc (1 / 2) 1) := by
      have h1 := S.Φϖ_cont.comp (f := fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1)) (s := Ico 0 (δ / 4)
          ×ˢ Icc (1 / 2) 1) (by fun_prop) fun p hp =>
        ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      exact h1.congr fun p (hp : p ∈ Ico 0 (δ / 4) ×ˢ Icc (1 / 2 : ℝ) 1) => (S.J_near hp.1 ⟨by
          linarith [hp.2.1], hp.2.2⟩).2 hp.2.1
    have hAB : ContinuousOn (fun p : ℝ × ℝ => Jf δ Ψ Φ L₀ θ ϖ x p.1 p.2) (Ico 0 (δ / 4)
        ×ˢ Icc 0 1) := by
      have h1 : ∀ p ∈ Ico 0 (δ / 4) ×ˢ Icc (0 : ℝ) 1, ContinuousWithinAt (fun p : ℝ × ℝ => Jf δ Ψ
          Φ L₀ θ ϖ x p.1 p.2) (Ico 0 (δ / 4) ×ˢ Icc 0 (1 / 2)) p := by
        intro p hp
        by_cases h2 : p.2 ≤ 1 / 2
        · exact hA p ⟨hp.1, hp.2.1, h2⟩
        · refine continuousWithinAt_of_notMem_closure fun h3 => h2 ?_
          exact closure_minimal (s := Ico 0 (δ / 4) ×ˢ Icc (0 : ℝ) (1 / 2)) (t :=
              {p : ℝ × ℝ | p.2 ≤ 1 / 2}) (fun p hp => hp.2.2) (isClosed_le continuous_snd
              continuous_const) h3
      have h1' : ∀ p ∈ Ico 0 (δ / 4) ×ˢ Icc (0 : ℝ) 1, ContinuousWithinAt (fun p : ℝ × ℝ => Jf δ Ψ
          Φ L₀ θ ϖ x p.1 p.2) (Ico 0 (δ / 4) ×ˢ Icc (1 / 2) 1) p := by
        intro p hp
        by_cases h2 : 1 / 2 ≤ p.2
        · exact hB p ⟨hp.1, h2, hp.2.2⟩
        · refine continuousWithinAt_of_notMem_closure fun h3 => h2 ?_
          exact closure_minimal (s := Ico 0 (δ / 4) ×ˢ Icc (1 / 2 : ℝ) 1) (t := {p : ℝ × ℝ | 1 / 2
              ≤ p.2}) (fun p hp => hp.2.1) (isClosed_le continuous_const continuous_snd) h3
      intro p hp
      have := (h1 p hp).union (h1' p hp)
      rwa [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
    refine (hAB (0, t) ⟨⟨le_rfl, by linarith⟩, ht⟩).mono_of_mem_nhdsWithin ?_
    have h1 : (Iio (δ / 4) ×ˢ (univ : Set ℝ)) ∈ 𝓝 ((0 : ℝ), t) := (isOpen_Iio.prod
        isOpen_univ).mem_nhds ⟨by simp only [mem_Iio]; linarith, mem_univ _⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with p h2 h3
    exact ⟨⟨h3.1.1, h2.1⟩, h3.2⟩
  · -- away from the root
    have hC : ContinuousOn (fun p : ℝ × ℝ => Jf δ Ψ Φ L₀ θ ϖ x p.1 p.2) (Ioc 0 q₁ ×ˢ Icc 0 1) := by
      have h2 : ContinuousOn (fun p : ℝ × ℝ => (1 - (lam' δ p.1 : ℂ)) * ell (L₀ p.1) (θ p.1)
          p.2 + (lam' δ p.1 : ℂ) * lhat (L₀ p.1) (ϖ p.1) p.2)
          (Ioc 0 q₁ ×ˢ Icc 0 1) := by
        have hl : Continuous fun p : ℝ × ℝ => (lam' δ p.1 : ℂ) := continuous_ofReal.comp
            ((continuous_lam' δ).comp continuous_fst)
        have hL : ContinuousOn (fun p : ℝ × ℝ => L₀ p.1) (Ioc 0 q₁ ×ˢ Icc 0 1) :=
            S.L_cont.comp continuousOn_fst fun p hp => ⟨hp.1.1.le, hp.1.2⟩
        have hθ : ContinuousOn (fun p : ℝ × ℝ => (θ p.1 : ℂ)) (Ioc 0 q₁ ×ˢ Icc 0 1) :=
          continuous_ofReal.comp_continuousOn (S.θ_cont.comp continuousOn_fst fun p hp => hp.1)
        have he : ContinuousOn (fun p : ℝ × ℝ => ell (L₀ p.1) (θ p.1) p.2) (Ioc 0 q₁ ×ˢ Icc 0 1)
            := by
          have m1 : Continuous fun p : ℝ × ℝ => ((min (2 * p.2) 1 : ℝ) : ℂ) :=
              continuous_ofReal.comp (by fun_prop)
          have m2 : Continuous fun p : ℝ × ℝ => ((max (2 * p.2 - 1) 0 : ℝ) : ℂ) :=
              continuous_ofReal.comp (by fun_prop)
          exact (hL.add (m1.continuousOn.mul (continuousOn_const.sub hL))).add
              (m2.continuousOn.mul ((hθ.sub continuousOn_const).mul continuousOn_const))
        refine ((continuousOn_const.sub hl.continuousOn).mul he).add ?_
        -- the second term vanishes for `q ≥ δ`
        rintro ⟨q', t'⟩ ⟨hq', ht'⟩
        simp only at hq' ht'
        rcases lt_or_ge q' δ with h | h
        · have h3 := (hl.continuousOn (s := Ico 0 δ ×ˢ Icc (0 : ℝ) 1)).mul S.lhat_cont
          refine (h3 (q', t') ⟨⟨hq'.1.le, h⟩, ht'⟩).mono_of_mem_nhdsWithin ?_
          have h1 : (Iio δ ×ˢ (univ : Set ℝ)) ∈ 𝓝 (q', t') := (isOpen_Iio.prod
              isOpen_univ).mem_nhds ⟨h, mem_univ _⟩
          filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with p h2 h3
          exact ⟨⟨h3.1.1.le, h2.1⟩, h3.2⟩
        · refine ContinuousAt.continuousWithinAt ?_
          refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          have h1 : (Ioi (δ / 2) ×ˢ (univ : Set ℝ)) ∈ 𝓝 (q', t') :=
            (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨by simp only [mem_Ioi]; linarith, mem_univ _⟩
          filter_upwards [h1] with p h2
          rw [lam'_zero' hδ (mem_Ioi.1 h2.1).le]; push_cast; ring
      have h3 : ContinuousOn (fun p : ℝ × ℝ => chi p.1 (exp ((1 - (lam' δ p.1 : ℂ)) * ell (L₀ p.1)
          (θ p.1) p.2 + (lam' δ p.1 : ℂ) * lhat (L₀ p.1) (ϖ p.1) p.2)))
          (Ioc 0 q₁ ×ˢ Icc 0 1) := by
        have h4 := h2.cexp
        have h5 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) (Ioc 0 q₁ ×ˢ Icc 0 1) :=
            (continuous_ofReal.comp continuous_fst).continuousOn
        exact ((continuousOn_const.sub h4).sub (h5.mul (continuousOn_const.add h4))).div
            ((continuousOn_const.sub h4).add (h5.mul (continuousOn_const.add h4)))
          fun p hp => chi_den_ne hp.1.1 (hp.1.2.trans S.q₁_lt.le) (norm_exp_le (S.mix_re hp.1 hp.2))
      refine (S.Ψ_cont.comp (continuousOn_fst.prodMk h3) fun p hp => ⟨hp.1,
          mem_closedBall_zero_iff.2
        (norm_chi_le hp.1.1 (hp.1.2.trans S.q₁_lt.le) (norm_exp_le (S.mix_re hp.1 hp.2)))⟩).congr
            fun p hp => ?_
      simp only [Jf]; rw [ite_eq_right (not_le.2 hp.1.1)]; rfl
    refine (hC (q, t) ⟨⟨h0, hq.2⟩, ht⟩).mono_of_mem_nhdsWithin ?_
    have h1 : (Ioi 0 ×ˢ (univ : Set ℝ)) ∈ 𝓝 (q, t) := (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨h0,
        mem_univ _⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with p h2 h3
    exact ⟨⟨h2.1, h3.1.2⟩, h3.2⟩

end Side

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-- the family of paths of Lemma 10.4(b) on one side of the root -/
noncomputable def Ff (Y : ℂ → ℂ → ℂ) (c : ℝ → ℂ) (ϑ d δ : ℝ) (Ψ Φ : ℝ → ℂ → ℂ) (L₀ : ℝ → ℂ)
    (θ : ℝ → ℝ) (ϖ : ℝ → ℝ → ℂ) (x : ℝ → ℂ)
    (q : ℝ) (t : I) : ℂ :=
  if (t : ℝ) ≤ 1 / 2 then Jf δ Ψ Φ L₀ θ ϖ x q (2 * t) else rfun Y (c q) ϑ d (x q) (2 * t - 1)

/-- `|s|` as a function of the modulus `ρ = (1 - s²)/(1 + s²)` of the multiplier -/
noncomputable def qr (ρ : ℝ) : ℝ := Real.sqrt ((1 - ρ) / (1 + ρ))

lemma rs_qr {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) : rs (qr ρ) = ρ := by
  have h2 : 0 ≤ (1 - ρ) / (1 + ρ) := div_nonneg (by linarith) (by linarith)
  have h3 : 1 + ρ ≠ 0 := by positivity
  rw [rs, qr, Real.sq_sqrt h2]; field_simp; ring

lemma qr_rs {q : ℝ} (h0 : 0 ≤ q) : qr (rs q) = q := by
  have h1 : (1 - rs q) / (1 + rs q) = q ^ 2 := by rw [rs]; field_simp; ring
  rw [qr, h1, Real.sqrt_sq h0]

lemma qr_mem {q₁ ρ : ℝ} (h0 : 0 ≤ q₁) (h1 : q₁ < 1) (hρ : ρ ∈ Icc (rs q₁) 1) : qr ρ ∈ Icc 0 q₁ := by
  have hr : 0 < rs q₁ := by unfold rs; apply div_pos <;> nlinarith
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [← qr_rs h0]
  unfold qr
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by linarith [hρ.1]) (by linarith)]
  nlinarith [hρ.1]

lemma qr_cont : ContinuousOn qr (Ioi 0) :=
  ((continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
      fun x hx => by
    have h : (0 : ℝ) < x := hx
    change 1 + x ≠ 0
    positivity).sqrt

/-- gluing two families of paths -/
lemma glue_cont {j g : ℝ → ℝ → ℂ} {A : ℝ} (hj : ContinuousOn (fun p : ℝ × ℝ => j p.1 p.2)
    (Icc 0 A ×ˢ Icc 0 1))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 A ×ˢ Icc 0 1)) (hjg : ∀ q ∈ Icc 0 A,
        j q 1 = g q 0) :
    ContinuousOn (fun p : ℝ × I => if (p.2 : ℝ) ≤ 1 / 2 then j p.1 (2 * p.2) else g p.1 (2 * p.2 -
        1)) (Icc 0 A ×ˢ univ) := by
  have e1 : Continuous fun p : ℝ × I => (p.1, 2 * (p.2 : ℝ)) :=
    continuous_fst.prodMk (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))
  have e2 : Continuous fun p : ℝ × I => (p.1, 2 * (p.2 : ℝ) - 1) :=
    continuous_fst.prodMk ((continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub
        continuous_const)
  have h1 : ContinuousOn (fun p : ℝ × I => j p.1 (2 * (p.2 : ℝ))) (Icc 0 A ×ˢ {t : I | (t : ℝ)
      ≤ 1 / 2}) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ => j p.1 p.2) hj e1.continuousOn fun p hp => by
      have h3 : (p.2 : ℝ) ≤ 1 / 2 := hp.2
      have h4 := p.2.property.1
      exact ⟨hp.1, by change 0 ≤ 2 * (p.2 : ℝ); linarith, by change 2 * (p.2 : ℝ) ≤ 1; linarith⟩
  have h2 : ContinuousOn (fun p : ℝ × I => g p.1 (2 * (p.2 : ℝ) - 1)) (Icc 0 A ×ˢ {t : I | 1 / 2 ≤
      (t : ℝ)}) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ => g p.1 p.2) hg e2.continuousOn fun p hp => by
      have h3 : 1 / 2 ≤ (p.2 : ℝ) := hp.2
      have h4 := p.2.property.2
      exact ⟨hp.1, by change 0 ≤ 2 * (p.2 : ℝ) - 1; linarith,
        by change 2 * (p.2 : ℝ) - 1 ≤ 1; linarith⟩
  have h1' := h1.congr (g := fun p : ℝ × I => if (p.2 : ℝ) ≤ 1 / 2 then j p.1 (2 * p.2)
      else g p.1 (2 * p.2 - 1)) fun p hp =>
    ite_eq_left (show (p.2 : ℝ) ≤ 1 / 2 from hp.2)
  have h2' := h2.congr (g := fun p : ℝ × I => if (p.2 : ℝ) ≤ 1 / 2 then j p.1 (2 * p.2)
      else g p.1 (2 * p.2 - 1)) fun p hp => by
    have h3 : 1 / 2 ≤ (p.2 : ℝ) := hp.2
    change (if (p.2 : ℝ) ≤ 1 / 2 then j p.1 (2 * p.2) else g p.1 (2 * p.2 - 1)) =
      g p.1 (2 * p.2 - 1)
    split_ifs with h
    · have h4 : (p.2 : ℝ) = 1 / 2 := le_antisymm h h3
      rw [h4, show 2 * (1 / 2 : ℝ) = 1 by norm_num, sub_self]; exact hjg _ hp.1
    · rfl
  have hc1 : IsClosed {t : I | (t : ℝ) ≤ 1 / 2} := isClosed_le continuous_subtypeVal
      continuous_const
  have hc2 : IsClosed {t : I | 1 / 2 ≤ (t : ℝ)} := isClosed_le continuous_const
      continuous_subtypeVal
  have := h1'.union_of_isClosed h2' (isClosed_Icc.prod hc1) (isClosed_Icc.prod hc2)
  refine this.mono fun p hp => ?_
  rcases le_total (p.2 : ℝ) (1 / 2) with h | h
  · exact Or.inl ⟨hp.1, h⟩
  · exact Or.inr ⟨hp.1, h⟩

section
variable {Y : ℂ → ℂ → ℂ} {c : ℝ → ℂ} {n : ℕ} {ϑ d q₁ δ : ℝ} {Ψ Φ : ℝ → ℂ → ℂ} {L₀ : ℝ → ℂ}
    {θ : ℝ → ℝ} {ϖ : ℝ → ℝ → ℂ} {u x : ℝ → ℂ}

lemma Side.F_cont (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) :
    ContinuousOn (fun p : ℝ × I => Ff Y c ϑ d δ Ψ Φ L₀ θ ϖ x p.1 p.2) (Icc 0 q₁ ×ˢ univ) := by
  have h := glue_cont (g := fun q t => rfun Y (c q) ϑ d (x q) t) S.J_cont S.ray_cont fun q hq => by
    rw [S.J_one hq, rfun, ite_eq_left le_rfl]
  exact h

/-- the family as data for the half-disk steps -/
theorem Side.arm (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) {φ : ℂ → ℂ} {ε : ℝ} (hφ :
    DifferentiableOn ℂ φ (ball 0 (1 + ε)))
    (hinj : ∀ μ : ℂ, μ ≠ 0 → ‖μ‖ < 1 + ε → InjOn (fun i : ℕ => (f (φ μ))^[i] 0) (Iic n))
    (hgr : ∀ μ : ℂ, μ ≠ 0 → ‖μ‖ < 1 + ε → 2 ^ n * Gr (φ μ) 0 < (2 : ℝ) ^ (-d)) (hc : ∀ q ∈ Icc 0
        q₁, φ (rs q : ℂ) = c q) :
    Arm Y φ ε n ϑ d (rs q₁) fun ρ => Ff Y c ϑ d δ Ψ Φ L₀ θ ϖ x (qr ρ) := by
  have h0 : 0 < q₁ := S.δ_pos.trans_le S.δ_le
  have hr : 0 < rs q₁ := (rs_mem h0 S.q₁_lt).1
  have hq := fun ρ hρ => qr_mem (ρ := ρ) h0.le S.q₁_lt hρ
  have hcq : ∀ ρ ∈ Icc (rs q₁) 1, φ (ρ : ℂ) = c (qr ρ) := fun ρ hρ => by
    rw [← hc _ (hq ρ hρ), rs_qr (hr.trans_le hρ.1) hρ.2]
  refine ⟨hφ, hinj, hgr, ?_, fun ρ hρ => ?_, fun ρ hρ => ?_, fun ρ hρ t => ?_⟩
  · refine S.F_cont.comp (f := fun p : ℝ × I => (qr p.1, p.2)) ?_ fun p hp => ⟨hq _ hp.1,
      mem_univ _⟩
    exact (qr_cont.comp (f := fun p : ℝ × I => p.1) (s := Icc (rs q₁) 1 ×ˢ univ) continuousOn_fst
      fun p hp => hr.trans_le hp.1.1).prodMk continuousOn_snd
  · rw [hcq ρ hρ, Ff, ite_eq_left (by norm_num), Icc.coe_zero, mul_zero, S.J_zero (hq ρ hρ)]
  · rw [hcq ρ hρ, Ff, ite_eq_right (by norm_num), Icc.coe_one, show (2 : ℝ) * 1 - 1 =
      1 by norm_num, rfun, ite_eq_right (by norm_num)]
    norm_num
  · rw [hcq ρ hρ, Ff]
    split_ifs with h
    · exact S.J_avoid (hq ρ hρ) ⟨by linarith [t.property.1], by linarith⟩
    · exact S.ray_avoid _ (hq ρ hρ) _ ⟨by linarith [not_le.1 h], by linarith [t.property.2]⟩

lemma Side.F_end (S : Side Y c n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x) :
    Ff Y c ϑ d δ Ψ Φ L₀ θ ϖ x q₁ = gf Y (c q₁) ϑ d (Ψ q₁) q₁ (L₀ q₁) (θ q₁) (u q₁) := by
  have h0 : 0 < q₁ := S.δ_pos.trans_le S.δ_le
  funext t
  unfold Ff gf
  split_ifs
  · rw [Jf, ite_eq_right (not_le.2 h0), lam'_zero S.δ_pos S.δ_le, kap]; push_cast; congr 3; ring
  · rw [S.xu q₁ ⟨h0, le_rfl⟩]
end

/-- **Through the root** (Section 10.5). The class of `Γ_{-s₀}` is transported to `s₁` with `2 (J
+ 1)` steps, `2^{-J} ≤ ε`. -/
theorem stage_D (hQ : QSmall) (hM : MotionExt) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : ℂ → ℂ → ℂ),
    Ext Y → ∀ (φ φ' : ℂ → ℂ) (ε : ℝ) (n : ℕ) (ϑ d : ℝ), 0 < n →
    0 < ε → ε ≤ 1 / 2 → φ 1 = φ' 1 → (∀ μ : ℂ, ‖μ‖ < 1 + ε → DifferentiableAt ℂ φ μ ∧
        DifferentiableAt ℂ φ' μ) →
    (∀ μ : ℂ, μ ≠ 0 → ‖μ‖ < 1 + ε → InjOn (fun i : ℕ => (f (φ μ))^[i] 0) (Iic n) ∧ InjOn (fun i :
        ℕ => (f (φ' μ))^[i] 0) (Iic n) ∧
      2 ^ n * Gr (φ μ) 0 < (2 : ℝ) ^ (-d) ∧ 2 ^ n * Gr (φ' μ) 0 < (2 : ℝ) ^ (-d)) →
    ∀ (q₁ q₁' δ δ' : ℝ) (Ψ Φ Ψ' Φ' : ℝ → ℂ → ℂ) (L₀ L₀' : ℝ → ℂ) (θ θ' : ℝ → ℝ) (ϖ ϖ' : ℝ → ℝ → ℂ)
        (u x u' x' : ℝ → ℂ),
    1 / 2 ≤ rs q₁ → 1 / 2 ≤ rs q₁' →
    Side Y (fun q => φ (rs q : ℂ)) n ϑ d q₁ δ Ψ Φ L₀ θ ϖ u x → Side Y (fun q => φ' (rs q : ℂ))
        n ϑ d q₁' δ' Ψ' Φ' L₀' θ' ϖ' u' x' →
    Φ 0 = Φ' 0 → L₀ 0 = L₀' 0 → ϖ 0 = ϖ' 0 → x 0 = x' 0 → ∀ J : ℕ, 1 / 2 ^ J ≤ ε → ∀ ℓ : ℝ, 0 ≤ ℓ →
      Cls (Es (φ (rs q₁ : ℂ)) n)ᶜ (ed (Es (φ (rs q₁ : ℂ)) n)) (gf Y (φ (rs q₁ : ℂ)) ϑ d (Ψ q₁)
          q₁ (L₀ q₁) (θ q₁) (u q₁)) ℓ →
      ∃ ℓ' : ℝ, 0 ≤ ℓ' ∧ ℓ' ≤ C ^ (J + 1) * (1 + ℓ) ∧ Cls (Es (φ' (rs q₁' : ℂ)) n)ᶜ (ed (Es (φ'
          (rs q₁' : ℂ)) n))
        (gf Y (φ' (rs q₁' : ℂ)) ϑ d (Ψ' q₁') q₁' (L₀' q₁') (θ' q₁') (u' q₁')) ℓ' := by
  obtain ⟨C, hC, ap⟩ := approach hQ hM
  refine ⟨2 * C ^ 2, by nlinarith, ?_⟩
  intro Y hY φ φ' ε n ϑ d hn hε hε1 h11 hdiff hgen q₁ q₁' δ δ' Ψ Φ Ψ' Φ' L₀ L₀' θ θ' ϖ ϖ' u x u'
      x' hr hr' S S' e1 e2 e3 e4 J hJ ℓ hℓ hcl
  have h0 : 0 < q₁ := S.δ_pos.trans_le S.δ_le
  have h0' : 0 < q₁' := S'.δ_pos.trans_le S'.δ_le
  have A := S.arm (φ := φ) (ε := ε) (fun μ hμ => (hdiff μ (mem_ball_zero_iff.1
      hμ)).1.differentiableWithinAt) (fun μ a b => (hgen μ a b).1)
    (fun μ a b => (hgen μ a b).2.2.1) fun q _ => rfl
  have A' := S'.arm (φ := φ') (ε := ε) (fun μ hμ => (hdiff μ (mem_ball_zero_iff.1
      hμ)).2.differentiableWithinAt) (fun μ a b => (hgen μ a b).2.1)
    (fun μ a b => (hgen μ a b).2.2.2) fun q _ => rfl
  obtain ⟨ℓ₁, g1, g2, g3⟩ := (ap Y hY φ ε n ϑ d (rs q₁) _ hn hε hε1 hr (rs_mem h0 S.q₁_lt).2 A J
      hJ ℓ hℓ).1 (by
    simp only [Arm.P, qr_rs h0.le]; rw [S.F_end]; exact hcl)
  have hq1 : qr 1 = 0 := by simp [qr]
  have hrs0 : rs 0 = 1 := by simp [rs]
  have heq : Ff Y (fun q => φ (rs q : ℂ)) ϑ d δ Ψ Φ L₀ θ ϖ x 0 = Ff Y (fun q => φ' (rs q : ℂ))
      ϑ d δ' Ψ' Φ' L₀' θ' ϖ' x' 0 := by
    funext t
    simp only [Ff, Jf, le_refl, ite_true, e1, e2, e3, e4, hrs0, ofReal_one, h11]
  obtain ⟨ℓ₂, k1, k2, k3⟩ := (ap Y hY φ' ε n ϑ d (rs q₁') _ hn hε hε1 hr' (rs_mem h0' S'.q₁_lt).2
      A' J hJ ℓ₁ g1).2 (by
    simp only [Arm.P, hq1] at g3 ⊢; rw [← heq]; push_cast at g3 ⊢; rw [← h11]; exact g3)
  refine ⟨ℓ₂, k1, k2.trans ?_, ?_⟩
  · have hCJ : 1 ≤ C ^ (J + 1) := one_le_pow₀ hC
    calc C ^ (J + 1) * (1 + ℓ₁) ≤ C ^ (J + 1) * (1 + C ^ (J + 1) * (1 + ℓ)) := by gcongr
      _ ≤ C ^ (J + 1) * (2 * C ^ (J + 1) * (1 + ℓ)) := by gcongr; nlinarith
      _ = 2 * (C ^ 2) ^ (J + 1) * (1 + ℓ) := by rw [← pow_mul, mul_comm 2 (J + 1), pow_mul]; ring
      _ ≤ (2 * C ^ 2) ^ (J + 1) * (1 + ℓ) := by
        rw [mul_pow]
        have : (2 : ℝ) ≤ 2 ^ (J + 1) := by
          rw [pow_succ]
          have := one_le_pow₀ (M₀ := ℝ) one_le_two (n := J)
          linarith
        gcongr
  · simp only [Arm.P, qr_rs h0'.le] at k3; rw [S'.F_end] at k3; exact k3

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The data of one side from Lemma 10.4(a) and Lemma 10.3 -/

/-- the first leg stays away from `χ = 1` -/
lemma leg_far' {L₀ : ℂ} (h3 : L₀.re ≤ 0) (h5 : ‖exp L₀‖ ≤ 36 / 100) (h2 : |L₀.im| ≤ π / 2)
    {θ t : ℝ} (_h0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    28 / 100 ≤ ‖exp (ell L₀ θ t) - 1‖ := by
  have hre : (ell L₀ θ t).re = L₀.re * (1 - 2 * t) := by rw [ell_first ht]; simp; ring
  have him : (ell L₀ θ t).im = (1 - 2 * t) * L₀.im + 2 * t * π := by rw [ell_first ht]; simp; ring
  have hpi := Real.pi_pos
  rcases le_total (2 * t) (2 / 3) with h | h
  · have h6 : ‖exp (ell L₀ θ t)‖ ^ 3 ≤ (72 / 100) ^ 3 := by
      rw [norm_exp, ← Real.exp_natCast_mul, hre]
      have : Real.exp (((3 : ℕ) : ℝ) * (L₀.re * (1 - 2 * t))) ≤ Real.exp L₀.re :=
          Real.exp_le_exp.2 (by push_cast; nlinarith)
      rw [← norm_exp] at this
      refine this.trans (h5.trans (by norm_num))
    have h7 := le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) h6
    have h8 := norm_sub_norm_le (1 : ℂ) (exp (ell L₀ θ t))
    rw [norm_one, norm_sub_rev] at h8; linarith
  · have h6 := abs_le.1 h2
    have h7 : Real.cos (ell L₀ θ t).im ≤ 0 := by
      refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_ <;> rw [him] <;> nlinarith
    have h8 : (exp (ell L₀ θ t) - 1).re ≤ -1 := by
      rw [sub_re, exp_re, one_re]; nlinarith [Real.exp_pos (ell L₀ θ t).re]
    have h9 := abs_re_le_norm (exp (ell L₀ θ t) - 1)
    have h10 := neg_abs_le (exp (ell L₀ θ t) - 1).re
    linarith

/-- the region of the logarithms of `χ` that stay away from `χ = 1` -/
def Reg (ε : ℝ) : Set ℂ := {L | L.re ≤ 0 ∧ ε ≤ L.im - 10 * L.re ∧ ε ≤ 2 * π - L.im - 10 * L.re}

lemma convex_Reg (ε : ℝ) : Convex ℝ (Reg ε) := by
  intro a ha b hb s t hs ht hst
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  have hs' : s = 1 - t := by linarith
  subst hs'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re,
      ofReal_im, zero_mul, sub_zero, add_zero] <;> nlinarith

lemma Reg_far {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : η ≤ ε / 100) {L : ℂ} (hL : L ∈ Reg ε)
    (h : ‖exp L - 1‖ ≤ η) : False := by
  obtain ⟨h1, h2, h3⟩ := hL
  have hη0 : 0 ≤ η := (norm_nonneg _).trans h
  have h4 := norm_sub_norm_le (1 : ℂ) (exp L)
  rw [norm_one, norm_sub_rev, norm_exp] at h4
  have h5 : 1 - η ≤ Real.exp L.re := by linarith
  have h6 : -2 * η ≤ L.re := by
    by_contra! h7
    have h8 : Real.exp L.re < Real.exp (-2 * η) := Real.exp_lt_exp.2 h7
    have h9 : Real.exp (-2 * η) ≤ 1 / (1 + 2 * η) := by
      rw [show -2 * η = -(2 * η) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * η)])
    have h10 : 1 / (1 + 2 * η) ≤ 1 - η := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have h7 : ε / 2 ≤ L.im := by linarith
  have h8 : L.im ≤ 2 * π - ε / 2 := by linarith
  have hpi := Real.pi_gt_three
  -- the cosine
  have h9 : Real.cos L.im ≤ Real.cos (ε / 2) := by
    rcases le_total L.im π with h10 | h10
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h10 h7
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h10 : Real.cos (ε / 2) ≤ 1 - 2 / π ^ 2 * (ε / 2) ^ 2 := Real.cos_le_one_sub_mul_cos_sq (by
      rw [abs_of_pos (by linarith)]; linarith)
  have h11 : ‖exp L - 1‖ ^ 2 = Real.exp L.re ^ 2 - 2 * Real.exp L.re * Real.cos L.im + 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, sub_im, exp_re, exp_im, one_re, one_im]
    have := Real.sin_sq_add_cos_sq L.im
    linear_combination (Real.exp L.re) ^ 2 * this
  have h12 : ‖exp L - 1‖ ^ 2 ≤ η ^ 2 := by gcongr
  have h13 : 1 / 8 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [Real.pi_lt_four]
  have h14 : 99 / 100 ≤ Real.exp L.re := by linarith
  have h15 : Real.cos L.im ≤ 1 - 1 / 8 * (ε / 2) ^ 2 := by nlinarith [sq_nonneg (ε / 2)]
  rw [h11] at h12
  have h16 : η ^ 2 ≤ (ε / 100) ^ 2 := by gcongr
  nlinarith [sq_nonneg (Real.exp L.re - 1), sq_pos_of_pos hε]

lemma chi_contOn {α : Type*} [TopologicalSpace α] {g : α → ℝ} {b : α → ℂ} {s : Set α}
    (hg : ContinuousOn g s) (hb : ContinuousOn b s)
    (h0 : ∀ a ∈ s, 0 < g a) (h1 : ∀ a ∈ s, g a ≤ 1) (h2 : ∀ a ∈ s, ‖b a‖ ≤ 1) : ContinuousOn (fun
        a => chi (g a) (b a)) s := by
  have hg' : ContinuousOn (fun a => (g a : ℂ)) s := continuous_ofReal.comp_continuousOn hg
  exact ((continuousOn_const.sub hb).sub (hg'.mul (continuousOn_const.add hb))).div
      ((continuousOn_const.sub hb).add (hg'.mul (continuousOn_const.add hb)))
    fun a ha => chi_den_ne (h0 a ha) (h1 a ha) (h2 a ha)

lemma cay_contOn {α : Type*} [TopologicalSpace α] {b : α → ℂ} {s : Set α} (hb : ContinuousOn b s)
    (h : ∀ a ∈ s, 0 ≤ (b a).im) :
    ContinuousOn (fun a => cay (b a)) s :=
  (hb.sub continuousOn_const).div (hb.add continuousOn_const) fun a ha => add_I_ne (h a ha)

/-- the inverse of a family of injective maps of a compact set is continuous -/
lemma cont_inv {Ψ : ℝ → ℂ → ℂ} {S : Set ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hc : ContinuousOn (fun p : ℝ × ℂ => Ψ p.1 p.2) (S ×ˢ K)) (hi : ∀ q ∈ S, InjOn (Ψ q) K)
    {u x : ℝ → ℂ} (hu : ∀ q ∈ S, u q ∈ K) (hx : ContinuousOn x S)
    (h : ∀ q ∈ S, x q = Ψ q (u q)) : ContinuousOn u S :=
  by
  intro q hq
  refine
    hK.tendsto_nhds_of_unique_mapClusterPt
      (by filter_upwards [self_mem_nhdsWithin] with q' hq' using hu q' hq') fun w hw hcl =>
      ?_
  refine hi q hq hw (hu q hq) ?_
  rw [← h q hq]
    -- a subfilter along which `u` tends to `w`
  obtain ⟨F, hF, hFu⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have h1 : Tendsto (fun q' => (q', u q')) F (𝓝[S ×ˢ K] (q, w)) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨(tendsto_id'.2 (hF.trans nhdsWithin_le_nhds)).prodMk_nhds hFu, ?_⟩
    filter_upwards [hF self_mem_nhdsWithin] with q' hq'
    exact ⟨hq', hu q' hq'⟩
  have h2 : Tendsto (fun q' => Ψ q' (u q')) F (𝓝 (Ψ q w)) :=
    (hc (q, w) ⟨hq, hw⟩).tendsto.comp h1
  have h3 : Tendsto x F (𝓝 (x q)) := (hx q hq).tendsto.mono_left hF
  refine tendsto_nhds_unique (h2.congr' ?_) h3
  filter_upwards [hF self_mem_nhdsWithin] with q' hq'
  exact (h q' hq').symm

/-- `Φ_s`, with `Φ_0` at `s = 0`, on one side of the root -/
noncomputable def Phq (Ψ : ℝ → ℂ → ℂ) (Φ₀ : ℂ → ℂ) (q : ℝ) (v : ℂ) : ℂ := if q ≤ 0 then Φ₀ v else
    Ψ q (chi q (cay v))

/-- the paths `ϖ_s` of Lemma 10.3 on one side of the root, `0 ≤ |s| < δ`, within `ε` of `v_*` -/
structure Tail (Ψ : ℝ → ℂ → ℂ) (Φ₀ : ℂ → ℂ) (x : ℝ → ℂ) (vs ε δ : ℝ) (ϖ : ℝ → ℝ → ℂ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => ϖ p.1 p.2) (Ico 0 δ ×ˢ Icc 0 1)
  near : ∀ q ∈ Ico 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, ‖ϖ q t - vs‖ < ε
  im : ∀ q ∈ Ico 0 δ, ∀ t ∈ Ico (0 : ℝ) 1, 0 < (ϖ q t).im
  im1 : ∀ q ∈ Ico 0 δ, (ϖ q 1).im = 0
  stop : ∀ q ∈ Ioo 0 δ, Ψ q (chi q (cay (ϖ q 1))) = x q
  img_cont : ContinuousOn (fun p : ℝ × ℝ => if p.2 < 1 then Phq Ψ Φ₀ p.1 (ϖ p.1 p.2) else x p.1)
      (Ico 0 δ ×ˢ Icc 0 1)

/-- the data of one side of the root, before the choice of the paths `ϖ_s`; `w q = χ(z_n)`, `e q`
is the cut in the coordinate `χ` -/
structure Pre (Y : ℂ → ℂ → ℂ) (c : ℝ → ℂ) (n : ℕ) (ϑ d q₁ M : ℝ) (Ψ : ℝ → ℂ → ℂ) (Φ₀ : ℂ → ℂ)
    (w e u x : ℝ → ℂ) : Prop where
  q₁_pos : 0 < q₁
  q₁_lt : q₁ < 1
  M_pos : 0 < M
  chart : ∀ q ∈ Ioc 0 q₁, JordanChart (Ψ q)
  Ψ_cont : ContinuousOn (fun p : ℝ × ℂ => Ψ p.1 p.2) (Ioc 0 q₁ ×ˢ closedBall 0 1)
  ray_cont : ContinuousOn (fun p : ℝ × ℝ => rfun Y (c p.1) ϑ d (x p.1) p.2) (Icc 0 q₁ ×ˢ Icc 0 1)
  u_norm : ∀ q ∈ Ioc 0 q₁, ‖u q‖ = 1
  xu : ∀ q ∈ Ioc 0 q₁, x q = Ψ q (u q)
  w_cont : ContinuousOn w (Icc 0 q₁)
  w_re : ∀ q ∈ Icc 0 q₁, 0 < (w q).re
  w_le : ∀ q ∈ Icc 0 q₁, ‖w q‖ ≤ 36 / 100
  start : ∀ q ∈ Ioc 0 q₁, Ψ q (chi q (w q)) = (f (c q))^[n] 0
  start0 : Φ₀ (cinv (w 0)) = (f (c 0))^[n] 0
  e_cont : ContinuousOn e (Ioc 0 q₁)
  e_norm : ∀ q ∈ Ioc 0 q₁, ‖e q‖ = 1
  e_M : ∀ q ∈ Ioc 0 q₁, ‖e q - 1‖ ≤ M * q
  e_le : ∀ q ∈ Ioc 0 q₁, ‖e q - 1‖ ≤ 1 / 50
  e_ne : ∀ q ∈ Ioc 0 q₁, chi q (u q) ≠ e q
  marks : ∀ q ∈ Ioc 0 q₁, ∀ b ∈ closedBall (0 : ℂ) 1, Ψ q b ∈ Es (c q) n →
    ‖b‖ < 1 ∧ (chi q b = 0 ∨ (‖chi q b - 1‖ ≤ M * q ∧ ‖chi q b - 1‖ ≤ 1 / 50))
  ray_avoid : ∀ q ∈ Icc 0 q₁, ∀ t ∈ Icc (0 : ℝ) 1, rfun Y (c q) ϑ d (x q) t ∉ Es (c q) n
  avoid0 : ∀ v : ℂ, 0 < v.im → v ≠ Complex.I → Φ₀ v ∉ Es (c 0) n
  Φ₀_cont : ContinuousOn Φ₀ {v | 0 < v.im}
  lim : TendstoLocallyUniformlyOn (fun q v => Ψ q (chi q (cay v))) Φ₀ (𝓝[>] 0) {v | 0 < v.im}

/-- the lift of the argument of `χ(x_s)` that avoids the cut -/
noncomputable def thq (e u : ℝ → ℂ) (q : ℝ) : ℝ := arg (-(chi q (u q)) / e q) + π + arg (e q)

namespace Pre
variable {Y : ℂ → ℂ → ℂ} {c : ℝ → ℂ} {n : ℕ} {ϑ d q₁ M : ℝ} {Ψ : ℝ → ℂ → ℂ} {Φ₀ : ℂ → ℂ}
    {w e u x : ℝ → ℂ}

lemma le_one (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) : q ≤ 1 :=
    hq.2.trans P.q₁_lt.le

lemma chi_u (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) : ‖chi q (u q)‖ = 1 :=
  norm_chi_eq hq.1 (P.le_one hq) (P.u_norm q hq)

lemma exp_thq (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) : exp (thq e u q *
    Complex.I) = chi q (u q) := by
  have he := P.e_norm q hq
  have he0 : e q ≠ 0 := norm_pos_iff.1 (by rw [he]; exact one_pos)
  have h1 : ‖-(chi q (u q)) / e q‖ = 1 := by rw [norm_div, norm_neg, P.chi_u hq, he, div_one]
  have h2 := norm_mul_exp_arg_mul_I (-(chi q (u q)) / e q)
  have h3 := norm_mul_exp_arg_mul_I (e q)
  rw [h1, ofReal_one, one_mul] at h2
  rw [he, ofReal_one, one_mul] at h3
  rw [thq]; push_cast
  rw [add_mul, add_mul, exp_add, exp_add, h2, h3, exp_pi_mul_I]; field_simp

lemma thq_abs (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) : |thq e u q| ≤ 10
    := by
  have h1 := abs_le.1 (abs_arg_le_pi (-(chi q (u q)) / e q))
  have hre : 0 < (e q).re := by
    have := P.e_le q hq
    have h2 := abs_re_le_norm (e q - 1)
    rw [sub_re, one_re] at h2
    have := (abs_le.1 (h2.trans this)).1; linarith
  have h2 := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre.le)
  have := Real.pi_lt_d2
  rw [thq, abs_le]; constructor <;> linarith

lemma u_cont (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) : ContinuousOn u (Ioc 0 q₁) := by
  have hx : ContinuousOn x (Icc 0 q₁) := by
    have h1 := P.ray_cont.comp (f := fun q : ℝ => (q, (0 : ℝ))) (s := Icc 0 q₁) (by fun_prop)
        fun q hq => ⟨hq, le_rfl, zero_le_one⟩
    refine h1.congr fun q hq => ?_
    simp [rfun]
  exact cont_inv (isCompact_closedBall _ _) P.Ψ_cont (fun q hq => (P.chart q hq).inj)
      (fun q hq => mem_closedBall_zero_iff.2 (P.u_norm q hq).le)
    (hx.mono Ioc_subset_Icc_self) P.xu

lemma chi_u_cont (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) : ContinuousOn (fun q => chi q (u q))
    (Ioc 0 q₁) := by
  exact chi_contOn continuousOn_id P.u_cont (fun q hq => hq.1) (fun q hq => P.le_one hq)
      fun q hq => (P.u_norm q hq).le

lemma slit (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) : -(chi q (u q))
    / e q ∈ slitPlane := by
  have he := P.e_norm q hq
  have he0 : e q ≠ 0 := norm_pos_iff.1 (by rw [he]; exact one_pos)
  have h1 : ‖-(chi q (u q)) / e q‖ = 1 := by rw [norm_div, norm_neg, P.chi_u hq, he, div_one]
  rw [mem_slitPlane_iff_arg]
  refine ⟨fun h => P.e_ne q hq ?_, norm_pos_iff.1 (by rw [h1]; exact one_pos)⟩
  have h2 := norm_mul_exp_arg_mul_I (-(chi q (u q)) / e q)
  rw [h1, h, ofReal_one, one_mul, exp_pi_mul_I, eq_div_iff he0] at h2
  linear_combination h2

lemma thq_cont (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) : ContinuousOn (thq e u) (Ioc 0 q₁) := by
  have h1 : ContinuousOn (fun q => -(chi q (u q)) / e q) (Ioc 0 q₁) := P.chi_u_cont.neg.div
      P.e_cont fun q hq =>
    norm_pos_iff.1 (by rw [P.e_norm q hq]; exact one_pos)
  intro q hq
  have h2 : ContinuousWithinAt (fun q => arg (-(chi q (u q)) / e q)) (Ioc 0 q₁) q :=
      ContinuousAt.comp_continuousWithinAt (g := arg) (f := fun q => -(chi q (u q)) / e q)
    (continuousAt_arg (P.slit hq)) (h1 q hq)
  have h3 : ContinuousWithinAt (fun q => arg (e q)) (Ioc 0 q₁) q := by
    refine ContinuousAt.comp_continuousWithinAt (g := arg) (f := e) (continuousAt_arg (Or.inl ?_))
        (P.e_cont q hq)
    have := P.e_le q hq
    have h2 := abs_re_le_norm (e q - 1)
    rw [sub_re, one_re] at h2
    have := (abs_le.1 (h2.trans this)).1; linarith
  exact (h2.add continuousWithinAt_const).add h3

lemma log_w (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Icc 0 q₁) :
    exp (log (w q)) = w q ∧ (log (w q)).re ≤ -1 ∧ |(log (w q)).im| ≤ π / 2 := by
  have h0 : w q ≠ 0 := fun h => by
    have := P.w_re q hq
    rw [h, zero_re] at this
    exact lt_irrefl _ this
  refine ⟨exp_log h0, ?_, ?_⟩
  · rw [log_re, Real.log_le_iff_le_exp (norm_pos_iff.2 h0)]
    refine (P.w_le q hq).trans ?_
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    have := Real.exp_one_lt_d9; linarith
  · rw [log_im]; exact abs_arg_le_pi_div_two_iff.2 (P.w_re q hq).le

lemma Phq_cont (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) : ContinuousOn (fun p : ℝ × ℂ => Phq Ψ Φ₀ p.1
    p.2) (Icc 0 q₁ ×ˢ {v | 0 < v.im}) := by
  have hop : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const continuous_im
  rintro ⟨q, v⟩ ⟨hq, hv⟩
  simp only at hq hv
  rcases hq.1.eq_or_lt with rfl | h0
  · -- the limit
    rw [ContinuousWithinAt]
    have e0 : Phq Ψ Φ₀ 0 v = Φ₀ v := ite_eq_left le_rfl
    simp only [e0]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 P.lim (ε / 2) (by linarith) v hv
    rw [hop.nhdsWithin_eq hv] at ht
    have h2 : ∀ᶠ v' in 𝓝 v, dist (Φ₀ v') (Φ₀ v) < ε / 2 := (P.Φ₀_cont.continuousAt (hop.mem_nhds
        hv)).eventually (ball_mem_nhds _ (by linarith))
    obtain ⟨s, hs, h3⟩ := (mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1)
    have h4 : ∀ᶠ p : ℝ × ℂ in 𝓝 ((0 : ℝ), v), p.1 ∈ s ∧ p.2 ∈ t ∧ dist (Φ₀ p.2) (Φ₀ v) < ε / 2 := by
      rw [nhds_prod_eq]
      exact (Filter.eventually_mem_set.2 hs).prod_mk (Filter.Eventually.and
          (Filter.eventually_mem_set.2 ht) h2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h4] with p hp
    obtain ⟨h5, h6, h7⟩ := hp
    by_cases h8 : p.1 ≤ 0
    · rw [Phq, ite_eq_left h8]; linarith
    · rw [Phq, ite_eq_right h8]
      have h9 := h3 ⟨h5, not_le.1 h8⟩ p.2 h6
      rw [dist_comm] at h9
      exact (dist_triangle _ _ _).trans_lt (by linarith)
  · have h1 : ContinuousOn (fun p : ℝ × ℂ => cay p.2) (Ioc 0 q₁ ×ˢ {v | 0 < v.im}) :=
      cay_contOn continuousOn_snd fun p hp => le_of_lt hp.2
    have h3 : ContinuousOn (fun p : ℝ × ℂ => chi p.1 (cay p.2)) (Ioc 0 q₁ ×ˢ {v | 0 < v.im}) :=
      chi_contOn continuousOn_fst h1 (fun p hp => hp.1.1) (fun p hp => P.le_one hp.1)
          fun p hp => norm_cay_le (le_of_lt hp.2)
    have h4 : ContinuousOn (fun p : ℝ × ℂ => Ψ p.1 (chi p.1 (cay p.2))) (Ioc 0 q₁ ×ˢ {v | 0 <
        v.im}) :=
      ContinuousOn.comp (g := fun p : ℝ × ℂ => Ψ p.1 p.2) P.Ψ_cont (continuousOn_fst.prodMk h3)
          fun p hp =>
        ⟨hp.1, mem_closedBall_zero_iff.2 (norm_chi_le hp.1.1 (P.le_one hp.1) (norm_cay_le
            (le_of_lt hp.2)))⟩
    have h5 : ContinuousOn (fun p : ℝ × ℂ => Phq Ψ Φ₀ p.1 p.2) (Ioc 0 q₁ ×ˢ {v | 0 < v.im}) :=
      h4.congr fun p hp => ite_eq_right (not_le.2 hp.1.1)
    refine (h5 (q, v) ⟨⟨h0, hq.2⟩, hv⟩).mono_of_mem_nhdsWithin ?_
    have h1 : (Ioi 0 ×ˢ (univ : Set ℂ)) ∈ 𝓝 (q, v) := (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨h0,
        mem_univ _⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with p h2 h3
    exact ⟨⟨h2.1, h3.1.2⟩, h3.2⟩

end Pre

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

namespace Pre
variable {Y : ℂ → ℂ → ℂ} {c : ℝ → ℂ} {n : ℕ} {ϑ d q₁ M : ℝ} {Ψ : ℝ → ℂ → ℂ} {Φ₀ : ℂ → ℂ}
    {w e u x : ℝ → ℂ}

/-- the first point `L₀` lies in the region -/
lemma L_Reg (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) {ε : ℝ} (h1 : ε ≤ 1) {q : ℝ} (hq : q ∈ Icc 0 q₁)
    : log (w q) ∈ Reg ε := by
  obtain ⟨-, h2, h3⟩ := P.log_w hq
  have h4 := abs_le.1 h3
  have := Real.pi_gt_three
  have := Real.pi_lt_four
  exact ⟨by linarith, by linarith, by linarith⟩

lemma ell_Reg {L₀ : ℂ} {ε θ t : ℝ} (hL : L₀ ∈ Reg ε) (h1 : ε ≤ 1) (h2 : ε ≤ θ) (h3 : ε ≤ 2 * π -
    θ) (ht : t ∈ Icc (0 : ℝ) 1) : ell L₀ θ t ∈ Reg ε := by
  have hpi := Real.pi_gt_three
  have hπ : (π * Complex.I : ℂ) ∈ Reg ε := ⟨by simp, by simp; linarith, by simp; linarith⟩
  have hθ : (θ * Complex.I : ℂ) ∈ Reg ε := ⟨by simp, by simpa using h2, by simpa using h3⟩
  rcases le_total t (1 / 2) with h | h
  · have := convex_Reg ε hL hπ (a := 1 - 2 * t) (b := 2 * t) (by linarith) (by linarith [ht.1])
      (by ring)
    convert this using 1
    rw [ell_first h, real_smul, real_smul]; push_cast; ring
  · have := convex_Reg ε hπ hθ (a := 2 - 2 * t) (b := 2 * t - 1) (by linarith [ht.2])
      (by linarith) (by ring)
    convert this using 1
    rw [ell_second h, real_smul, real_smul]; push_cast; ring

/-- **Lemma 10.4(b)** of [Jas26b], one side of the root: for paths `ϖ_s` near enough to `v_*` the
family is continuous up to the root, avoids
`E`, and coincides with `Γ_s` away from the root. -/
theorem side (P : Pre Y c n ϑ d q₁ M Ψ Φ₀ w e u x) (vs : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (δ₀ : ℝ)
    (ϖ : ℝ → ℝ → ℂ), 0 < δ₀ → Tail Ψ Φ₀ x vs ε δ₀ ϖ →
    ∃ δ : ℝ, Side Y c n ϑ d q₁ δ Ψ (Phq Ψ Φ₀) (fun q => log (w q)) (thq e u) ϖ u x := by
  have hpi := Real.pi_gt_three
  -- the argument at `v_*`
  have hvs : (0 : ℝ) ≤ ((vs : ℂ)).im := by simp
  have hcn : ‖cay vs‖ = 1 := by
    have h := normSq_cay hvs
    rw [ofReal_im, mul_zero, mul_eq_zero] at h
    have h2 := (h.resolve_left (by have := norm_pos_iff.2 (add_I_ne hvs); positivity))
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  have hc1 : cay vs ≠ 1 := fun h => by
    rw [cay, div_eq_one_iff_eq (add_I_ne hvs)] at h
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
    simp at this
  have hslit : -cay vs ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]
    refine ⟨fun h => hc1 ?_, norm_pos_iff.1 (by rw [norm_neg, hcn]; exact one_pos)⟩
    have h2 := norm_mul_exp_arg_mul_I (-cay vs)
    rw [norm_neg, hcn, h, ofReal_one, one_mul, exp_pi_mul_I] at h2
    linear_combination h2
  set A := arg (-cay vs) with hA
  have hA1 : |A| < π := lt_of_le_of_ne (abs_arg_le_pi _) fun h => by
    have h1 := (mem_slitPlane_iff_arg.1 hslit).1
    have h2 := neg_pi_lt_arg (-cay vs)
    rcases abs_cases A with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact h1 (by rw [← hA, ← h3, h])
    · rw [← hA] at h2; linarith
  set ε' := (π - |A|) / 2 with hε'
  have hε0 : 0 < ε' := by linarith
  have hcc : ContinuousAt (fun v => -cay v) (vs : ℂ) :=
    ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
        (add_I_ne hvs)).neg
  have hca : ContinuousAt (fun v => arg (-cay v)) (vs : ℂ) := ContinuousAt.comp (g := arg) (f :=
      fun v => -cay v) (continuousAt_arg hslit) hcc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((hcc.eventually
      (isOpen_slitPlane.mem_nhds hslit)).and
    (hca.eventually (ball_mem_nhds _ hε0)))
  refine ⟨ε, hε, fun δ₀ ϖ hδ₀ T => ?_⟩
  set ε₁ := min ε' 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε0 one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁' : ε₁ ≤ ε' := min_le_left _ _
  -- the argument of the cut
  obtain ⟨η, hη, hηa⟩ := Metric.eventually_nhds_iff.1 ((continuousAt_arg (x := 1)
      (Or.inl one_pos)).eventually (ball_mem_nhds _ hε0))
  have hM := P.M_pos
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ q₁ ∧ δ ≤ δ₀ ∧ M * δ ≤ ε₁ / 100 ∧ M * δ
      < η := by
    refine ⟨min (min q₁ δ₀) (min (ε₁ / (100 * M)) (η / (2 * M))), ?_, ?_, ?_, ?_, ?_⟩
    · have := P.q₁_pos; positivity
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have h1 : min (min q₁ δ₀) (min (ε₁ / (100 * M)) (η / (2 * M))) ≤ ε₁ / (100 * M) :=
        (min_le_right _ _).trans (min_le_left _ _)
      calc _ ≤ M * (ε₁ / (100 * M)) := by gcongr
        _ = _ := by field_simp
    · have h1 : min (min q₁ δ₀) (min (ε₁ / (100 * M)) (η / (2 * M))) ≤ η / (2 * M) :=
        (min_le_right _ _).trans (min_le_right _ _)
      calc _ ≤ M * (η / (2 * M)) := by gcongr
        _ = η / 2 := by field_simp
        _ < η := by linarith
  have hI : Ico 0 δ ⊆ Ico 0 δ₀ := Ico_subset_Ico_right hδ2
  have hsubI : Ico 0 δ ×ˢ Icc (0 : ℝ) 1 ⊆ Ico 0 δ₀ ×ˢ Icc 0 1 := prod_mono hI subset_rfl
  have hnear : ∀ q ∈ Ico 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, -cay (ϖ q t) ∈ slitPlane ∧ |arg (-cay (ϖ q t))
      - A| < ε' := fun q hq t ht => by
    have := hball (y := ϖ q t) (by rw [dist_eq_norm]; exact T.near q (hI hq) t ht)
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    exact h2
  have him : ∀ q ∈ Ico 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (ϖ q t).im := fun q hq t ht => by
    rcases ht.2.eq_or_lt with rfl | h
    · exact (T.im1 q (hI hq)).ge
    · exact (T.im q (hI hq) t ⟨ht.1, h⟩).le
  have hA2 := abs_lt.1 hA1
  have hA3 := le_abs_self A
  have hA4 := neg_abs_le A
  have hLgR : ∀ q ∈ Ico 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, Lg (ϖ q t) ∈ Reg ε₁ := fun q hq t ht => by
    have h1 := abs_lt.1 (hnear q hq t ht).2
    have h2 : (Lg (ϖ q t)).re ≤ 0 := by
      rw [Lg_re]
      exact Real.log_nonpos (norm_nonneg _) (norm_cay_le (him q hq t ht))
    refine ⟨h2, ?_, ?_⟩ <;> rw [Lg_im] <;> linarith
  have hLθ : ∀ q ∈ Ioo 0 δ, Lg (ϖ q 1) = thq e u q * Complex.I := fun q hq => by
    have hq' : q ∈ Ioc 0 q₁ := ⟨hq.1, hq.2.le.trans hδ1⟩
    have hqI : q ∈ Ico 0 δ := ⟨hq.1.le, hq.2⟩
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h0 := him q hqI 1 h1I
    have h1 : chi q (cay (ϖ q 1)) = u q := by
      refine (P.chart q hq').inj (mem_closedBall_zero_iff.2 (norm_chi_le hq.1 (P.le_one hq')
          (norm_cay_le h0)))
        (mem_closedBall_zero_iff.2 (P.u_norm q hq').le) ?_
      rw [T.stop q ⟨hq.1, hq.2.trans_le hδ2⟩, P.xu q hq']
    have h2 : cay (ϖ q 1) = chi q (u q) := by rw [← h1, chi_chi hq.1 (P.le_one hq')
        (norm_cay_le h0)]
    have h3 : exp (Lg (ϖ q 1)) = exp (thq e u q * Complex.I) := by
      rw [P.exp_thq hq', exp_Lg, h2]
      rw [h2]; exact norm_pos_iff.1 (by rw [P.chi_u hq']; exact one_pos)
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h3
    have h4 : (Lg (ϖ q 1)).im = thq e u q + m * (2 * π) := by rw [hm]; simp
    have h5 : |arg (e q)| < ε' := by
      have := hηa (y := e q) (by
        rw [dist_eq_norm]; exact (P.e_M q hq').trans_lt (lt_of_le_of_lt (by gcongr; exact hq.2.le)
            hδ4))
      rwa [arg_one, Real.dist_eq, sub_zero] at this
    have h6 := abs_lt.1 (hnear q hqI 1 h1I).2
    have h7 := abs_lt.1 h5
    have h8 := abs_le.1 (abs_arg_le_pi (-(chi q (u q)) / e q))
    rw [Lg_im, thq] at h4
    have h9 : m = 0 := by
      have h10 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith
      have h11 : (-1 : ℝ) * (2 * π) < m * (2 * π) := by linarith
      have h12 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right h10 (by linarith)
      have h13 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right h11 (by linarith)
      have h14 : m < 1 := by exact_mod_cast h12
      have h15 : -1 < m := by exact_mod_cast h13
      omega
    rw [hm, h9]; simp
  refine ⟨δ, ⟨P.q₁_lt, hδ, hδ1, P.Ψ_cont, P.ray_cont, P.u_norm, P.xu, ?_, fun q hq => ?_,
      fun q hq => ?_, ?_, P.thq_cont, fun q hq => P.exp_thq hq,
    T.cont.mono hsubI, fun q hq => T.im q (hI hq), fun q hq => (T.im1 q (hI hq)).ge,
        fun q hq t ht => (hnear q hq t ht).1, hLθ,
    P.Phq_cont.mono (prod_mono (fun q hq => ⟨hq.1, hq.2.le.trans hδ1⟩) subset_rfl),
        fun q hq v _ => ite_eq_right (not_le.2 hq.1),
    T.img_cont.mono hsubI, P.ray_avoid, ?_, ?_⟩⟩
  · exact P.w_cont.clog fun q hq => Or.inl (P.w_re q hq)
  · have := (P.log_w hq).2.1; linarith
  · rw [(P.log_w ⟨hq.1.le, hq.2⟩).1]; exact P.start q hq
  · simp only [Phq, le_refl, ite_true]
    rw [(P.log_w ⟨le_rfl, P.q₁_pos.le⟩).1]; exact P.start0
  · intro v hv hv'; simp only [Phq, le_refl, ite_true]; exact P.avoid0 v hv hv'
  · -- the paths avoid `E`
    intro q hq t ht hE
    have hq' : q ∈ Icc 0 q₁ := ⟨hq.1.le, hq.2⟩
    obtain ⟨hw1, hw2, hw3⟩ := P.log_w hq'
    set L := (1 - (lam' δ q : ℂ)) * ell (log (w q)) (thq e u q) t + (lam' δ q : ℂ)
        * lhat (log (w q)) (ϖ q) t with hL
    have hell := ell_re (θ := thq e u q) (t := t) (show (log (w q)).re ≤ 0 by linarith) ht.1
    have hcase : (L = ell (log (w q)) (thq e u q) t) ∨ (q < δ ∧ L ∈ Reg ε₁) := by
      rcases lt_or_ge q δ with h | h
      · right
        refine ⟨h, ?_⟩
        have hqI : q ∈ Ico 0 δ := ⟨hq.1.le, h⟩
        have hR := P.L_Reg hε₁1 hq'
        have hR1 := hLgR q hqI 1 ⟨zero_le_one, le_rfl⟩
        rw [hLθ q ⟨hq.1, h⟩] at hR1
        have h1 := ell_Reg hR hε₁1 (by simpa using hR1.2.1) (by simpa using hR1.2.2) ht
        have h2 : lhat (log (w q)) (ϖ q) t ∈ Reg ε₁ := by
          rcases le_total t (1 / 2) with h3 | h3
          · have := convex_Reg ε₁ hR (hLgR q hqI 0 ⟨le_rfl, zero_le_one⟩) (a := 1 - 2 * t) (b :=
              2 * t) (by linarith) (by linarith [ht.1]) (by ring)
            rw [lhat_first h3]; convert this using 1
            rw [real_smul, real_smul]; push_cast; ring
          · rw [lhat_second h3]; exact hLgR q hqI _ ⟨by linarith, by linarith [ht.2]⟩
        obtain ⟨h3, h4⟩ := lam'_mem δ q
        have := convex_Reg ε₁ h1 h2 (a := 1 - lam' δ q) (b := lam' δ q) (by linarith) h3 (by ring)
        convert this using 1
        rw [real_smul, real_smul, hL]; push_cast; ring
      · left; rw [hL, lam'_zero hδ h]; push_cast; ring
    have hLre : L.re ≤ 0 := by
      rcases hcase with h | h
      · rw [h]; exact hell.2
      · exact h.2.1
    have hLn := norm_exp_le hLre
    obtain ⟨h1, h2⟩ := P.marks q hq _ (mem_closedBall_zero_iff.2 (norm_chi_le hq.1 (P.le_one hq)
        hLn)) hE
    rw [chi_chi hq.1 (P.le_one hq) hLn] at h2
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact exp_ne_zero _ h2
    · rcases hcase with h | ⟨h, h'⟩
      · rcases le_total t (1 / 2) with h4 | h4
        · have := leg_far' (θ := thq e u q) (show (log (w q)).re ≤ 0 by linarith)
            (by rw [hw1]; exact P.w_le q hq') hw3 ht.1 h4
          rw [← h] at this; linarith
        · have h5 : ‖exp L‖ = 1 := by rw [h, ell_second h4, norm_exp_ofReal_mul_I]
          rw [norm_chi_eq hq.1 (P.le_one hq) h5] at h1
          exact lt_irrefl _ h1
      · exact Reg_far hε₁0 hε₁1 (hη := le_rfl) h' (h2.trans (le_trans (by gcongr) hδ3))

end Pre

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## Lemma 10.2(b) and Lemma 10.3 as a hypothesis -/

/-- the parameter `c(s)`: `ψ_{H⁻}(r ξ)` for `s ≤ 0` and `ψ_H(r)` for `s ≥ 0`, `r = (1-s²)/(1+s²)` -/
noncomputable def cc (ψp ψ : ℂ → ℂ) (ξ : ℂ) (s : ℝ) : ℂ := if s ≤ 0 then ψp (rs s * ξ) else ψ (rs s)

/-- the inverse of the disk coordinate `b` of `D_s`, `0 < |s| < 1` -/
noncomputable def Chs (Bp B : ℂ → ℕ → ℂ → ℂ) (ξ : ℂ) (s : ℝ) : ℂ → ℂ := if s < 0 then Bp (rs s *
    ξ) 0 else B (rs s) 0

/-- `Φ_s : ℍ → D_s`, the inverse of the coordinate `v`, `0 < |s| < 1`; `chi` is an involution and
`χ = (v-i)/(v+i)` -/
noncomputable def Phs (Bp B : ℂ → ℕ → ℂ → ℂ) (ξ : ℂ) (s : ℝ) (v : ℂ) : ℂ := Chs Bp B ξ s (chi |s|
    (cay v))

/-- **[Jas26b, Section 10.2, Lemma 10.2(b), Lemma 10.3]** for one external angle `ϑ`: the landing
point `x s` of the ray at `c(s)`, `-1 ≤ s ≤ 1`, the
conformal map `Φ₀` of the half-plane onto the parabolic basin `D_0` at the root, and `v_*`. -/
structure Follow (Y : ℂ → ℂ → ℂ) (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (Bp B : ℂ → ℕ → ℂ → ℂ) (ϑ : ℝ)
    (x : ℝ → ℂ) (Φ₀ : ℂ → ℂ) (vs : ℝ) : Prop where
  /-- the ray lands at `x_s` -/
  land : ∀ s ∈ Icc (-1 : ℝ) 1, Lands Y (cc ψp ψ ξ s) ϑ (x s)
  /-- "The ray, with its landing point, depends continuously on `s`" -/
  cont : ∀ d : ℝ, ContinuousOn (fun p : ℝ × ℝ => rfun Y (cc ψp ψ ξ p.1) ϑ d (x p.1) p.2) (Icc (-1)
      1 ×ˢ Icc 0 1)
  /-- "the landing point keeps the exact period `l n`", `l ≥ 2` -/
  per : ∀ s ∈ Icc (-1 : ℝ) 1, (f (cc ψp ψ ξ s))^[k * nm] (x s) ≠ x s ∧ ∃ l : ℕ, 0 < l ∧ (f (cc ψp
      ψ ξ s))^[l * (k * nm)] (x s) = x s
  /-- Lemma 10.3: `x_s ∈ ∂D_s` for every `s` -/
  bdry : ∀ s ∈ Icc (-1 : ℝ) 1, x s ∈ frontier (basin (cc ψp ψ ξ s) 0)
  /-- Lemma 10.2(b): `Φ₀ : ℍ → D₀` is conformal, `Φ₀(i) = 0`, `fⁿ ∘ Φ₀ = Φ₀ ∘ g`, `g(v) = v -
  1/v`, and `Φ_s → Φ₀` locally uniformly -/
  Φ_diff : DifferentiableOn ℂ Φ₀ {v | 0 < v.im}
  Φ_inj : InjOn Φ₀ {v | 0 < v.im}
  Φ_img : Φ₀ '' {v | 0 < v.im} = basin (cc ψp ψ ξ 0) 0
  Φ_I : Φ₀ Complex.I = 0
  Φ_conj : ∀ v : ℂ, 0 < v.im → (f (cc ψp ψ ξ 0))^[k * nm] (Φ₀ v) = Φ₀ (v - 1 / v)
  Φ_lim : TendstoLocallyUniformlyOn (Phs Bp B ξ) Φ₀ (𝓝[≠] 0) {v | 0 < v.im}
  /-- proof of Lemma 10.2(b): "At `c(0)` the parabolic basin has period `n`" -/
  phases : ∀ j : ℕ, 0 < j → j < k * nm → (f (cc ψp ψ ξ 0))^[j] 0 ∉ basin (cc ψp ψ ξ 0) 0
  /-- Lemma 10.3(a), (b) -/
  paths : ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (ϖ : ℝ → ℝ → ℂ), 0 < δ ∧ ContinuousOn (fun p : ℝ × ℝ => ϖ p.1
      p.2) (Ioo (-δ) δ ×ˢ Icc 0 1) ∧
    (∀ s ∈ Ioo (-δ) δ, (∀ t ∈ Icc (0 : ℝ) 1, ‖ϖ s t - vs‖ < ε) ∧ (∀ t ∈ Ico (0 : ℝ) 1,
        0 < (ϖ s t).im) ∧ (ϖ s 1).im = 0) ∧ ϖ 0 1 = vs ∧
    (∀ s ∈ Ioo (-δ) δ, s ≠ 0 → Phs Bp B ξ s (ϖ s 1) = x s) ∧
    ContinuousOn (fun p : ℝ × ℝ => if p.2 < 1 then (if p.1 = 0 then Φ₀ else Phs Bp B ξ p.1)
        (ϖ p.1 p.2) else x p.1) (Ioo (-δ) δ ×ˢ Icc 0 1)

/-! ## Marks and rays at one parameter -/

lemma isOpen_intK (c : ℂ) : IsOpen (intK c) := isOpen_interior

lemma f_intK {c z : ℂ} (h : z ∈ intK c) : f c z ∈ intK c := by
  have hop : IsOpenMap (f c) := by
    have ha : AnalyticOnNhd ℂ (f c) univ := fun z _ => by unfold f; fun_prop
    rcases ha.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
    · exfalso
      have h0 := hw 0 (mem_univ _); have h1 := hw 1 (mem_univ _)
      rw [← h0] at h1; simp [f] at h1
    · exact fun s hs => h s (subset_univ _) hs
  suffices hsub : f c '' intK c ⊆ {z | Gr c z = 0} by
    exact interior_maximal hsub (hop _ (isOpen_intK c)) (mem_image_of_mem _ h)
  rintro _ ⟨w, hw, rfl⟩
  have : Gr c w = 0 := interior_subset hw
  change Gr c (f c w) = 0
  rw [Gr_f, this, mul_zero]

lemma iter_intK {c z : ℂ} (h : z ∈ intK c) (j : ℕ) : (f c)^[j] z ∈ intK c := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact f_intK ih

lemma Es_intK {c : ℂ} (h : (0 : ℂ) ∈ intK c) (N : ℕ) : Es c N ⊆ intK c := by
  rintro _ ⟨j, rfl⟩; exact iter_intK h j

lemma isOpen_basin (c : ℂ) (i : ℕ) : IsOpen (basin c i) := (isOpen_intK c).connectedComponentIn

/-- boundary points of a basin lie in the Julia set -/
lemma bdry_notMem {c x : ℂ} {i : ℕ} (h : x ∈ frontier (basin c i)) : x ∉ intK c := fun hx => by
  have h1 : IsOpen (connectedComponentIn (intK c) x) := (isOpen_intK c).connectedComponentIn
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (frontier_subset_closure h) _ h1
      (mem_connectedComponentIn hx)
  have h2 := connectedComponentIn_eq hy1
  have h3 : basin c i = connectedComponentIn (intK c) y := connectedComponentIn_eq hy2
  have h4 : x ∈ basin c i := by rw [h3, ← h2]; exact mem_connectedComponentIn hx
  exact h.2 (by rwa [(isOpen_basin c i).interior_eq])

/-- the ray, with its landing point on `∂D`, avoids the interior of the filled Julia set -/
lemma ray_notMem_intK {Y : ℂ → ℂ → ℂ} (hY : Ext Y) {c x : ℂ} {ϑ d : ℝ} {i : ℕ} (h0 : Gr c 0 = 0)
    (hx : x ∈ frontier (basin c i)) (t : ℝ) :
    rfun Y c ϑ d x t ∉ intK c := by
  unfold rfun
  split_ifs with h
  · exact bdry_notMem hx
  · intro h1
    have h2 : Gr c (ray Y c ϑ (d + (1 / t - 1))) = 0 := interior_subset h1
    have h3 := Real.log_pos (one_lt_wd ϑ (d + (1 / t - 1)))
    rw [ray, hY.gr _ _ (one_lt_wd _ _) (by rw [h0]; exact h3)] at h2
    linarith

/-- a boundary point of a basin has a coordinate on the circle -/
lemma bdry_coord {c x : ℂ} {i : ℕ} {Ψ : ℂ → ℂ} (hΨ : JordanChart Ψ) (himg : Ψ '' ball 0 1 =
    basin c i) (hx : x ∈ frontier (basin c i)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ x = Ψ u := by
  have h1 : closure (Ψ '' ball 0 1) ⊆ Ψ '' closedBall 0 1 := closure_minimal (image_mono
      ball_subset_closedBall)
    ((isCompact_closedBall _ _).image_of_continuousOn hΨ.cont).isClosed
  rw [himg] at h1
  obtain ⟨u, hu, rfl⟩ := h1 (frontier_subset_closure hx)
  refine ⟨u, le_antisymm (mem_closedBall_zero_iff.1 hu) (not_lt.1 fun h => ?_), rfl⟩
  exact hx.2 (by rw [(isOpen_basin c i).interior_eq, ← himg]; exact
      mem_image_of_mem _ (mem_ball_zero_iff.2 h))

/-- the return in the chart of the critical basin -/
lemma ret {ψ : ℂ → ℂ} {m : ℕ} {a : ℂ → ℂ} {B : ℂ → ℕ → ℂ → ℂ} (hB : Charts ψ m a B) (hm : 0 < m)
    {μ : ℂ} (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) {b : ℂ}
    (hb : ‖b‖ ≤ 1) (hQ : ‖μ / ‖μ‖ * Qr ‖μ‖ b‖ ≤ 1) : (f (ψ μ))^[m] (B μ 0 b) = B μ 0 (μ / ‖μ‖ * Qr
        ‖μ‖ b) := by
  have key : ∀ i < m, (f (ψ μ))^[i + 1] (B μ 0 b) = B μ ((i + 1) % m) (μ / ‖μ‖ * Qr ‖μ‖ b) := by
    intro i
    induction i with
    | zero => intro _; simpa using hB.dyn μ h0 h1 0 hm b (mem_closedBall_zero_iff.2 hb)
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), Nat.mod_eq_of_lt hi, hB.dyn μ h0 h1 (i + 1)
          hi _ (mem_closedBall_zero_iff.2 hQ)]
      simp
  have := key (m - 1) (by omega)
  rwa [Nat.sub_add_cancel hm, Nat.mod_self] at this

lemma norm_Qr_one {r : ℝ} (h1 : r < 1) (h0 : 0 ≤ r) {b : ℂ} (hb : ‖b‖ = 1) : ‖Qr r b‖ = 1 := by
  have h2 : 0 < ‖1 - r * b‖ := by
    have h3 := norm_sub_norm_le (1 : ℂ) (r * b)
    rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg h0, hb] at h3
    linarith
  have h3 : ‖(r : ℂ) - b‖ ^ 2 = ‖1 - r * b‖ ^ 2 := by
    have : ‖1 - r * b‖ ^ 2 - ‖(r : ℂ) - b‖ ^ 2 = (1 - r ^ 2) * (1 - ‖b‖ ^ 2) := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply,
          normSq_apply, normSq_apply]
      simp; ring
    rw [hb] at this; linarith
  have h5 : ‖(r : ℂ) - b‖ = ‖1 - r * b‖ := (pow_left_inj₀ (norm_nonneg _) h2.le two_ne_zero).1 h3
  rw [Qr, norm_div, norm_mul, hb, one_mul, h5, div_self h2.ne']

lemma rs_neg (s : ℝ) : rs (-s) = rs s := by simp [rs]
lemma rs_zero : rs 0 = 1 := by simp [rs]
lemma continuous_rs : Continuous rs := by
  unfold rs; exact (by fun_prop : Continuous fun q : ℝ => 1 - q ^ 2).div (by fun_prop)
      fun q => by positivity

lemma cinv_third : cinv (1 / 3) = 2 * Complex.I := by unfold cinv; norm_num; ring

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-- `s₁ = 1/√3` -/
noncomputable def s1 : ℝ := 1 / Real.sqrt 3

lemma s1_sq : s1 ^ 2 = 1 / 3 := by rw [s1, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
lemma s1_pos : 0 < s1 := by unfold s1; positivity
lemma s1_lt : s1 < 1 := by nlinarith [s1_sq, s1_pos]
lemma rs_s1 : rs s1 = 1 / 2 := by rw [rs, s1_sq]; norm_num

lemma bs_cont {ξ : ℂ} (hξ : ‖ξ‖ = 1) {q₁ : ℝ} (h1 : q₁ < 1) (j : ℕ) : ContinuousOn (fun q => bs ξ
    q j) (Ioc 0 q₁) := by
  induction j with
  | zero =>
    have : ContinuousOn b0 (Ioc 0 q₁) := (continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.add continuousOn_id) fun q hq => by
      have := hq.1; change 1 + q ≠ 0; positivity
    exact continuous_ofReal.comp_continuousOn this
  | succ j ih =>
    have hr : ContinuousOn (fun q => (rs q : ℂ)) (Ioc 0 q₁) := (continuous_ofReal.comp
        continuous_rs).continuousOn
    refine continuousOn_const.mul ((ih.mul (hr.sub ih)).div (continuousOn_const.sub (hr.mul ih))
        fun q hq h => ?_)
    have h2 := rs_mem hq.1 (hq.2.trans_lt h1)
    have h3 := bs_lt hξ hq.1 (hq.2.trans_lt h1) j
    have h4 : ‖(rs q : ℂ) * bs ξ q j‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, norm_real, Real.norm_of_nonneg h2.1.le] at h4
    nlinarith [norm_nonneg (bs ξ q j)]

section
variable {Y : ℂ → ℂ → ℂ} {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {Bp B : ℂ → ℕ → ℂ → ℂ} {ϑ : ℝ}
    {x : ℝ → ℂ} {Φ₀ : ℂ → ℂ} {vs : ℝ} {ap a : ℂ → ℂ}

lemma cc_neg {q : ℝ} (h : 0 ≤ q) : cc ψp ψ ξ (-q) = ψp (rs q * ξ) := by rw [cc, ite_eq_left (by
    linarith), rs_neg]
lemma cc_pos (h1 : ψ 1 = ψp ξ) {q : ℝ} (h : 0 ≤ q) : cc ψp ψ ξ q = ψ (rs q) := by
  rcases h.eq_or_lt with rfl | h
  · rw [cc, ite_eq_left le_rfl, rs_zero, ofReal_one, one_mul, h1]
  · rw [cc, ite_eq_right (not_le.2 h)]

/-- `0` lies in the interior of the filled Julia set, over the open disk -/
lemma zero_intK (hB : Charts ψ nm a B) (hn : 0 < nm) {μ : ℂ} (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hq : ‖μ‖ = rs q) : (0 : ℂ) ∈ intK (ψ μ) :=
  by
  have h := hB.crit μ q hq0 hq1 hq
  have h2 := b0_mem hq0 hq1
  have : B μ 0 (b0 q) ∈ basin (ψ μ) 0 :=
    by
    rw [← hB.img μ h0 h1 0 hn]
    exact
      mem_image_of_mem _
        (mem_ball_zero_iff.2 (by rw [norm_real, Real.norm_of_nonneg h2.1.le]; linarith))
  rw [h] at this
  exact connectedComponentIn_subset _ _ this

lemma root_intK (F : Follow Y ψp ψ nm k ξ Bp B ϑ x Φ₀ vs) : (0 : ℂ) ∈ intK (cc ψp ψ ξ 0) := by
  have : Φ₀ Complex.I ∈ basin (cc ψp ψ ξ 0) 0 := by rw [← F.Φ_img]; exact mem_image_of_mem _ (by
      simp)
  rw [F.Φ_I] at this
  exact connectedComponentIn_subset _ _ this

lemma root_avoid (F : Follow Y ψp ψ nm k ξ Bp B ϑ x Φ₀ vs) (v : ℂ) (hv : 0 < v.im)
    (hI : v ≠ Complex.I) : Φ₀ v ∉ Es (cc ψp ψ ξ 0) (k * nm) := by
  rintro ⟨j, hj⟩
  simp only at hj
  have h1 : Φ₀ v ∈ basin (cc ψp ψ ξ 0) 0 := by rw [← F.Φ_img]; exact mem_image_of_mem _ hv
  rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
  · rw [h, Function.iterate_zero, id, ← F.Φ_I] at hj
    exact hI (F.Φ_inj (by simp : Complex.I ∈ {v : ℂ | 0 < v.im}) hv hj).symm
  · exact F.phases j h j.isLt (hj ▸ h1)

lemma root_start (F : Follow Y ψp ψ nm k ξ Bp B ϑ x Φ₀ vs) : Φ₀ (cinv (1 / 3)) = (f (cc ψp ψ ξ
    0))^[k * nm] 0 := by
  have h := F.Φ_conj Complex.I (by simp)
  rw [F.Φ_I] at h
  rw [h, cinv_third]; congr 1
  rw [one_div, inv_I]; ring

private lemma continuous_chi_coordinate_at_root {ξ : ℂ} {k : ℕ} {q₁ : ℝ}
    (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k) (hqK : q₁ ≤ 1 / (100 * (k : ℝ) ^ 2)) :
    ContinuousOn (fun q : ℝ => if q ≤ 0 then (1 / 3 : ℂ) else chi q (bs ξ q k)) (Icc 0 q₁) := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : q₁ ≤ 1 / 400 := hqK.trans <|
    one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hk0, sq_nonneg ((k : ℝ) - 2)])
  have hq1' : q₁ < 1 := hq1.trans_lt (by norm_num)
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have hlt : ∀ {q}, q ∈ Ioc 0 q₁ → q < 1 := fun hq => hq.2.trans_lt hq1'
  have h104 := fun q (hq : q ∈ Ioc 0 q₁) =>
    lemma_10_4_a_neg hk hξ hq.1 (hq.2.trans hqK) (b := bs ξ q) rfl fun j => rfl
  have hwq : ∀ q ∈ Ioc 0 q₁, (if q ≤ 0 then (1 / 3 : ℂ) else chi q (bs ξ q k)) = chi q (bs ξ q k) :=
    fun q hq => ite_eq_right (not_le.2 hq.1)
  intro q hq
  rcases hq.1.eq_or_lt with rfl | h0
  · rw [ContinuousWithinAt]
    simp only [le_refl, ite_true]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun q => (2 * k ^ 2 + 1) * q) (Eventually.of_forall fun q =>
        norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      split_ifs with h
      · rw [sub_self, norm_zero]; have := hq.1; positivity
      · have hq' : q ∈ Ioc 0 q₁ := ⟨not_le.1 h, hq.2⟩
        have h1 := (h104 q hq').1 k (by omega) le_rfl
        rw [hξ.pow_eq_one, inv_one, one_mul] at h1
        obtain ⟨hb0, hb1⟩ := b0_mem hq'.1 (hlt hq')
        have h2 : ‖((b0 q ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
          rw [norm_real, Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ hb0.le (by
              linarith [hq'.1])
        have h3 := chi_sub hq'.1 (hlt hq').le (bs_lt hξ1 hq'.1 (hlt hq') k).le h2
        have h4 := (lemma_10_4_a_pos hq'.1 (by
          change q ≤ s1
          have : (1 / 400 : ℝ) ≤ s1 := by nlinarith [s1_sq, s1_pos]
          linarith [hq'.2])).1
        rw [Qr_b0 hq'.1] at h4
        rw [h4] at h3
        have h5 : ‖(((1 - q ^ 2) / (3 + q ^ 2) : ℝ) : ℂ) - 1 / 3‖ ≤ q := by
          rw [show (((1 - q ^ 2) / (3 + q ^ 2) : ℝ) : ℂ) - 1 / 3 = (((1 - q ^ 2) / (3 + q ^ 2)
              - 1 / 3 : ℝ) : ℂ) by push_cast; ring, norm_real,
            Real.norm_eq_abs, show (1 - q ^ 2) / (3 + q ^ 2) - 1 / 3 = -(4 * q ^ 2 / (3 * (3 + q
                ^ 2))) by field_simp; ring, abs_neg,
            abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
          nlinarith [hq'.1, hlt hq', sq_nonneg q, mul_pos hq'.1 (pow_pos hq'.1 2)]
        have h6 : ‖bs ξ q k - ((b0 q ^ 2 : ℝ) : ℂ)‖ / q ≤ 2 * k ^ 2 * q := by
          rw [div_le_iff₀ hq'.1]
          refine h1.trans ?_
          have := hq'.1
          nlinarith [mul_pos (show (0 : ℝ) < k by linarith) (pow_pos hq'.1 2)]
        have h7 := norm_add_le (chi q (bs ξ q k) - (((1 - q ^ 2) / (3 + q ^ 2) : ℝ) : ℂ))
            ((((1 - q ^ 2) / (3 + q ^ 2) : ℝ) : ℂ) - 1 / 3)
        rw [sub_add_sub_cancel] at h7
        linarith
    · have : Tendsto (fun q : ℝ => (2 * (k : ℝ) ^ 2 + 1) * q) (𝓝 0) (𝓝 ((2 * (k : ℝ) ^ 2 + 1)
        * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  · have h1 : ContinuousOn (fun q : ℝ => chi q (bs ξ q k)) (Ioc 0 q₁) :=
      chi_contOn continuousOn_id (bs_cont hξ1 hq1' k) (fun q hq => hq.1) (fun q hq => (hlt
          hq).le) fun q hq => (bs_lt hξ1 hq.1 (hlt hq) k).le
    refine ((h1.congr hwq) q ⟨h0, hq.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0), self_mem_nhdsWithin]
        with q h2 h3
    exact ⟨h2, h3.2⟩

/-- the side `s < 0` -/
theorem Follow.pre_neg (F : Follow Y ψp ψ nm k ξ Bp B ϑ x Φ₀ vs) (hY : Ext Y) (hBp : Charts ψp nm
    ap Bp) (hnm : 0 < nm) (hk : 2 ≤ k)
    (hξ : IsPrimitiveRoot ξ k) : ∃ w u : ℝ → ℂ, w 0 = 1 / 3 ∧ (∀ q ∈ Ioc 0 (1 / (100 * (k : ℝ)
        ^ 2)), w q = chi q (bs ξ q k)) ∧ ∀ d,
      Pre Y (fun q => ψp (rs q * ξ)) (k * nm) ϑ d (1 / (100 * (k : ℝ) ^ 2)) (2 * k)
          (fun q => Bp (rs q * ξ) 0) Φ₀ w (fun q => chi q ξ⁻¹) u
        (fun q => x (-q)) := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set q₁ : ℝ := 1 / (100 * (k : ℝ) ^ 2) with hq₁
  have hq0 : 0 < q₁ := by positivity
  have hq1 : q₁ ≤ 1 / 400 := by
    rw [hq₁]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hq1' : q₁ < 1 := by linarith
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (by rw [hξ1]; exact one_pos)
  have hξi : ‖ξ⁻¹‖ = 1 := by rw [norm_inv, hξ1, inv_one]
  have hlt : ∀ {q}, q ∈ Ioc 0 q₁ → q < 1 := fun hq => hq.2.trans_lt hq1'
  have hn : ∀ {q}, q ∈ Ioc 0 q₁ → ‖(rs q : ℂ) * ξ‖ = rs q := fun hq => by
    rw [norm_mul, hξ1, mul_one, norm_real, Real.norm_of_nonneg (rs_mem hq.1 (hlt hq)).1.le]
  have hμ0 : ∀ {q}, q ∈ Ioc 0 q₁ → 0 < ‖(rs q : ℂ) * ξ‖ := fun hq => by rw [hn hq]; exact (rs_mem
      hq.1 (hlt hq)).1
  have hμ1 : ∀ {q}, q ∈ Ioc 0 q₁ → ‖(rs q : ℂ) * ξ‖ < 1 := fun hq => by rw [hn hq]; exact (rs_mem
      hq.1 (hlt hq)).2
  have hmem : ∀ {q}, q ∈ Icc 0 q₁ → -q ∈ Icc (-1 : ℝ) 1 := fun hq => ⟨by linarith [hq.2],
      by linarith [hq.1]⟩
  have h0K : ∀ q ∈ Icc 0 q₁, (0 : ℂ) ∈ intK (ψp (rs q * ξ)) := fun q hq => by
    rcases hq.1.eq_or_lt with rfl | h
    · have := root_intK F; rw [← neg_zero, cc_neg le_rfl] at this; exact this
    · exact zero_intK hBp hnm (hμ0 ⟨h, hq.2⟩) (hμ1 ⟨h, hq.2⟩) h (hlt ⟨h, hq.2⟩) (hn ⟨h, hq.2⟩)
  have hcoord : ∀ q, ∃ u : ℂ, q ∈ Ioc 0 q₁ → ‖u‖ = 1 ∧ x (-q) = Bp (rs q * ξ) 0 u := fun q => by
    by_cases hq : q ∈ Ioc 0 q₁
    · have h1 := F.bdry (-q) (hmem ⟨hq.1.le, hq.2⟩)
      rw [cc_neg hq.1.le] at h1
      obtain ⟨u, h2⟩ := bdry_coord (hBp.chart _ (hμ0 hq) (hμ1 hq) 0 hnm) (hBp.img _ (hμ0 hq)
          (hμ1 hq) 0 hnm) h1
      exact ⟨u, fun _ => h2⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose u hu using hcoord
  have h104 := fun q (hq : q ∈ Ioc 0 q₁) => lemma_10_4_a_neg hk hξ hq.1 hq.2 (b := bs ξ q)
      rfl fun j => rfl
  refine ⟨fun q => if q ≤ 0 then 1 / 3 else chi q (bs ξ q k), u, by simp, fun q hq => ite_eq_right
      (not_le.2 hq.1), fun d => ?_⟩
  have hw3 : ∀ q ∈ Icc 0 q₁, ‖(if q ≤ 0 then (1 / 3 : ℂ) else chi q (bs ξ q k)) - 1 / 3‖ ≤ 1 / 50
      := fun q hq => by
    split_ifs with h
    · rw [sub_self, norm_zero]; norm_num
    · exact (h104 q ⟨not_le.1 h, hq.2⟩).2.1
  refine
    { q₁_pos := hq0
      q₁_lt := hq1'
      M_pos := by positivity
      chart := fun q hq => hBp.chart _ (hμ0 hq) (hμ1 hq) 0 hnm
      Ψ_cont := ?_
      ray_cont := ?_
      u_norm := fun q hq => (hu q hq).1
      xu := fun q hq => (hu q hq).2
      w_cont := ?_
      w_re := fun q hq => ?_
      w_le := fun q hq => ?_
      start := fun q hq => ?_
      start0 := ?_
      e_cont := chi_contOn continuousOn_id continuousOn_const (fun q hq => hq.1) (fun q hq => (hlt
          hq).le) fun q hq => hξi.le
      e_norm := fun q hq => norm_chi_eq hq.1 (hlt hq).le hξi
      e_M := fun q hq => (h104 q hq).2.2.2.1
      e_le := fun q hq => (h104 q hq).2.2.2.1.trans (h104 q hq).2.2.2.2
      e_ne := fun q hq he => ?_
      marks := fun q hq b hb hE => ?_
      ray_avoid := fun q hq t _ hE => ?_
      avoid0 := ?_
      Φ₀_cont := F.Φ_diff.continuousOn
      lim := ?_ }
  · refine ContinuousOn.comp (g := fun p : ℂ × ℂ => Bp p.1 0 p.2) (f := fun p : ℝ × ℂ => ((rs p.1
      : ℂ) * ξ, p.2)) hBp.cont ?_ fun p hp =>
      ⟨⟨hμ0 hp.1, hμ1 hp.1⟩, hp.2⟩
    exact ((((continuous_ofReal.comp continuous_rs).comp continuous_fst).mul
        continuous_const).prodMk continuous_snd).continuousOn
  · have h1 := (F.cont d).comp (f := fun p : ℝ × ℝ => (-p.1, p.2)) (s := Icc 0 q₁ ×ˢ Icc 0 1)
      (by fun_prop) fun p hp => ⟨hmem hp.1, hp.2⟩
    refine h1.congr fun p hp => ?_
    simp only [Function.comp]
    rw [cc_neg (show 0 ≤ p.1 from hp.1.1)]
  · exact continuous_chi_coordinate_at_root hk hξ le_rfl
  · have h1 := abs_re_le_norm ((if q ≤ 0 then (1 / 3 : ℂ) else chi q (bs ξ q k)) - 1 / 3)
    have h2 := (abs_le.1 (h1.trans (hw3 q hq))).1
    rw [sub_re, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring, ofReal_re] at h2
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring]; linarith
  · have h1 := norm_sub_norm_le (if q ≤ 0 then (1 / 3 : ℂ) else chi q (bs ξ q k)) (1 / 3)
    have h2 := hw3 q hq
    have h3 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    linarith
  · simp only [ite_eq_right (not_le.2 hq.1)]
    rw [chi_chi hq.1 (hlt hq).le (bs_lt hξ1 hq.1 (hlt hq) k).le]
    have := orbit_pos hBp hξ1 hq.1 (hlt hq) hnm k 0 hnm
    simp only [zero_add, ite_true] at this
    exact this.symm
  · simp only [le_refl, ite_true]
    have := root_start F
    rw [← neg_zero, cc_neg le_rfl] at this
    exact this
  · -- the cut
    obtain ⟨hu1, hux⟩ := hu q hq
    have h1 : u q = ξ⁻¹ := by rw [← chi_chi hq.1 (hlt hq).le hu1.le, he, chi_chi hq.1 (hlt hq).le
        hξi.le]
    obtain ⟨hr0, hr1⟩ := rs_mem hq.1 (hlt hq)
    have hunit : (rs q : ℂ) * ξ / ‖(rs q : ℂ) * ξ‖ = ξ := by
      have : (rs q : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      rw [hn hq]; field_simp
    set b₁ : ℂ := ξ * Qr (rs q) ξ⁻¹ with hb₁
    have hb1 : ‖b₁‖ = 1 := by rw [hb₁, norm_mul, hξ1, one_mul, norm_Qr_one hr1 hr0.le hξi]
    have hfix : ξ * Qr (rs q) b₁ = b₁ := by
      have h2 : (1 : ℂ) - rs q * ξ⁻¹ ≠ 0 := fun h => by
        have h3 : ‖(rs q : ℂ) * ξ⁻¹‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
        rw [norm_mul, hξi, mul_one, norm_real, Real.norm_of_nonneg hr0.le] at h3; linarith
      have h4 : (1 : ℂ) - rs q ^ 2 ≠ 0 := by
        have : (1 : ℝ) - rs q ^ 2 ≠ 0 := by nlinarith
        exact_mod_cast this
      have e1 : b₁ = (rs q - ξ⁻¹) / (1 - rs q * ξ⁻¹) := by rw [hb₁, Qr]; field_simp
      have e2 : (rs q : ℂ) - b₁ = ξ⁻¹ * (1 - rs q ^ 2) / (1 - rs q * ξ⁻¹) :=
          by rw [e1, sub_div' h2]; congr 1; ring
      have e3 : 1 - rs q * b₁ = (1 - rs q ^ 2) / (1 - rs q * ξ⁻¹) := by
        rw [e1, eq_div_iff h2, sub_mul, mul_div_assoc', div_mul_cancel₀ _ h2]; ring
      have e4 : ((rs q : ℂ) - b₁) / (1 - rs q * b₁) = ξ⁻¹ := by
        rw [e2, e3, div_div_div_cancel_right₀ h2, mul_div_cancel_right₀ _ h4]
      rw [Qr, mul_div_assoc, e4]; field_simp
    have hr1' : (f (ψp (rs q * ξ)))^[nm] (Bp (rs q * ξ) 0 ξ⁻¹) = Bp (rs q * ξ) 0 b₁ := by
      have := ret hBp hnm (hμ0 hq) (hμ1 hq) hξi.le (by rw [hunit, hn hq]; exact hb1.le)
      rwa [hunit, hn hq] at this
    have hr2 : (f (ψp (rs q * ξ)))^[nm] (Bp (rs q * ξ) 0 b₁) = Bp (rs q * ξ) 0 b₁ := by
      have := ret hBp hnm (hμ0 hq) (hμ1 hq) hb1.le (by rw [hunit, hn hq, hfix]; exact hb1.le)
      rwa [hunit, hn hq, hfix] at this
    have hall : ∀ j : ℕ, (f (ψp (rs q * ξ)))^[(j + 1) * nm] (Bp (rs q * ξ) 0 ξ⁻¹) = Bp (rs q * ξ)
        0 b₁ := fun j => by
      rw [add_mul, one_mul, Function.iterate_add_apply, hr1']
      have : Function.IsFixedPt (f (ψp (rs q * ξ)))^[nm] (Bp (rs q * ξ) 0 b₁) := hr2
      have h2 := this.iterate j
      rw [← Function.iterate_mul, mul_comm nm j] at h2
      exact h2
    obtain ⟨hp1, l, hl, hp2⟩ := F.per (-q) (hmem ⟨hq.1.le, hq.2⟩)
    rw [cc_neg hq.1.le, hux, h1] at hp1 hp2
    have hlk : 0 < l * k := by positivity
    have h3 := hall (l * k - 1)
    rw [Nat.sub_add_cancel hlk, mul_assoc, hp2] at h3
    have h4 := hall (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), ← h3] at h4
    exact hp1 h4
  · -- the marks
    have h1 := (marks_neg hBp hξ1 hq.1 (hlt hq) hnm (k := k)).2 b hb
    by_contra hcon
    refine h1 (fun hP => hcon ?_) hE
    obtain ⟨j, hj, rfl⟩ := hP
    refine ⟨bs_lt hξ1 hq.1 (hlt hq) j, ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · left; exact chi_b0 hq.1
    · right
      have := (h104 q hq).2.2.1 j hj0 hj
      exact ⟨this, this.trans (h104 q hq).2.2.2.2⟩
  · have h1 := F.bdry (-q) (hmem hq)
    rw [cc_neg hq.1] at h1
    exact ray_notMem_intK hY (interior_subset (h0K q hq)) h1 t (Es_intK (h0K q hq) _ hE)
  · intro v hv hI
    have := root_avoid F v hv hI
    rw [← neg_zero, cc_neg le_rfl] at this
    exact this
  · have ht : Tendsto (fun q : ℝ => -q) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_neg (G := ℝ)).tendsto 0; rw [neg_zero] at this; exact this.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact (neg_neg_of_pos hq).ne
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε v hv
    obtain ⟨t, h1, h2⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 F.Φ_lim ε hε v hv
    refine ⟨t, h1, ?_⟩
    filter_upwards [ht.eventually h2, self_mem_nhdsWithin] with q h3 h4 y hy
    have h5 : (0 : ℝ) < q := h4
    have := h3 y hy
    rwa [Phs, Chs, ite_eq_left (neg_neg_of_pos h5), rs_neg, abs_neg, abs_of_pos h5] at this
end

end MLC.Centers
end
