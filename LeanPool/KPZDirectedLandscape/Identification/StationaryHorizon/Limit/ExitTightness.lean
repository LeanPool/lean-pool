/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.Barrier
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.ExitCombine
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.Growth
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exit-point tightness, uniform in `N` (memo node SH11)

Memo §3.3 (the Brownian analogue of BSS24 Lemma C.5). Let `R` be a Brownian motion with
diffusion coefficient `2` and drift `a` (the marginal of every class of DZ's tuple, SH6(a)) and
let `W` be `N = n + 1` independent two-sided standard Brownian rows, with preliminary Airy sheet
`S_N` (DOV §8). For every `y` and `ε > 0` there are `M` and `N₀` such that for all `N ≥ N₀`

`P(∃ x, |x| > M, x in the physical range, R(x) + S_N(x, y) ≥ R(0) + S_N(0, y) - 1) ≤ ε`.

No independence of `R` and `W` is needed. The three exceptional events are: the reversed
barrier fails (`reversed_barrier`, DOV Prop. 2.7), the one-point bound at the start `0` fails
(`rows_one_point_tail`, DOV Thm. 2.5), and `R` grows faster than linearly with slope `a`
(`exists_growth_const`). Outside them `exit_deterministic` applies. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace KPZIdentification.StationaryHorizon

open PathLaws PathLaws.DL

universe u

/-- A stretched-exponential tail can be made small. -/
theorem exists_tail_param {A c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ m : ℝ, 0 ≤ m ∧ A * Real.exp (-c * m ^ ((3 : ℝ) / 2)) ≤ ε := by
  have h1 : Tendsto (fun m : ℝ => c * m ^ ((3 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop hc
  have h2 : Tendsto (fun m : ℝ => A * Real.exp (-c * m ^ ((3 : ℝ) / 2))) atTop (𝓝 (A * 0)) := by
    refine Tendsto.const_mul A ?_
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    refine this.congr fun m => ?_
    simp only [Function.comp_apply, neg_mul]
  rw [mul_zero] at h2
  obtain ⟨m, hm1, hm2⟩ := ((h2.eventually (Iic_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  exact ⟨m, hm2, hm1⟩

/-- The scale `s = N^{1/6}` is eventually large. -/
theorem eventually_scale_ge (s₀ : ℝ) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → s₀ ≤ rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ := by
  refine ⟨⌈(max s₀ 0) ^ 6⌉₊, fun n hn => ?_⟩
  have h0 : 0 ≤ max s₀ 0 := le_max_right _ _
  have hn' : (max s₀ 0) ^ 6 ≤ ((n + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil ((max s₀ 0) ^ 6)
    have : (⌈(max s₀ 0) ^ 6⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  have h := Real.rpow_le_rpow (by positivity) hn' (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have heq : ((max s₀ 0) ^ 6) ^ ((1 : ℝ) / 6) = max s₀ 0 := by
    rw [one_div]; exact_mod_cast Real.pow_rpow_inv_natCast h0 (by norm_num)
  rw [heq] at h
  exact (le_max_left _ _).trans h

theorem rescaledMelonScale_succ (n : ℕ) :
    rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ = ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) := rfl

/-- The physical end time in terms of `s`. -/
theorem rescaledMelonTime_eq_scale (n : ℕ) (y : ℝ) :
    rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y =
      1 + 2 * y / rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 2 := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨_, _, _, h4, _⟩ := rpow_sixth_facts hN
  rw [rescaledMelonScale_succ]
  unfold rescaledMelonTime
  change 1 + 2 * y * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = _
  rw [h4]; ring

theorem airySheetPhysicalStart_eq_scale (n : ℕ) (x : ℝ) :
    airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x =
      2 * x / rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 2 := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨_, _, _, h4, _⟩ := rpow_sixth_facts hN
  rw [rescaledMelonScale_succ]
  unfold airySheetPhysicalStart
  change 2 * x * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = _
  rw [h4]; ring

/-- The barrier in terms of `s = N^{1/6}`. -/
theorem lppBarrier_eq_scale (n : ℕ) (m B t : ℝ) :
    lppBarrier ((n + 1 : ℕ) : ℝ) m B t =
      2 * rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 3 * Real.sqrt t +
        Real.sqrt t * (rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩)⁻¹ *
          (m + B * (Real.log (1 + rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 2 *
            |Real.log t|)) ^ ((2 : ℝ) / 3)) := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨_, h2, h3, _, h5⟩ := rpow_sixth_facts hN
  unfold lppBarrier rescaledMelonScale
  change _ = 2 * (((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 * Real.sqrt t +
    Real.sqrt t * (((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * (m + B * (Real.log
      (1 + (((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 * |Real.log t|)) ^ ((2 : ℝ) / 3))
  rw [h2, h3, Real.sqrt_mul hN.le, h5]
  ring

/-- The one-point centering in terms of `s`. -/
theorem onePoint_eq_scale (n : ℕ) (T : ℝ) :
    Real.sqrt T * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6) =
        Real.sqrt T * (rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩)⁻¹ ∧
      Real.sqrt ((n + 1 : ℝ) * T) =
        rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 3 * Real.sqrt T := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨_, h2, _, _, h5⟩ := rpow_sixth_facts hN
  have hc : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; ring
  rw [hc] at h2 h5
  rw [rescaledMelonScale_succ, hc]
  refine ⟨by rw [h2], ?_⟩
  rw [Real.sqrt_mul (by positivity), h5]

/-- Thresholds on `s` for `exit_deterministic`. -/
theorem scale_conditions {a B m y s : ℝ} (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hs : 1 + exitL a B + m + 9 * B + 2 * |y| ≤ s) :
    1 ≤ s ∧ exitL a B ≤ s ^ 2 ∧ (m + B) / s ^ 2 + 8 * B / s ≤ 1 ∧ 0 < 1 + 2 * y / s ^ 2 := by
  have hL := exitL_pos (a := a) hB
  have hy := abs_nonneg y
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  refine ⟨hs1, by nlinarith, ?_, ?_⟩
  · have h1 : (m + B) / s ^ 2 ≤ (m + B) / s := div_le_div_of_nonneg_left (by linarith)
      hs0 (by nlinarith)
    have h2 : (m + B) / s + 8 * B / s = (m + 9 * B) / s := by ring
    have h3 : (m + 9 * B) / s ≤ 1 := by rw [div_le_one hs0]; linarith
    linarith
  · have h1 : |2 * y / s ^ 2| < 1 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2), div_lt_one
        (by positivity)]
      norm_num; nlinarith
    linarith [neg_abs_le (2 * y / s ^ 2)]

/-- **Node SH11** (exit-point tightness, uniform in `N`; memo §3.3, the Brownian analogue of
BSS24 Lemma C.5): for the preliminary Airy sheet `S_N` of `N = n + 1` independent two-sided
Brownian rows and a Brownian motion `R` with diffusion coefficient `2` and drift `a`, for every
`y` and `ε > 0` there are `M` and `N₀` such that for `n ≥ N₀`, with probability at least `1 - ε`,
no physical start `x` with `|x| > M` comes within `1` of the start `0`. -/
theorem exit_tightness (a y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℝ) (N₀ : ℕ), ∀ n, N₀ ≤ n → ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (R : Ω → C(ℝ, ℝ)) (W : Fin (n + 1) → Ω → C(ℝ, ℝ)),
      AEMeasurable R μ → μ.map R = bmLaw 2 a → (∀ i, IsTwoSidedBrownianReal (W i) μ) →
      iIndepFun W μ →
      μ {ω | ∃ x : ℝ, M < |x| ∧
        airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
          rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y ∧
        R ω 0 + preliminaryAirySheet (fun i => W i ω) (0, y) - 1 ≤
          R ω x + preliminaryAirySheet (fun i => W i ω) (x, y)} ≤ ENNReal.ofReal ε := by
  obtain ⟨A, c, B, hA, hc, hB, hbar⟩ := reversed_barrier.{u}
  obtain ⟨K, c₂, hK, hc₂, htail⟩ := rows_one_point_tail.{u}
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨m, hm, hmε⟩ := exists_tail_param (A := A) hc hε3
  obtain ⟨m₂, hm₂, hm₂ε⟩ := exists_tail_param (A := K) hc₂ hε3
  obtain ⟨C, hC, hCε⟩ := exists_growth_const (v := 2) (by norm_num) a hε3
  obtain ⟨N₀, hN₀⟩ := eventually_scale_ge (1 + exitL a B + m + 9 * B + 2 * |y|)
  refine ⟨exitRadius a C m B m₂ y, N₀, ?_⟩
  intro n hn Ω _ μ _ R W hR hRlaw hW hWi
  obtain ⟨hs1, hsL, hsmall, hTpos⟩ := scale_conditions (a := a) hB.le hm (hN₀ n hn)
  set s := rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ with hs_def
  have hs0 : 0 < s := by linarith
  set T := rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y with hT_def
  have hT : T = 1 + 2 * y / s ^ 2 := rescaledMelonTime_eq_scale n y
  let T' : ℝ≥0 := ⟨T, by rw [hT]; exact hTpos.le⟩
  -- the three exceptional events
  let E₁ : Set Ω := {ω | ∃ (z : ℝ) (hz : z ≤ T), lppBarrier ((n + 1 : ℕ) : ℝ) m B (T - z) <
    lastPassage (fun i => W i ω) ⟨(z, T), hz⟩}
  let E₂ : Set Ω := {ω | m₂ * (Real.sqrt (T' : ℝ) * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6)) ≤
    |lastPassage (fun i => W i ω) (horizontalInterval T' T'.val_nonneg) -
      2 * Real.sqrt ((n + 1 : ℝ) * (T' : ℝ))|}
  let E₃ : Set Ω := R ⁻¹' (growthSet a C)ᶜ
  have hsub : {ω | ∃ x : ℝ, exitRadius a C m B m₂ y < |x| ∧
      airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤ T ∧
      R ω 0 + preliminaryAirySheet (fun i => W i ω) (0, y) - 1 ≤
        R ω x + preliminaryAirySheet (fun i => W i ω) (x, y)} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    rintro ω ⟨x, hxM, hguard, hineq⟩
    by_contra hω
    simp only [Set.mem_union, not_or] at hω
    obtain ⟨⟨h1, h2⟩, h3⟩ := hω
    -- the sheet at `x`
    have hu : T - airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x =
        1 + 2 * (y - x) / s ^ 2 := by
      rw [hT, airySheetPhysicalStart_eq_scale]; ring
    have hu0 : 0 ≤ 1 + 2 * (y - x) / s ^ 2 := by rw [← hu]; linarith
    have hbx : lastPassage (fun i => W i ω) ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x,
        T), hguard⟩ ≤ lppBarrier ((n + 1 : ℕ) : ℝ) m B (1 + 2 * (y - x) / s ^ 2) := by
      by_contra hlt
      push Not at hlt
      exact h1 ⟨_, hguard, by rw [hu]; exact hlt⟩
    rw [lppBarrier_eq_scale, ← hs_def] at hbx
    have hsqrtN : Real.sqrt ((n + 1 : ℕ) : ℝ) = s ^ 3 :=
      (rpow_sixth_facts (N := ((n + 1 : ℕ) : ℝ)) (by positivity)).2.2.2.2
    have hSx : preliminaryAirySheet (fun i => W i ω) (x, y) = s * (lastPassage (fun i => W i ω)
        ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x, T), hguard⟩ - 2 * s ^ 3 -
          2 * (y - x) * s) := by
      rw [preliminaryAirySheet_apply (fun i => W i ω) x y hguard]
      simp only [PNat.mk_coe]
      rw [hsqrtN, ← hs_def]
    have hSxle : preliminaryAirySheet (fun i => W i ω) (x, y) ≤
        -(s ^ 4 * (Real.sqrt (1 + 2 * (y - x) / s ^ 2) - 1) ^ 2) +
          (1 + |y - x| / s ^ 2) * (m + B) +
          2 * B * (3 * Real.sqrt |y - x| + 4 * |y - x| / s) := by
      refine le_trans ?_ (barrier_scaled_upper (d := y - x) hs1 hm hB.le hu0)
      rw [hSx]
      exact mul_le_mul_of_nonneg_left (by linarith) hs0.le
    -- the sheet at `0`
    have hguard0 : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ 0 ≤ T := by
      rw [airySheetPhysicalStart_eq_scale, hT]; simp only [mul_zero, zero_div]; linarith
    have hint : (⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ 0, T), hguard0⟩ :
        TimeInterval) = horizontalInterval T' T'.val_nonneg :=
      Subtype.ext (Prod.ext (by simp [airySheetPhysicalStart, horizontalInterval]) rfl)
    have hS0 : preliminaryAirySheet (fun i => W i ω) (0, y) = s * (lastPassage (fun i => W i ω)
        (horizontalInterval T' T'.val_nonneg) - 2 * s ^ 3 - 2 * y * s) := by
      rw [preliminaryAirySheet_apply (fun i => W i ω) 0 y hguard0]
      simp only [PNat.mk_coe]
      rw [hsqrtN, ← hs_def, hint, sub_zero]
    obtain ⟨hop1, hop2⟩ := onePoint_eq_scale n T
    rw [← hs_def] at hop1 hop2
    have h2' : ¬ m₂ * (Real.sqrt T * (n + 1 : ℝ) ^ (-(1 : ℝ) / 6)) ≤
        |lastPassage (fun i => W i ω) (horizontalInterval T' T'.val_nonneg) -
          2 * Real.sqrt ((n + 1 : ℝ) * T)| := h2
    rw [hop1, hop2] at h2'
    have hS0le := start_lower (ℓ := lastPassage (fun i => W i ω)
        (horizontalInterval T' T'.val_nonneg))
      hs1 hm₂ hT (by rw [hT]; exact hTpos) h2'
    -- the initial path
    have hRg : R ω ∈ growthSet a C := by simpa [E₃] using h3
    have := exit_deterministic (Rx := R ω x) (R0 := R ω 0)
      (S0 := preliminaryAirySheet (fun i => W i ω) (0, y)) hs1 hB.le hsL hsmall hxM hu0 hSxle
      (by rw [hS0]; exact hS0le) (hRg x)
    linarith
  -- probabilities
  have hμ₁ : μ E₁ ≤ ENNReal.ofReal (ε / 3) :=
    (hbar μ n W hW hWi m hm T).trans (ENNReal.ofReal_le_ofReal hmε)
  have hμ₂ : μ E₂ ≤ ENNReal.ofReal (ε / 3) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((htail μ n W hW hWi T' (by
      change (0 : ℝ) < T; rw [hT]; exact hTpos) m₂ hm₂).trans hm₂ε)
  have hμ₃ : μ E₃ ≤ ENNReal.ofReal (ε / 3) := by
    refine (Measure.le_map_apply hR _).trans ?_
    rw [hRlaw]; exact hCε
  calc _ ≤ μ (E₁ ∪ E₂ ∪ E₃) := measure_mono hsub
    _ ≤ μ E₁ + μ E₂ + μ E₃ := (measure_union_le _ _).trans (add_le_add_left
        (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
        congr 1; ring

end KPZIdentification.StationaryHorizon
