/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetFiniteCompactComposition
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetFiniteCornerLocalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Airy sheet prelimit window mass -/

@[expose] public section

open Filter
open scoped Topology

namespace PathLaws.DL

/-- The rounded physical seam window eventually lies between all endpoints in a
fixed square, as required by `finiteCompact_parent_eq_composition` in DOV
Proposition 9.2. -/
theorem eventually_finiteCompact_window_admissible
    (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop) (θ : ℝ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hθ : Tendsto (fun n => (a n + 1 : ℝ) / (a n + b n + 2)) atTop (𝓝 θ))
    (k R : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (-k) k, ∀ z ∈ Set.Icc (-k) k,
      ∀ w ∈ Set.Icc (-R) R,
        2 * x * (a n + b n + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
          (a n + 1 : ℝ) / (a n + b n + 2) +
            2 * w * (a n + b n + 2 : ℝ) ^ (-(1 : ℝ) / 3) ∧
        (a n + 1 : ℝ) / (a n + b n + 2) +
            2 * w * (a n + b n + 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤
          1 + 2 * z * (a n + b n + 2 : ℝ) ^ (-(1 : ℝ) / 3) := by
  -- The total number of rows diverges, so the rounded spatial scale vanishes.
  have hN : Tendsto (fun n => (a n + b n + 2 : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ ((tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp ha)
    filter_upwards with n
    have hb : (0 : ℝ) ≤ b n := by positivity
    simpa only [Function.comp_apply] using (show (a n : ℝ) ≤ a n + b n + 2 by linarith)
  have hε : Tendsto (fun n => (a n + b n + 2 : ℝ) ^ (-(1 : ℝ) / 3))
      atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hN
  -- The aspect stays away from both endpoints, while the endpoint errors vanish.
  have hsmall : ∀ᶠ n in atTop,
      2 * (k + R) * (a n + b n + 2 : ℝ) ^ (-(1 : ℝ) / 3) < min θ (1 - θ) / 2 := by
    have ht : Tendsto (fun n => 2 * (k + R) *
        (a n + b n + 2 : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε.const_mul (2 * (k + R))
    exact ht.eventually_lt_const (by positivity)
  have hlow : ∀ᶠ n in atTop, θ / 2 < (a n + 1 : ℝ) / (a n + b n + 2) :=
    hθ.eventually_const_lt (by linarith)
  have hhigh : ∀ᶠ n in atTop, (a n + 1 : ℝ) / (a n + b n + 2) < (1 + θ) / 2 :=
    hθ.eventually_lt_const (by linarith)
  filter_upwards [hsmall, hlow, hhigh] with n hs hl hh x hx z hz w hw
  have hp : 0 ≤ (a n + b n + 2 : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
  have hxw : x - w ≤ k + R := by linarith [hx.2, hw.1]
  have hwz : w - z ≤ k + R := by linarith [hw.2, hz.1]
  have hmul₁ := mul_le_mul_of_nonneg_right hxw hp
  have hmul₂ := mul_le_mul_of_nonneg_right hwz hp
  have hm₁ := min_le_left θ (1 - θ)
  have hm₂ := min_le_right θ (1 - θ)
  constructor <;> nlinarith

/-- For fixed endpoints and seam, the finite parent dominates its two children
eventually, by `finiteCompact_child_sum_le_parent_iff` (DOV Proposition 9.2). -/
theorem eventually_finiteCompact_child_sum_le_parent
    (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop) (θ : ℝ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hθ : Tendsto (fun n => (a n + 1 : ℝ) / (a n + b n + 2)) atTop (𝓝 θ))
    (x z w : ℝ) :
    ∀ᶠ n in atTop, ∀ f : RowProfiles (a n + (b n + 1)),
      finiteCompactLeftField f (x, w) + finiteCompactRightField f (w, z) ≤
        preliminaryAirySheet f (x, z) := by
  -- Embed the fixed coordinates in a square and seam window.
  let k := max |x| |z|
  have hx : x ∈ Set.Icc (-k) k := abs_le.mp (le_max_left _ _)
  have hz : z ∈ Set.Icc (-k) k := abs_le.mp (le_max_right _ _)
  have hw : w ∈ Set.Icc (-|w|) |w| := abs_le.mp le_rfl
  filter_upwards [eventually_finiteCompact_window_admissible a b ha θ hθ₀ hθ₁ hθ k |w|] with n hn f
  exact (finiteCompact_child_sum_le_parent_iff f x w z (hn x hx z hz w hw).1
    (hn x hx z hz w hw).2).1

private theorem aemeasurable_finiteCompact_triple {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.ProbabilityMeasure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) (P : MeasureTheory.Measure Ω)) (a b : ℕ) :
    AEMeasurable (fun ω =>
      let f : RowProfiles (a + (b + 1)) := fun i => B (0 - (i.val : ℤ)) ω
      (preliminaryAirySheet f, (finiteCompactLeftField f, finiteCompactRightField f)))
      (P : MeasureTheory.Measure Ω) := by
  -- The two affine child row maps and the parent use the same Brownian coordinates.
  let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
  let ρ : ℝ := (b + 1 : ℝ) / (a + b + 2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hm (j : ℤ) := (hB j).aemeasurable_and_zero_provider.1
  -- Continuous field rescaling and preliminary-sheet evaluation preserve measurability.
  have hs (c : ℝ) : Measurable (scaleField c) := by
    exact (((ContinuousMap.continuous_precomp (Z := ℝ)
      ⟨fun p : ℝ × ℝ => (p.1 * c ^ (-(2 : ℝ) / 3),
        p.2 * c ^ (-(2 : ℝ) / 3)), by fun_prop⟩).const_smul
          (c ^ ((1 : ℝ) / 3)))).measurable
  have hf : AEMeasurable (fun ω (i : Fin (a + (b + 1) + 1)) =>
      B (0 - (i.val : ℤ)) ω) (P : MeasureTheory.Measure Ω) :=
    AEMeasurable.of_eval fun i => hm _
  have hl : AEMeasurable (fun ω (i : Fin (a + 1)) =>
      brownianAffinePath 0 θ hθ (prefixRows (a := a) (b := b + 1)
        (fun j => B (0 - (j.val : ℤ)) ω) i)) (P : MeasureTheory.Measure Ω) := by
    apply AEMeasurable.of_eval
    intro i
    exact (continuous_brownianAffinePath 0 θ hθ).measurable.comp_aemeasurable (hm _)
  have hr : AEMeasurable (fun ω (i : Fin (b + 1)) =>
      brownianAffinePath θ ρ hρ (adjacentRowSuffix (a := a) (b := b)
        (fun j => B (0 - (j.val : ℤ)) ω) i)) (P : MeasureTheory.Measure Ω) := by
    apply AEMeasurable.of_eval
    intro i
    exact (continuous_brownianAffinePath θ ρ hρ).measurable.comp_aemeasurable (hm _)
  -- Assemble the three coordinates in the order used by the compact-limit law.
  exact (continuous_preliminaryAirySheet.measurable.comp_aemeasurable hf).prodMk
    (((hs θ).comp continuous_preliminaryAirySheet.measurable).comp_aemeasurable hl |>.prodMk
      (((hs ρ).comp continuous_preliminaryAirySheet.measurable).comp_aemeasurable hr))

/-- The actual finite Brownian triple laws satisfy the rational upper hypothesis
of `airySheet_limit_attained_composition_ae`, by
`finiteCompact_child_sum_le_parent_iff` (DOV Proposition 9.2). -/
theorem airySheet_prelimit_upper
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.ProbabilityMeasure Ω)
    (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) (P : MeasureTheory.Measure Ω))
    (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop) (θ : ℝ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hθ : Tendsto (fun n => (a n + 1 : ℝ) / (a n + b n + 2)) atTop (𝓝 θ)) :
    ∀ x y w : ℚ, ∀ᶠ n in atTop,
      (P.map (fun ω =>
        let f : RowProfiles (a n + (b n + 1)) := fun i => B (0 - (i.val : ℤ)) ω
        (preliminaryAirySheet f, (finiteCompactLeftField f, finiteCompactRightField f))) :
          MeasureTheory.Measure (C(ℝ × ℝ, ℝ) × (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ))))
        {q | q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y)} = 1 := by
  intro x y w
  filter_upwards [eventually_finiteCompact_child_sum_le_parent a b ha θ hθ₀ hθ₁ hθ
    (x : ℝ) (y : ℝ) (w : ℝ)] with n hn
  have hc : IsClosed {q : C(ℝ × ℝ, ℝ) × (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) |
      q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y)} := by
    apply isClosed_le <;> fun_prop
  rw [MeasureTheory.ProbabilityMeasure.map_apply' P (aemeasurable_finiteCompact_triple P B hB _ _)
    hc.measurableSet]
  have hu : (fun ω =>
      let f : RowProfiles (a n + (b n + 1)) := fun i => B (0 - (i.val : ℤ)) ω
      (preliminaryAirySheet f, (finiteCompactLeftField f, finiteCompactRightField f))) ⁻¹'
        {q : C(ℝ × ℝ, ℝ) × (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) |
          q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y)} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    exact hn _
  rw [hu, MeasureTheory.measure_univ]

/-- The literal finite Brownian triple has the fixed-window mass required by
`airySheet_limit_attained_composition_ae`, using
`brownian_adjacent_seam_rounded_corner_localization` (DOV Proposition 9.2). -/
theorem airySheet_prelimit_window_mass
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.ProbabilityMeasure Ω)
    (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) (P : MeasureTheory.Measure Ω))
    (hind : ProbabilityTheory.iIndepFun B (P : MeasureTheory.Measure Ω))
    (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop) (θ : ℝ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hθ : Tendsto (fun n => (a n + 1 : ℝ) / (a n + b n + 2)) atTop (𝓝 θ)) :
    ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∃ hR : 0 ≤ R,
      ∀ᶠ n in atTop, 1 - ENNReal.ofReal η ≤
        (P.map (fun ω =>
          let f : RowProfiles (a n + (b n + 1)) := fun i => B (0 - (i.val : ℤ)) ω
          (preliminaryAirySheet f, (finiteCompactLeftField f, finiteCompactRightField f))) :
            MeasureTheory.Measure (C(ℝ × ℝ, ℝ) × (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ))))
          {q | ∀ p ∈ Set.Icc (-(k : ℝ)) k ×ˢ Set.Icc (-(k : ℝ)) k,
            q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p} := by
  intro k η hη
  obtain ⟨K, c, hK, hc, hloc⟩ := brownian_adjacent_seam_rounded_corner_localization
  -- Choose the tail threshold before choosing the finite size.
  have ht : Tendsto (fun m : ℝ => K * Real.exp (-c * m ^ ((3 : ℝ) / 4)))
      atTop (𝓝 0) := by
    have hp := tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)
    have he := Real.tendsto_exp_atBot.comp (hp.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa only [mul_zero, Function.comp_apply] using he.const_mul K
  obtain ⟨m, hmpos, hmtail⟩ : ∃ m : ℝ, 0 < m ∧
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) ≤ η := by
    have h := (ht.eventually_lt_const hη).and (eventually_gt_atTop (0 : ℝ))
    obtain ⟨m, hm⟩ := h.exists
    exact ⟨m, hm.2, hm.1.le⟩
  let R : ℝ := k + m / 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  filter_upwards [eventually_finiteCompact_window_admissible a b ha θ hθ₀ hθ₁ hθ k R] with n hadm
  obtain ⟨G, hG, htail, hgood⟩ := hloc (a n) (b n) (P : MeasureTheory.Measure Ω)
    B hB hind k (by positivity) m hmpos
  let F := fun ω =>
    let f : RowProfiles (a n + (b n + 1)) := fun i => B (0 - (i.val : ℤ)) ω
    (preliminaryAirySheet f, (finiteCompactLeftField f, finiteCompactRightField f))
  let C : Set (C(ℝ × ℝ, ℝ) × (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ))) :=
    {q | ∀ p ∈ Set.Icc (-(k : ℝ)) k ×ˢ Set.Icc (-(k : ℝ)) k,
      q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p}
  have hC : IsClosed C := airySheetCompactComposition_eq_isClosed R hR _
  -- A least physical maximizing cut is localized by the same good event.
  have hsub : G ⊆ F ⁻¹' C := by
    intro ω hω p hp
    rcases p with ⟨x, z⟩
    have hx := hp.1
    have hz := hp.2
    let N : ℝ := (a n + b n + 2 : ℝ)
    let t : ℝ := (a n + 1 : ℝ) / N
    let ε : ℝ := 2 * N ^ (-(1 : ℝ) / 3)
    have hε : 0 < ε := by dsimp [ε, N]; positivity
    have hzero : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
    have hord : ε * x ≤ 1 + ε * z := by
      have h := (hadm x hx z hz 0 hzero).1.trans (hadm x hx z hz 0 hzero).2
      dsimp [ε, N]; nlinarith
    let xy : TimeInterval := ⟨(ε * x, 1 + ε * z), hord⟩
    let f : RowProfiles (a n + (b n + 1)) := fun i => B (0 - (i.val : ℤ)) ω
    let U : ℝ := (leastOptimizer f xy).val ⟨a n, by omega⟩
    have hU : U ∈ adjacentMaximizingSeams (a n) (b n) f xy :=
      (adjacentMaximizingSeams_extrema (a n) (b n) f xy).1.1
    let w : ℝ := (U - t) / ε
    have hwid : t + ε * w = U := by dsimp [w]; field_simp; ring
    have hw : w ∈ Set.Icc (-R) R := by
      have h := hgood ω hω x hx z hz hord w (by change t + ε * w ∈ _; rw [hwid]; exact hU)
      constructor <;> dsimp [R] <;> linarith [h.1, h.2]
    have hc : (((a n + (b n + 1) + 1 : ℕ) : ℝ)) = N := by dsimp [N]; push_cast; ring
    have hxy : (⟨(airySheetPhysicalStart ⟨a n + (b n + 1) + 1, by omega⟩ x,
        rescaledMelonTime ⟨a n + (b n + 1) + 1, by omega⟩ z), by
          unfold airySheetPhysicalStart rescaledMelonTime
          simp only [PNat.mk_coe, hc]
          dsimp [ε, N] at hord
          nlinarith⟩ : TimeInterval) = xy := by
      apply Subtype.ext
      simp only [xy, airySheetPhysicalStart, rescaledMelonTime, PNat.mk_coe, hc]
      dsimp [ε]
      simp only [neg_div, mul_assoc, mul_comm]
    change preliminaryAirySheet f (x, z) = _
    apply finiteCompact_parent_eq_composition f x z R hR (hadm x hx z hz)
    refine ⟨w, hw, ?_⟩
    rw [hxy]
    convert hU using 1
    dsimp [t, ε, N] at hwid ⊢
    nlinarith [hwid]
  -- Transfer the null-measurable good set's mass through the literal readout.
  have htail' : (P : MeasureTheory.Measure Ω) Gᶜ ≤ ENNReal.ofReal η := by
    have h := ENNReal.ofReal_le_ofReal (htail.trans hmtail)
    simpa only [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _
      _)] using h
  have hmass : 1 - ENNReal.ofReal η ≤ (P : MeasureTheory.Measure Ω) G := by
    have hg := MeasureTheory.measure_compl₀ hG.compl (MeasureTheory.measure_ne_top _ _)
    rw [compl_compl, MeasureTheory.measure_univ] at hg
    rw [hg]
    exact tsub_le_tsub_left htail' _
  change 1 - ENNReal.ofReal η ≤ (P.map F : MeasureTheory.Measure _) C
  rw [MeasureTheory.ProbabilityMeasure.map_apply' P (aemeasurable_finiteCompact_triple P B hB _ _)
    hC.measurableSet]
  exact hmass.trans (MeasureTheory.measure_mono hsub)

end PathLaws.DL

end
