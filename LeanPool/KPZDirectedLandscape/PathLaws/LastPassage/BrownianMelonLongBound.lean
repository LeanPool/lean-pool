/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLongBoundPortmanteau

/-! # Brownian melon long bound -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace PathLaws.DL

open BrownianBridgeGibbs

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV `P:longbound`, using the two-sided estimate
`airy_actual_passage_error_summable` from task DL-PROVE-AIRY-ACTUAL-PASSAGE-ERROR. -/
theorem brownian_melon_longbound_of_deps
    (h_airy_actual_passage_error_summable :
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
      ∀ (x : ℝ) (hx : 0 < x),
      ∃ d : ℕ, ∀ ε : ℝ, 0 < ε →
        Summable (fun k : ℕ+ => P.toMeasure.real {L |
          ε * (k.val : ℝ) ^ ((3 : ℝ) / 7) * (Real.log k.val) ^ d <
            |lastPassage (k := k.val - 1) (fun i => L i.rev.val)
              ⟨(0, x), hx.le⟩ - 2 * Real.sqrt (2 * k.val * x)|}))
    (x : ℝ) (hx : 0 < x) (z : ℕ+ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (∑' k : ℕ+, Filter.limsup (fun n : ℕ =>
      if hk : k.val - 1 ≤ n then
        if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
            rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (z k) then
          (brownianMelonCenteredPrefixLaw n (k.val - 1) hk x (z k) hx ht).toMeasure
            {v | ε * Real.sqrt k.val < |v - 2 * Real.sqrt (2 * k.val * x)|}
        else 0
      else 0) atTop) ≠ ∞ := by
  -- Choose the actual padded limit once, with all its rectangular projections.
  obtain ⟨Q, P, hQ, hP, _, hrect, _⟩ := exists_brownian_melon_centered_prefix_tendsto
  have hQeq : Q = paddedLaw := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    exact hQ n
  have hP' : Tendsto paddedLaw atTop (𝓝 P) := hQeq ▸ hP
  obtain ⟨d, hd⟩ := h_airy_actual_passage_error_summable P hP' x hx
  -- Transfer the actual Airy estimate through the continuous passage map.
  have hAiry (δ : ℝ) (hδ : 0 < δ) :
      Summable (fun k : ℕ+ =>
        (P.map (fun f => lastPassage (k := (k : ℕ) - 1)
          (fun i => f i.rev.val) ⟨(0, x), hx.le⟩)).toMeasure.real
          {v | δ * (k : ℝ) ^ ((3 : ℝ) / 7) * (Real.log (k : ℝ)) ^ (d : ℝ) <
            |v - 2 * Real.sqrt (2 * (k : ℝ) * x)|}) := by
    convert hd δ hδ using 1
    funext k
    have hc : Continuous (fun f : LineEnsemble => lastPassage (k := (k : ℕ) - 1)
        (fun i => f i.rev.val) ⟨(0, x), hx.le⟩) :=
      continuous_lastPassage.comp ((continuous_pi fun i => continuous_apply i.rev.val).prodMk
        continuous_const)
    have hs : MeasurableSet {v : ℝ | δ * (k : ℝ) ^ ((3 : ℝ) / 7) *
        (Real.log (k : ℝ)) ^ (d : ℝ) < |v - 2 * Real.sqrt (2 * (k : ℝ) * x)|} :=
      (isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)).measurableSet
    simp only [Measure.real, ProbabilityMeasure.toMeasure_map, Real.rpow_natCast] at hs ⊢
    rw [Measure.map_apply hc.measurable hs]
    rfl
  -- Portmanteau and the smaller strict Airy threshold give real summability.
  have hsum := brownian_melon_prefix_limsup_summable P Q hQ hP hrect x hx z d hAiry ε hε
  -- The zero guards are bounded by the default probability laws used above.
  refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun k => ?_)
  let a := ε * Real.sqrt (k : ℝ)
  let b := 2 * Real.sqrt (2 * (k : ℝ) * x)
  let g : ℕ → ℝ≥0∞ := fun n => ((if hk : (k : ℕ) - 1 ≤ n then
    if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
      rescaledMelonTime ⟨n + 1, by omega⟩ (z k) then
      brownianMelonCenteredPrefixLaw n ((k : ℕ) - 1) hk x (z k) hx ht
    else default else default : ProbabilityMeasure ℝ) : Measure ℝ) {v | a < |v - b|}
  have hg : limsup g atTop ≤ 1 := by
    apply Filter.limsup_le_of_le
    · exact Filter.isCoboundedUnder_le_of_le _ (fun _ => bot_le)
    · exact Filter.Eventually.of_forall fun n => prob_le_one
  have hle : limsup (fun n : ℕ =>
      if hk : k.val - 1 ≤ n then
        if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
            rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (z k) then
          (brownianMelonCenteredPrefixLaw n (k.val - 1) hk x (z k) hx ht).toMeasure
            {v | a < |v - b|} else 0 else 0) atTop ≤ limsup g atTop := by
    apply Filter.limsup_le_limsup
    · exact Filter.Eventually.of_forall (fun n => by
      dsimp [g]
      split
      · split <;> simp only [le_refl, zero_le]
      · exact bot_le)
    · exact Filter.isCoboundedUnder_le_of_le _ (fun _ => bot_le)
    · exact ⟨⊤, Filter.Eventually.of_forall (fun _ => le_top)⟩
  have hfin : limsup g atTop ≠ ∞ := ne_top_of_le_ne_top (by simp) hg
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.limsup_toReal_eq (b := 1) (by simp)
    (Filter.Eventually.of_forall (fun _ => prob_le_one))] at hle
  exact hle

end PathLaws.DL
