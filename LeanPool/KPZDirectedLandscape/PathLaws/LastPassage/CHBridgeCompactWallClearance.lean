/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeTrimmedWallClearance
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Provider.BridgeEndpoints

/-! # CH bridge compact wall clearance -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- Scalar helper for the wall event of Corwin–Hammond Definition 2.3 and its
use on the closed strips in Lemma 5.10. The interior equality is supplied by
`ch_bridge_trimmed_wall_clearance_ae`, the accepted Corollary 2.9 argument.
The envelope input comes from the least concave majorant in Definition 5.3.
Lean derives the endpoint margins from the bridge endpoint values and
continuity of the path minus the envelope. -/
theorem ch_bridge_compact_wall_clearance_ae (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : ℝ) (S : Set (Set.Icc (0 : ℝ) (T : ℝ))) (hS : IsCompact S)
    (f : Set.Icc (0 : ℝ) (T : ℝ) → ℝ)
    (g : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) (hfg : ∀ t, f t ≤ g t)
    (hx : g ⟨0, le_rfl, hT.le⟩ < x) (hy : g ⟨T, hT.le, le_rfl⟩ < y) :
    let μ := (brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t ∈ S, f t ≤ p t} =ᵐ[μ]
      {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, f t + δ ≤ p t} ∧
    {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t ∈ S, f t < p t} =ᵐ[μ]
      {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, f t + δ ≤ p t} := by
  classical
  let μ := (brownianBridgeLaw hT x y standardWienerPathLaw :
    Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
  let D : ℕ → Set (Set.Icc (0 : ℝ) (T : ℝ)) := fun j =>
    {t | t ∈ S ∧ 1 / ((j : ℝ) + 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ T - 1 / ((j : ℝ) + 1)}
  -- The countable family of interior trims has simultaneous clearance.
  have ht : ∀ᵐ p ∂μ, ∀ j, (∀ t ∈ D j, f t ≤ p t) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ D j, f t + δ ≤ p t := by
    apply ae_all_iff.mpr
    intro j
    have he := ch_bridge_trimmed_wall_clearance_ae T hT x y (D j) f
      ⟨1 / ((j : ℝ) + 1), by positivity, fun t ht => ⟨ht.2.1, ht.2.2⟩⟩
    filter_upwards [he] with p hp
    exact hp.mp
  have hend : ∀ᵐ p ∂μ, p ⟨0, le_rfl, hT.le⟩ = x ∧ p ⟨T, hT.le, le_rfl⟩ = y :=
    PathLaws.Provider.brownianBridgeLaw_endpoints_ae standardWienerPathLaw
      standardWienerPathLaw_isBrownian hT x y
  have hAC : {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t ∈ S, f t ≤ p t} =ᵐ[μ]
      {p | ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, f t + δ ≤ p t} := by
    filter_upwards [ht, hend] with p hp he
    apply propext
    constructor
    · intro ha
      -- Continuity of the path minus the majorant gives endpoint margins.
      let q : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := p - g
      have hq0 : 0 < q ⟨0, le_rfl, hT.le⟩ := by simp [q, he.1]; linarith
      have hqT : 0 < q ⟨T, hT.le, le_rfl⟩ := by simp [q, he.2]; linarith
      obtain ⟨ε₀, hε₀, h₀⟩ := Metric.continuousAt_iff.mp q.continuous.continuousAt _ (half_pos hq0)
      obtain ⟨ε₁, hε₁, h₁⟩ := Metric.continuousAt_iff.mp q.continuous.continuousAt _ (half_pos hqT)
      -- The compact part outside the endpoint neighborhoods fits in a single trim.
      let t₀ : Set.Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, hT.le⟩
      let t₁ : Set.Icc (0 : ℝ) (T : ℝ) := ⟨T, hT.le, le_rfl⟩
      let K := S ∩ {t | ε₀ ≤ dist t t₀} ∩ {t | ε₁ ≤ dist t t₁}
      have hK : IsCompact K :=
        IsCompact.inter_right
          (hS.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const)))
          (isClosed_le continuous_const (continuous_id.dist continuous_const))
      obtain ⟨η, hη, hηK⟩ := hK.exists_forall_le'
        (((continuous_id.dist continuous_const).min
          (continuous_id.dist continuous_const) :
          Continuous (fun t => min (dist t t₀) (dist t t₁))).continuousOn)
        (fun t ht => lt_min (hε₀.trans_le ht.1.2) (hε₁.trans_le ht.2))
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
      have hKD : K ⊆ D j := by
        intro t ht
        have hl := hj.le.trans ((hηK t ht).trans (min_le_left _ _))
        have hr := hj.le.trans ((hηK t ht).trans (min_le_right _ _))
        change _ ≤ dist t t₀ at hl
        change _ ≤ dist t t₁ at hr
        simp only [t₀, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1] at hl
        simp only [t₁, Subtype.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr t.2.2)] at hr
        exact ⟨ht.1.1, hl, by linarith⟩
      obtain ⟨δ, hδ, hδD⟩ := hp j (fun t ht => ha t ht.1)
      refine ⟨min δ (min (q ⟨0, le_rfl, hT.le⟩ / 2) (q ⟨T, hT.le, le_rfl⟩ / 2)),
        lt_min hδ (lt_min (half_pos hq0) (half_pos hqT)), ?_⟩
      intro t htS
      by_cases hl : dist t t₀ < ε₀
      · have hh := h₀ hl
        have hd' : |q t - q ⟨0, le_rfl, hT.le⟩| < q ⟨0, le_rfl, hT.le⟩ / 2 := by simpa
          [Real.dist_eq] using hh
        have := (abs_lt.mp hd').1
        have := hfg t
        have hm : min δ (min (q ⟨0, le_rfl, hT.le⟩ / 2) (q ⟨T, hT.le, le_rfl⟩ / 2)) ≤ q ⟨0, le_rfl,
          hT.le⟩ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hqt : q t = p t - g t := rfl
        linarith
      · by_cases hr : dist t t₁ < ε₁
        · have hh := h₁ hr
          have hd' : |q t - q ⟨T, hT.le, le_rfl⟩| < q ⟨T, hT.le, le_rfl⟩ / 2 := by simpa
            [Real.dist_eq] using hh
          have := (abs_lt.mp hd').1
          have := hfg t
          have hm : min δ (min (q ⟨0, le_rfl, hT.le⟩ / 2) (q ⟨T, hT.le, le_rfl⟩ / 2)) ≤ q ⟨T, hT.le,
            le_rfl⟩ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          have hqt : q t = p t - g t := rfl
          linarith
        · exact le_trans (add_le_add_right (min_le_left _ _) _)
            (hδD t (hKD ⟨⟨htS, le_of_not_gt hl⟩, le_of_not_gt hr⟩))
    · rintro ⟨δ, hδ, hh⟩ t ht
      linarith [hh t ht]
  -- Uniform clearance implies strict clearance, which implies weak clearance.
  constructor
  · exact hAC
  · filter_upwards [hAC] with p hp
    apply propext
    constructor
    · intro hb
      exact hp.mp (fun t ht => (hb t ht).le)
    · rintro ⟨δ, hδ, hh⟩ t ht
      linarith [hh t ht]

end PathLaws.DL
