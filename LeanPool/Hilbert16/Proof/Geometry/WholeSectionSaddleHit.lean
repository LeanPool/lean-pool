/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.PrescribedBallSaddleSeeds
public import LeanPool.Hilbert16.Proof.Geometry.OpenSectionFinitePassage
public import LeanPool.Hilbert16.Proof.Analysis.HalfOrbitGluing

/-! # Continuing a selected saddle branch to the entire original section

Source: source TeX §2.3, lines 232–250; PROOF_ROUTE Section 2, items 3–4.
DAG node: G08_WholeSectionSaddleHit.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.SeparatrixGap
open Set Filter
open Hilbert16Target (Plane)
open scoped Topology ContDiff

/-- A prescribed section-free saddle ball and far-section separation give smooth hit
coordinates on the unchanged open section.

Source: §2.3, lines 232–250, the branch continuation step. Apply
`prescribedBallSaddleSeeds` with the given radius. Translate the reference orbit so
its seed occurs at time zero, then apply `openSectionFinitePassage`. Its far-image
hypothesis follows by restriction of the reference range. Glue each seed tail and
finite passage with `halfOrbitGluing`, and translate the resulting hit to zero.
The two pieces exclude earlier section hits, while eventual equality with the tail
preserves its equilibrium and normalized-ray limits. Classical choice supplies total
curves outside the parameter neighborhood, where no properties are required. -/
theorem wholeSectionSaddleHit
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (X : Q → Plane → Plane)
    (hX : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ X p.1 p.2) (U ×ˢ univ))
    (a : Plane) (hequilibrium : ∀ q ∈ U, X q a = 0)
    (ray : Plane) (hunit : ‖ray‖ = 1)
    (rate : Q → ℝ) (hrate : ContinuousOn rate U)
    (hpositive : ∀ q ∈ U, 0 < rate q)
    (heigenvector : ∀ q ∈ U, fderiv ℝ (X q) a ray = rate q • ray)
    (hopposite : ∀ q ∈ U, ∃ (r : ℝ) (w : Plane),
      r < 0 ∧ w ≠ 0 ∧ fderiv ℝ (X q) a w = r • w)
    (γ : ℝ → Plane) (hγ : IsIntegralCurve γ (fun _ z ↦ X 0 z))
    (hγregular : ∀ t : ℝ, X 0 (γ t) ≠ 0)
    (hlimit : Tendsto γ atBot (𝓝 a))
    (hray : Tendsto (fun t ↦ ‖γ t - a‖⁻¹ • (γ t - a)) atBot (𝓝 ray))
    (R : ℝ) (hR : 0 < R) (S : SignedSection)
    (hball : Disjoint (Metric.ball a R) S.image)
    (hcenter : S.parametrization 0 = γ 0)
    (htransverse : (deriv S.parametrization 0) 0 * X 0 (γ 0) 1 -
      (deriv S.parametrization 0) 1 * X 0 (γ 0) 0 ≠ 0)
    (hnoHit : ∀ t < 0, γ t ∉ S.image)
    (hfar : ∀ η : ℝ, 0 < η → η < S.radius →
      Disjoint (range γ)
        (closure (S.parametrization '' (Ioo (-S.radius) S.radius \ Ioo (-η) η)))) :
    ∃ (W : Set Q) (u : Q → ℝ) (α : Q → ℝ → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ u W ∧ u 0 = 0 ∧
      ∀ q ∈ W, u q ∈ Ioo (-S.radius) S.radius ∧
        IsIntegralCurveOn (α q) (fun _ ↦ X q) (Iic 0) ∧
        α q 0 = S.parametrization (u q) ∧ Tendsto (α q) atBot (𝓝 a) ∧
        Tendsto (fun t ↦ ‖α q t - a‖⁻¹ • (α q t - a)) atBot (𝓝 ray) ∧
        (∀ t < 0, α q t ∉ S.image) := by
  classical
  obtain ⟨W₀, L, b, ζ, hW₀, h0W₀, hW₀U, hL, hb, hb0, _, hζ⟩ :=
    prescribedBallSaddleSeeds U hU hzero X hX a hequilibrium ray hunit rate hrate
      hpositive heigenvector hopposite γ hγ hγregular hlimit hray R hR
  let γ₀ : ℝ → Plane := fun t ↦ γ (t - L)
  have hd (t : ℝ) (_ht : t ∈ Icc 0 L) : HasDerivAt γ₀ (X 0 (γ₀ t)) t := by
    simpa only [γ₀, Function.comp_def, one_smul, id_eq] using
      (hγ (t - L)).scomp t ((hasDerivAt_id t).sub_const L)
  have hc : S.parametrization 0 = γ₀ L := by simpa [γ₀] using hcenter
  have ht : (deriv S.parametrization 0) 0 * X 0 (γ₀ L) 1 -
      (deriv S.parametrization 0) 1 * X 0 (γ₀ L) 0 ≠ 0 := by
    simpa [γ₀] using htransverse
  obtain ⟨W, δ, τ, u, c, hW, h0W, hWW₀, hδ, _, hu, _, _, hu0, _, hcq⟩ :=
    openSectionFinitePassage W₀ hW₀ h0W₀ X (hX.mono (prod_mono hW₀U Subset.rfl))
      L hL γ₀ hd (fun t _ ↦ hγregular (t - L)) b hb (by simpa [γ₀] using hb0)
      S hc ht (fun t ht ↦ hnoHit (t - L) (sub_neg.mpr ht.2))
      (fun η hη hηS ↦ (hfar η hη hηS).mono_left (by
        rintro z ⟨t, _, rfl⟩
        exact mem_range_self (t - L)))
  have existsPath (q : Q) (hq : q ∈ W) :
      ∃ α : ℝ → Plane, IsIntegralCurveOn α (fun _ ↦ X q) (Iic 0) ∧
        α 0 = S.parametrization (u q) ∧ Tendsto α atBot (𝓝 a) ∧
        Tendsto (fun t ↦ ‖α t - a‖⁻¹ • (α t - a)) atBot (𝓝 ray) ∧
        (∀ t < 0, α t ∉ S.image) := by
    obtain ⟨hτ, _, hc0, hchit, hcd, hcavoid⟩ := hcq q hq
    obtain ⟨hζ0, hζd, hζball, hζlim, hζray⟩ := hζ q (hWW₀ hq)
    obtain ⟨G, hG, htail, hpass⟩ := halfOrbitGluing (fun _ ↦ X q) 0 (τ q) hτ.1.le
      (ζ q) (c q) (fun t ht ↦ (hζd t ht).hasDerivWithinAt)
      (fun t ht ↦ (hcd t ⟨by linarith [ht.1], ht.2.trans_lt hτ.2⟩).hasDerivWithinAt)
      (hζ0.trans hc0.symm)
    have heq : G =ᶠ[atBot] ζ q :=
      (eventually_le_atBot 0).mono (fun t ht ↦ htail ht)
    have hlimG : Tendsto G atBot (𝓝 a) := hζlim.congr' heq.symm
    have hrayG : Tendsto (fun t ↦ ‖G t - a‖⁻¹ • (G t - a)) atBot (𝓝 ray) := by
      apply hζray.congr'
      filter_upwards [heq] with t ht
      rw [ht]
    have htime : Tendsto (fun t : ℝ ↦ t + τ q) atBot atBot :=
      tendsto_atBot_add_const_right atBot (τ q) tendsto_id
    refine ⟨fun t ↦ G (t + τ q), ?_, ?_, hlimG.comp htime, hrayG.comp htime, ?_⟩
    · intro t ht
      have hdG := hG (t + τ q) (show t + τ q ∈ Iic (τ q) by
        change t ≤ 0 at ht
        change t + τ q ≤ τ q
        linarith)
      simpa only [one_smul, Function.comp_def, id_eq] using
        hdG.scomp t ((hasDerivAt_id t).add_const (τ q)).hasDerivWithinAt
          (show MapsTo (fun t : ℝ ↦ t + τ q) (Iic 0) (Iic (τ q)) by
            intro x hx
            change x + τ q ≤ τ q
            change x ≤ 0 at hx
            linarith)
    · simpa using (hpass ⟨hτ.1.le, le_rfl⟩).trans hchit
    · intro t ht
      change G (t + τ q) ∉ S.image
      by_cases hs : t + τ q ≤ 0
      · rw [htail hs]
        exact Set.disjoint_left.mp hball (hζball _ hs).1
      · rw [hpass ⟨(not_le.mp hs).le, by linarith⟩]
        exact hcavoid _ ⟨(not_le.mp hs).le, by linarith⟩
  let α : Q → ℝ → Plane := fun q ↦
    if hq : q ∈ W then (existsPath q hq).choose else fun _ ↦ a
  refine ⟨W, u, α, hW, h0W, hWW₀.trans hW₀U, hu, hu0, ?_⟩
  intro q hq
  refine ⟨(hcq q hq).2.1, ?_⟩
  simpa only [α, dite_eq_left hq] using (existsPath q hq).choose_spec

end Hilbert16.SeparatrixGap
