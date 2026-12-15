/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionField
public import LeanPool.Hilbert16.Proof.Geometry.MelnikovSeparatrixGap
public import LeanPool.Hilbert16.Proof.Analysis.HalfOrbitClock
public import LeanPool.Hilbert16.Proof.Geometry.HalfOrbitEndpointComparison
public import Mathlib.Analysis.ODE.Transform

/-!
# Physical clocks for continued confined seeds

Source: §2.3, lines 232–249, especially `dt₀ = (1 + T Z) dt`.
The finite crossing is an input. All curves below use saddleward time on `Ici 0`:
physical time at the incoming saddle and its reversal at the outgoing saddle.

The final comparison theorem explicitly requires an intersection of the two tails.
It proves the time-change and endpoint-order part independently of the still separate
same-ray intersection argument and of compact first-hit stability.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- On any compact piece of the actual domain, `1 + T Z` lies between one and a
finite positive constant. This applies to both a finite passage and a convergent
tail with its endpoint adjoined. Source: §2.3, lines 236–249. -/
theorem confinedSeed_timeFactor_bounds {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    (K : Set Plane) (hK : IsCompact K) (hKD : K ⊆ D.domain) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ K, 1 ≤ D.timeFactor T z ∧ D.timeFactor T z ≤ M := by
  have hc : ContinuousOn (D.timeFactor T) D.domain :=
    continuousOn_const.add (continuousOn_const.mul D.Z_smooth.continuousOn)
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hc.mono hKD)
  exact ⟨max M 1, le_max_right _ _, fun z hz ↦
    ⟨D.timeFactor_one_le T hT (hKD hz),
      (hM (mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩⟩

/-- A continued divided half-orbit has a complete, increasing physical clock.
The sign may be either saddleward orientation. The actual field identity is
checked on the supplied domain; no uniform bound on a family of tails is used.
The clock record includes quantitative time bounds, all hit-time bijections,
finite-interval order, initial point, image, and infinite-end preservation.
Source: §2.3, lines 236–249; specialize `halfOrbitClock` to `1 + T Z`. -/
theorem confinedSeed_physicalClock {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T) (q : I → ℝ) (σ : ℝ)
    (γ : ℝ → Plane) (e : Plane) (he : e ∈ D.domain)
    (hγ : IsIntegralCurveOn γ (fun _ z ↦ σ • D.dividedField T q z) (Ici 0))
    (hγD : MapsTo γ (Ici 0) D.domain) (hlim : Tendsto γ atTop (𝓝 e)) :
    ∃ (M : ℝ) (ψ : ℝ → ℝ),
      PositiveOrbitClock (insert e (γ '' Ici 0)) (Ici 0)
        (fun z ↦ σ • D.dividedField T q z) (D.timeFactor T) 1 M γ ψ ∧
      IsIntegralCurveOn (γ ∘ ψ) (fun _ z ↦ σ • D.field T q z) (Ici 0) := by
  have hc : ContinuousOn (D.timeFactor T) D.domain :=
    continuousOn_const.add (continuousOn_const.mul D.Z_smooth.continuousOn)
  obtain ⟨M, ψ, H⟩ := halfOrbitClock D.domain
    (fun z ↦ σ • D.dividedField T q z) (D.timeFactor T) hc
    (fun z hz ↦ D.timeFactor_one_le T hT hz) γ e he (Ici 0) (Or.inl rfl)
    hγ hγD ⟨fun _ ↦ hlim, fun h ↦ by
      have hh : (1 : ℝ) ∈ Iic (0 : ℝ) := h ▸ (by norm_num : (1 : ℝ) ∈ Ici (0 : ℝ))
      norm_num at hh⟩
  refine ⟨M, ψ, H, ?_⟩
  intro t ht
  have hz := hγD (H.inverse_bij.mapsTo ht)
  have hf : D.timeFactor T (γ (ψ t)) • (σ • D.dividedField T q (γ (ψ t))) =
      σ • D.field T q (γ (ψ t)) := by
    simp only [dividedField, smul_smul]
    rw [mul_left_comm, mul_inv_cancel₀ (D.timeFactor_pos T hT hz).ne', mul_one]
  simpa only [Function.comp_apply, hf] using H.orbit t ht

/-- The already continued finite passage keeps its endpoint and ordered subinterval
under the actual physical clock. Its positive duration lies between `a / M` and `a`.
Source: §2.3, line 243; the bounds use the compact convergent half-orbit chosen by
`confinedSeed_physicalClock`, not a parameter-uniform bound. -/
theorem confinedSeed_physicalFlight {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (q : I → ℝ) (σ : ℝ)
    (γ : ℝ → Plane) (e : Plane) (M : ℝ) (ψ : ℝ → ℝ)
    (H : PositiveOrbitClock (insert e (γ '' Ici 0)) (Ici 0)
      (fun z ↦ σ • D.dividedField T q z) (D.timeFactor T) 1 M γ ψ)
    (a : ℝ) (ha : 0 < a) :
    let θ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, (D.timeFactor T (γ u))⁻¹
    1 ≤ M ∧ 0 < θ a ∧ a / M ≤ θ a ∧ θ a ≤ a ∧
      (γ ∘ ψ) (θ a) = γ a ∧ BijOn θ (Icc 0 a) (Icc 0 (θ a)) := by
  let θ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, (D.timeFactor T (γ u))⁻¹
  have hz : (0 : ℝ) ∈ Ici 0 := by simp
  have hθ : 0 < θ a := by
    simpa [θ] using H.primitive_strictMono hz ha.le ha
  have hbounds := H.primitive_bounds 0 hz a ha.le
  have hinv := H.inverse_bounds 0 hz 1 (by norm_num)
  have hM : 1 ≤ M := by
    have hh := hinv.1.trans hinv.2
    simpa using hh
  refine ⟨hM, hθ, ?_, ?_, H.anchor a ha.le, ?_⟩
  · simpa [θ, abs_of_pos ha, abs_of_pos hθ] using hbounds.1
  · simpa [θ, abs_of_pos ha, abs_of_pos hθ] using hbounds.2
  · simpa [θ] using H.intervals 0 hz a ha.le

/-- Extract the actually selected physical witness in saddleward time. Domain
containment follows from the route ball and compact corridor, with the endpoint
included. This consumes only an actual hit, obtainable from the parent's
`B.stable_unique` or `B.unstable_unique` at its selected coordinate.
Source: §2.3, lines 232–249. -/
theorem confinedSeed_selectedPhysicalHalfOrbit {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (stable : Bool) (q : I → ℝ) (hq : q ∈ C.parameters) (s : ℝ)
    (hhit : if stable then SeparatrixGap.IsStableHit C.incoming q s
      else SeparatrixGap.IsUnstableHit C.outgoing q s) :
    ∃ η : ℝ → Plane,
      IsIntegralCurveOn η
        (fun _ z ↦ (if stable then (1 : ℝ) else -1) • D.field T q z) (Ici 0) ∧
      η 0 = C.crossSection.parametrization s ∧ MapsTo η (Ici 0) D.domain ∧
      Tendsto η atTop (𝓝 (if stable then D.pointPlus else D.pointMinus)) ∧
      Tendsto (fun t ↦ ‖η t - (if stable then D.pointPlus else D.pointMinus)‖⁻¹ •
        (η t - (if stable then D.pointPlus else D.pointMinus))) atTop
        (𝓝 (if stable then C.incoming.ray q else C.outgoing.ray q)) ∧
      (∀ t > 0, η t ∉ C.crossSection.image) := by
  cases stable
  · change SeparatrixGap.IsUnstableHit C.outgoing q s at hhit
    obtain ⟨_, R, η, hR, hη, hzero, hlim, hray, htail, hcorr, hno⟩ := hhit
    have he := C.outgoing_equilibrium q hq
    refine ⟨fun t ↦ η (-t), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [IsIntegralCurveOn, Function.comp_def, Set.Iic, Set.Ici, Pi.neg_apply]
        using hη.comp_mul (-1)
    · simpa using hzero
    · intro t ht
      by_cases hh : -t ≤ -R
      · exact (C.outgoing.ball_in_domain q hq _ (htail _ hh).1).2
      · exact (C.outgoing.corridor_in_domain q hq _
          (hcorr _ ⟨le_of_not_ge hh, by simpa using ht⟩)).2
    · simpa [he, Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot
    · simpa [he, Function.comp_def] using hray.comp tendsto_neg_atTop_atBot
    · intro t ht
      exact hno _ (neg_neg_of_pos ht)
  · change SeparatrixGap.IsStableHit C.incoming q s at hhit
    obtain ⟨_, R, η, hR, hη, hzero, hlim, hray, htail, hcorr, hno⟩ := hhit
    have he := C.incoming_equilibrium q hq
    refine ⟨η, ?_, hzero, ?_, ?_, ?_, hno⟩
    · simpa only [Bool.true_eq, ↓reduceIte, one_smul] using hη
    · intro t ht
      by_cases hh : R ≤ t
      · exact (C.incoming.ball_in_domain q hq _ (htail _ hh).1).2
      · exact (C.incoming.corridor_in_domain q hq _
          (hcorr _ ⟨ht, le_of_not_ge hh⟩)).2
    · simpa [he] using hlim
    · simpa [he] using hray

/-- Once the continued divided seed tail and the actual physical witness intersect,
the selected crossing occurs on the continued divided half-orbit. Both time variables
are saddleward and nonnegative. This is conditional on the explicit interior
intersection `hab`; equality of normalized rays alone is not silently assumed to
supply it.

Source: §2.3, lines 232–249. Use the complete physical clock above. Its strictly
increasing primitive sends the positive divided intersection time to a positive
physical time, preserving the common spatial point. Apply finite-time uniqueness
(`halfOrbitEndpointComparison_of_intersection`). The witness's no-later-hit clause
excludes the order in which the constructed crossing lies strictly within the
selected half-orbit. The inverse clock returns the surviving comparison to divided
time. The compact first-hit argument at the parent must still prove this occurrence
is the continued crossing itself. -/
theorem confinedSeed_physicalTimeComparison_of_intersection
    {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (q : I → ℝ) (σ : ℝ) (γ η : ℝ → Plane) (e : Plane) (he : e ∈ D.domain)
    (hγ : IsIntegralCurveOn γ (fun _ z ↦ σ • D.dividedField T q z) (Ici 0))
    (hη : IsIntegralCurveOn η (fun _ z ↦ σ • D.field T q z) (Ici 0))
    (hγD : MapsTo γ (Ici 0) D.domain) (hηD : MapsTo η (Ici 0) D.domain)
    (hlim : Tendsto γ atTop (𝓝 e)) (hsection : γ 0 ∈ C.crossSection.image)
    (hno : ∀ t > 0, η t ∉ C.crossSection.image)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : γ a = η b) :
    ∃ t ∈ Ici (0 : ℝ), γ t = η 0 := by
  obtain ⟨M, ψ, H, hphysical⟩ := confinedSeed_physicalClock D T C.time_nonneg q σ
    γ e he hγ hγD hlim
  let θ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, (D.timeFactor T (γ u))⁻¹
  have hθ : 0 < θ a := by
    have hh := H.primitive_strictMono (show (0 : ℝ) ∈ Ici 0 by simp) ha.le ha
    simpa [θ] using hh
  have hsmooth : ContDiffOn ℝ 1 (fun z ↦ σ • D.field T q z) D.domain :=
    ((D.field_joint_smooth T univ).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨mem_univ q, hz⟩)).const_smul σ
      |>.of_le (by simp)
  have hphysicalD : MapsTo (γ ∘ ψ) (Ici 0) D.domain := hγD.comp H.inverse_bij.mapsTo
  have hcmp := SeparatrixGap.halfOrbitEndpointComparison_of_intersection
    D.domain_open hsmooth (-1) (by norm_num) (γ ∘ ψ) η
    (by simpa only [neg_one_mul, neg_nonpos, Set.Ici] using hphysical)
    (by simpa only [neg_one_mul, neg_nonpos, Set.Ici] using hη)
    (fun t ht ↦ hphysicalD (by simpa using ht))
    (fun t ht ↦ hηD (by simpa using ht))
    (θ a) b (by linarith) (by linarith) ((H.anchor a ha.le).trans hab)
  rcases hcmp with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · exact ⟨ψ t, H.inverse_bij.mapsTo (by simpa using ht), h⟩
  · have ht0 : t = 0 := by
      by_contra hn
      have htp : 0 < t := lt_of_le_of_ne (by linarith) (Ne.symm hn)
      exact hno t htp (by rw [h, H.initial]; exact hsection)
    exact ⟨0, by simp, by simpa only [ht0, H.initial] using h.symm⟩

end Hilbert16.Melnikov
