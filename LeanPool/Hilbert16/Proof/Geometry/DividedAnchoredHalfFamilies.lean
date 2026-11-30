/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionField
public import LeanPool.Hilbert16.Proof.Analysis.SmoothHalfLineRepresentative
public import LeanPool.Hilbert16.Proof.Analysis.SmoothIntegralCurveExtension

/-! # Smooth anchored divided separatrix families

Source: §2.3, lines 239–249 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
This constructs the divided orbit families independently of physical travel windows.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Smooth divided half-orbits through the supplied local section hits.
Source: the finite-time smooth dependence implicit in §2.3, lines 239–249.
Choose actual hit witnesses away from parameter zero, and choose the given reference
orbit at zero. Both choices have the same smooth initial section points. Balls and
corridors put every witness in the field domain. Smooth integral-curve extension and
the half-line representative lemma give total smooth representatives after shrinking
parameters. All assertions about the old half-orbits survive because the representatives
agree there pointwise; in particular the reference identities and endpoint limits do.
The opposite half-lines are used only to supply smooth germs at time zero. -/
theorem dividedAnchoredHalfFamilies {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    (W : Set (I → ℝ)) (L : SeparatrixGap.LocalData W (D.dividedField T))
    (hdom : L.domain ⊆ univ ×ˢ D.domain)
    (hparam : L.crossSection.parametrization = D.crossSection.parametrization)
    (hends : ∀ q ∈ W, L.outgoing.equilibrium q = D.pointMinus ∧
      L.incoming.equilibrium q = D.pointPlus)
    (hu : ContDiffOn ℝ ∞ L.unstableCoordinate W)
    (hs : ContDiffOn ℝ ∞ L.stableCoordinate W) :
    ∃ (U : Set (I → ℝ)) (etaU etaS : (I → ℝ) → ℝ → Plane),
      IsOpen U ∧ (0 : I → ℝ) ∈ U ∧ U ⊆ W ∧
      (∀ q ∈ U,
        IsIntegralCurveOn (etaU q) (fun _ ↦ D.dividedField T q) (Iic 0) ∧
        etaU q 0 = L.crossSection.parametrization (L.unstableCoordinate q) ∧
        (∀ t ≤ 0, etaU q t ∈ D.domain) ∧ Tendsto (etaU q) atBot (𝓝 D.pointMinus)) ∧
      (∀ q ∈ U,
        IsIntegralCurveOn (etaS q) (fun _ ↦ D.dividedField T q) (Ici 0) ∧
        etaS q 0 = L.crossSection.parametrization (L.stableCoordinate q) ∧
        (∀ t, 0 ≤ t → etaS q t ∈ D.domain) ∧ Tendsto (etaS q) atTop (𝓝 D.pointPlus)) ∧
      (∀ t ≤ 0, etaU 0 t = D.gamma t) ∧
      (∀ t, 0 ≤ t → etaS 0 t = D.gamma t) ∧
      (∀ q ∈ U, ∀ t ≤ 0,
        ContDiffAt ℝ ∞ (fun p : (I → ℝ) × ℝ ↦ etaU p.1 p.2) (q, t)) ∧
      (∀ q ∈ U, ∀ t, 0 ≤ t →
        ContDiffAt ℝ ∞ (fun p : (I → ℝ) × ℝ ↦ etaS p.1 p.2) (q, t)) := by
  classical
  have hrawU (q : I → ℝ) : ∃ x : ℝ → Plane,
      (q ∈ W → IsIntegralCurveOn x (fun _ ↦ D.dividedField T q) (Iic 0) ∧
        x 0 = L.crossSection.parametrization (L.unstableCoordinate q) ∧
        (∀ t ≤ 0, x t ∈ D.domain) ∧ Tendsto x atBot (𝓝 D.pointMinus)) ∧
      (q = 0 → x = D.gamma) := by
    by_cases hq0 : q = 0
    · subst q
      refine ⟨D.gamma, fun _ ↦ ⟨(D.gamma_divided_integralCurve T hT).isIntegralCurveOn _,
        ?_, fun t _ ↦ D.gamma_mem_domain t, D.gamma_atBot⟩, fun _ ↦ rfl⟩
      rw [L.unstable_zero, hparam, D.section_zero]
    · by_cases hq : q ∈ W
      · obtain ⟨_, a, x, _, hx, hx0, hlim, _, hball, hcorr, _⟩ := L.unstable_hit q hq
        refine ⟨x, fun _ ↦ ⟨hx, hx0, ?_, ?_⟩, fun h ↦ (hq0 h).elim⟩
        · intro t ht
          by_cases ha : t ≤ -a
          · exact (hdom (L.outgoing.ball_in_domain q hq _ (hball t ha).1)).2
          · exact (hdom (L.outgoing.corridor_in_domain q hq _
              (hcorr t ⟨le_of_not_ge ha, ht⟩))).2
        · simpa only [(hends q hq).1] using hlim
      · exact ⟨D.gamma, fun h ↦ (hq h).elim, fun h ↦ (hq0 h).elim⟩
  have hrawS (q : I → ℝ) : ∃ x : ℝ → Plane,
      (q ∈ W → IsIntegralCurveOn x (fun _ ↦ D.dividedField T q) (Ici 0) ∧
        x 0 = L.crossSection.parametrization (L.stableCoordinate q) ∧
        (∀ t, 0 ≤ t → x t ∈ D.domain) ∧ Tendsto x atTop (𝓝 D.pointPlus)) ∧
      (q = 0 → x = D.gamma) := by
    by_cases hq0 : q = 0
    · subst q
      refine ⟨D.gamma, fun _ ↦ ⟨(D.gamma_divided_integralCurve T hT).isIntegralCurveOn _,
        ?_, fun t _ ↦ D.gamma_mem_domain t, D.gamma_atTop⟩, fun _ ↦ rfl⟩
      rw [L.stable_zero, hparam, D.section_zero]
    · by_cases hq : q ∈ W
      · obtain ⟨_, a, x, _, hx, hx0, hlim, _, hball, hcorr, _⟩ := L.stable_hit q hq
        refine ⟨x, fun _ ↦ ⟨hx, hx0, ?_, ?_⟩, fun h ↦ (hq0 h).elim⟩
        · intro t ht
          by_cases ha : a ≤ t
          · exact (hdom (L.incoming.ball_in_domain q hq _ (hball t ha).1)).2
          · exact (hdom (L.incoming.corridor_in_domain q hq _
              (hcorr t ⟨ht, le_of_not_ge ha⟩))).2
        · simpa only [(hends q hq).2] using hlim
      · exact ⟨D.gamma, fun h ↦ (hq h).elim, fun h ↦ (hq0 h).elim⟩
  choose xU hxU hrU using hrawU
  choose xS hxS hrS using hrawS
  have hU0 : ContDiffOn ℝ ∞ (fun q ↦ xU q 0) W :=
    (L.crossSection.parametrization_smooth.comp hu
      (fun q hq ↦ (L.unstable_hit q hq).1)).congr (fun q hq ↦ (hxU q hq).2.1)
  have hS0 : ContDiffOn ℝ ∞ (fun q ↦ xS q 0) W :=
    (L.crossSection.parametrization_smooth.comp hs
      (fun q hq ↦ (L.stable_hit q hq).1)).congr (fun q hq ↦ (hxS q hq).2.1)
  obtain ⟨U, etaU, hU, hUzero, hUW, heU, hjU⟩ :=
    smoothHalfLineRepresentative W L.parameters_open 0 L.zero_mem (Iic 0) (Or.inl rfl) xU
      (smoothIntegralCurveExtension W D.domain (Iic 0) L.parameters_open D.domain_open
        ordConnected_Iic (by simp) (D.dividedField T) (D.dividedField_joint_smooth T hT W)
        xU (fun q hq ↦ (hxU q hq).1) (fun q hq ↦ (hxU q hq).2.2.1) hU0)
  obtain ⟨S, etaS, hS, hSzero, hSW, heS, hjS⟩ :=
    smoothHalfLineRepresentative W L.parameters_open 0 L.zero_mem (Ici 0) (Or.inr rfl) xS
      (smoothIntegralCurveExtension W D.domain (Ici 0) L.parameters_open D.domain_open
        ordConnected_Ici (by simp) (D.dividedField T) (D.dividedField_joint_smooth T hT W)
        xS (fun q hq ↦ (hxS q hq).1) (fun q hq ↦ (hxS q hq).2.2.1) hS0)
  refine ⟨U ∩ S, etaU, etaS, hU.inter hS, ⟨hUzero, hSzero⟩,
    fun q hq ↦ hUW hq.1, ?_, ?_, ?_, ?_,
    fun q hq t ht ↦ hjU q hq.1 t ht, fun q hq t ht ↦ hjS q hq.2 t ht⟩
  · intro q hq
    have he := heU q hq.1
    refine ⟨?_, (he 0 (by simp)).trans (hxU q (hUW hq.1)).2.1,
      fun t ht ↦ (he t ht).symm ▸ (hxU q (hUW hq.1)).2.2.1 t ht, ?_⟩
    · intro t ht
      rw [he t ht]
      exact ((hxU q (hUW hq.1)).1 t ht).congr he (he t ht)
    · apply ((hxU q (hUW hq.1)).2.2.2).congr'
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      exact (he t ht).symm
  · intro q hq
    have he := heS q hq.2
    refine ⟨?_, (he 0 (by simp)).trans (hxS q (hSW hq.2)).2.1,
      fun t ht ↦ (he t ht).symm ▸ (hxS q (hSW hq.2)).2.2.1 t ht, ?_⟩
    · intro t ht
      rw [he t ht]
      exact ((hxS q (hSW hq.2)).1 t ht).congr he (he t ht)
    · apply ((hxS q (hSW hq.2)).2.2.2).congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (he t ht).symm
  · intro t ht
    exact (heU 0 hUzero t ht).trans (congrFun (hrU 0 rfl) t)
  · intro t ht
    exact (heS 0 hSzero t ht).trans (congrFun (hrS 0 rfl) t)

end Hilbert16.Melnikov
