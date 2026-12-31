/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Geometry.ConfinedSeedFiniteCrossing
public import LeanPool.Hilbert16.Proof.Geometry.ConfinedSeedRayComparison
public import LeanPool.Hilbert16.Proof.Analysis.HalfOrbitGluing
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness

/-!
# Bounded first-hit identification for confined tails with the reference endpoint ray

Source: §2.3, lines 232–249; §2.4, lines 265–267 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

private theorem selected_branch_orbit {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool)
    (q : I → ℝ) (hq : q ∈ C.parameters) :
    let actual : ℝ → Plane := fun t ↦ if stable then etaS q t else etaU q (-t)
    IsIntegralCurveOn actual
      (fun _ x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x) (Ici 0) ∧
    MapsTo actual (Ici 0) D.domain ∧
    actual 0 = C.crossSection.parametrization
      (if stable then C.stableCoordinate q else C.unstableCoordinate q) := by
  intro actual
  refine ⟨?_, ?_, ?_⟩
  · cases stable
    · simpa [actual, IsIntegralCurveOn, Set.Ici, Set.Iic, Function.comp_def, Pi.neg_apply]
        using (B.unstable_orbit q hq).1.comp_mul (-1)
    · simpa [actual] using (B.stable_orbit q hq).1
  · intro t ht
    change 0 ≤ t at ht
    cases stable
    · exact (B.unstable_orbit q hq).2.2.1 (-t) (by linarith)
    · exact (B.stable_orbit q hq).2.2.1 t ht
  · cases stable
    · simpa [actual] using (B.unstable_orbit q hq).2.1
    · exact (B.stable_orbit q hq).2.1

/-- A smooth confined seed with the prescribed reference ray lies on the selected
actual branch at a time in the fixed compact interval [R/2,2R]. No time selector
or continuity of a selector is asserted here.

Source: §2.3, lines 232–249; §2.4, lines 265–267; PROOF_ROUTE Section 2 items 3–4.
DAG: G06A_SeparatrixConfinedRayBoundedHit. This is the remaining geometric obligation.
The arbitrary-ray identification and the compact continuous selection are separate
proved lemmas. This statement assumes neither a stable graph nor uniform convergence
of the parameterwise infinite tails.

Proof: Set the signed divided field to +X/h at the incoming saddle and -X/h at
the outgoing saddle. It is smooth on D.domain because h=1+TZ is at least one.
Use `confinedSeedFiniteCrossing` to continue the smooth seed backwards along the
reference segment of length R by smooth ODE dependence. Section transversality
and the implicit function theorem give a nearby crossing with a
continuous duration equal to R at parameter zero. Shrink the parameter neighborhood
so this duration lies in (R/2,2R). Glue the finite passage to each supplied tail
by autonomous ODE uniqueness at the seed.

For fixed q, the tail, its endpoint limit and the finite passage form a compact
subset of D.domain. The same compactification applies to a selected physical hit
witness supplied by B.stable_unique or B.unstable_unique: its tail is eventually
arbitrarily close to the endpoint and its finite remainder lies in the domain.
The positive time factor has finite upper and strictly positive lower bounds on
each compact set. Positive time change therefore gives complete physical half-orbits
with unchanged spatial order and normalized rays. The ray in this statement equals
the route ray by C.incoming_ray or C.outgoing_ray. Same-ray saddle half-orbit comparison
orders the constructed and selected section crossings along one orbit. A constructed
crossing strictly saddleward of the selected crossing contradicts the selected
witness's no-other-hit property.

For the opposite order choose a small closed section patch around coordinate zero
inside C.crossSection.image. At q=0 the constructed finite passage is the reference
orbit by uniqueness. The reference selected first-hit certificate, time change and
uniqueness show that its part outside a short crossing-time interval avoids this
patch. Compact first-hit stability preserves this avoidance for nearby parameters.
The entire supplied infinite tail avoids the section by havoid. Smoothness of the
selected coordinate and its zero reference value put its crossing in the patch.
If it is saddleward of the constructed crossing, it must therefore lie in the short
crossing interval; local transverse crossing uniqueness identifies the two crossings.
This also covers equality in the half-orbit ordering. Thus the two endpoints agree.

Return to divided time. The constructed branch and the anchored actual branch solve
the same divided ODE through that endpoint. Continuous endpoint uniqueness identifies
them up to the seed, with the duration already confined to (R/2,2R). Intersect all
parameter neighborhoods with V and C.parameters and weaken the open interval to its
closed counterpart. The same argument applies with reversed outgoing time; it uses
no uniform estimates at infinite time. -/
theorem separatrixConfinedRayBoundedHit {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool)
    (V : Set (I → ℝ)) (hV : IsOpen V) (h0V : (0 : I → ℝ) ∈ V)
    (u : (I → ℝ) → Plane) (hu : ContDiffOn ℝ ∞ u V)
    (R ρ : ℝ) (hR : 0 < R) (_hρ : 0 < ρ)
    (havoid : Disjoint (Metric.ball (if stable then D.pointPlus else D.pointMinus) ρ)
      C.crossSection.image)
    (href : (if stable then etaS 0 R else etaU 0 (-R)) = u 0)
    (htail : ∀ q ∈ V, ∃ (δ : ℝ) (γ : ℝ → Plane),
      0 < δ ∧ γ 0 = u q ∧
      (∀ t ∈ Ioi (-δ),
        γ t ∈ Metric.ball (if stable then D.pointPlus else D.pointMinus) ρ ∧
        γ t ∈ D.domain ∧ HasDerivAt γ
          ((if stable then (1 : ℝ) else -1) • D.dividedField T q (γ t)) t) ∧
      Tendsto γ atTop (𝓝 (if stable then D.pointPlus else D.pointMinus)) ∧
      Tendsto (fun t ↦ ‖γ t - (if stable then D.pointPlus else D.pointMinus)‖⁻¹ •
        (γ t - (if stable then D.pointPlus else D.pointMinus))) atTop
        (𝓝 (if stable then -(‖deriv D.curve 1‖⁻¹ • deriv D.curve 1)
          else ‖deriv D.curve 0‖⁻¹ • deriv D.curve 0))) :
    ∀ᶠ q in 𝓝 (0 : I → ℝ), ∃ t ∈ Icc (R / 2) (2 * R),
      (if stable then etaS q t else etaU q (-t)) = u q := by
  classical
  obtain ⟨W, r, lo, hi, ε, K, θ, s, η, hW, h0W, hWV, hr, hrS,
    hlo, hlohi, hRwindow, hε, hK, hKD, hθ, hθ0, hθcont, hs, hs0,
    hη, hηref, hpass, hfirst⟩ :=
    confinedSeedFiniteCrossing D T C etaU etaS B stable V hV h0V u hu R hR href
  let X : (I → ℝ) → Plane → Plane :=
    fun q z ↦ (if stable then (-1 : ℝ) else 1) • D.dividedField T q z
  let ref : ℝ → Plane := fun t ↦ if stable then D.gamma (-t) else D.gamma t
  have hrefinj : Function.Injective ref := by
    intro a b hab
    cases stable
    · exact D.gamma_injective hab
    · exact neg_injective (D.gamma_injective hab)
  have hzero : η 0 R = C.crossSection.parametrization 0 := by
    simpa only [hθ0, hs0] using (hpass 0 h0W).2.2.2.1
  have hηcont : ContinuousOn (η 0) (Icc 0 R) := by
    intro t ht
    exact ((hpass 0 h0W).2.2.2.2.1 t
      ⟨by linarith [ht.1], by linarith [ht.2, hRwindow.2]⟩).1.continuousAt.continuousWithinAt
  let L : Set Plane := η 0 '' Icc 0 lo
  have hL : IsCompact L := isCompact_Icc.image_of_continuousOn
    (hηcont.mono (Icc_subset_Icc_right hRwindow.1.le))
  have hnot : C.crossSection.parametrization 0 ∉ L := by
    rintro ⟨t, ht, he⟩
    have heq : ref (t - R) = ref (R - R) := by
      exact (hηref t ⟨ht.1, ht.2.trans hRwindow.1.le⟩).symm.trans
        (he.trans (hzero.symm.trans (hηref R ⟨hR.le, le_rfl⟩)))
    have := hrefinj heq
    linarith [ht.2, hRwindow.1]
  have hparam : ContinuousAt C.crossSection.parametrization 0 :=
    (C.crossSection.parametrization_smooth.contDiffAt (isOpen_Ioo.mem_nhds
      ⟨by linarith [C.crossSection.radius_pos], C.crossSection.radius_pos⟩)).continuousAt
  obtain ⟨d, hd, hdL⟩ := Metric.mem_nhds_iff.mp
    (hparam (hL.isClosed.isOpen_compl.mem_nhds hnot))
  let a := min d r / 2
  have ha : 0 < a := half_pos (lt_min hd hr)
  have had : a < d := by dsimp [a]; linarith [min_le_left d r]
  have har : a < r := by dsimp [a]; linarith [min_le_right d r]
  have hbaseavoid : ∀ t ∈ Ico (-R) 0, ∀ y ∈ Icc (-a) a,
      ref t ≠ C.crossSection.parametrization y := by
    intro t ht y hy he
    have htR : t + R ∈ Icc 0 R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hhit : η 0 (t + R) = C.crossSection.parametrization y := by
      rw [hηref _ htR]
      simpa only [add_sub_cancel_right] using he
    by_cases htle : t + R ≤ lo
    · have hyL := hdL (show y ∈ Metric.ball (0 : ℝ) d from by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using
          (show -d < y ∧ y < d from ⟨by linarith [hy.1], by linarith [hy.2]⟩))
      exact hyL ⟨t + R, ⟨htR.1, htle⟩, hhit⟩
    · have heq := (hpass 0 h0W).2.2.2.2.2 (t + R)
        ⟨lt_of_not_ge htle, by linarith [htR.2, hRwindow.2]⟩ y
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ hhit
      rw [hθ0] at heq
      linarith [heq.1, ht.2]
  obtain ⟨W', hW', h0W', hW'W, hno⟩ := hfirst a ha har hbaseavoid
  let c : (I → ℝ) → ℝ := fun q ↦
    if stable then C.stableCoordinate q else C.unstableCoordinate q
  have hc0 : c 0 = 0 := by
    cases stable
    · exact C.coordinates_zero.1
    · exact C.coordinates_zero.2
  have hccont : ContinuousAt c 0 := by
    cases stable
    · exact B.unstable_smooth.continuousOn.continuousAt
        (C.parameters_open.mem_nhds C.zero_mem)
    · exact B.stable_smooth.continuousOn.continuousAt
        (C.parameters_open.mem_nhds C.zero_mem)
  have hcsmall : ∀ᶠ q in 𝓝 (0 : I → ℝ), c q ∈ Ioo (-a) a :=
    hccont (isOpen_Ioo.mem_nhds (by rw [hc0]; exact ⟨by linarith, ha⟩))
  have hθsmall : ∀ᶠ q in 𝓝 (0 : I → ℝ), θ q ∈ Ioo (R / 2) (2 * R) :=
    hθcont (isOpen_Ioo.mem_nhds (by rw [hθ0]; constructor <;> linarith))
  filter_upwards [hW'.mem_nhds h0W', hcsmall, hθsmall] with q hq hqc hqθ
  have hqW := hW'W hq
  have hqV := (hWV hqW).1
  have hqC := (hWV hqW).2
  obtain ⟨δ, γ, hδ, hγ0, hγ, hγlim, hγray⟩ := htail q hqV
  obtain ⟨hsq, hθq, hη0, hηend, hηode, hηunique⟩ := hpass q hqW
  have hθpos : 0 < θ q := hlo.trans hθq.1
  have hα : IsIntegralCurveOn (fun t ↦ γ (-t)) (fun _ ↦ X q) (Iic 0) := by
    intro t ht
    change t ≤ 0 at ht
    have hd := (hγ (-t) (by change -δ < -t; linarith)).2.2
    have hh := (hd.scomp t (hasDerivAt_neg t)).hasDerivWithinAt (s := Iic 0)
    cases stable <;> simpa [X, Function.comp_def] using hh
  have hβ : IsIntegralCurveOn (η q) (fun _ ↦ X q) (Icc 0 (θ q)) := by
    intro t ht
    exact (hηode t ⟨by linarith [ht.1], by linarith [ht.2, hθq.2]⟩).1.hasDerivWithinAt
  obtain ⟨g, hg, hgtail, hgpass⟩ := halfOrbitGluing (fun _ ↦ X q) 0 (θ q)
    hθpos.le (fun t ↦ γ (-t)) (η q) hα hβ (by simpa using hγ0.trans hη0.symm)
  let z : ℝ → Plane := fun t ↦ g (θ q - t)
  have hz : IsIntegralCurveOn z
      (fun _ x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x) (Ici 0) := by
    intro t ht
    change 0 ≤ t at ht
    have hh := (hg (θ q - t) (by change θ q - t ≤ θ q; linarith)).scomp t
      ((hasDerivAt_id t).const_sub (θ q)).hasDerivWithinAt
      (show MapsTo (fun t ↦ θ q - t) (Ici 0) (Iic (θ q)) from fun t ht ↦ by
        change 0 ≤ t at ht
        change θ q - t ≤ θ q; linarith)
    cases stable <;> simpa [X, z, Function.comp_def] using hh
  have hzpass (t : ℝ) (ht : t ∈ Icc 0 (θ q)) : z t = η q (θ q - t) :=
    hgpass ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hztail (t : ℝ) (ht : θ q ≤ t) : z t = γ (t - θ q) := by
    simpa only [neg_sub] using hgtail (show θ q - t ≤ 0 by linarith)
  have hzD : MapsTo z (Ici 0) D.domain := by
    intro t ht
    change 0 ≤ t at ht
    by_cases hle : t ≤ θ q
    · rw [hzpass t ⟨ht, hle⟩]
      exact (hKD q hqW _ (hηode (θ q - t)
        ⟨by linarith, by linarith [hθq.2]⟩).2).1
    · rw [hztail t (le_of_not_ge hle)]
      exact (hγ (t - θ q) (by change -δ < t - θ q; linarith)).2.1
  have hztail_event : z =ᶠ[atTop] (fun t ↦ γ (t - θ q)) :=
    (eventually_ge_atTop (θ q)).mono (fun t ht ↦ hztail t ht)
  have hshift : Tendsto (fun t : ℝ ↦ t - θ q) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-(θ q)) tendsto_id
  have hzlim : Tendsto z atTop (𝓝 (if stable then D.pointPlus else D.pointMinus)) :=
    (hγlim.comp hshift).congr' hztail_event.symm
  have hzray : Tendsto (fun t ↦
      ‖z t - (if stable then D.pointPlus else D.pointMinus)‖⁻¹ •
        (z t - (if stable then D.pointPlus else D.pointMinus))) atTop
      (𝓝 (if stable then -(‖deriv D.curve 1‖⁻¹ • deriv D.curve 1)
        else ‖deriv D.curve 0‖⁻¹ • deriv D.curve 0)) := by
    apply (hγray.comp hshift).congr'
    filter_upwards [hztail_event] with t ht
    simp only [Function.comp_apply, ht]
  have hz0 : z 0 = C.crossSection.parametrization (s q) := by
    rw [hzpass 0 ⟨le_rfl, hθpos.le⟩, sub_zero, hηend]
  have hsqS : s q ∈ Ioo (-C.crossSection.radius) C.crossSection.radius :=
    ⟨by linarith [hsq.1, C.crossSection.radius_pos],
      by linarith [hsq.2, C.crossSection.radius_pos]⟩
  have hhit : if stable then SeparatrixGap.IsStableHit C.incoming q (c q)
      else SeparatrixGap.IsUnstableHit C.outgoing q (c q) := by
    cases stable
    · exact (B.unstable_unique q hqC _).mpr rfl
    · exact (B.stable_unique q hqC _).mpr rfl
  obtain ⟨t, ht, he⟩ := confinedSeed_selectedHit_on_halfOrbit D T C stable q hqC
    (c q) hhit z hz hzD hzlim hzray (by rw [hz0]; exact ⟨s q, hsqS, rfl⟩)
  have ht0 : t = 0 := by
    by_contra hn
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm hn)
    by_cases hle : θ q ≤ t
    · have hb := (hγ (t - θ q) (by change -δ < t - θ q; linarith)).1
      have hcS : c q ∈ Ioo (-C.crossSection.radius) C.crossSection.radius :=
        ⟨by linarith [hqc.1, C.crossSection.radius_pos],
          by linarith [hqc.2, C.crossSection.radius_pos]⟩
      exact Set.disjoint_left.mp havoid hb (by
        rw [← hztail t hle, he]; exact ⟨c q, hcS, rfl⟩)
    · apply (hno q hq).2 (θ q - t)
        ⟨by linarith, by linarith⟩ (c q) ⟨hqc.1.le, hqc.2.le⟩
      rw [← hzpass t ⟨ht, le_of_not_ge hle⟩]
      exact he
  have hzselected : z 0 = C.crossSection.parametrization (c q) := by
    simpa only [ht0] using he
  let actual : ℝ → Plane := fun t ↦ if stable then etaS q t else etaU q (-t)
  obtain ⟨hactual, hactualD, hactual0⟩ :=
    selected_branch_orbit D T C etaU etaS B stable q hqC
  have hfield : ContDiffOn ℝ 1
      (fun x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x) D.domain :=
    (((D.dividedField_joint_smooth T C.time_nonneg univ).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun x hx ↦ ⟨mem_univ q, hx⟩)).const_smul
        (if stable then (1 : ℝ) else -1)).of_le (by simp)
  have heq := continuousEndpointUniqueness D.domain _ D.domain_open hfield
    (Ici 0) ordConnected_Ici 0 (by simp) z actual hz.continuousOn hactual.continuousOn
    hzD hactualD
    (fun t ht ↦ (hz t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
    (fun t ht ↦ (hactual t (interior_subset ht)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)) (hzselected.trans hactual0.symm)
  refine ⟨θ q, ⟨hqθ.1.le, hqθ.2.le⟩, ?_⟩
  change actual (θ q) = u q
  rw [← heq hθpos.le, hzpass (θ q) ⟨hθpos.le, le_rfl⟩, sub_self, hη0]

end Hilbert16.Melnikov
