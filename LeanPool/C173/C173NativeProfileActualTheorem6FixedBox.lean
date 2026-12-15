/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileActualRookCurveCommon
public import LeanPool.C173.C173NativeProfileF9BaselineFirstTangent
public import LeanPool.C173.C173NativeProfileActualMatchedFirstJetNeighborhood
public import LeanPool.C173.C173NativeProfileMatchedB6F9F7
public import LeanPool.C173.C173NativeProfileActualF6OnF9Columns
public import LeanPool.C173.C173NativeProfileActualF10Nonspan
public import LeanPool.C173.C173NativeProfileActualGram
public import LeanPool.C173.C173NativeProfileHarmonicAxis
public import LeanPool.C173.C173NativeProfilePhysicalBranch
public import LeanPool.C173.C173NativeProfileUniformInverse
public import LeanPool.C173.C173NativeProfilePhysicalFixedBoxCost
public import LeanPool.C173.C173NativeSpringFixedBoxPositiveF7Limit
import Mathlib.Tactic.Linarith

/-! # The original native C173 Theorem 6 fixed-box Hellinger profile -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace C173.Call47
open Pathwise RootDensity Hierarchy RookPath C173.SpringBridge
open Call38 (PairGraph Site)
open C173.StaticEq30 (pairSimpleGraph)
open Call45 (stiffnessShiftSize)

/-- Exact original native fixed-box profile. For each sufficiently
small fixed physical search box (both trap and spring baseline
interior, quartic starts at zero), the positive infimum coefficient
is the attained centered F10 Hilbert residual squared. The target
path laws are the original Gibbs quartic laws; the cost minimizes
over every physical alternative, not only fitted or graded ones.
The sole analytic inputs are the original native chart clock margin
and genuine stationary path realizations. No W₂/W₄ witness, secular
lower bound, optimizer, Taylor jet or localization is assumed. -/
theorem nativeProfile_actual_theorem6_fixed_box
    {ΩR ΩS Ωh ΩRu ΩSu : Type}
    [MeasurableSpace ΩR] [MeasurableSpace ΩS] [MeasurableSpace Ωh]
    [MeasurableSpace ΩRu] [MeasurableSpace ΩSu]
    {P : Measure ΩR} {Q : Measure ΩS} {L : Measure Ωh} {PR : Measure ΩRu} {QS : Measure ΩSu}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure L]
    [IsProbabilityMeasure PR] [IsProbabilityMeasure QS]
    {α κ T amin U ρ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) (hmin : 0 < amin)
    (hU : 0 < U) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    {H : ℝ≥0} (hH : 0 < H) {alo ahi klo khi : ℝ}
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ < khi)
    (hBox : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ G : PairGraph, ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
        (harmonicGraphMatrix (pairSimpleGraph G) θ.1 θ.2.1) ≤ ρ)
    (hMoment : ∀ G : PairGraph, 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix
      (pairSimpleGraph G) α κ) * ρ + ρ ^ 2)/(4 * T)) *
      ((H : ℝ) + 2)) < α/(2 * T))
    (R : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph .rook) α κ) 0 0 T)
    (S : GibbsQuarticPath Q (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ) 0 0 T)
    (hR : R.InitialNoiseIndependent) (hS : S.InitialNoiseIndependent)
    (har : ∀ a k : ℝ, 0 < a → 0 ≤ k →
      GibbsQuarticPath L (harmonicGraphMatrix (pairSimpleGraph .shrikhande) a k) 0 0 T)
    (hiHar : ∀ a k ha hk, (har a k ha hk).InitialNoiseIndependent)
    (Ru : ∀ g : ℝ, 0 < g → GibbsQuarticPath PR (harmonicGraphMatrix (pairSimpleGraph .rook) α κ)
      (fun _ ↦ g) 0 T)
    (Su : ∀ θ : NativeGraphParams, 0 < θ.1 → 0 ≤ θ.2.1 → 0 ≤ θ.2.2 →
      GibbsQuarticPath QS (harmonicGraphMatrix (pairSimpleGraph .shrikhande) θ.1 θ.2.1)
        (fun _ ↦ θ.2.2) 0 T) :
    let Γ := pairSimpleGraph .shrikhande
    let K₀ := harmonicGraphMatrix Γ α κ
    let μ := Q.map (S.stateSegment H)
    let ν := homogeneousObservedLaw (H := H) S
    let master := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
    let q₄ := nativePathFourth (H := H) R S
    let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ := by
      classical
      exact if θ ∈ master then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T w θ y else 0
    ∃ (hJ : ∀ w θ, MemLp (J w θ) 2 ν) (hq : MemLp q₄ 2 ν),
      let x : NativeGraphParams := (α, κ, 0)
      let B w θ := (hJ w θ).toLp (J w θ)
      let A := B [nativeGraphBasis 0] x
      let U₀ := B [nativeGraphBasis 2] x
      let K := (1/2 : ℝ) • B [nativeGraphBasis 2, nativeGraphBasis 2, nativeGraphBasis 1] x -
        (3 * nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2, nativeGraphBasis 0] x
      let q := (1/2 : ℝ) • hq.toLp q₄
      let lawR (g : ℝ) := if hg : 0 < g then homogeneousObservedLaw (H := H) (Ru g hg) else ν
      let lawS (θ : NativeGraphParams) := if ht : 0 < θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 then
        homogeneousObservedLaw (H := H) (Su θ ht.1 ht.2.1 ht.2.2) else ν
      ∃ δ > 0, ∀ (al ah kl kh u : ℝ),
        α-δ ≤ al → al < α → α < ah → ah ≤ α + δ →
        κ-δ ≤ kl → kl < κ → κ < kh → kh ≤ κ + δ → 0 < u → u ≤ δ →
        let s := nativeGraphRectangle (al, kl, 0) (ah, kh, u)
        let Cost (g : ℝ) := sInf (Set.range fun θ : s ↦ hierarchySquaredHellinger ν (lawR g)
          (lawS θ.val)/g ^ 8)
        ∃ z : ℝ × ℝ × ℝ,
          let m := ‖q-nativeProfileNuisance A U₀ K z‖
          0 < m ∧ (∀ w, m ≤ ‖q-nativeProfileNuisance A U₀ K w‖) ∧
            Tendsto Cost (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (m ^ 2)) ∧
            ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, m ^ 2/2 < Cost g := by
  classical
  let Γ := pairSimpleGraph .shrikhande
  let K₀ := harmonicGraphMatrix Γ α κ
  let μ := Q.map (S.stateSegment H)
  let ν := homogeneousObservedLaw (H := H) S
  let master := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
  let q₄ := nativePathFourth (H := H) R S
  let x : NativeGraphParams := (α, κ, 0)
  let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ :=
    if θ ∈ master then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T w θ y else 0
  let lawR (g : ℝ) := if hg : 0 < g then homogeneousObservedLaw (H := H) (Ru g hg) else ν
  let lawS (θ : NativeGraphParams) := if ht : 0 < θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 then
    homogeneousObservedLaw (H := H) (Su θ ht.1 ht.2.1 ht.2.2) else ν
  let D := min (ahi-α) (min (khi-κ) U)/2
  have hd₀ : 0 < min (ahi-α) (min (khi-κ) U) := lt_min (sub_pos.mpr hah)
    (lt_min (sub_pos.mpr hkh) hU)
  have hd : 0 < D := half_pos hd₀
  have hdA : α + D ≤ ahi := by
    have h := (half_lt_self hd₀).le.trans (min_le_left (ahi-α) (min (khi-κ) U))
    change D ≤ ahi-α at h
    linarith
  have hdK : κ + D ≤ khi := by
    have h := (half_lt_self hd₀).le.trans ((min_le_right (ahi-α) (min (khi-κ) U)).trans
      (min_le_left (khi-κ) U))
    change D ≤ khi-κ at h
    linarith
  have hdU : D ≤ U := (half_lt_self hd₀).le.trans ((min_le_right (ahi-α) (min (khi-κ) U)).trans
    (min_le_right (khi-κ) U))
  have ax (t : ℝ) (ht : t ∈ Icc 0 D) :
      (α + t, κ, 0) ∈ master ∧ (α, κ, t) ∈ master :=
    ⟨⟨⟨hal.le.trans (le_add_of_nonneg_right ht.1), (add_le_add_right ht.2 α).trans hdA⟩,
      ⟨hkl.le, hkh.le⟩, ⟨le_rfl, hU.le⟩⟩, ⟨⟨hal.le, hah.le⟩, ⟨hkl.le, hkh.le⟩, ⟨ht.1,
        ht.2.trans hdU⟩⟩⟩
  have hx : x ∈ master := ⟨⟨hal.le, hah.le⟩, ⟨hkl.le, hkh.le⟩, ⟨le_rfl, hU.le⟩⟩
  obtain ⟨fR, hRd, hRone, hRword, hRlaw⟩ := nativeProfile_actual_Rook_curve_common
    hα hκ.le hT hmin hU hρ hρsmall hH hal hah hkl hkh hBox (hNear .rook) (hMoment .rook) R S
      hR hS Ru
  obtain ⟨hJ, D₀, hSd, hSD, hSA, hSU, hRank, _⟩ := nativePairB6_actual_regularGram .shrikhande
    hα hκ.le hT hmin hU hρ hρsmall hd hH alo ahi klo khi hal hah hkl hkh hBox
    (hNear .shrikhande) (hMoment .shrikhande) ax S hS
    (fun t ↦ Su (α + t.val, κ, 0) (add_pos_of_pos_of_nonneg hα t.property.1) hκ.le le_rfl)
    (fun t ↦ Su (α, κ, t.val) hα hκ.le t.property.1)
  let B w θ := (hJ w θ).toLp (J w θ)
  let A := B [nativeGraphBasis 0] x
  let U₀ := B [nativeGraphBasis 2] x
  let K := (1/2 : ℝ) • B [nativeGraphBasis 2, nativeGraphBasis 2, nativeGraphBasis 1] x -
    (3 * nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2, nativeGraphBasis 0] x
  let fS : NativeGraphParams → Lp ℝ 2 ν := nativeGraphSixReflection (B [])
  let hk (k : ℝ) (hk' : 0 ≤ k) := har α k hα hk'
  let qt (k u : ℝ) (hk' : 0 ≤ k) (hu' : 0 ≤ u) := Su (α, k, u) hα hk' hu'
  obtain ⟨_, hq, _, hF9⟩ := nativeProfile_actual_F9_graded_expansion hα hκ hT hmin hU hd hρ hρsmall
    hH hal hah hkl hdK hBox (hNear .shrikhande) (hMoment .shrikhande)
    R S hR hS hk (fun k hk' ↦ hiHar α k hα hk') Ru qt fR hRword
  let q := (1/2 : ℝ) • hq.toLp q₄
  have eqS (θ : NativeGraphParams) (hθ : θ ∈ master) :
      fS θ =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T [] θ := by
    have e : fS θ = B [] θ := ite_eq_left hθ.2.2.1
    rw [e]
    exact (hJ [] θ).coeFn_toLp.trans (Eventually.of_forall fun _ ↦ ite_eq_left hθ)
  have base : fR 0 = fS x := by
    apply Lp.ext
    exact hRone.trans (((eqS x hx).trans (Eventually.of_forall
      (nativeGraphConditionalMixedRootJet_baseline_eq_one Γ H.coe_nonneg μ hα hκ.le hT))).symm)
  have hgS : HasDerivAt (fun g ↦ fS (α, κ, g)) U₀ 0 := by
    have line : HasDerivAt (fun g : ℝ ↦ (α, κ, g)) (nativeGraphBasis 2) 0 :=
      (hasDerivAt_const 0 α).prodMk ((hasDerivAt_const 0 κ).prodMk (hasDerivAt_id 0))
    have d := hSD.comp_hasDerivAt 0 line
    exact d.congr_deriv hSU
  have hgR := nativeProfile_F9_baseline_first_tangent hF9 base
    (hRd.differentiableAt (by decide)).hasDerivAt hgS
  obtain ⟨χ, hχ₀, hχ, hM⟩ := nativeRegularMatching_local_chart A U₀ hSd hSD hRd base hSA hSU hRank
  obtain ⟨r, L', hr, hL, hInv⟩ := nativeRegularMatching_uniform_same_spring A U₀ hSd hSD hSA
    hSU hRank
  have hClose : ∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ), χ p ∈ Metric.closedBall x r := by
    have ht : Tendsto χ (𝓝 ((0, κ) : ℝ × ℝ)) (𝓝 x) := by
      have e := hχ.continuousAt.tendsto
      rw [hχ₀] at e
      exact e
    exact ht.eventually (Metric.closedBall_mem_nhds _ hr)
  have hAxisRoot : ∀ᶠ k in 𝓝 κ, fS (α, k, 0) = fR 0 := by
    filter_upwards [Ioo_mem_nhds hkl hkh] with k hka
    have hθ : (α, k, 0) ∈ master := ⟨hx.1, ⟨hka.1.le, hka.2.le⟩, hx.2.2⟩
    have hkn := (hBox (α, k, 0) hθ).2.1
    have e := nativeGraphConditionalRoot_harmonic_spring_ae_one Γ hα hκ.le hkn hT
      ((hNear .shrikhande (α, k, 0) hθ).trans_lt hρsmall) hH S (hk k hkn) hS (hiHar α k hα hkn)
    exact Lp.ext ((eqS (α, k, 0) hθ).trans (e.trans hRone.symm))
  have hAxis := nativeProfile_chart_harmonic_axis A U₀ hr χ (hClose.and hM) hInv hAxisRoot
  have hM0 : ∀ᶠ k in 𝓝 κ, fS (χ (0, k)) = fR 0 := by
    filter_upwards [hAxis, hAxisRoot] with k h h'
    rw [h, h']
  have hShear := nativeProfile_actual_matched_first_jet_neighborhood .shrikhande
    hα hκ.le hT hU hd hρ hρsmall hH hal hdA hkl hkh (fun θ h ↦ (hBox θ h).2.1)
    (hNear .shrikhande) (hMoment .shrikhande) S hS har hiHar qt hJ fR χ D₀
    hSd hSD hSA hSU hχ hAxis hgR hRank hM
  obtain ⟨ℓ₂, hA₂, hU₂, hK₂⟩ := nativeProfile_actual_F6_on_F9_columns .shrikhande
    hα hκ hT hmin hU hρ hρsmall hH hal hah hkl hkh hBox (hNear .shrikhande) (hMoment .shrikhande)
    S hS hk (fun k hk' ↦ hiHar α k hα hk') qt hJ
  obtain ⟨ℓ₄, hA₄, hU₄, hK₄, hq₄⟩ := nativeProfile_actual_F10_nonspan
    hα hκ hT hmin hU hρ hρsmall hH hal hah hkl hkh hBox (hNear .shrikhande)
    (hMoment .shrikhande) R S hR hS hk (fun k hk' ↦ hiHar α k hα hk') qt hJ hq
  have anchored := nativeProfile_matched_B6_F9_F7 χ hχ₀ hχ hSd hM0 (hShear.mono fun _ h ↦ h.1)
    hr hL.le (hClose.and hM) hInv hF9 ℓ₂ hA₂ hU₂ hK₂
  let F (z : ℝ × ℝ) := fS (χ z)
  let P₀ (z : ℝ × ℝ) := fderiv ℝ F z (0, 1)
  let P₁ (z : ℝ × ℝ) := fderiv ℝ P₀ z (1, 0)
  let P₂ (z : ℝ × ℝ) := fderiv ℝ P₁ z (1, 0)
  obtain ⟨hPos, hC, h0, hD, hChart, _⟩ := anchored
  obtain ⟨δ, hδ, boxed⟩ := native_spring_fixed_box_positive_F7_limit hα hκ hT
    fR fS A U₀ K q χ D₀ hSd hSD hSA hSU hRank (hχ.of_le (by decide)) hχ₀ hM hAxis
    (hShear.mono fun _ h ↦ h.2) P₀ P₁ P₂ ℓ₂ ℓ₄ hPos hC h0 hD hChart hA₄ hU₄ hK₄ hq₄ hF9
  let δ' := min δ (min D (min (α-alo) (κ-klo)))
  have hδ' : 0 < δ' := lt_min hδ (lt_min hd (lt_min (sub_pos.mpr hal) (sub_pos.mpr hkl)))
  have dδ : δ' ≤ δ := min_le_left _ _
  have dD : δ' ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have dA : δ' ≤ α-alo := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have dK : δ' ≤ κ-klo := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hJ, hq, δ', hδ', ?_⟩
  intro al ah kl kh u hAl hAl' hAh' hAh hKl hKl' hKh' hKh hu hu'
  let s := nativeGraphRectangle (al, kl, 0) (ah, kh, u)
  have dAl : α-δ ≤ al := (sub_le_sub_left dδ _).trans hAl
  have dAh : ah ≤ α + δ := hAh.trans (add_le_add_right dδ _)
  have dKl : κ-δ ≤ kl := (sub_le_sub_left dδ _).trans hKl
  have dKh : kh ≤ κ + δ := hKh.trans (add_le_add_right dδ _)
  have hm : s ⊆ master := by
    intro θ h
    change θ.1 ∈ Icc al ah ∧ θ.2.1 ∈ Icc kl kh ∧ θ.2.2 ∈ Icc 0 u at h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨h.2.2.1, h.2.2.2.trans (hu'.trans (dD.trans hdU))⟩⟩
    · exact (by linarith [dA] : alo ≤ α-δ').trans (hAl.trans h.1.1)
    · exact h.1.2.trans (hAh.trans ((add_le_add_right dD α).trans hdA))
    · exact (by linarith [dK] : klo ≤ κ-δ').trans (hKl.trans h.2.1.1)
    · exact h.2.1.2.trans (hKh.trans ((add_le_add_right dD κ).trans hdK))
  let ht (θ : s) := hBox θ.val (hm θ.property)
  let tg (θ : s) := Su θ.val (hmin.trans_le (ht θ).1) (ht θ).2.1 (ht θ).2.2.1
  let Cost (g : ℝ) :=
    sInf (Set.range fun θ : s ↦ hierarchySquaredHellinger ν (lawR g) (lawS θ.val)/g ^ 8)
  have eLaw (θ : s) : lawS θ.val = homogeneousObservedLaw (H := H) (tg θ) :=
    dite_eq_left ⟨hmin.trans_le (ht θ).1, (ht θ).2.1, (ht θ).2.2.1⟩
  have eqCost : Cost =ᶠ[𝓝[Ioi (0 : ℝ)] 0] nativeProfileFixedBoxCost (s := s) fR fS := by
    have eq := nativeProfile_fixed_box_original_hellinger Γ hα hκ.le hT hH S s
      (fun θ ht ↦ ht.2.2.1) (fun θ ht ↦ (hNear .shrikhande θ (hm ht)).trans_lt hρsmall)
      tg lawR fR fS hRlaw (fun θ ht ↦ eqS θ (hm ht))
    filter_upwards [eq] with g heq
    change (sInf (Set.range fun θ : s ↦ hierarchySquaredHellinger ν (lawR g) (lawS θ.val)/g
      ^ 8)) = _
    simp_rw [eLaw]
    exact heq
  obtain ⟨z, hp, hmin', hl, he⟩ := boxed al ah kl kh u dAl hAl' hAh' dAh dKl hKl' hKh' dKh
    hu (hu'.trans dδ)
  refine ⟨z, hp, hmin', hl.congr' eqCost.symm, ?_⟩
  filter_upwards [he, eqCost] with g he hg
  have ht' := lt_of_lt_of_eq he hg.symm
  exact ht'

end C173.Call47
