/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.ALE
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.ScaledPathLaw
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonLimitGibbs

/-! # DAU-BG1: Brownian Gibbs property of the top line on a window

Dau24 (dau 639–650), from Corwin–Hammond Proposition 3.7 as packaged in
`melon_limit_topBlock_gibbs` (block `m = 0`). For a parabolic Airy line ensemble `L` and `a < b`,
conditionally on everything outside line `0` on `(a, b)`, the top line on `[a, b]` is a rate-2
Brownian bridge from `L₀(a)` to `L₀(b)` conditioned to stay above `L₁` on `[a, b]`.

We record it in the form used by the U7m proof, for tests that depend on the exterior only
through `(L₀(a), L₀(b), L₁)`:

`E[Ψ(L₀(a), L₀(b), L₁; L₀|[a,b])] = E[ Z⁻¹ ∫_{NI} Ψ(L₀(a), L₀(b), L₁; z) G(dz) ]`,

where `G = topBridge hab L` is the free bridge law, `NI = topAvoid a b L` is the avoidance set
`{z | z > L₁ on [a, b]}`, and `Z = G(NI) > 0` a.s. (`top_gibbs_lintegral`). In particular the
conditional law is at most `free bridge / Z` (`top_gibbs_le_free`). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Interface

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs

/-- The top line restricted to `[a, b]`. -/
@[expose] def topWindow (a b : ℝ) (L : LineEnsemble) : C(Icc a b, ℝ) :=
  (L 0).restrict (Icc a b)

/-- The free rate-2 bridge law on `[a, b]` from `L₀(a)` to `L₀(b)`. -/
@[expose] noncomputable def topBridge {a b : ℝ} (hab : a < b) (L : LineEnsemble) :
    Measure C(Icc a b, ℝ) :=
  brownianBridgeLaw hab (L 0 a) (L 0 b) (scaledPathLaw 2 standardWienerPathLaw)

/-- Avoidance of a wall `g` on `[a, b]`: `{z | g < z on [a, b]}`. -/
@[expose] def wallAvoid (a b : ℝ) (g : C(ℝ, ℝ)) : Set C(Icc a b, ℝ) :=
  {z | ∀ u : Icc a b, g u < z u}

/-- The avoidance set of the second line on `[a, b]`. -/
@[expose] def topAvoid (a b : ℝ) (L : LineEnsemble) : Set C(Icc a b, ℝ) :=
  wallAvoid a b (L 1)

instance {a b : ℝ} (hab : a < b) (L : LineEnsemble) : IsProbabilityMeasure (topBridge hab L) := by
  unfold topBridge; infer_instance

theorem measurable_topWindow (a b : ℝ) : Measurable (topWindow a b) :=
  ((ContinuousMap.continuous_restrict (Icc a b)).comp
    (continuous_apply (0 : ℕ) : Continuous fun L : LineEnsemble => L 0)).measurable

/-- Strict avoidance of a continuous wall on a compact window is an open condition. -/
theorem isOpen_wallAvoid (a b : ℝ) (g : C(ℝ, ℝ)) : IsOpen (wallAvoid a b g) := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hU : IsOpen {f : C(Icc a b, ℝ) | MapsTo f univ (Ioi 0)} :=
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi
  have hc : Continuous fun z : C(Icc a b, ℝ) => z - g.restrict (Icc a b) :=
    continuous_id.sub continuous_const
  convert hU.preimage hc using 1
  ext z
  simp only [wallAvoid, mem_preimage, MapsTo, mem_univ, mem_Ioi, true_implies, mem_ofPred_eq]
  exact forall_congr' fun u => by
    rw [ContinuousMap.sub_apply, ContinuousMap.restrict_apply, sub_pos]

theorem measurableSet_wallAvoid (a b : ℝ) (g : C(ℝ, ℝ)) : MeasurableSet (wallAvoid a b g) :=
  (isOpen_wallAvoid a b g).measurableSet

/-- The exterior data `(L₀(a), L₀(b), L₁)` read from the package's exterior observation. -/
private def extData {a b : ℝ} (o : ExteriorPathSpace 0 0 a b) : ℝ × ℝ × C(ℝ, ℝ) :=
  ((o.1 ⟨0, by simp⟩).1 ⟨a, le_rfl⟩, (o.1 ⟨0, by simp⟩).2 ⟨b, le_rfl⟩, o.2 ⟨1, by simp⟩)

private theorem measurable_extData (a b : ℝ) : Measurable (extData (a := a) (b := b)) := by
  have h0 : Measurable fun o : ExteriorPathSpace 0 0 a b => o.1 ⟨0, by simp⟩ :=
    (measurable_pi_apply _).comp measurable_fst
  refine (((continuous_eval_const _).measurable.comp h0.fst).prodMk
    (((continuous_eval_const _).measurable.comp h0.snd).prodMk
      ((measurable_pi_apply _).comp measurable_snd)))

/-- **DAU-BG1 (Brownian Gibbs, top line).** For a parabolic Airy line ensemble `P`, `a < b` and
a measurable test `Ψ` of `((L₀(a), L₀(b), L₁), z)`: `Z = G(NI) > 0` a.s., and
`E Ψ(·, L₀|[a,b]) = E[Z⁻¹ ∫_{NI} Ψ(·, z) G(dz)]`. -/
theorem top_gibbs_lintegral {P : ProbabilityMeasure LineEnsemble}
    (hP : IsParabolicAiryLineEnsembleLaw P) {a b : ℝ} (hab : a < b)
    (Ψ : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc a b, ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    (∀ᵐ L ∂(P : Measure LineEnsemble), 0 < topBridge hab L (topAvoid a b L)) ∧
    ∫⁻ L, Ψ ((L 0 a, L 0 b, L 1), topWindow a b L) ∂(P : Measure LineEnsemble) =
      ∫⁻ L, (topBridge hab L (topAvoid a b L))⁻¹ *
        ∫⁻ z in topAvoid a b L, Ψ ((L 0 a, L 0 b, L 1), z) ∂topBridge hab L
        ∂(P : Measure LineEnsemble) := by
  obtain ⟨Q, hpad, hQ, hstrict, -⟩ := ale_package_hyps hP
  obtain ⟨K, hK, hfib, hjoint, -⟩ := melon_limit_topBlock_gibbs Q hpad P hQ hstrict 0 hab
  set O := exteriorPathObservation 0 0 a b
  set Y := interiorRestriction 0 0 a b
  have hO : Measurable O := measurable_exteriorPathObservation 0 0 a b
  have hY : Measurable Y := measurable_interiorRestriction 0 0 a b
  let F : ExteriorPathSpace 0 0 a b × (Fin 1 → C(Icc a b, ℝ)) → ℝ≥0∞ :=
    fun p => Ψ (extData p.1, p.2 0)
  have hF : Measurable F :=
    hΨ.comp (((measurable_extData a b).comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd))
  -- The fibre of the Gibbs kernel, one line.
  have hfib' : ∀ᵐ L ∂(P : Measure LineEnsemble),
      0 < topBridge hab L (topAvoid a b L) ∧
      ∫⁻ y, F (O L, y) ∂K (O L) = (topBridge hab L (topAvoid a b L))⁻¹ *
        ∫⁻ z in topAvoid a b L, Ψ ((L 0 a, L 0 b, L 1), z) ∂topBridge hab L := by
    filter_upwards [hfib] with L hL
    obtain ⟨hpos, hKL⟩ := hL
    let G1 := topBridge hab L
    have hpres : MeasurePreserving (fun y : Fin 1 → C(Icc a b, ℝ) => y 0)
        (Measure.pi fun _ : Fin 1 => G1) G1 := measurePreserving_eval _ 0
    have hA : {z : Fin (0 + 1) → C(Icc a b, ℝ) |
        (∀ i t, L (0 + 1) t.val < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)} =
        (fun y : Fin 1 → C(Icc a b, ℝ) => y 0) ⁻¹' topAvoid a b L := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage, topAvoid, wallAvoid]
      constructor
      · rintro ⟨h1, -⟩ u
        exact h1 0 u
      · intro h
        refine ⟨fun i t => ?_, fun t => fun i j hij => absurd hij (by omega)⟩
        obtain rfl : i = 0 := Fin.ext (by omega)
        exact h t
    have hGA : (Measure.pi fun _ : Fin 1 => G1) ((fun y : Fin 1 → C(Icc a b, ℝ) => y 0) ⁻¹'
        topAvoid a b L) = G1 (topAvoid a b L) :=
      hpres.measure_preimage (measurableSet_wallAvoid a b _).nullMeasurableSet
    have hGpi : (Measure.pi fun i : Fin (0 + 1) => (brownianBridgeLaw hab (L i.val a)
        (L i.val b) (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ))) =
        Measure.pi fun _ : Fin 1 => G1 := by
      congr 1
      funext i
      obtain rfl : i = 0 := Fin.ext (by omega)
      rfl
    simp only [hA, hGpi] at hpos hKL
    rw [hGA] at hpos
    refine ⟨hpos, ?_⟩
    rw [hKL, lintegral_smul_measure, hGA, smul_eq_mul]
    congr 1
    exact hpres.setLIntegral_comp_preimage (measurableSet_wallAvoid a b _)
      (f := fun z => Ψ ((L 0 a, L 0 b, L 1), z)) (hΨ.comp (measurable_const.prodMk measurable_id))
  refine ⟨hfib'.mono fun L h => h.1, ?_⟩
  calc ∫⁻ L, Ψ ((L 0 a, L 0 b, L 1), topWindow a b L) ∂(P : Measure LineEnsemble)
      = ∫⁻ p, F p ∂((P : Measure LineEnsemble).map fun L => (O L, Y L)) := by
        rw [lintegral_map hF (hO.prodMk hY)]
        rfl
    _ = ∫⁻ o, ∫⁻ y, F (o, y) ∂K o ∂((P : Measure LineEnsemble).map O) := by
        rw [hjoint, Measure.lintegral_compProd hF]
    _ = ∫⁻ L, ∫⁻ y, F (O L, y) ∂K (O L) ∂(P : Measure LineEnsemble) := by
        rw [lintegral_map (hF.lintegral_kernel_prod_right') hO]
    _ = _ := lintegral_congr_ae (hfib'.mono fun L h => h.2)

/-- **DAU-BG1, domination form.** The conditional law of the top line on `[a, b]` is at most the
free bridge divided by `Z`: `E Ψ(·, L₀|[a,b]) ≤ E[Z⁻¹ ∫ Ψ(·, z) G(dz)]`. -/
theorem top_gibbs_le_free {P : ProbabilityMeasure LineEnsemble}
    (hP : IsParabolicAiryLineEnsembleLaw P) {a b : ℝ} (hab : a < b)
    (Ψ : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc a b, ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ L, Ψ ((L 0 a, L 0 b, L 1), topWindow a b L) ∂(P : Measure LineEnsemble) ≤
      ∫⁻ L, (topBridge hab L (topAvoid a b L))⁻¹ *
        ∫⁻ z, Ψ ((L 0 a, L 0 b, L 1), z) ∂topBridge hab L ∂(P : Measure LineEnsemble) := by
  rw [(top_gibbs_lintegral hP hab Ψ hΨ).2]
  exact lintegral_mono fun L => mul_le_mul_right (setLIntegral_le_lintegral _ _) _

end KPZIdentification.Dau24.Interface

end
