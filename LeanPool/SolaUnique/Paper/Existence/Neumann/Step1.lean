/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Neumann.PureSelectionAgreement
public import LeanPool.SolaUnique.Paper.Excess.ZeroLimits
public import LeanPool.SolaUnique.Paper.Pure.LemJh
import LeanPool.SolaUnique.Paper.Excess.TEq
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Neumann: Step1 -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem density_totalVariation {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfΩ : tsupport f ⊆ (Ω : Set (Fin n → ℝ))) :
    SignedMeasure.totalVariation
      ((volume.comap (Subtype.val : ↥(Problem.neumann.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f (x : Fin n → ℝ))) Set.univ =
        eLpNorm f 1 (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  classical
  have hC : MeasurableSet (Problem.neumann.carrier Ω) := isClosed_closure.measurableSet
  have hi : Integrable (fun x : ↥(Problem.neumann.carrier Ω) => f x)
      (volume.comap Subtype.val) := by
    apply (MeasurableEmbedding.subtype_coe hC).integrable_map_iff.1
    rw [map_comap_subtype_coe hC]
    exact (hf.integrable_of_hasCompactSupport hfc).restrict
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hi,
    MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_subtype_comap hC (fun x => ‖f x‖ₑ),
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← lintegral_indicator hC, ← lintegral_indicator Ω.isOpen.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ (Ω : Set (Fin n → ℝ))
  · have hxC : x ∈ Problem.neumann.carrier Ω := subset_closure hx
    rw [Set.indicator_of_mem hxC, Set.indicator_of_mem hx]
  · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hfΩ hm))
    rw [Set.indicator_of_notMem hx, Set.indicator_apply]
    split
    · rw [hfx, eNorm_zero]
    · rfl

private theorem absolute_neumann_congr {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    {v u : (Fin n → ℝ) → ℝ} (h : v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u)
    (hv : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ 0 v) :
    IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ 0 u := by
  classical
  obtain ⟨hmeas, G, vt, μd, μp, μm, hdec, hSob, htrunc, hqc, htest, hpos, hneg⟩ := hv
  have htr (k : ℝ) (hk : 0 < k) :
      (fun x => trunc k hk (v x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) := h.mono fun _ hx => congrArg (trunc k hk) hx
  refine ⟨hmeas.congr h, G, vt, μd, μp, μm, hdec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hsStar
    obtain ⟨hV, hG, hGrad⟩ := hSob s hs hsStar
    exact ⟨hV.ae_eq h, hG, hasWeakGradient_congr_ae hGrad h EventuallyEq.rfl⟩
  · intro k hk
    obtain ⟨w, hw⟩ := htrunc k hk
    exact ⟨w, hw.trans (htr k hk)⟩
  · intro k hk w hw
    exact hqc k hk w (hw.trans (htr k hk).symm)
  · intro f hf hfc η hη w hw ηt hηt
    have heq : (fun x => f (u x) * η.value x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => f (v x) * η.value x) := h.symm.mono fun x hx =>
      congrArg (fun t => f t * η.value x) hx
    exact htest f hf hfc η hη w (hw.trans heq) ηt hηt
  · intro ψ
    have heq (N : ℝ) :
        (fun x => {y | N < v y ∧ v y < 2 * N}.indicator (fun y => dot (b y (G y)) (G y)) x *
          (if hx : x ∈ Problem.neumann.carrier Ω then ψ ⟨x, hx⟩ else 0)) =ᵐ[
            volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => {y | N < u y ∧ u y < 2 * N}.indicator (fun y => dot (b y (G y)) (G y)) x *
          (if hx : x ∈ Problem.neumann.carrier Ω then ψ ⟨x, hx⟩ else 0)) := by
      filter_upwards [h] with x hx
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx]
    refine ⟨fun N hN => ((hpos ψ).1 N hN).congr (heq N), ?_⟩
    exact (hpos ψ).2.congr (fun N => congrArg (N⁻¹ * ·) (integral_congr_ae (heq N)))
  · intro ψ
    have heq (N : ℝ) :
        (fun x => {y | N < -v y ∧ -v y < 2 * N}.indicator (fun y => dot (b y (G y)) (G y)) x *
          (if hx : x ∈ Problem.neumann.carrier Ω then ψ ⟨x, hx⟩ else 0)) =ᵐ[
            volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => {y | N < -u y ∧ -u y < 2 * N}.indicator (fun y => dot (b y (G y)) (G y)) x *
          (if hx : x ∈ Problem.neumann.carrier Ω then ψ ⟨x, hx⟩ else 0)) := by
      filter_upwards [h] with x hx
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx]
    refine ⟨fun N hN => ((hneg ψ).1 N hN).congr (heq N), ?_⟩
    exact (hneg ψ).2.congr (fun N => congrArg (N⁻¹ * ·) (integral_congr_ae (heq N)))

/-- `prop:neumann#step1`. For balanced pure data the regularizations
have uniformly bounded variation and converge strictly. Their zero-mean energy solutions
select `u`, and along each sequence a subsequential absolute renormalized limit agrees
with `u` almost everywhere. The pure selection agrees with `u` as well. -/
theorem prop_neumann.step1 {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω)) (hμ : μ Set.univ = 0)
    (u : (Fin n → ℝ) → ℝ)
    (hu : ∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
      (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
      IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b μ 0 μs ℒs U →
        Selects Ω hΩb p hp hpn b U u) :
    let Sequences :=
      ∀ (h : ℕ → ℝ) (hh : ∀ j, 0 < h j), Tendsto h atTop (𝓝 0) →
        let J (j : ℕ) := (smoothMeasureDiscretization Ω hΩb (h j) (hh j)).1 .neumann μ
        let μs (j : ℕ) : SignedMeasure ↥(Problem.neumann.carrier Ω) :=
          (volume.comap (Subtype.val : ↥(Problem.neumann.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
            (fun x => J j (x : Fin n → ℝ))
        let Sol (U : ℕ → SobolevSpace Ω p) := ∀ j,
          SatisfiesEnergyEquation .neumann Ω hΩb hΩL p b (μs j) 0 (U j) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0
        (∀ j, eLpNorm (J j) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          μ.totalVariation Set.univ) ∧
        IsStrictlyConvergent .neumann Ω hΩb μs μ ∧ (∃ U, Sol U) ∧
        ∀ U, Sol U → Selects Ω hΩb p hp hpn b U u ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : (Fin n → ℝ) → ℝ,
            Selects Ω hΩb p hp hpn b (U ∘ φ) W ∧
            IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ 0 W ∧
            W =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u
    (∀ v : (Fin n → ℝ) → ℝ,
      (∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω)) (U : ℕ → SobolevSpace Ω p),
        IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b μ 0 μs 0 U →
          Selects Ω hΩb p hp hpn b U v) →
      v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u ∧
      IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ 0 v) ∧ Sequences ∧
    IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ 0 u := by
  intro Sequences
  suffices hSeq : Sequences by
    let h : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
    have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
    obtain ⟨_, _, ⟨U, hU⟩, hsub⟩ := hSeq h hh tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨_, _, _, W, _, hW, hWu⟩ := hsub U hU
    have hAbs := absolute_neumann_congr Ω hΩb hΩL p hp hpn b μ hWu hW
    refine ⟨fun v hv => ?_, hSeq, hAbs⟩
    have hEq := prop_neumann.pure_selection_agreement Ω hΩb hΩc hΩL p hp hpn
      b hb μ hμ v hv u hu
    exact ⟨hEq, absolute_neumann_congr Ω hΩb hΩL p hp hpn b μ hEq.symm hAbs⟩
  have hStructure := hb
  obtain ⟨ν, Λ, hν, hνΛ, hbstruct, _⟩ := hStructure
  have hCar := hbstruct.1
  have hGrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b := by
    filter_upwards [hbstruct.2.2.2.2] with x hx
    intro z z₁ z₂
    obtain ⟨hbound, hmono⟩ := hx z z₁ z₂
    exact ⟨hbound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hbstruct.2.2.2.1)), hmono⟩
  have hb0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), b x 0 = 0 := by
    filter_upwards [hbstruct.2.2.2.2] with x hx
    have hlen := (hx 0 0 0).1
    rw [len_zero, Real.zero_rpow (by linarith only [hp] : p - 1 ≠ 0), mul_zero] at hlen
    exact norm_le_zero_iff.mp ((norm_le_len (b x 0)).trans hlen)
  have hField : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => b x (zs j)) atTop (𝓝 (b x z)) := by
    filter_upwards [hCar.2] with x hx
    exact fun zs z hz => (hx.tendsto z).comp hz
  obtain ⟨_, _, happrox, _⟩ :=
    pureprop .neumann Ω hΩb hΩc hΩL p hp hpn b hb μ (fun _ => hμ) PUnit.unit
  have hJh := lem_Jh Ω hΩb hΩc hΩL .neumann μ
  intro h hh hlim J μs Sol
  obtain ⟨hExist, hStrict⟩ := happrox h hh hlim
  have hconv : IsStrictlyConvergent .neumann Ω hΩb μs μ := (hJh.2 h hh hlim).2.2
  have hbound (j : ℕ) := (hJh.1 (h j) (hh j)).2.2.2.1
  refine ⟨hbound, hconv, hExist, fun U hU => ?_⟩
  have hA := hStrict U hU
  have huSelect := hu μs 0 U hA
  have hsup : (⨆ j, (μs j).totalVariation Set.univ) = μ.totalVariation Set.univ := by
    refine iSup_eq_of_forall_le_of_tendsto (fun j => ?_) hconv.2
    obtain ⟨⟨hc, hcs, hi⟩, _⟩ := hJh.1 (h j) (hh j)
    exact (density_totalVariation Ω hc.continuous hcs hi).le.trans (hbound j)
  have hM : (⨆ j, (μs j).totalVariation Set.univ) =
      ((μ.totalVariation Set.univ).toNNReal : ENNReal) := by
    rw [hsup, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  have hMass (j : ℕ) : μs j Set.univ = 0 := by
    simpa only [IsNeumannBalanced, Pi.zero_apply, zero_apply, add_zero] using hA.2.2.2.2.1 j
  obtain ⟨φ, hφ, W, G, ⟨hSob, _, hFlux⟩, ⟨hT, hboundT, _⟩, hzl3⟩ :=
    lem_zero_limits .neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
      (fun _ => b) (fun _ => hCar) (fun _ => hGrowth) (fun _ => hb0)
      b hCar hGrowth hb0 hField μ μs hA.1 _ hM hconv.1 hMass U
      (fun j => ⟨Submodule.mem_top, (hU j).1⟩) (fun j => (hU j).2)
  obtain ⟨m, hm⟩ := (eq_T_eq .neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ b
    hCar hGrowth hb0 W hT.1 _ hboundT).1
  have hW : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ 0 W :=
    (hzl3 m (fun k hk w hw ψ hψ => (hm k hk ψ hψ).2 w hw)).2.2
  have hn : (0 : ℝ) < n := by linarith only [hp, hpn]
  have hs : (1 : ℝ) < n * (p - 1) / ((n : ℝ) - 1) := by
    apply (lt_div_iff₀ (by linarith only [hp, hpn])).2
    calc
      1 * ((n : ℝ) - 1) < (n : ℝ) * 1 := by rw [one_mul, mul_one]; linarith
      _ ≤ n * (p - 1) := mul_le_mul_of_nonneg_left (by linarith only [hp]) hn.le
  have ⟨_, huSob, _⟩ := huSelect
  have hne : ENNReal.ofReal (1 : ℝ) ≠ 0 := ENNReal.ofReal_pos.mpr one_pos |>.ne'
  have hWu : W =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u :=
    tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm hne (hSob 1 le_rfl hs).2.1)
      (tendstoInMeasure_of_tendsto_eLpNorm hne
        ((huSob 1 le_rfl hs).2.1.comp hφ.tendsto_atTop))
  exact ⟨huSelect, φ, hφ, W, ⟨G, hSob, hFlux⟩, hW, hWu⟩

end PLaplace.Paper

end
