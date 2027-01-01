/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Sharp.Step2
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Integral.Average

import all LeanPool.SolaUnique.Paper.Uniqueness.Sharp.Step3Aux
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct
import LeanPool.SolaUnique.Library.Classical.SobolevDual.Full
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Dual
import LeanPool.SolaUnique.Library.DMOP.Products.Ball
import LeanPool.SolaUnique.Library.Sobolev.Product.Global
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! # Sharp: Step3 -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ContDiff

namespace PLaplace.Paper.lemSharp

/-- Inclusion of the spatial domain in the measure carrier of either boundary problem. -/
def carrierInclusion {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ)) :
    Ω → ↥(P.carrier Ω) :=
  fun x => ⟨x, by cases P; exacts [x.property, subset_closure x.property]⟩

open Classical in
/-- The measure `α⁽ᵏ⁾` in (eq:alpha-k).
The diffuse restriction uses a measurable hull of the strict sublevel set, which is equal
to that sublevel set almost everywhere for the diffuse variation. The slice and density
measures on the open domain are extended by zero to the carrier. -/
noncomputable def measureAtHeight {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (μd : SignedMeasure ↥(P.carrier Ω)) (u ut : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → ℝ)
    (S : Bool → Bool → ℝ → SignedMeasure Ω) (k : ℝ) : SignedMeasure ↥(P.carrier Ω) :=
  μd.restrict (toMeasurable μd.totalVariation {x | |ut (x : Fin n → ℝ)| < k}) +
    (((S true true k - S false true k) - (S true false k - S false false k)).map
      (carrierInclusion P Ω)) -
    ((lemSlicing.domainVolume Ω).withDensityᵥ (fun x : Ω => if k ≤ |u x| then f x else 0)).map
      (carrierInclusion P Ω)

/-- Test functions used in the cutoff calculation at a sharp height. -/
def IsSharpSmoothTest {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) : Prop :=
  match P with
  | .dirichlet => Problem.dirichlet.IsSmoothTest Ω φ
  | .neumann => IsC1OnClosure Ω φ

end PLaplace.Paper.lemSharp

end

public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ContDiff

namespace PLaplace.Paper.lemSharp

private theorem measurableEmbedding_carrierInclusion {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) :
    MeasurableEmbedding (carrierInclusion P Ω) := by
  have hc : Continuous (carrierInclusion P Ω) := continuous_subtypeVal.subtype_mk _
  refine ⟨fun x y h => Subtype.ext (congrArg (fun z : ↥(P.carrier Ω) => (z : Fin n → ℝ)) h),
      hc.measurable, fun U hU => ?_⟩
  have heq : carrierInclusion P Ω '' U =
      (Subtype.val : ↥(P.carrier Ω) → Fin n → ℝ) ⁻¹' ((Subtype.val : Ω → Fin n → ℝ) '' U) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, Subtype.ext he⟩
  rw [heq]
  exact measurable_subtypeVal
    ((MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet).measurableSet_image.2 hU)

private theorem integrable_signed_test {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (s : SignedMeasure X) (φ : X →ᵇ ℝ) :
    s.Integrable φ := by
  change Integrable φ s.variation
  rw [← s.totalVariation_eq_variation]
  exact φ.integrable (μ := s.totalVariation)

private theorem density_action {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : Measure X} {f : X → ℝ}
    (hf : Integrable f m) (φ : X →ᵇ ℝ) :
    ∫ᵛ x, φ x ∂<•m.withDensityᵥ f = ∫ x, f x * φ x ∂m := by
  have hp := hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hn : AEMeasurable (fun x => ENNReal.ofReal (-f x)) m :=
    hf.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have : IsFiniteMeasure (m.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hf.2
  have : IsFiniteMeasure (m.withDensity fun x => ENNReal.ofReal (-f x)) :=
    isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hpi : Integrable (fun x => (ENNReal.ofReal (f x)).toReal) m := by
    refine hf.norm.mono' (ENNReal.measurable_toReal.comp_aemeasurable hp).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal',
        Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
  have hni : Integrable (fun x => (ENNReal.ofReal (-f x)).toReal) m := by
    refine hf.neg.norm.mono' (ENNReal.measurable_toReal.comp_aemeasurable
        hn).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal',
        Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
  have hi (g : X → ℝ) (hg : Integrable g m) : Integrable (fun x => g x * φ x) m := by
    exact (hg.bdd_mul φ.continuous.aestronglyMeasurable (ae_of_all _ φ.norm_coe_le_norm)).congr
      (ae_of_all _ fun _ => mul_comm _ _)
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf,
    VectorMeasure.integral_sub_vectorMeasure (integrable_signed_test _ φ)
        (integrable_signed_test _ φ),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hp (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hn (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  rw [← integral_sub (hi _ hpi) (hi _ hni)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ← sub_mul]
  congr 1
  rcases le_total 0 (f x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem measure_at_height_action {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (μd : SignedMeasure ↥(P.carrier Ω)) {u ut φ f : (Fin n → ℝ) → ℝ}
    (hU : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (S : Bool → Bool → ℝ → SignedMeasure Ω) (k : ℝ)
    (φM : ↥(P.carrier Ω) →ᵇ ℝ) (φΩ : Ω →ᵇ ℝ)
    (hφM : ∀ x, φM x = φ x) (hφΩ : ∀ x, φΩ x = φ x) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    let δ := μd.restrict (toMeasurable μd.totalVariation {x | |ut (x : Fin n → ℝ)| < k})
    ∫ᵛ x, φ x ∂<•measureAtHeight μd u ut f S k =
      (∫ᵛ x, φ x ∂<•δ) +
        ((∫ᵛ x, φΩ x ∂<•(S true true k)) - (∫ᵛ x, φΩ x ∂<•(S false true k)) -
          ((∫ᵛ x, φΩ x ∂<•(S true false k)) - (∫ᵛ x, φΩ x ∂<•(S false false k)))) -
        ∫ x in {x | k ≤ |u x|}, f x * φ x ∂m := by
  classical
  intro m δ
  have hm : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let d := lemSlicing.domainVolume Ω
  have hemb := MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  have hpres : MeasurePreserving (Subtype.val : Ω → Fin n → ℝ) d m :=
    ⟨measurable_subtypeVal, map_comap_subtypeVal Ω.isOpen.measurableSet volume⟩
  have hd : IsFiniteMeasure d := by
    have : IsFiniteMeasure (d.map (Subtype.val : Ω → Fin n → ℝ)) := hpres.map_eq.symm ▸ hm
    exact Measure.isFiniteMeasure_of_map hpres.measurable.aemeasurable
  let F := fun x : Ω => if k ≤ |u x| then f x else 0
  have hA : NullMeasurableSet {x | k ≤ |u x|} m :=
    (continuous_abs.measurable.comp_aemeasurable hU).nullMeasurable measurableSet_Ici
  have hF : Integrable F d :=
    (hpres.integrable_comp_emb hemb).2 ((integrable_indicator_iff₀ hA).2 hf.integrableOn)
  let Q := (S true true k - S false true k) - (S true false k - S false false k)
  have hact (q : SignedMeasure Ω) :
      ∫ᵛ x, φM x ∂<•q.map (carrierInclusion P Ω) = ∫ᵛ x, φΩ x ∂<•q := by
    rw [(measurableEmbedding_carrierInclusion P Ω).integral_map_vectorMeasure]
    apply VectorMeasure.integral_congr_ae
    exact ae_of_all _ fun x => (hφM (carrierInclusion P Ω x)).trans (hφΩ x).symm
  have hFa : ∫ x, F x * φΩ x ∂d = ∫ x in {x | k ≤ |u x|}, f x * φ x ∂m := by
    simp_rw [hφΩ]
    rw [← integral_indicator₀ hA, ← hpres.integral_comp hemb]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change F x * φ x = Set.indicator {x | k ≤ |u x|} (fun x => f x * φ x) x
      by_cases hx : k ≤ |u x| <;> simp [F, hx]
  simp_rw [← hφM]
  change ∫ᵛ x, φM x ∂<•(δ + Q.map (carrierInclusion P Ω) -
      (d.withDensityᵥ F).map (carrierInclusion P Ω)) = _
  rw [VectorMeasure.integral_sub_vectorMeasure (integrable_signed_test _ φM)
      (integrable_signed_test _ φM),
    VectorMeasure.integral_add_vectorMeasure (integrable_signed_test _ φM)
        (integrable_signed_test _ φM),
    hact, hact, density_action hF φΩ, hFa]
  dsimp only [Q]
  repeat rw [VectorMeasure.integral_sub_vectorMeasure (integrable_signed_test _ φΩ)
    (integrable_signed_test _ φΩ)]

private theorem centered_energy_solution {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)]
    {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {α : SignedMeasure ↥(Problem.neumann.carrier Ω)}
    {L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ}
    (w : SobolevSpace Ω p)
    (hE : SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p B α L w) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    let c := ⨍ x, w.value x ∂m
    (∃ W : SobolevSpace Ω p, W.value =ᵐ[m] (fun x => w.value x - c)) ∧
      ∀ W : SobolevSpace Ω p, W.value =ᵐ[m] (fun x => w.value x - c) →
        IsEnergyNeumannSolution Ω hΩb hΩL p B α L W ∧ ∫ x, W.value x ∂m = 0 := by
  intro m c
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨v, hv, hvg⟩ := exists_sobolev_of_memSobolev (r := p) Fact.out (memSobolev_const Ω hΩb
      Fact.out c)
  have hvw : (w - v).value =ᵐ[m] fun x => w.value x - c := by
    change ⇑(w.value - v.value) =ᵐ[m] _
    filter_upwards [Lp.coeFn_sub w.value v.value, hv] with x hx h'
    rw [hx, Pi.sub_apply, h']
  have hgw : (fun x => WithLp.ofLp ((w - v).grad x)) =ᵐ[m] fun x => WithLp.ofLp (w.grad x) := by
    change (fun x => WithLp.ofLp ((w.grad - v.grad) x)) =ᵐ[m] _
    filter_upwards [Lp.coeFn_sub w.grad v.grad, hvg] with x hx h'
    rw [hx, Pi.sub_apply, WithLp.ofLp_sub, h', sub_zero]
  refine ⟨⟨w - v, hvw⟩, fun W hW => ⟨?_, ?_⟩⟩
  · have hG := (sobolev_ofLp_grad_ae_eq (hW.trans hvw.symm)).trans hgw
    obtain ⟨A, hA, hEq⟩ := hE
    refine ⟨A, hA, fun φ => ?_⟩
    have hh : (fun x => dot (B x (WithLp.ofLp (W.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) =ᵐ[m]
        (fun x => dot (B x (WithLp.ofLp (w.grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) := hG.mono fun x hx => congrArg
      (fun z => dot (B x z) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) hx
    exact ⟨(hEq φ).1.congr hh.symm, (integral_congr_ae hh).trans (hEq φ).2⟩
  · rw [integral_congr_ae hW]
    exact integral_sub_average m ⇑w.value

private theorem energy_boundary_consequence {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (α : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (w : SobolevSpace Ω p) (hE : SatisfiesEnergyEquation P Ω hΩb hΩL p B α L w) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    ((match (motive := ∀ P' : Problem, SignedMeasure ↥(P'.carrier Ω) →
      (↥(P'.testSubmodule Ω p) →L[ℝ] ℝ) → Prop) P with
    | .dirichlet => fun _ _ => True
    | .neumann => fun a l => IsNeumannBalanced Ω hΩb p a l ∧
        (∃ W : SobolevSpace Ω p, W.value =ᵐ[m] (fun x => w.value x - ⨍ y, w.value y ∂m)) ∧
        ∀ W : SobolevSpace Ω p, W.value =ᵐ[m] (fun x => w.value x - ⨍ y, w.value y ∂m) →
          IsEnergyNeumannSolution Ω hΩb hΩL p B a l W ∧ ∫ x, W.value x ∂m = 0) α L) := by
  intro m
  cases P with
  | dirichlet => trivial
  | neumann =>
    refine ⟨?_, centered_energy_solution Ω hΩb hΩL w hE⟩
    obtain ⟨E, hPair, hEq⟩ := hE
    have hc : Problem.neumann.IsSmoothTest Ω (fun _ => 1) := by
      change ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (1 : ℝ))
      exact contDiff_const
    obtain ⟨η, hη, _, hEη⟩ := hPair _ hc
    let one : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    have : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hOne : (one : SobolevSpace Ω p).value =ᵐ[m] fun _ => (1 : ℝ) :=
      MemLp.coeFn_toLp (memLp_const (1 : ℝ))
    have hEqOne : η = one := by
      apply Subtype.ext
      apply Subtype.ext
      apply WithLp.ofLp_injective
      exact Prod.ext (Lp.ext (hη.trans hOne.symm)) (Lp.ext (sobolev_grad_ae_eq (hη.trans
          hOne.symm)))
    have hZero : (∫ x, dot (B x (WithLp.ofLp (w.grad x)))
        (WithLp.ofLp ((one : SobolevSpace Ω p).grad x)) ∂m) = 0 := by
      change (∫ x, dot (B x (WithLp.ofLp (w.grad x)))
        (WithLp.ofLp ((0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) m) x)) ∂m) = 0
      have hzero : (fun x => dot (B x (WithLp.ofLp (w.grad x)))
          (WithLp.ofLp ((0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) m) x))) =ᵐ[m]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) m] with x hx
        simp only [hx, Pi.zero_apply, WithLp.ofLp_zero, dot_zero]
      rw [integral_congr_ae hzero, integral_zero]
    rw [hEqOne] at hEη
    have he := (hEq one).2
    rw [hZero, hEη] at he
    have : IsFiniteMeasure α.variation := α.totalVariation_eq_variation ▸ inferInstance
    rw [VectorMeasure.integral_const] at he
    change 0 = α univ * 1 + L one at he
    rw [mul_one] at he
    exact he.symm

private theorem dual_tendsto_of_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E →L[ℝ] ℝ) (L : E →L[ℝ] ℝ)
    (h : Tendsto (fun k => ‖F k - L‖) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 L) :=
  tendsto_iff_norm_sub_tendsto_zero.2 h

section SmoothAtHeight

variable {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (Du : (Fin n → ℝ) → (Fin n → ℝ)) (hDu : MemSobolev Ω 1 le_rfl u Du)
    (ut : (Fin n → ℝ) → ℝ)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω))
    (hdec : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm)
    (hUt : AEMeasurable (fun x : ↥(P.carrier Ω) => ut x) μd.totalVariation)
    (f : Lp ℝ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (Gℒ : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hrep : ∀ φ : ↥(P.testSubmodule Ω p), L φ = ∫ x in (Ω : Set (Fin n → ℝ)),
      (f x * (φ : SobolevSpace Ω p).value x +
        dot (WithLp.ofLp (Gℒ x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))))
    (Z : Set ℝ) (S : Bool → Bool → ℝ → SignedMeasure Ω)
    (hInt : ∀ (i : Bool) t, 0 < t →
      IntegrableOn (fun x => dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x))
        {x | |u x| < t} (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hSlice : ∀ (i s : Bool) k, k ∈ Ioi (0 : ℝ) \ Z → ∀ φ : Ω →ᵇ ℝ,
      Tendsto (lemSlicing.stripAverage (lemSlicing.domainVolume Ω)
        (fun x : Ω => (if s then 1 else -1) * u x)
        (fun x => φ x * dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x)) k)
        (𝓝[>] 0) (𝓝 (∫ᵛ x, φ x ∂<•(S i s k))))
    (k : ℝ) (hk : 0 < k) (hkZ : k ∉ Z)
    (hkD : μd.totalVariation {x | |ut (x : Fin n → ℝ)| = k} = 0)
    (hkU : volume.restrict (Ω : Set (Fin n → ℝ)) {x | |u x| = k} = 0)
    (w : SobolevSpace Ω p)
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)))
    (Fw : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)

include P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u Du hDu ut hut μd μp μm hdec
  hUt f Gℒ hrep Z S hInt hSlice k hk hkZ hkD hkU w hw Fw

private theorem smooth_at_height
    (hsol : match (generalizing := false) P, μ, L with
      | .dirichlet, μ, L => ∃ g : TraceSpace Ω hΩb hΩL p,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ L g u
      | .neumann, μ, L => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ L u)
    (hFw' : ∀ v : ↥(P.testSubmodule Ω p), Integrable (fun x => dot (B x (WithLp.ofLp (w.grad x)))
      (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧ Fw
      v = ∫ x in (Ω : Set (Fin n → ℝ)), dot (B x (WithLp.ofLp (w.grad x))) (WithLp.ofLp ((v :
      SobolevSpace Ω p).grad x)))
    (Lk : ℝ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hcor : ∀ k (φ : ↥(P.testSubmodule Ω p)),
      let m := volume.restrict (Ω : Set (Fin n → ℝ))
      let A := fun x => (WithLp.toLp 2 (B x 0) : EuclideanSpace ℝ (Fin n)) - Gℒ x
      IntegrableOn (fun x => dot (WithLp.ofLp (A x))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) {x | k ≤ |u x|} m ∧
      Lk k φ = L φ + ∫ x in {x | k ≤ |u x|},
        dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂m)
    (φ : (Fin n → ℝ) → ℝ)
      (hφ : IsSharpSmoothTest P Ω φ) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    let α := measureAtHeight μd u ut (⇑f) S
    let E := Fw - Lk k
      ∃ η : ↥(P.testSubmodule Ω p), (η : SobolevSpace Ω p).value =ᵐ[m] φ ∧
        (α k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot (B x (WithLp.ofLp (w.grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) m ∧
        (∫ x, dot (B x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂m) =
          (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α k)) + Lk k η ∧
        E η = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α k) := by
  classical
  intro m α E
  let A := fun x => (WithLp.toLp 2 (B x 0) : EuclideanSpace ℝ (Fin n)) - Gℒ x
  let q := p / (p - 1)
  have hpc : Real.HolderConjugate q p := (Real.HolderConjugate.conjExponent (one_lt_two.trans
      hp)).symm
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) := hpc.ennrealOfReal
  have hm : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hf : Integrable f m := (Lp.memLp f).integrable (ENNReal.one_le_ofReal.2 hpc.lt.le)
  have hUm := hDu.1.aestronglyMeasurable.aemeasurable
  have hmA : NullMeasurableSet {x | k ≤ |u x|} m :=
    (continuous_abs.measurable.comp_aemeasurable hUm).nullMeasurable measurableSet_Ici
  have hWg := truncation_gradient hDu hk w hw
  let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
  have hφ₁ : IsC1OnClosure Ω φ := by
    cases P
    · exact ⟨univ, isOpen_univ, subset_univ _, (hφ.1.of_le (by simp)).contDiffOn⟩
    · exact hφ
  obtain ⟨hφw, hφBdd, hDφBdd, φM, φΩ, hφM, hφΩ⟩ := smooth_test_data P Ω hΩb hφ₁
  have ht := (lem_tail P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u hsol).2.2.1
    Du hDu ut hut μd μp μm hdec φ (by cases P <;> exact hφ)
  obtain ⟨hBi, ⟨η, hη⟩, _⟩ := ht.2.1
  have hηg := gradient_of_representative hφw (η : SobolevSpace Ω p) hη
  let b := fun x => dot (B x (Du x)) (Dφ x)
  let g := fun x => dot (WithLp.ofLp (Gℒ x)) (Dφ x)
  let d := fun x => f x * φ x
  let J := fun x => b x - (d x + g x)
  have hDφLp : MemLp Dφ (ENNReal.ofReal p) m := hDφBdd.mono_exponent le_top
  have hGi : Integrable g m := integrable_dot
    ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' (Lp.memLp Gℒ)) hDφLp
  have hdi : Integrable d m :=
    (memLp_one_iff_integrable.1 (hφBdd.mul (memLp_one_iff_integrable.2 hf))).congr
      (ae_of_all _ fun _ => mul_comm _ _)
  have hJi : Integrable J m := hBi.sub (hdi.add hGi)
  let strip (i s : Bool) := lemSlicing.stripAverage (lemSlicing.domainVolume Ω)
    (fun x : Ω => (if s then 1 else -1) * u x)
    (fun x => φΩ x * dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x)) k
  let a (i s : Bool) := ∫ᵛ x, φΩ x ∂<•(S i s k)
  let δ := μd.restrict (toMeasurable μd.totalVariation {x | |ut (x : Fin n → ℝ)| < k})
  have hlimJ := cutoff_integral_limit hk hUm hJi hkU
  have hs (i s : Bool) : Tendsto (strip i s) (𝓝[>] 0) (𝓝 (a i s)) :=
    hSlice i s k ⟨hk, hkZ⟩ φΩ
  have hmμd : μd.Integrable (fun x => φ (x : Fin n → ℝ)) := by
    simp_rw [← hφM]
    exact integrable_signed_test μd φM
  have hlimd := signed_cutoff_limit hk hUt hmμd hkD
  have hJd :
      (∫ x in {x | |u x| < k}, J x ∂m) - (a true true - a false true) +
        (a true false - a false false) = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•δ := by
    apply tendsto_nhds_unique
      ((hlimJ.sub ((hs true true).sub (hs false true))).add ((hs true false).sub (hs false false)))
    apply hlimd.congr'
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h)] with h hh
    let χ := evenCutoff k h hk hh
    have hχLip := cutoff_lipschitz k h hk hh
    have hχb : ∃ C : ℝ, ∀ s, |χ s| ≤ C :=
      ⟨1, fun s => abs_le.2 ⟨(neg_nonpos.mpr zero_le_one).trans (cutoff_bounds k h hk hh s).1,
        (cutoff_bounds k h hk hh s).2⟩⟩
    have hχsupp : HasCompactSupport χ := by
      have hsup : Function.support χ ⊆ Icc (-(k + h)) (k + h) := fun s hs' =>
        abs_le.1 (le_of_not_ge (fun hs => hs' ((evenCutoff_spec k h hk hh).2.2.1 s hs)))
      exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) (closure_minimal hsup
          isClosed_Icc)
    have htP : Tendsto χ atTop (𝓝 0) := tendsto_const_nhds.congr' <|
      (eventually_ge_atTop (k + h)).mono fun s h' =>
        ((evenCutoff_spec k h hk hh).2.2.1 s (h'.trans (le_abs_self _))).symm
    have htM : Tendsto χ atBot (𝓝 0) := tendsto_const_nhds.congr' <|
      (eventually_le_atBot (-(k + h))).mono fun s h' =>
        ((evenCutoff_spec k h hk hh).2.2.1 s (by linarith [neg_le_abs s])).symm
    have hdχ : HasCompactSupport (deriv χ) := hχsupp.deriv
    obtain ⟨⟨v, hv⟩, htest⟩ := ht.1 χ hχLip hχb hdχ 0 0 htP htM
    have hvg := cutoff_gradient hΩb hDu hφw hφBdd hk hh (v : SobolevSpace Ω p) hv
    have hFB := cutoff_test_flux hDu hφBdd hBi (hInt true) hk hh (v : SobolevSpace Ω p) hvg
    have hFG := cutoff_test_flux hDu hφBdd hGi (hInt false) hk hh (v : SobolevSpace Ω p) hvg
    have hvf : Integrable (fun x => f x * (v : SobolevSpace Ω p).value x) m :=
      (Lp.memLp f).integrable_mul (Lp.memLp (v : SobolevSpace Ω p).value)
    have hvgI : Integrable (fun x => dot (WithLp.ofLp (Gℒ x))
        (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) m := integrable_dot
      ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' (Lp.memLp Gℒ))
      (memSobolev_of_sobolevSpace (v : SobolevSpace Ω p)).2.1
    have hl := hrep v
    rw [integral_add hvf hvgI, hFG] at hl
    have hef : (fun x => f x * (v : SobolevSpace Ω p).value x) =ᵐ[m]
        (fun x => χ (u x) * d x) := hv.mono fun x hx => by
      dsimp only at hx ⊢
      rw [hx]
      dsimp [d, χ]
      ring
    rw [integral_congr_ae hef] at hl
    have eq := (htest v hv).2.2
    rw [hFB, hl] at eq
    simp only [zero_mul, add_zero, sub_zero] at eq
    have hmul (z : (Fin n → ℝ) → ℝ) (hz : Integrable z m) :
        Integrable (fun x => χ (u x) * z x) m :=
      hz.bdd_mul (hχLip.choose_spec.continuous.comp_aestronglyMeasurable
        hUm.aestronglyMeasurable) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          exact hχb.choose_spec (u x))
    have hsplit : (∫ x, χ (u x) * J x ∂m) =
        (∫ x, χ (u x) * b x ∂m) - ((∫ x, χ (u x) * d x ∂m) + ∫ x, χ (u x) * g x ∂m) := by
      calc
        _ = ∫ x, χ (u x) * b x - (χ (u x) * d x + χ (u x) * g x) ∂m :=
          integral_congr_ae (ae_of_all _ fun x => by dsimp [J]; ring)
        _ = _ := by
          have hsub := integral_sub (hmul b hBi) ((hmul d hdi).add (hmul g hGi))
          simpa only [Pi.add_apply, integral_add (hmul d hdi) (hmul g hGi)] using hsub
    change (∫ᵛ x, cutoffKernel k hk h (ut (x : Fin n → ℝ)) * φ (x : Fin n → ℝ) ∂<•μd) =
      (∫ x, cutoffKernel k hk h (u x) * J x ∂m) -
        (strip true true h - strip false true h) + (strip true false h - strip false false h)
    have hχk : cutoffKernel k hk h = χ := funext fun _ => dite_eq_left (show 0 < h from hh)
    have hs' (i s : Bool) : strip i s h =
        h⁻¹ * ∫ x in {x | k < (if s then 1 else -1) * u x ∧
          (if s then 1 else -1) * u x < k + h},
          φ x * dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x) ∂m :=
      strip_average_eq Ω (u := u)
        (ρ := fun x => dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x))
        φΩ hφΩ _ _ _
    rw [hχk, hsplit, hs' true true, hs' false true, hs' true false, hs' false false]
    simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
    dsimp only [b, g, χ, Dφ, m] at eq ⊢
    linarith only [eq]
  have hAct := measure_at_height_action hΩb μd (ut := ut) hUm hf S k φM φΩ hφM hφΩ
  have hIα : (α k).Integrable (fun x => φ (x : Fin n → ℝ)) := by
    simp_rw [← hφM]
    exact integrable_signed_test _ φM
  have hGrad : (fun x => dot (B x (WithLp.ofLp (w.grad x))) (WithLp.ofLp ((η : SobolevSpace Ω
      p).grad x)))
      =ᵐ[m] fun x => dot (B x (WithLp.ofLp (w.grad x))) (Dφ x) :=
    hηg.mono fun x hx => congrArg (dot (B x (WithLp.ofLp (w.grad x)))) hx
  have hEη : E η = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α k) := by
    change Fw η - Lk k η = _
    rw [(hFw' η).2, (hcor k η).2, hrep η, hAct]
    have hGood : NullMeasurableSet {x | |u x| < k} m :=
      (continuous_abs.measurable.comp_aemeasurable hUm).nullMeasurable measurableSet_Iio
    have hJint := (integrable_indicator_iff₀ hGood).2 hJi.integrableOn
    have hdiT := (integrable_indicator_iff₀ hmA).2 hdi.integrableOn
    have hLi : Integrable (fun x => f x * (η : SobolevSpace Ω p).value x +
        dot (WithLp.ofLp (Gℒ x)) (WithLp.ofLp ((η : SobolevSpace Ω p).grad x))) m :=
      (hdi.add hGi).congr (by filter_upwards [hη, hηg] with x h1 h2; simp only [Pi.add_apply, d,
          g, Dφ, h1, h2])
    have hCi := (integrable_indicator_iff₀ hmA).2 (hcor k η).1
    have hLHS : (∫ x, dot (B x (WithLp.ofLp (w.grad x)))
          (WithLp.ofLp ((η : SobolevSpace Ω p).grad x)) ∂m) -
        ((∫ x, f x * (η : SobolevSpace Ω p).value x +
          dot (WithLp.ofLp (Gℒ x)) (WithLp.ofLp ((η : SobolevSpace Ω p).grad x)) ∂m) +
        ∫ x in {x | k ≤ |u x|}, dot (WithLp.ofLp (A x))
          (WithLp.ofLp ((η : SobolevSpace Ω p).grad x)) ∂m) =
        (∫ x in {x | |u x| < k}, J x ∂m) - ∫ x in {x | k ≤ |u x|}, d x ∂m := by
      rw [← integral_indicator₀ hmA, ← integral_add hLi hCi]
      have hsub := integral_sub (hFw' η).1 (hLi.add hCi)
      simp only [Pi.add_apply] at hsub
      rw [← hsub, ← integral_indicator₀ hGood, ← integral_indicator₀ hmA]
      have hsub' := integral_sub hJint hdiT
      rw [← hsub']
      apply integral_congr_ae
      filter_upwards [hWg, hηg, hη] with x hwx hηx hvx
      rw [hηx, hvx, hwx]
      by_cases hx : |u x| < k
      · simp [hx, not_le_of_gt hx, J, b, d, g, Dφ]
      · simp [hx, le_of_not_gt hx, J, b, d, g, hηx, WithLp.ofLp_sub, dot_sub_left]
    rw [hLHS]
    dsimp only [δ, a] at hJd
    linarith only [hJd]
  refine ⟨η, hη, hIα, (hFw' η).1.congr hGrad, ?_, hEη⟩
  rw [← integral_congr_ae hGrad, ← (hFw' η).2]
  exact sub_eq_iff_eq_add.mp hEη

end SmoothAtHeight

private theorem corrected_loads {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (u : (Fin n → ℝ) → ℝ)
    (hUm : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (Gℒ : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    let A := fun x => (WithLp.toLp 2 (B x 0) : EuclideanSpace ℝ (Fin n)) - Gℒ x
    ∃ Lk : ℝ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ,
      (∀ (k : ℝ) (φ : ↥(P.testSubmodule Ω p)),
        IntegrableOn (fun x => dot (WithLp.ofLp (A x))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) {x | k ≤ |u x|} m ∧
        Lk k φ = L φ + ∫ x in {x | k ≤ |u x|},
          dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂m) ∧
      (∀ k, ‖Lk k - L‖ ≤ lpNorm ({x | k ≤ |u x|}.indicator A)
        (ENNReal.ofReal (p / (p - 1))) m) ∧
      Tendsto (fun k => lpNorm ({x | k ≤ |u x|}.indicator A)
        (ENNReal.ofReal (p / (p - 1))) m) atTop (𝓝 0) ∧
      Tendsto Lk atTop (𝓝 L) := by
  classical
  intro m A
  have hm : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let q := p / (p - 1)
  have hp1 := one_lt_two.trans hp
  have hpc : Real.HolderConjugate q p := (Real.HolderConjugate.conjExponent hp1).symm
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) := hpc.ennrealOfReal
  let hq₁ : Fact (1 ≤ q) := ⟨hpc.lt.le⟩
  let hq₁' : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hpc.lt.le⟩
  have hA : MemLp A (ENNReal.ofReal q) m := by
    refine (MemLp.of_bound ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (hB.1 0).aestronglyMeasurable) Λ ?_).sub (Lp.memLp Gℒ)
    filter_upwards [hgrowth] with x hx
    simpa only [norm_ofLp_eq_len, WithLp.ofLp_toLp, len_zero, Real.zero_rpow
      (sub_ne_zero.mpr hp1.ne'), add_zero, mul_one] using (hx 0 0 0).1
  let Tail := fun k : ℝ => {x | k ≤ |u x|}.indicator A
  have hmA (k : ℝ) : NullMeasurableSet {x | k ≤ |u x|} m :=
    (continuous_abs.measurable.comp_aemeasurable hUm).nullMeasurable measurableSet_Ici
  have hTail (k : ℝ) : MemLp (Tail k) (ENNReal.ofReal q) m := MemLp.indicator (hmA k) hA
  choose F hFn hF using fun k => pairing_norm (P := P) hp1 ((hTail k).toLp (Tail k))
  let Lk := fun k => L + F k
  have hcor (k : ℝ) (φ : ↥(P.testSubmodule Ω p)) :
      IntegrableOn (fun x => dot (WithLp.ofLp (A x))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) {x | k ≤ |u x|} m ∧
      Lk k φ = L φ + ∫ x in {x | k ≤ |u x|},
        dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂m := by
    have hh := (hTail k).coeFn_toLp
    have he : (fun x => dot (WithLp.ofLp (((hTail k).toLp (Tail k)) x))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) =ᵐ[m]
        ({x | k ≤ |u x|}.indicator (fun x => dot (WithLp.ofLp (A x))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))) := by
      filter_upwards [hh] with x hx
      rw [hx]
      by_cases h : k ≤ |u x| <;> simp [Tail, h, dot]
    refine ⟨(integrable_indicator_iff₀ (hmA k)).1 ((hF k φ).1.congr he), ?_⟩
    change L φ + F k φ = _
    rw [(hF k φ).2, integral_congr_ae he, integral_indicator₀ (hmA k)]
  have hbound (k : ℝ) : ‖Lk k - L‖ ≤ lpNorm (Tail k) (ENNReal.ofReal q) m := by
    have he : Lk k - L = F k := by
      ext φ
      change L φ + F k φ - L φ = F k φ
      ring
    rw [he]
    simpa only [Lp.norm_toLp, toReal_eLpNorm] using hFn k
  have hlim := tail_lp_norm hpc.pos hUm hA
  refine ⟨Lk, hcor, hbound, hlim, ?_⟩
  let iN : NormedAddCommGroup ↥(P.testSubmodule Ω p) := inferInstance
  let iS : NormedSpace ℝ ↥(P.testSubmodule Ω p) := inferInstance
  exact @dual_tendsto_of_norm ↥(P.testSubmodule Ω p) iN iS Lk L
      (squeeze_zero (fun k => norm_nonneg (Lk k - L)) hbound hlim)

private theorem truncated_flux_functional {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (w : SobolevSpace Ω p) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    ∃ Fw : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, ∀ v : ↥(P.testSubmodule Ω p),
      Integrable (fun x => dot (B x (WithLp.ofLp (w.grad x)))
        (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) m ∧
      Fw v = ∫ x, dot (B x (WithLp.ofLp (w.grad x)))
        (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) ∂m := by
  intro m
  have hm : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let q := p / (p - 1)
  have hp1 := one_lt_two.trans hp
  have hFLp := memLp_flux hp1 hB.1 hB.2
    (memLp_const (1 : ℝ) : MemLp (fun _ => (1 : ℝ)) (ENNReal.ofReal q) m)
    (hgrowth.mono fun _ hx z => (hx z 0 0).1) (Lp.memLp w.grad)
  obtain ⟨Fw, _, hFw⟩ := pairing_norm (P := P) hp1 (hFLp.toLp _)
  have hFw' (v : ↥(P.testSubmodule Ω p)) :
      Integrable (fun x => dot (B x (WithLp.ofLp (w.grad x)))
        (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) m ∧
      Fw v = ∫ x, dot (B x (WithLp.ofLp (w.grad x)))
        (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) ∂m := by
    have he : (fun x => dot (WithLp.ofLp ((hFLp.toLp _) x))
        (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) =ᵐ[m]
        (fun x => dot (B x (WithLp.ofLp (w.grad x)))
          (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) := by
      filter_upwards [hFLp.coeFn_toLp] with x hx
      rw [hx, WithLp.ofLp_toLp]
    exact ⟨(hFw v).1.congr he, (hFw v).2.trans (integral_congr_ae he)⟩
  exact ⟨Fw, hFw'⟩

private theorem smooth_is_sharp_test {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) {φ : (Fin n → ℝ) → ℝ}
    (hφ : P.IsSmoothTest Ω φ) : IsSharpSmoothTest P Ω φ := by
  cases P with
  | dirichlet => exact hφ
  | neumann =>
    have hφ' : ContDiff ℝ ∞ φ := hφ
    exact ⟨univ, isOpen_univ, subset_univ _, (hφ'.of_le (by simp)).contDiffOn⟩

private theorem energy_measure_of_pairing {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (α : SignedMeasure ↥(P.carrier Ω))
    (E : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hpair : IsEnergyPairing P Ω hΩb hΩL p α E) :
    IsEnergyMeasure P Ω hΩb p α := by
  refine ⟨‖E‖, fun φ hφ => ?_⟩
  obtain ⟨η, hη, hi, he⟩ := hpair φ hφ
  refine ⟨η, hη, hi, ?_⟩
  rw [← he, ← Real.norm_eq_abs]
  let iN : NormedAddCommGroup ↥(P.testSubmodule Ω p) := inferInstance
  let iS : NormedSpace ℝ ↥(P.testSubmodule Ω p) := inferInstance
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥(P.testSubmodule Ω p) ℝ
    iN.toSeminormedAddCommGroup _ _ _ iS _ (RingHom.id ℝ) _ E η

private theorem energy_from_smooth {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (α : SignedMeasure ↥(P.carrier Ω)) (Fw L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (w : SobolevSpace Ω p)
    (hFw' : ∀ v : ↥(P.testSubmodule Ω p),
      Integrable (fun x => dot (B x (WithLp.ofLp (w.grad x)))
        (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Fw v = ∫ x in (Ω : Set (Fin n → ℝ)), dot (B x (WithLp.ofLp (w.grad x)))
        (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
    (hmain : ∀ (φ : (Fin n → ℝ) → ℝ), IsSharpSmoothTest P Ω φ →
      let m := volume.restrict (Ω : Set (Fin n → ℝ))
      ∃ η : ↥(P.testSubmodule Ω p), (η : SobolevSpace Ω p).value =ᵐ[m] φ ∧
        α.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot (B x (WithLp.ofLp (w.grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) m ∧
        (∫ x, dot (B x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂m) =
          (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•α) + L η ∧
        (Fw - L) η = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•α) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    (∀ φ : (Fin n → ℝ) → ℝ,
      IsSharpSmoothTest P Ω φ →
      ∃ η : ↥(P.testSubmodule Ω p), (η : SobolevSpace Ω p).value =ᵐ[m] φ ∧
        α.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot (B x (WithLp.ofLp (w.grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) m ∧
        (∫ x, dot (B x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂m) =
          (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•α) + L η) ∧
    IsEnergyMeasure P Ω hΩb p α ∧
    SatisfiesEnergyEquation P Ω hΩb hΩL p B α L w ∧
    ((match (motive := ∀ P' : Problem, (SignedMeasure ↥(P'.carrier Ω)) →
        (↥(P'.testSubmodule Ω p) →L[ℝ] ℝ) → Prop) P with
      | .dirichlet => fun _ _ => True
      | .neumann => fun a l => IsNeumannBalanced Ω hΩb p a l ∧
        (∃ W : SobolevSpace Ω p, W.value =ᵐ[m]
          fun x => w.value x - ⨍ y, w.value y ∂m) ∧
        ∀ W : SobolevSpace Ω p, W.value =ᵐ[m]
          (fun x => w.value x - ⨍ y, w.value y ∂m) →
          IsEnergyNeumannSolution Ω hΩb hΩL p B a l W ∧ ∫ x, W.value x ∂m = 0) α L) := by
  intro m
  let E := Fw - L
  have hpair : IsEnergyPairing P Ω hΩb hΩL p α E := by
    intro φ hφ
    obtain ⟨η, hη, hi, _, _, he⟩ := hmain φ (smooth_is_sharp_test P Ω hφ)
    exact ⟨η, hη, hi, he⟩
  have hEnergy : SatisfiesEnergyEquation P Ω hΩb hΩL p B α L w := by
    refine ⟨E, hpair, fun φ => ⟨(hFw' φ).1, ?_⟩⟩
    rw [← (hFw' φ).2]
    change Fw φ = Fw φ - L φ + L φ
    ring
  refine ⟨fun φ hφ => ?_, energy_measure_of_pairing P Ω hΩb hΩL p α E hpair, hEnergy,
    energy_boundary_consequence P Ω hΩb hΩL p B α L w hEnergy⟩
  obtain ⟨η, hη, hi, hFi, hEq, _⟩ := hmain φ hφ
  exact ⟨η, hη, hi, hFi, hEq⟩

/-- `lem:sharp#step3`. At each good height, the sharp truncation solves
(eq:Tk-eq) with the signed measure and corrected load of (eq:alpha-k). The equation holds first
on the smooth tests and then on the energy space. The Neumann data balance and the mean-subtracted
truncation is a normalized energy solution. The corrected loads satisfy (eq:Lk-conv). -/
theorem step3 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (hsol : match P, μ, L with
      | .dirichlet, μ, L => ∃ g : TraceSpace Ω hΩb hΩL p,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ L g u
      | .neumann, μ, L => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ L u)
    (_hMean : P = .neumann → ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0)
    (Du : (Fin n → ℝ) → (Fin n → ℝ)) (hDu : MemSobolev Ω 1 le_rfl u Du)
    (ut : (Fin n → ℝ) → ℝ)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω))
    (hdec : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm)
    (hUt : AEMeasurable (fun x : ↥(P.carrier Ω) => ut x) μd.totalVariation)
    (f : Lp ℝ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (Gℒ : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hrep : ∀ φ : ↥(P.testSubmodule Ω p), L φ = ∫ x in (Ω : Set (Fin n → ℝ)),
      (f x * (φ : SobolevSpace Ω p).value x +
        dot (WithLp.ofLp (Gℒ x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))))
    (Z : Set ℝ) (S : Bool → Bool → ℝ → SignedMeasure Ω)
    (hInt : ∀ (i : Bool) t, 0 < t →
      IntegrableOn (fun x => dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x))
        {x | |u x| < t} (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hSlice : ∀ (i s : Bool) k, k ∈ Ioi (0 : ℝ) \ Z → ∀ φ : Ω →ᵇ ℝ,
      Tendsto (lemSlicing.stripAverage (lemSlicing.domainVolume Ω)
        (fun x : Ω => (if s then 1 else -1) * u x)
        (fun x => φ x * dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x)) k)
        (𝓝[>] 0) (𝓝 (∫ᵛ x, φ x ∂<•(S i s k)))) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    let α := measureAtHeight μd u ut (⇑f) S
    let A := fun x => (WithLp.toLp 2 (B x 0) : EuclideanSpace ℝ (Fin n)) - Gℒ x
    ∃ Lk : ℝ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ,
      (∀ (k : ℝ) (φ : ↥(P.testSubmodule Ω p)),
        IntegrableOn (fun x => dot (WithLp.ofLp (A x))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) {x | k ≤ |u x|} m ∧
        Lk k φ = L φ + ∫ x in {x | k ≤ |u x|},
          dot (WithLp.ofLp (A x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂m) ∧
      (∀ (k : ℝ) (hk : 0 < k), k ∉ Z →
        μd.totalVariation {x | |ut (x : Fin n → ℝ)| = k} = 0 →
        m {x | |u x| = k} = 0 →
        ∀ w : SobolevSpace Ω p, w.value =ᵐ[m] (fun x => trunc k hk (u x)) →
        (∀ φ : (Fin n → ℝ) → ℝ,
          IsSharpSmoothTest P Ω φ →
          ∃ η : ↥(P.testSubmodule Ω p), (η : SobolevSpace Ω p).value =ᵐ[m] φ ∧
            (α k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
            Integrable (fun x => dot (B x (WithLp.ofLp (w.grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1))) m ∧
            (∫ x, dot (B x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂m) =
              (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α k)) + Lk k η) ∧
        IsEnergyMeasure P Ω hΩb p (α k) ∧
        SatisfiesEnergyEquation P Ω hΩb hΩL p B (α k) (Lk k) w ∧
        ((match (motive := ∀ P' : Problem, (SignedMeasure ↥(P'.carrier Ω)) →
            (↥(P'.testSubmodule Ω p) →L[ℝ] ℝ) → Prop) P with
          | .dirichlet => fun _ _ => True
          | .neumann => fun a l => IsNeumannBalanced Ω hΩb p a l ∧
            (∃ W : SobolevSpace Ω p, W.value =ᵐ[m]
              fun x => w.value x - ⨍ y, w.value y ∂m) ∧
            ∀ W : SobolevSpace Ω p, W.value =ᵐ[m]
              (fun x => w.value x - ⨍ y, w.value y ∂m) →
              IsEnergyNeumannSolution Ω hΩb hΩL p B a l W ∧ ∫ x, W.value x ∂m = 0) (α k) (Lk k))) ∧
      (∀ k, ‖Lk k - L‖ ≤ lpNorm ({x | k ≤ |u x|}.indicator A)
        (ENNReal.ofReal (p / (p - 1))) m) ∧
      Tendsto (fun k => lpNorm ({x | k ≤ |u x|}.indicator A)
        (ENNReal.ofReal (p / (p - 1))) m) atTop (𝓝 0) ∧
      Tendsto Lk atTop (𝓝 L) := by
  classical
  intro m α A
  obtain ⟨Lk, hcor, hbound, hlim, hLk⟩ := corrected_loads P Ω hΩb p hp hpn ν Λ hν hνΛ B hB hgrowth
    L u hDu.1.aestronglyMeasurable.aemeasurable Gℒ
  refine ⟨Lk, hcor, ?_, hbound, hlim, hLk⟩
  intro k hk hkZ hkD hkU w hw
  obtain ⟨Fw, hFw'⟩ := truncated_flux_functional P Ω hΩb p hp hpn ν Λ hν hνΛ B hB hgrowth w
  have hmain := smooth_at_height P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth
    μ L u Du hDu ut hut μd μp μm hdec hUt f Gℒ hrep Z S hInt hSlice
    k hk hkZ hkD hkU w hw Fw hsol hFw' Lk hcor
  exact energy_from_smooth P Ω hΩb hΩL p B (α k) Fw (Lk k) w hFw' hmain

end PLaplace.Paper.lemSharp

end
