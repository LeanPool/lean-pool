/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Approximations.Lsa.ApproxData
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import LeanPool.SolaUnique.Paper.Intro.Ssol.ExtendPairing
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet
import LeanPool.SolaUnique.Paper.Prelim.Sobolev
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.Endpoint
import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.LevelMeasures
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Densities as data (`def:lsa#densities`)

After Definition `def:lsa`, in the setting of Section 10.1
(`a` satisfies (growth)–(rate) and (eq:a0), homogeneous Dirichlet problem): "By Hölder's
inequality and (eq:sobolev), we have
`|∫_Ω f φ dx| ≤ ‖f‖_{L^{(p*)'}(Ω)} ‖φ‖_{L^{p*}(Ω)} ≤ c ‖f‖_{L^{(p*)'}(Ω)} ‖φ‖_{W^{1,p}}` whenever
`φ ∈ W^{1,p}_0(Ω)`. Therefore `f dx` is an energy measure on `Ω` for every `f ∈ L^{(p*)'}(Ω)`, in
particular for every bounded `f`, and the approximate solutions exist and are unique by Lemma
`energylem`. Under (H1), condition (H2) holds for all `φ ∈ C_c(Ω)`, by density: it is the vague
convergence `μ_j dx → μ` on `Ω`."

* `L^{(p*)'}(Ω)` is `MemLp` with the exponent of `IsSolaApproximation`, `p* = np/(n − p)`.
  `f dx` is the signed measure with density `f` on `𝓜 = Ω`, in the form of
  `IsSolaApproximateSolutions` and of the frozen `selects_of_sola_dirichlet`; since `f ∈ L¹(Ω)` it
  is the actual measure.
* "In particular for every bounded `f`" is its own clause (`MemLp f ⊤`), the form of the
  densities in the frozen `selects_of_sola_dirichlet`.
* The constant `c` (from `eq:sobolev`) is chosen after `Ω` and `p` and before `f` and `φ`; the
  integrand `f φ` is stated integrable. `φ ∈ W^{1,p}_0(Ω)` is an element of `V`, and
  `‖φ‖_{W^{1,p}}` its norm.
* Existence and uniqueness are stated for every field `a` of the setting (the binders of
  `IsSolaApproximateSolutions`): for every `f ∈ L^{(p*)'}(Ω)` there is exactly one energy solution
  for `(a, f dx, 0)` with trace `0`.
* The vague convergence is stated for every approximation (`IsSolaApproximation`, which contains
  (H1) and (H2)), against every `φ ∈ C_c(Ω)`, with the integrals of `φ` against the finite signed
  measures `μ_j dx` and `μ`; it does not involve `a`.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ZeroAtInfty

namespace PLaplace.Paper

/-- Integration against an integrable signed density agrees with the volume pairing
on bounded measurable tests. -/
private theorem integral_signed_density {X : Type*} [MeasurableSpace X]
    {m : Measure X} {f g : X → ℝ} (hf : Integrable f m) (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    ∫ᵛ x, g x ∂<•(m.withDensityᵥ f) = ∫ x, f x * g x ∂m := by
  let mPos := m.withDensity (fun x => ENNReal.ofReal (f x))
  let mNeg := m.withDensity (fun x => ENNReal.ofReal (-f x))
  let : IsFiniteMeasure mPos := isFiniteMeasure_withDensity_ofReal hf.2
  let : IsFiniteMeasure mNeg := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hsplit : m.withDensityᵥ f = mPos.toSignedMeasure - mNeg.toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf
  have hi (m' : Measure X) [IsFiniteMeasure m'] : m'.toSignedMeasure.Integrable g := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  have hpos : Integrable (fun x => (ENNReal.ofReal (f x)).toReal) m := by
    simp only [ENNReal.toReal_ofReal']
    exact hf.sup (integrable_zero X ℝ m)
  have hneg : Integrable (fun x => (ENNReal.ofReal (-f x)).toReal) m := by
    simp only [ENNReal.toReal_ofReal']
    exact hf.neg.sup (integrable_zero X ℝ m)
  rw [hsplit, VectorMeasure.integral_sub_vectorMeasure (hi mPos) (hi mNeg),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  change (∫ x, g x ∂mPos) - (∫ x, g x ∂mNeg) = _
  rw [show (∫ x, g x ∂mPos) = ∫ x, (ENNReal.ofReal (f x)).toReal * g x ∂m from
      integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g,
    show (∫ x, g x ∂mNeg) = ∫ x, (ENNReal.ofReal (-f x)).toReal * g x ∂m from
      integral_withDensity_eq_integral_toReal_smul₀ hf.neg.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g,
    ← integral_sub (hpos.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hC))
      (hneg.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hC))]
  congr 1
  funext x
  rw [← sub_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 (f x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- The Hölder estimate on zero-trace tests, using the constant from the critical
Sobolev inequality. -/
private theorem density_holder_sobolev {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {p q c : ℝ} [Fact (1 ≤ p)] (hc : 0 < c)
    (hq : 1 < q)
    (hSob : ∀ w ∈ zeroTraceSubspace Ω p,
      eLpNorm (⇑w.value) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal c * eLpNorm (⇑w.grad) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))))
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (φ : Problem.dirichlet.testSubmodule Ω p) :
    Integrable (fun x => f x * (φ : SobolevSpace Ω p).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    |∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x| ≤
      c * (eLpNorm f (ENNReal.ofReal (q / (q - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal * ‖(φ : SobolevSpace Ω p)‖ := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let w : SobolevSpace Ω p := φ
  have hgrad := Lp.memLp w.grad
  have hwq : MemLp (⇑w.value) (ENNReal.ofReal q) m :=
    (hSob w φ.property).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgrad.eLpNorm_lt_top)
  let : ENNReal.HolderConjugate (ENNReal.ofReal (q / (q - 1))) (ENNReal.ofReal q) :=
    (Real.HolderConjugate.conjExponent hq).symm.ennrealOfReal
  have hprod : Integrable (fun x => f x * w.value x) m := hf.integrable_mul hwq
  refine ⟨hprod, ?_⟩
  have hH : eLpNorm (fun x => f x * w.value x) 1 m ≤
      eLpNorm f (ENNReal.ofReal (q / (q - 1))) m * eLpNorm (⇑w.value) (ENNReal.ofReal q) m :=
    eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hwq.aestronglyMeasurable
  have hS := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgrad.eLpNorm_ne_top)
    (hSob w φ.property)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← Lp.norm_def] at hS
  have hH' := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hwq.eLpNorm_ne_top) hH
  rw [eLpNorm_one_eq_lintegral_eNorm hprod.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hprod.aestronglyMeasurable, ENNReal.toReal_mul] at hH'
  let F := (eLpNorm f (ENNReal.ofReal (q / (q - 1))) m).toReal
  change |∫ x, f x * w.value x ∂m| ≤ c * F * ‖w‖
  calc
    |∫ x, f x * w.value x ∂m| ≤ ∫ x, ‖f x * w.value x‖ ∂m := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ _ := hH'
    _ ≤ F * (c * ‖w.grad‖) := mul_le_mul_of_nonneg_left hS ENNReal.toReal_nonneg
    _ ≤ F * (c * ‖w‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (DC1_norm_grad_le w) hc.le) ENNReal.toReal_nonneg
    _ = _ := by ac_rfl

/-- `def:lsa#densities`: `f dx` is an energy measure for
`f ∈ L^{(p*)'}(Ω)`, with one Sobolev constant; the approximate solutions exist and are unique; and
an approximation converges vaguely on `Ω`. -/
theorem def_lsa.densities {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) :
    -- the Hölder–Sobolev bound, with `c` uniform in `f` and `φ`
    (∃ c : ℝ, ∀ f : (Fin n → ℝ) → ℝ,
      MemLp f (ENNReal.ofReal (((n : ℝ) * p / ((n : ℝ) - p)) / ((n : ℝ) * p / ((n : ℝ) - p) - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
        Integrable (fun x => f x * (φ : SobolevSpace Ω p).value x)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x| ≤
          c * (eLpNorm f (ENNReal.ofReal (((n : ℝ) * p / ((n : ℝ) - p)) /
              ((n : ℝ) * p / ((n : ℝ) - p) - 1))) (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal *
            ‖(φ : SobolevSpace Ω p)‖) ∧
    -- `f dx` is an energy measure on `Ω`
    (∀ f : (Fin n → ℝ) → ℝ,
      MemLp f (ENNReal.ofReal (((n : ℝ) * p / ((n : ℝ) - p)) / ((n : ℝ) * p / ((n : ℝ) - p) - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) →
      IsEnergyMeasure Problem.dirichlet Ω hΩb p
        ((volume.comap (Subtype.val :
          ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
            (fun x => f (x : Fin n → ℝ)))) ∧
    -- in particular for every bounded `f`
    (∀ f : (Fin n → ℝ) → ℝ, MemLp f ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      IsEnergyMeasure Problem.dirichlet Ω hΩb p
        ((volume.comap (Subtype.val :
          ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
            (fun x => f (x : Fin n → ℝ)))) ∧
    -- the approximate solutions exist and are unique
    (∀ (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
      IsCaratheodory Ω A → SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A →
      SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A →
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0) →
      ∀ f : (Fin n → ℝ) → ℝ,
        MemLp f
          (ENNReal.ofReal (((n : ℝ) * p / ((n : ℝ) - p)) / ((n : ℝ) * p / ((n : ℝ) - p) - 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ∃! U : SobolevSpace Ω p, IsEnergyDirichletSolution Ω hΩb hΩL p a
          ((volume.comap (Subtype.val :
            ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => f (x : Fin n → ℝ))) 0 0 U) ∧
    -- (H1) and (H2) give the vague convergence `μ_j dx → μ` on `Ω`
    ∀ (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (f : ℕ → (Fin n → ℝ) → ℝ),
      IsSolaApproximation Ω p hp hpn μ f →
      ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ x, φ x ∂<•((volume.comap (Subtype.val :
            ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => f j (x : Fin n → ℝ)))) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hD : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  let mD := volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))
  let q : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  let r := ENNReal.ofReal (q / (q - 1))
  let density (f : (Fin n → ℝ) → ℝ) : SignedMeasure ↥(Problem.dirichlet.carrier Ω) :=
    mD.withDensityᵥ (fun x => f x)
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hn : 0 < (n : ℝ) := (zero_lt_one.trans hp₁).trans hpn
  have hq : 1 < q := by
    dsimp only [q]
    rw [lt_div_iff₀ (sub_pos.mpr hpn), one_mul]
    exact (sub_lt_self _ (zero_lt_one.trans hp₁)).trans (lt_mul_of_one_lt_right hn hp₁)
  have hr : 1 ≤ r := by
    refine ENNReal.one_le_ofReal.mpr ((one_le_div (sub_pos.mpr hq)).mpr ?_)
    exact sub_le_self _ zero_le_one
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hf1 {f : (Fin n → ℝ) → ℝ} (hf : MemLp f r m) : Integrable f m :=
    memLp_one_iff_integrable.mp (hf.mono_exponent hr)
  have hcarrier {f : (Fin n → ℝ) → ℝ} (hf : Integrable f m) :
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => f x) mD :=
    (integrableOn_iff_comap_subtypeVal Ω.isOpen.measurableSet).mp hf
  obtain ⟨c, hc, hSob, _⟩ := eq_sobolev Ω hΩb _hΩc hΩL p hp hpn
  have hbound (f : (Fin n → ℝ) → ℝ) (hf : MemLp f r m) (φ : Problem.dirichlet.testSubmodule Ω p) :=
    density_holder_sobolev Ω hc hq (fun w hw => hSob w hw _ EventuallyEq.rfl) f hf φ
  have hIntegral (g : (Fin n → ℝ) → ℝ) :
      (∫ x : ↥(Problem.dirichlet.carrier Ω), g x ∂mD) = ∫ x, g x ∂m :=
    integral_subtype_comap hD g
  have henergy (f : (Fin n → ℝ) → ℝ) (hf : MemLp f r m) :
      IsEnergyMeasure Problem.dirichlet Ω hΩb p (density f) := by
    refine ⟨c * (eLpNorm f r m).toReal, fun φ hφ => ?_⟩
    obtain ⟨w, hw, hwφ, _⟩ :=
      exists_zeroTrace_of_smooth_compactSupport Ω p φ hφ.1 hφ.2.1 hφ.2.2
    obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
    have hm : Measurable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x) :=
      (hφ.1.continuous.comp continuous_subtype_val).measurable
    refine ⟨w, hwφ, Radon.R2_integrable_of_bound _ hm C
      (fun x => (Real.norm_eq_abs _).symm.trans_le (hC x)), ?_⟩
    rw [show (∫ᵛ x, φ x ∂<•(density f)) = ∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x by
      exact (integral_signed_density (hcarrier (hf1 hf)) hm (fun x => hC x)).trans
        (hIntegral (fun x => f x * φ x))]
    have heq : (fun x => f x * w.value x) =ᵐ[m] (fun x => f x * φ x) :=
      hwφ.mono fun x hx => congrArg (f x * ·) hx
    rw [← integral_congr_ae heq]
    exact (hbound f hf ⟨w, hw⟩).2
  refine ⟨⟨c, hbound⟩, henergy, fun f hf => henergy f (hf.mono_exponent le_top), ?_, ?_⟩
  · intro ν Λ hν hνΛ a _ ha hg _ _ _ _ f hf
    obtain ⟨L, hL, huniq⟩ :=
      ssol.extend_pairing Problem.dirichlet Ω hΩb _hΩc hΩL p hp hpn (density f) (henergy f hf)
    have hzero (φ : Problem.dirichlet.testSubmodule Ω p) :
        L φ + (0 : (Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) φ = L φ := by
      rw [zero_apply, add_zero]
    have hsolve := (energylem.dirichlet Ω p hΩb _hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg L 0).2
    refine (existsUnique_congr fun U => ?_).mp hsolve
    constructor
    · rintro ⟨htr, hflux⟩
      exact ⟨⟨L, hL, fun φ => ⟨(hflux φ).1, (hflux φ).2.trans (hzero φ).symm⟩⟩, htr⟩
    · rintro ⟨⟨L', hL', hflux⟩, htr⟩
      rw [huniq L' hL'] at hflux
      exact ⟨htr, fun φ => ⟨(hflux φ).1, (hflux φ).2.trans (hzero φ)⟩⟩
  · intro μ f hf φ
    obtain ⟨hLp, ⟨M, hM⟩, hconv⟩ := hf
    have hfi (j : ℕ) := hcarrier (hf1 (hLp j))
    have hTV (j : ℕ) : (density (f j)).totalVariation.real Set.univ ≤ (M : ℝ) := by
      have hTVeq : (density (f j)).totalVariation = mD.withDensity (fun x => ‖f j x‖ₑ) :=
        (SignedMeasure.totalVariation_eq_variation _).trans (Measure.variation_withDensityᵥ (hfi j))
      rw [hTVeq, measureReal_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← integral_norm_eq_lintegral_eNorm (hfi j).aestronglyMeasurable,
        hIntegral (fun x => ‖f j x‖),
        integral_norm_eq_lintegral_eNorm (hf1 (hLp j)).aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm (hf1 (hLp j)).aestronglyMeasurable]
      exact ENNReal.toReal_mono ENNReal.coe_ne_top (hM j)
    let ψ : C₀(↥(Problem.dirichlet.carrier Ω), ℝ) :=
      ⟨φ.toContinuousMap, ZeroAtInftyContinuousMapClass.zero_at_infty φ⟩
    refine Testing.RR4_weakstar hΩb (fun j => density (f j)) μ hTV ?_ ψ
    intro g hg
    obtain ⟨C, hC⟩ := hg.1.continuous.bounded_above_of_compact_support hg.2.1
    have hm : Measurable (fun x : ↥(Problem.dirichlet.carrier Ω) => g x) :=
      (hg.1.continuous.comp continuous_subtype_val).measurable
    refine (hconv g hg.1 hg.2.1 hg.2.2).congr fun j => ?_
    rw [integral_signed_density (hfi j) hm (fun x => hC x),
      hIntegral (fun x => f j x * g x)]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm (g x) (f j x))

end PLaplace.Paper

end
