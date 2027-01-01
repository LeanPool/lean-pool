/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.EqJh
public import LeanPool.SolaUnique.Paper.Pure.S1
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import LeanPool.SolaUnique.Paper.Prelim.Strict.LowerSemicontinuity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Pure: Lem Jh -/

public section

open MeasureTheory Filter Topology Set
open scoped ContDiff CompactlySupported ENNReal

namespace PLaplace.Paper

open Classical in
private noncomputable def closureTestExtension {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) (x : Fin n → ℝ) : ℝ :=
  if hx : x ∈ closure (Ω : Set (Fin n → ℝ)) then φ ⟨x, hx⟩ else 0

open Classical in
private theorem closureTestExtension_measurable {n : ℕ}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) :
    Measurable (closureTestExtension φ) :=
  φ.continuous.measurable.dite measurable_const isClosed_closure.measurableSet

private theorem closureTestExtension_norm_le {n : ℕ}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    [CompactSpace ↥(closure (Ω : Set (Fin n → ℝ)))]
    (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) (x : Fin n → ℝ) :
    ‖closureTestExtension φ x‖ ≤ ‖φ‖ := by
  unfold closureTestExtension
  split
  · exact φ.norm_coe_le_norm _
  · simp

private noncomputable def closureModulus {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (x : ↥(closure (Ω : Set (Fin n → ℝ)))) (y : ↥(closure (Ω : Set (Fin n → ℝ))))
    (_ : len ((x : Fin n → ℝ) - (y : Fin n → ℝ)) ≤ r), ENNReal.ofReal |φ x - φ y|

private theorem closureModulus_ne_top {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    [CompactSpace ↥(closure (Ω : Set (Fin n → ℝ)))]
    (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) (r : ℝ) :
    closureModulus φ r ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (2 * ‖φ‖)) ENNReal.ofReal_ne_top
    (iSup_le fun x => iSup_le fun y => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.norm_eq_abs, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (φ.norm_coe_le_norm x) (φ.norm_coe_le_norm y))

private theorem bumpSum_regular {n I : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {ρ : Fin I → (Fin n → ℝ) → ℝ} (hbump : ∀ i, IsUnitBump Ω (ρ i))
    (a : Fin I → ℝ) :
    let f (x : Fin n → ℝ) := ∑ i, a i * ρ i x
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ (Ω : Set (Fin n → ℝ)) := by
  dsimp only
  have hs : Function.support (fun x => ∑ i, a i * ρ i x) ⊆ ⋃ i, tsupport (ρ i) := by
    intro x hx
    by_contra hn
    apply hx
    exact Finset.sum_eq_zero fun i _ =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hi => hn (mem_iUnion.2 ⟨i, hi⟩))
  refine ⟨ContDiff.sum (fun i _ => contDiff_const.mul (hbump i).1), ?_, ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i => (hbump i).2.1) hs
  · exact (closure_minimal hs (isClosed_iUnion_of_finite fun _ => isClosed_closure)).trans
      (iUnion_subset fun i => (hbump i).2.2.1)

private theorem bumpSum_norm_le {n I : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {ρ : Fin I → (Fin n → ℝ) → ℝ} (hbump : ∀ i, IsUnitBump Ω (ρ i))
    (a : Fin I → ℝ) :
    eLpNorm (fun x => ∑ i, a i * ρ i x) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ∑ i, ENNReal.ofReal |a i| := by
  have hint (i : Fin I) : IntegrableOn (ρ i) (Ω : Set (Fin n → ℝ)) :=
    ((hbump i).1.continuous.integrable_of_hasCompactSupport (hbump i).2.1).integrableOn
  have hsum : IntegrableOn (fun x => ∑ i, a i * ρ i x) (Ω : Set (Fin n → ℝ)) :=
    integrable_finsetSum _ fun i _ => (hint i).const_mul _
  have habs : IntegrableOn (fun x => ∑ i, |a i| * ρ i x) (Ω : Set (Fin n → ℝ)) :=
    integrable_finsetSum _ fun i _ => (hint i).const_mul _
  rw [eLpNorm_one_eq_lintegral_eNorm hsum.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hsum]
  calc
    ENNReal.ofReal (∫ x in (Ω : Set (Fin n → ℝ)), ‖∑ i, a i * ρ i x‖) ≤
        ENNReal.ofReal (∫ x in (Ω : Set (Fin n → ℝ)), ∑ i, |a i| * ρ i x) := by
      refine ENNReal.ofReal_le_ofReal (integral_mono hsum.norm habs fun x => ?_)
      rw [Real.norm_eq_abs]
      simpa only [abs_mul, abs_of_nonneg ((hbump _).2.2.2.1 x)] using
        (Finset.abs_sum_le_sum_abs (fun i => a i * ρ i x) Finset.univ)
    _ = ∑ i, ENNReal.ofReal |a i| := by
      rw [integral_finsetSum _ (fun i _ => (hint i).const_mul _),
        ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        funext i
        rw [integral_const_mul, (hbump i).2.2.2.2, mul_one]
      · intro i _
        rw [integral_const_mul, (hbump i).2.2.2.2, mul_one]
        exact abs_nonneg _

private theorem unitBump_average_sub_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    [CompactSpace ↥(closure (Ω : Set (Fin n → ℝ)))]
    {ρ : (Fin n → ℝ) → ℝ} (hbump : IsUnitBump Ω ρ)
    (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ))
    (z : ↥(closure (Ω : Set (Fin n → ℝ)))) (r : ℝ)
    (hclose : ∀ x ∈ tsupport ρ, len (x - (z : Fin n → ℝ)) ≤ r) :
    |(∫ x in (Ω : Set (Fin n → ℝ)), closureTestExtension φ x * ρ x) - φ z| ≤
      (closureModulus φ r).toReal := by
  let M := (closureModulus φ r).toReal
  have hint : IntegrableOn ρ (Ω : Set (Fin n → ℝ)) :=
    (hbump.1.continuous.integrable_of_hasCompactSupport hbump.2.1).integrableOn
  have hprod : IntegrableOn (fun x => closureTestExtension φ x * ρ x)
      (Ω : Set (Fin n → ℝ)) :=
    hint.bdd_mul (closureTestExtension_measurable φ).aestronglyMeasurable
      (Eventually.of_forall (closureTestExtension_norm_le φ))
  have hidentity :
      (∫ x in (Ω : Set (Fin n → ℝ)), closureTestExtension φ x * ρ x) - φ z =
        ∫ x in (Ω : Set (Fin n → ℝ)), (closureTestExtension φ x - φ z) * ρ x := by
    simp_rw [sub_mul]
    rw [integral_sub hprod (hint.const_mul _), integral_const_mul, hbump.2.2.2.2, mul_one]
  rw [hidentity, ← Real.norm_eq_abs]
  calc
    ‖∫ x in (Ω : Set (Fin n → ℝ)), (closureTestExtension φ x - φ z) * ρ x‖ ≤
        ∫ x in (Ω : Set (Fin n → ℝ)), M * ρ x := by
      refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport ρ
      · have hxK := subset_closure (hbump.2.2.1 hx)
        have hbound : |φ ⟨x, hxK⟩ - φ z| ≤ M := by
          refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 ?_
          rw [ENNReal.ofReal_toReal (closureModulus_ne_top φ r)]
          exact le_iSup_of_le ⟨x, hxK⟩
            (le_iSup_of_le z (le_iSup_of_le (hclose x hx) le_rfl))
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hbump.2.2.2.1 x),
          closureTestExtension, dite_eq_left hxK]
        exact mul_le_mul_of_nonneg_right hbound (hbump.2.2.2.1 x)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    _ = M := by rw [integral_const_mul, hbump.2.2.2.2, mul_one]

/-- The bump averages define a test function that is constant on each partition cell. -/
private theorem partitionAverage_error {X : Type*} [MeasurableSpace X] {I : ℕ}
    (α : SignedMeasure X) (F : Fin I → Set X) (hF : ∀ i, MeasurableSet (F i))
    (hcover : (⋃ i, F i) = univ) (hdisjoint : Pairwise (Function.onFun Disjoint F))
    (q : Fin I → ℝ) {g : X → ℝ} (hg : α.Integrable g) (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hq : ∀ i, ∀ z ∈ F i, |q i - g z| ≤ M.toReal) :
    ENNReal.ofReal |(∑ i, α (F i) * q i) - ∫ᵛ z, g z ∂<•α| ≤
      M * α.totalVariation univ := by
  classical
  let f (i : Fin I) := (F i).indicator (fun _ => q i)
  let : IsFiniteMeasure α.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hf (i : Fin I) : α.Integrable (f i) :=
    (integrable_const (q i)).indicator (hF i)
  have heval : (∫ᵛ z, ∑ i, f i z ∂<•α) = ∑ i, α (F i) * q i := by
    rw [VectorMeasure.integral_finsetSum _ (fun i _ => hf i)]
    congr 1
    funext i
    rw [show f i = (F i).indicator (fun _ => q i) from rfl,
      VectorMeasure.integral_indicator_const _ (hF i)]
    rfl
  rw [← heval, ← VectorMeasure.integral_fun_sub
    (VectorMeasure.Integrable.fun_finsetSum _ (fun i _ => hf i)) hg]
  have hbound := PLaplace.Radon.R2_abs_integral_le α ENNReal.toReal_nonneg
    (f := fun z => (∑ i, f i z) - g z) (C := M.toReal) (fun z => by
      obtain ⟨i, hi⟩ : ∃ i, z ∈ F i := mem_iUnion.1 (hcover.symm ▸ mem_univ z)
      have hsum : (∑ j, f j z) = q i := by
        rw [Finset.sum_eq_single i]
        · exact indicator_of_mem hi _
        · intro j _ hji
          exact indicator_of_notMem (fun hj => disjoint_left.1 (hdisjoint hji) hj hi) _
        · simp
      simpa only [hsum] using hq i z hi)
  apply (ENNReal.ofReal_le_ofReal hbound).trans_eq
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem discretization_fixed {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (P : Problem)
    (α : SignedMeasure ↥(P.carrier Ω)) (h : ℝ) (hh : 0 < h) :
    let J := (smoothMeasureDiscretization Ω hΩb h hh).val P
    (ContDiff ℝ ∞ (J α) ∧ HasCompactSupport (J α) ∧
      tsupport (J α) ⊆ (Ω : Set (Fin n → ℝ))) ∧
    (∀ (β : SignedMeasure ↥(P.carrier Ω)) (c : ℝ),
      J (α + β) = J α + J β ∧ J (c • α) = c • J α) ∧
    (∫ x in (Ω : Set (Fin n → ℝ)), J α x) = α univ ∧
    eLpNorm (J α) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ α.totalVariation univ ∧
    ((∀ E : Set ↥(P.carrier Ω), MeasurableSet E → 0 ≤ α E) → ∀ x, 0 ≤ J α x) ∧
    ∀ φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ),
      ENNReal.ofReal |(∫ x in (Ω : Set (Fin n → ℝ)), closureTestExtension φ x * J α x) -
          ∫ᵛ y, φ ⟨y, carrier_subset_closure P Ω y.property⟩ ∂<•α| ≤
        closureModulus φ (3 * h) * α.totalVariation univ := by
  classical
  let : CompactSpace ↥(closure (Ω : Set (Fin n → ℝ))) :=
    isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  obtain ⟨I, E, y, ρ, hEcover, hEdisj, hE, hformula⟩ :=
    (smoothMeasureDiscretization Ω hΩb h hh).property
  let F (i : Fin I) : Set ↥(P.carrier Ω) := Subtype.val ⁻¹' E i
  have hF (i : Fin I) : MeasurableSet (F i) := (hE i).2.1.preimage measurable_subtypeVal
  have hFcover : (⋃ i, F i) = univ := by
    rw [eq_univ_iff_forall]
    intro x
    have hx : (x : Fin n → ℝ) ∈ ⋃ i, E i := hEcover.symm ▸ carrier_subset_closure P Ω x.property
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, hi⟩
  have hFdisj : Pairwise (Function.onFun Disjoint F) :=
    fun i j hij => (hEdisj hij).preimage Subtype.val
  have hJ (β : SignedMeasure ↥(P.carrier Ω)) (x : Fin n → ℝ) :
      (smoothMeasureDiscretization Ω hΩb h hh).val P β x = ∑ i, β (F i) * ρ i x := by
    rw [hformula P]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * ρ i x)
      (VectorMeasure.map_apply β measurable_subtypeVal (hE i).2.1)
  have hbump (i : Fin I) : IsUnitBump Ω (ρ i) := (hE i).2.2.2.2.1
  have hint (i : Fin I) : IntegrableOn (ρ i) (Ω : Set (Fin n → ℝ)) :=
    ((hbump i).1.continuous.integrable_of_hasCompactSupport (hbump i).2.1).integrableOn
  have hTV :
      (∑ i, ENNReal.ofReal |α (F i)|) ≤ α.totalVariation univ := by
    rw [← hFcover, measure_iUnion hFdisj hF, tsum_fintype]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.norm_eq_abs, ofReal_norm, SignedMeasure.totalVariation_eq_variation]
    exact α.eNorm_measure_le_variation (F i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [funext (hJ α)]
    exact bumpSum_regular hbump _
  · intro β c
    constructor <;> funext x
    · simp only [Pi.add_apply, hJ, _root_.add_apply, add_mul, Finset.sum_add_distrib]
    · simp only [Pi.smul_apply, hJ, _root_.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  · simp_rw [hJ]
    rw [integral_finsetSum _ (fun i _ => (hint i).const_mul _)]
    simp_rw [integral_const_mul, fun i => (hbump i).2.2.2.2, mul_one]
    have hmass := α.of_disjoint_iUnion hF hFdisj
    rw [hFcover, tsum_fintype] at hmass
    exact hmass.symm
  · rw [funext (hJ α)]
    exact (bumpSum_norm_le hbump _).trans hTV
  · intro hnonneg x
    rw [hJ]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hnonneg _ (hF i)) ((hbump i).2.2.2.1 x)
  · intro φ
    -- Compare the average on each bump with the value at any point in its cell.
    let q (i : Fin I) := ∫ x in (Ω : Set (Fin n → ℝ)), closureTestExtension φ x * ρ i x
    let g (z : ↥(P.carrier Ω)) := φ ⟨z, carrier_subset_closure P Ω z.property⟩
    have hg : α.Integrable g :=
      PLaplace.Radon.R2_integrable_of_bound α
        (φ.continuous.comp (continuous_subtypeVal.subtype_mk _)).measurable ‖φ‖
        (fun z => by rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm _)
    have hprod (i : Fin I) :
        IntegrableOn (fun x => closureTestExtension φ x * ρ i x) (Ω : Set (Fin n → ℝ)) :=
      (hint i).bdd_mul (closureTestExtension_measurable φ).aestronglyMeasurable
        (Eventually.of_forall (closureTestExtension_norm_le φ))
    have htest :
        (∫ x in (Ω : Set (Fin n → ℝ)), closureTestExtension φ x *
          (smoothMeasureDiscretization Ω hΩb h hh).val P α x) = ∑ i, α (F i) * q i := by
      simp_rw [hJ, Finset.mul_sum, mul_left_comm (closureTestExtension φ _)]
      rw [integral_finsetSum _ (fun i _ => (hprod i).const_mul _)]
      simp_rw [integral_const_mul, q]
    rw [htest]
    refine partitionAverage_error α F hF hFcover hFdisj q hg _
      (closureModulus_ne_top φ _) fun i z hz => ?_
    refine unitBump_average_sub_le (hbump i) φ ⟨z, carrier_subset_closure P Ω z.property⟩ _ ?_
    obtain ⟨w, hw, hnear⟩ := (hE i).2.2.2.1
    intro x hx
    have hxy : len (x - (y i : Fin n → ℝ)) < h := (hE i).2.2.2.2.2 hx
    calc
      len (x - (z : Fin n → ℝ)) =
          len ((x - (y i : Fin n → ℝ)) + (((y i : Fin n → ℝ) - w) + (w - (z : Fin n → ℝ)))) := by
        congr 1
        abel
      _ ≤ len (x - (y i : Fin n → ℝ)) + (len ((y i : Fin n → ℝ) - w) + len (w - (z : Fin n → ℝ))) :=
        (len_add_le _ _).trans (add_le_add_right (len_add_le _ _) _)
      _ ≤ 3 * h := by linarith [(hE i).2.2.1 w hw (z : Fin n → ℝ) hz]

private theorem closureModulus_le_of_small {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    [CompactSpace ↥(closure (Ω : Set (Fin n → ℝ)))]
    (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r < δ, closureModulus φ r ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) ε hε
  refine ⟨δ, hδ, fun r hr => iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.dist_eq]
  apply (hosc ?_).le
  change dist (x : Fin n → ℝ) (y : Fin n → ℝ) < δ
  rw [dist_eq_norm]
  exact ((norm_le_len _).trans hxy).trans_lt hr

private theorem discretization_weak {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (P : Problem)
    (α : SignedMeasure ↥(P.carrier Ω)) (hs : ℕ → ℝ) (hpos : ∀ j, 0 < hs j)
    (hlim : Tendsto hs atTop (𝓝 0)) (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), closureTestExtension φ x *
      (smoothMeasureDiscretization Ω hΩb (hs j) (hpos j)).val P α x) atTop
      (𝓝 (∫ᵛ y, φ ⟨y, carrier_subset_closure P Ω y.property⟩ ∂<•α)) := by
  let : CompactSpace ↥(closure (Ω : Set (Fin n → ℝ))) :=
    isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  let T := α.totalVariation univ
  have hT : T ≠ ⊤ := measure_ne_top _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η := ε / (T.toReal + 1)
  have hden : 0 < T.toReal + 1 := by positivity
  have hη : 0 < η := div_pos hε hden
  obtain ⟨δ, hδ, hmod⟩ := closureModulus_le_of_small φ hη
  have hscale : Tendsto (fun j => 3 * hs j) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hlim (a := (3 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hscale.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun j hj => ?_⟩
  have hweak := (discretization_fixed Ω hΩb P α (hs j) (hpos j)).2.2.2.2.2 φ
  rw [Real.dist_eq]
  have hb : ENNReal.ofReal η * T = ENNReal.ofReal (η * T.toReal) := by
    rw [ENNReal.ofReal_mul hη.le, ENNReal.ofReal_toReal hT]
  have herr := hweak.trans (mul_le_mul_of_nonneg_right (hmod _ (hN j hj)) zero_le)
  change _ ≤ ENNReal.ofReal η * T at herr
  rw [hb] at herr
  refine ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hη.le ENNReal.toReal_nonneg)).1
      herr).trans_lt ?_
  have hηmul : η * (T.toReal + 1) = ε := div_mul_cancel₀ _ hden.ne'
  linarith [show η * (T.toReal + 1) = η * T.toReal + η by ring]

private theorem integral_withSignedDensity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Measurable g)
    {C : ℝ} (hbound : ∀ x, ‖g x‖ ≤ C) :
    (∫ᵛ x, g x ∂<•(μ.withDensityᵥ f)) = ∫ x, g x * f x ∂μ := by
  let fpos (x : X) := ENNReal.ofReal (f x)
  let fneg (x : X) := ENNReal.ofReal (-f x)
  let : IsFiniteMeasure (μ.withDensity fpos) := isFiniteMeasure_withDensity_ofReal hf.2
  let : IsFiniteMeasure (μ.withDensity fneg) := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hgi (ν : Measure X) [IsFiniteMeasure ν] : ν.toSignedMeasure.Integrable g := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hbound)
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf]
  rw [VectorMeasure.integral_sub_vectorMeasure
    (hgi (μ.withDensity fpos)) (hgi (μ.withDensity fneg))]
  simp only [VectorMeasure.integral_toSignedMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g,
    integral_withDensity_eq_integral_toReal_smul₀ (f := fneg) hf.neg.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp only [fneg, ENNReal.toReal_ofReal', smul_eq_mul, mul_comm _ (g _)]
  rw [← integral_sub (hf.pos_part.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hbound))
    (hf.neg_part.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hbound))]
  congr 1
  funext x
  rw [← mul_sub]
  by_cases hx : 0 ≤ f x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), sub_zero]
  · have hx' := le_of_not_ge hx
    rw [max_eq_right hx', max_eq_left (neg_nonneg.2 hx'), zero_sub, neg_neg]

/-- A density supported in the open set gives the same integrals and variation on either carrier. -/
private theorem carrier_density {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (P : Problem)
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ (Ω : Set (Fin n → ℝ))) :
    let μ := volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))
    let σ : SignedMeasure ↥(P.carrier Ω) := μ.withDensityᵥ (fun z => f (z : Fin n → ℝ))
    σ.totalVariation univ = eLpNorm f 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    ∀ φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ),
      (∫ᵛ z, φ ⟨z, carrier_subset_closure P Ω z.property⟩ ∂<•σ) =
        ∫ x in (Ω : Set (Fin n → ℝ)), closureTestExtension φ x * f x := by
  let : CompactSpace ↥(closure (Ω : Set (Fin n → ℝ))) :=
    isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  have hmeas : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hsub : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
    cases P
    · exact subset_rfl
    · exact subset_closure
  have hzero (x : Fin n → ℝ) (hx : x ∉ (Ω : Set (Fin n → ℝ))) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' => hx (hfs hx')
  let μ := volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
  have hint : Integrable (fun z : ↥(P.carrier Ω) => f (z : Fin n → ℝ)) μ :=
    (integrableOn_iff_comap_subtypeVal hmeas).1 hfi.integrableOn
  change (SignedMeasure.totalVariation (μ.withDensityᵥ fun z => f (z : Fin n → ℝ)) univ = _) ∧ _
  constructor
  · rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hint,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      eLpNorm_one_eq_lintegral_eNorm hfi.integrableOn.aestronglyMeasurable]
    rw [lintegral_subtype_comap hmeas (fun x => ‖f x‖ₑ)]
    rw [← lintegral_indicator hmeas, ← lintegral_indicator Ω.isOpen.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ (Ω : Set (Fin n → ℝ))
    · rw [indicator_of_mem (hsub hx), indicator_of_mem hx]
    · simp [hx, hzero x hx]
  · intro φ
    have hg : Measurable (fun z : ↥(P.carrier Ω) => φ ⟨z, carrier_subset_closure P Ω z.property⟩) :=
      (φ.continuous.comp (continuous_subtypeVal.subtype_mk _)).measurable
    rw [integral_withSignedDensity hint hg (fun z => φ.norm_coe_le_norm ⟨z, _⟩)]
    calc
      _ = ∫ z : ↥(P.carrier Ω), closureTestExtension φ (z : Fin n → ℝ) * f z ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        classical
        simp [closureTestExtension, carrier_subset_closure P Ω z.property]
      _ = _ := by
        rw [show μ = volume.comap Subtype.val from rfl,
          integral_subtype_comap hmeas (fun x => closureTestExtension φ x * f x)]
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsub ?_
        exact fun x hx => by rw [hzero x hx.2, mul_zero]

private theorem carrier_test_convergence {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (P : Problem) (σs : ℕ → SignedMeasure ↥(P.carrier Ω)) (α : SignedMeasure ↥(P.carrier Ω)) :
    (∀ φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ),
      Tendsto (fun j => ∫ᵛ z, φ ⟨z, carrier_subset_closure P Ω z.property⟩ ∂<•(σs j)) atTop
        (𝓝 (∫ᵛ z, φ ⟨z, carrier_subset_closure P Ω z.property⟩ ∂<•α))) →
    match P, σs, α with
    | .dirichlet, σs, α => ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ z, φ z ∂<•(σs j)) atTop (𝓝 (∫ᵛ z, φ z ∂<•α))
    | .neumann, σs, α => ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ z, φ z ∂<•(σs j)) atTop (𝓝 (∫ᵛ z, φ z ∂<•α)) := by
  cases P with
  | dirichlet =>
    intro hclosure φ
    let ψ : (Fin n → ℝ) → ℝ := Function.extend (Subtype.val : Ω → (Fin n → ℝ)) φ 0
    have hc : Continuous ψ :=
      HasCompactSupport.continuous_extend_zero Ω.isOpen φ.continuous φ.hasCompactSupport
    let Φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ) := ⟨ψ ∘ Subtype.val,
      hc.comp continuous_subtypeVal⟩
    have hΦ : (fun z : ↥(Problem.dirichlet.carrier Ω) =>
        Φ ⟨z, carrier_subset_closure .dirichlet Ω z.property⟩) = φ :=
      funext fun z => Subtype.coe_injective.extend_apply _ _ z
    simpa only [hΦ] using hclosure Φ
  | neumann =>
    intro hclosure φ
    exact hclosure φ

open Classical in
/-- `lem:Jh`: discretization. For a finite signed measure
`α` on `𝓜` (a measure on `Ω` is identified with its extension by zero to `Ω‾`) and
`h > 0`, with `J_h α = ∑ᵢ α(Eᵢʰ) ρᵢʰ` (`smoothMeasureDiscretization`):
(J1) `J_h α ∈ C_c^∞(Ω)` depends linearly on `α`, `∫_Ω J_h α dx = α(Ω‾)`,
`‖J_h α‖_{L¹(Ω)} ≤ |α|(Ω‾)`, and `J_h α ≥ 0` if `α ≥ 0`;
(J2) `|∫_Ω φ J_h α dx - ∫_Ω‾ φ dα| ≤ ω_φ(3h) |α|(Ω‾)` for every `φ ∈ C(Ω‾)`, where
`ω_φ(r) = sup {|φ(x) - φ(y)| : x, y ∈ Ω‾, |x - y| ≤ r}` is its modulus of continuity.
Consequently, along every sequence `h_j → 0⁺`, `J_{h_j} α dx → α` weakly on `Ω‾`,
`‖J_{h_j} α‖_{L¹(Ω)} → |α|(Ω‾)`, and `J_{h_j} α dx → α` strictly: in the Neumann sense for
`P = .neumann` (every `α` on `Ω‾`), in the Dirichlet sense for `P = .dirichlet` (`α` carried by
`Ω`). The measure `J_h α dx` on `𝓜` is `withDensityᵥ` of `volume` on the subtype. -/
theorem lem_Jh {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (P : Problem) (α : SignedMeasure ↥(P.carrier Ω)) :
    -- `φ ∈ C(Ω‾)` read at the points of `Ω`
    let ext (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) (x : Fin n → ℝ) : ℝ :=
      if hx : x ∈ closure (Ω : Set (Fin n → ℝ)) then φ ⟨x, hx⟩ else 0
    (∀ (h : ℝ) (hh : 0 < h),
      let J := (smoothMeasureDiscretization Ω hΩb h hh).val P
      -- (J1)
      (ContDiff ℝ ∞ (J α) ∧ HasCompactSupport (J α) ∧
        tsupport (J α) ⊆ (Ω : Set (Fin n → ℝ))) ∧
      (∀ (β : SignedMeasure ↥(P.carrier Ω)) (c : ℝ),
        J (α + β) = J α + J β ∧ J (c • α) = c • J α) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), J α x) = α Set.univ ∧
      eLpNorm (J α) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ α.totalVariation Set.univ ∧
      ((∀ E : Set ↥(P.carrier Ω), MeasurableSet E → 0 ≤ α E) → ∀ x, 0 ≤ J α x) ∧
      -- (J2)
      ∀ φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ),
        ENNReal.ofReal |(∫ x in (Ω : Set (Fin n → ℝ)), ext φ x * J α x) -
            ∫ᵛ y, φ ⟨y, carrier_subset_closure P Ω y.property⟩ ∂<•α| ≤
          (⨆ (x : ↥(closure (Ω : Set (Fin n → ℝ)))) (y : ↥(closure (Ω : Set (Fin n → ℝ))))
              (_ : len ((x : Fin n → ℝ) - (y : Fin n → ℝ)) ≤ 3 * h),
              ENNReal.ofReal |φ x - φ y|) *
            α.totalVariation Set.univ) ∧
    -- the consequences as `h → 0`
    ∀ (hs : ℕ → ℝ) (hpos : ∀ j, 0 < hs j), Tendsto hs atTop (𝓝 0) →
      let J (j : ℕ) := (smoothMeasureDiscretization Ω hΩb (hs j) (hpos j)).val P α
      (∀ φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ),
        Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), ext φ x * J j x) atTop
          (𝓝 (∫ᵛ y, φ ⟨y, carrier_subset_closure P Ω y.property⟩ ∂<•α))) ∧
      Tendsto (fun j => eLpNorm (J j) 1 (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
        (𝓝 (α.totalVariation Set.univ)) ∧
      IsStrictlyConvergent P Ω hΩb
        (fun j => (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
          (fun x => J j (x : Fin n → ℝ))) α := by
  -- The discretization needs only boundedness and the openness bundled in Ω.
  have _ := hΩc
  have _ := hΩL
  refine ⟨discretization_fixed Ω hΩb P α, ?_⟩
  intro hs hpos hlim
  let J (j : ℕ) := (smoothMeasureDiscretization Ω hΩb (hs j) (hpos j)).val P α
  let ν (j : ℕ) : SignedMeasure ↥(P.carrier Ω) := (volume.comap (Subtype.val : ↥(P.carrier Ω) →
      (Fin n → ℝ))).withDensityᵥ
    (fun z => J j (z : Fin n → ℝ))
  have hfixed (j : ℕ) := discretization_fixed Ω hΩb P α (hs j) (hpos j)
  have hdensity (j : ℕ) :=
    carrier_density Ω hΩb P (hfixed j).1.1.continuous (hfixed j).1.2.1 (hfixed j).1.2.2
  have hweak := discretization_weak Ω hΩb P α hs hpos hlim
  have hclosure (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) :
      Tendsto (fun j => ∫ᵛ z, φ ⟨z, carrier_subset_closure P Ω z.property⟩ ∂<•(ν j)) atTop
        (𝓝 (∫ᵛ z, φ ⟨z, carrier_subset_closure P Ω z.property⟩ ∂<•α)) := by
    have hidentity (j : ℕ) :
        (∫ᵛ z, φ ⟨z, carrier_subset_closure P Ω z.property⟩ ∂<•(ν j)) =
          ∫ x in (Ω : Set (Fin n → ℝ)), closureTestExtension φ x * J j x :=
      (hdensity j).2 φ
    simpa only [hidentity] using hweak φ
  have htest := carrier_test_convergence Ω P ν α hclosure
  have hnorm_eq (j : ℕ) : (ν j).totalVariation univ =
      eLpNorm (J j) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) := (hdensity j).1
  have hvar : Tendsto (fun j => (ν j).totalVariation univ) atTop
      (𝓝 (α.totalVariation univ)) := by
    apply tendsto_of_le_liminf_of_limsup_le
      (lem_strict.lower_semicontinuity P Ω hΩb ν α htest)
    exact limsup_le_of_le (h := Eventually.of_forall fun j =>
      (hnorm_eq j).trans_le (hfixed j).2.2.2.1)
  have hnorm : Tendsto (fun j => eLpNorm (J j) 1 (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
      (𝓝 (α.totalVariation univ)) := by
    simpa only [hnorm_eq] using hvar
  refine ⟨hweak, hnorm, ?_⟩
  change IsStrictlyConvergent P Ω hΩb ν α
  cases P
  · exact ⟨htest, hvar⟩
  · exact ⟨htest, hvar⟩

end PLaplace.Paper

end
