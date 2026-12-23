/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Paper.Prelim.Qc.BorelVersion
public import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
public import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Global
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Limit
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.ConstantMass
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import LeanPool.SolaUnique.Paper.Excess.Trunc.Reflection
public import LeanPool.SolaUnique.Paper.Excess.A0.Calculus
public import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Positive
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.SignedRiesz
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Trunc: Source Support -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal ContDiff

namespace PLaplace.Paper

private theorem cutoff_qe_trans {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {S : Set (Fin n → ℝ)} {f g h : (Fin n → ℝ) → ℝ}
    (hfg : QuasiEverywhereOn p S (fun x => f x = g x))
    (hgh : QuasiEverywhereOn p S (fun x => g x = h x)) :
    QuasiEverywhereOn p S (fun x => f x = h x) := by
  unfold QuasiEverywhereOn at hfg hgh ⊢
  refine isPolar_mono ?_ (isPolar_union hp hfg hgh)
  rintro x ⟨hx, hne⟩
  by_cases he : f x = g x
  · exact Or.inr ⟨hx, fun he' => hne (he.trans he')⟩
  · exact Or.inl ⟨hx, he⟩

private theorem cutoff_qe_signed {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (m : SignedMeasure S)
    (hd : ∀ E : Set S, MeasurableSet E → IsPolar p (Subtype.val '' E) → m.totalVariation E = 0)
    {f g : (Fin n → ℝ) → ℝ} (h : QuasiEverywhereOn p S (fun x => f x = g x)) :
    (∫ᵛ x, f (x : Fin n → ℝ) ∂<•m) = ∫ᵛ x, g (x : Fin n → ℝ) ∂<•m := by
  apply VectorMeasure.integral_congr_ae
  rw [← SignedMeasure.totalVariation_eq_variation]
  apply Capacity.ae_of_qe_of_diffuse hp S hS hd
  refine isPolar_mono ?_ h
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y.2, hy⟩

private theorem cutoff_product {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hc : IsConnected (Ω : Set (Fin n → ℝ))) (hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (w : SobolevSpace Ω p)
    {f : (Fin n → ℝ) → ℝ} (hf : IsQuasiRepOn p P Ω hb hL w f)
    {F : ℝ → ℝ} {K : NNReal} (hF : LipschitzWith K F) {B : ℝ} (hB : ∀ t, |F t| ≤ B)
    {φ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) :
    ∃ z : ↥(P.testSubmodule Ω p), ∃ g : (Fin n → ℝ) → ℝ,
      MemLp (z : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      IsQuasiRepOn p P Ω hb hL z g ∧
      QuasiEverywhereOn p (P.carrier Ω) (fun x => g x = φ x * F (f x)) ∧
      (z : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => φ x * F (w.value x)) ∧
      (fun x => WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =ᵐ[
        volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => φ x • (deriv F (w.value x) • WithLp.ofLp (w.grad x)) +
          F (w.value x) • (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  classical
  let dx := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure dx := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hp₁ : 1 ≤ p := Fact.out
  have hp₀ : 1 < p := by linarith
  have hφs : ContDiff ℝ ∞ φ := by cases P <;> first | exact hφ.1 | exact hφ
  let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
  have hDφc : Continuous Dφ := continuous_pi fun i =>
    (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hΩ : ∀ᵐ x ∂dx, x ∈ closure (Ω : Set (Fin n → ℝ)) :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => subset_closure hx
  obtain ⟨C, hC⟩ := (hb.isCompact_closure.image hφs.continuous.norm).bddAbove
  obtain ⟨D, hD⟩ := (hb.isCompact_closure.image hDφc.norm).bddAbove
  have hfB : ∀ᵐ x ∂dx, ‖φ x‖ ≤ C := hΩ.mono fun x hx => hC ⟨x, hx, rfl⟩
  have hDB : ∀ᵐ x ∂dx, ‖Dφ x‖ ≤ D := hΩ.mono fun x hx => hD ⟨x, hx, rfl⟩
  have hφm : MemSobolev Ω p hp₁ φ Dφ :=
    ⟨MemLp.of_bound hφs.continuous.aestronglyMeasurable C hfB,
      MemLp.of_bound hDφc.aestronglyMeasurable D hDB, hasWeakGradient_of_contDiff hφs⟩
  let Fw := fun x => F (w.value x)
  have hFmc : AEStronglyMeasurable Fw dx :=
    hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hFB : ∀ᵐ x ∂dx, ‖Fw x‖ ≤ B := Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hB (w.value x)
  have hFtop := memLp_top_of_bound hFmc B hFB
  have hjet := lipschitz_comp_jet hp₁ (memSobolev_of_sobolevSpace w) hF
    (MemLp.of_bound hFmc B hFB : MemLp Fw (ENNReal.ofReal p) dx)
  have hprod := bounded_mul_jet hp₁ hφm hjet
    (memLp_top_of_bound hφs.continuous.aestronglyMeasurable C hfB) hFtop
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_of_memSobolev hp₁ hprod.1
  have hzt : MemLp z.value ⊤ dx := hprod.2.ae_eq hzv.symm
  have hz : z ∈ P.testSubmodule Ω p := by
    cases P with
    | dirichlet =>
      apply mem_zeroTraceSubspace_of_isCompact z hφ.2.1.isCompact hφ.2.2
      filter_upwards [hzv] with x hx hns
      rw [hx, image_eq_zero_of_notMem_tsupport hns, zero_mul]
    | neumann => exact Submodule.mem_top
  obtain ⟨g, _, _, hg, _⟩ := lem_qc.borel_version p hp hpn P Ω hb hc hL z hzt
  refine ⟨⟨z, hz⟩, g, hzt, hg, ?_, hzv, hzg⟩
  cases P with
  | dirichlet =>
    refine Capacity.qe_eq_of_ae_eq hp₀ Ω hg.1 ?_ (hg.2.1.trans ?_)
    · intro ε hε
      obtain ⟨O, hO, hcap, hcont⟩ := hf.1 ε hε
      exact ⟨O, hO, hcap, hφs.continuous.continuousOn.mul
        (hF.continuous.comp_continuousOn hcont)⟩
    · filter_upwards [hzv, hf.2.1] with x hz' hf'
      rw [hz', hf']
      rfl
  | neumann =>
    obtain ⟨v, hv, _⟩ := exists_sobolev_of_memSobolev hp₁ hjet
    obtain ⟨b, hbv, _⟩ := exists_sobolev_of_memSobolev hp₁ hφm
    obtain ⟨ft, hft, _⟩ := (lem_qc.closure_representative p hp hpn).1 Ω hb hc hL |>.1 v
    obtain ⟨bt, hbt, _⟩ := (lem_qc.closure_representative p hp hpn).1 Ω hb hc hL |>.1 b
    have hftq := ((lem_qc.identities p hp hpn).1 Ω hb hc hL w w f f hf hf).2.1
      K F hF |>.2 v hv ft hft
    have hbtq := ((lem_qc.closure_representative p hp hpn).1 Ω hb hc hL).2
      b φ hφs.continuous.continuousOn hbv.symm bt hbt
    have hzab : z.value =ᵐ[dx] (fun x => b.value x * v.value x) := by
      filter_upwards [hzv, hv, hbv] with x xz xv xb
      rw [xz, xv, xb]
    have hzq := ((lem_qc.identities p hp hpn).1 Ω hb hc hL b v bt ft hbt hft).2.2.1
      ((memLp_top_of_bound hφs.continuous.aestronglyMeasurable C hfB).ae_eq hbv.symm)
      (hFtop.ae_eq hv.symm) |>.2 z hzab g hg
    refine cutoff_qe_trans hp₀ hzq ?_
    unfold QuasiEverywhereOn at hbtq hftq ⊢
    refine isPolar_mono ?_ (isPolar_union hp₀ hbtq hftq)
    rintro x ⟨hx, hne⟩
    by_cases h : bt x = φ x
    · exact Or.inr ⟨hx, fun h' => hne (by simp only [h, h'])⟩
    · exact Or.inl ⟨hx, h⟩

private theorem cutoffCarrierMeasurable {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) : MeasurableSet (P.carrier Ω) := by
  cases P
  · exact Ω.isOpen.measurableSet
  · exact isClosed_closure.measurableSet

open scoped ZeroAtInfty

private theorem positiveRamp_bound (κ δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ ramp κ δ hδ t ∧ ramp κ δ hδ t ≤ 1 := by
  unfold ramp
  exact ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) hδ.le), min_le_left _ _⟩

private theorem positiveRamp_mono (κ δ : ℝ) (hδ : 0 < δ) : Monotone (ramp κ δ hδ) := by
  intro s t hst
  unfold ramp
  gcongr

private theorem positiveRamp_lip (κ δ : ℝ) (hδ : 0 < δ) :
    ∃ K : NNReal, LipschitzWith K (ramp κ δ hδ) := by
  have h₁ : LipschitzWith 1 (fun t : ℝ => t - κ) :=
    (LipschitzWith.id.sub (LipschitzWith.const κ)).weaken (by simp)
  let K : NNReal := ⟨δ⁻¹, inv_nonneg.2 hδ.le⟩
  have h₂ : LipschitzWith K (fun t : ℝ => t / δ) := by
    apply lipschitzWith_iff_dist_le_mul.2
    intro x y
    simp only [Real.dist_eq]
    rw [← sub_div, abs_div, abs_of_pos hδ, div_eq_inv_mul]
    rfl
  exact ⟨_, (h₂.comp (h₁.max_const 0)).const_min 1⟩

private theorem positiveRamp_clip (k δ : ℝ) (hk : 0 < k) (hδ : 0 < δ)
    (κ : ℝ) (hκ : -k ≤ κ) (htop : κ + δ ≤ k) (t : ℝ) :
    ramp κ δ hδ (trunc k hk t) = ramp κ δ hδ t := by
  have hspec := ramp_spec κ δ hδ
  rcases le_total t (-k) with ht | ht
  · have hcl : trunc k hk t = -k := by
      unfold trunc
      rw [min_eq_left (by linarith : t ≤ k), max_eq_left ht]
    rw [hcl, hspec.1 _ hκ, hspec.1 _ (ht.trans hκ)]
  · rcases le_total t k with ht' | ht'
    · rw [T6_trunc_eq_self k hk (abs_le.2 ⟨ht, ht'⟩)]
    · have hcl : trunc k hk t = k := by
        unfold trunc
        rw [min_eq_right ht', max_eq_right (by linarith : -k ≤ k)]
      rw [hcl, hspec.2.1 _ htop, hspec.2.1 _ (htop.trans ht')]

private theorem positiveRestrictTotalVariation {X : Type*} [MeasurableSpace X] (s : SignedMeasure X)
    (hs : ∀ E : Set X, MeasurableSet E → 0 ≤ s E) :
    s.totalVariation.toSignedMeasure = s := by
  have hle : 0 ≤[Set.univ] s := by
    intro E hE
    simpa using hs E hE
  let μ := s.toMeasureOfZeroLE Set.univ MeasurableSet.univ hle
  have h : μ.toSignedMeasure = s := s.toMeasureOfZeroLE_toSignedMeasure hle
  have heq : s.totalVariation = μ := by
    rw [← h, SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
  ext E hE
  rw [Measure.toSignedMeasure_apply_measurable hE, heq, ← h,
    Measure.toSignedMeasure_apply_measurable hE]

private theorem sourceSmoothPos {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (s : SignedMeasure ↥(P.carrier Ω))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      (∀ x : P.carrier Ω, 0 ≤ φ x) → 0 ≤ ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•s) :
    ∀ E : Set ↥(P.carrier Ω), MeasurableSet E → 0 ≤ s E := by
  have := locallyCompactSpace_problemCarrier P Ω
  obtain ⟨L, hL⟩ := Radon.c0Action_bijective.1 s
  refine smooth_test_measure_nonneg P Ω hb
    ((L : C₀(P.carrier Ω, ℝ) →ₗ[ℝ] ℝ).comp (smoothTestSubmodule P Ω hb).subtype) s
    (fun f => hL f) ?_
  intro f hf
  obtain ⟨φ, hφ, hfφ⟩ := M4_exists_of_mem P Ω hb f.2
  change 0 ≤ L (f : C₀(P.carrier Ω, ℝ))
  rw [hL]
  simp_rw [hfφ]
  exact h φ hφ fun x => hfφ x ▸ hf x

private theorem sourceSmoothBound {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {φ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) :
    Continuous φ ∧ ∃ C : ℝ, ∀ x : P.carrier Ω, ‖φ (x : Fin n → ℝ)‖ ≤ C := by
  have hφs : ContDiff ℝ ∞ φ := by cases P <;> first | exact hφ.1 | exact hφ
  obtain ⟨C, hC⟩ := (hb.isCompact_closure.image hφs.continuous.norm).bddAbove
  refine ⟨hφs.continuous, C, fun x => hC ⟨x, ?_, rfl⟩⟩
  cases P
  · exact subset_closure x.2
  · exact x.2

private theorem positive_source_level_support {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (m : SignedMeasure ↥(P.carrier Ω)) {ut : (Fin n → ℝ) → ℝ} (hut : Measurable ut) (k : ℝ) :
    let X := ↥(P.carrier Ω)
    let B := {x : X | k ≤ ut (x : Fin n → ℝ)}
    let β : SignedMeasure X := m.restrict B
    (∀ E : Set X, MeasurableSet E → 0 ≤ β E) →
    (∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      ∫ᵛ x : X, φ x * ramp k 1 zero_lt_one (ut x) ∂<•β = 0) →
    β.totalVariation {x | ut (x : Fin n → ℝ) ≠ k} = 0 := by
  intro X B β hPos hzero
  have := locallyCompactSpace_problemCarrier P Ω
  have hBm : MeasurableSet B := (hut.comp measurable_subtype_coe) measurableSet_Ici
  let J := fun t => ramp k 1 zero_lt_one t
  have hJpos (t : ℝ) (ht : k < t) : 0 < J t := by
    unfold J ramp
    exact lt_min zero_lt_one (div_pos ((sub_pos.2 ht).trans_le (le_max_left _ _)) zero_lt_one)
  have hJnon (t : ℝ) : 0 ≤ J t := (positiveRamp_bound k 1 zero_lt_one t).1
  have hJb (t : ℝ) : |J t| ≤ 1 := by
    rw [abs_of_nonneg (hJnon t)]
    exact (positiveRamp_bound k 1 zero_lt_one t).2
  have hβ := positiveRestrictTotalVariation β hPos
  have hcap (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) (hφpos : ∀ x : X, 0 ≤ φ x) :
      ∀ᵐ x : X ∂β.totalVariation, φ x * J (ut x) = 0 := by
    obtain ⟨hc, C, hC'⟩ := sourceSmoothBound P Ω hΩb hφ
    have hI : Integrable (fun x : X => φ x * J (ut x)) β.totalVariation := by
      obtain ⟨_, hJL⟩ : ∃ K : NNReal, LipschitzWith K J := positiveRamp_lip k 1 zero_lt_one
      refine Integrable.of_bound ((hc.measurable.comp measurable_subtype_coe).mul
        (hJL.continuous.measurable.comp (hut.comp measurable_subtype_coe))).aestronglyMeasurable C
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (J (ut x))]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hJb _)).trans (hC' x)
    refine (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hφpos x) (hJnon _)) hI).1 ?_
    have h := hzero φ hφ
    rwa [← hβ, VectorMeasure.integral_toSignedMeasure] at h
  let E := {x : X | k < ut (x : Fin n → ℝ)}
  have hE : β.totalVariation E = 0 := by
    let K := CompactExhaustion.choice X
    have hK (j : ℕ) : β.totalVariation (E ∩ K j) = 0 := by
      have ht (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ)
          (hφpos : ∀ x : X, 0 ≤ φ x) (hφone : ∀ x ∈ K j, φ (x : Fin n → ℝ) = 1) :
          β.totalVariation (E ∩ K j) = 0 := by
        apply measure_mono_null _ (ae_iff.1 (hcap φ hφ hφpos))
        rintro x ⟨hx, hxK⟩
        change φ x * J (ut x) ≠ 0
        rw [hφone x hxK, one_mul]
        exact (hJpos _ hx).ne'
      cases P with
      | dirichlet =>
        let C := (Subtype.val : X → (Fin n → ℝ)) '' K j
        obtain ⟨φ, hφ, hφc, hφs, hφb, U, _, hCU, _, hφ1⟩ :=
          exists_smooth_cutoff_eq_one Ω.isOpen ((K.isCompact j).image continuous_subtype_val)
            (show C ⊆ (Ω : Set (Fin n → ℝ)) from by rintro x ⟨y, _, rfl⟩; exact y.2)
        exact ht φ ⟨hφ, hφc, hφs⟩ (fun x => (hφb x).1)
          (fun x hx => hφ1 _ (hCU ⟨x, hx, rfl⟩))
      | neumann =>
        exact ht (fun _ => 1)
          (show ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (1 : ℝ)) from contDiff_const)
          (fun _ => zero_le_one) (fun _ _ => rfl)
    rw [show E = ⋃ j, E ∩ K j from by rw [← Set.inter_iUnion, K.iUnion_eq, Set.inter_univ]]
    exact measure_iUnion_null hK
  rw [show β.totalVariation {x | ut (x : Fin n → ℝ) ≠ k} =
      m.totalVariation ({x | ut (x : Fin n → ℝ) ≠ k} ∩ B) from by
    rw [show β = m.restrict B from rfl, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.variation_restrict hBm, Measure.restrict_apply, ←
          SignedMeasure.totalVariation_eq_variation]
    exact ((hut.comp measurable_subtype_coe) (measurableSet_singleton k)).compl]
  have hBE : {x : X | ut (x : Fin n → ℝ) ≠ k} ∩ B = E := by
    ext x
    change (ut (x : Fin n → ℝ) ≠ k ∧ k ≤ ut (x : Fin n → ℝ)) ↔ k < ut (x : Fin n → ℝ)
    exact ⟨fun ⟨hne, hle⟩ => lt_of_le_of_ne hle hne.symm, fun h => ⟨h.ne', h.le⟩⟩
  rw [hBE]
  have hEm : MeasurableSet E := (hut.comp measurable_subtype_coe) measurableSet_Ioi
  have hEB : E ⊆ B := by
    intro x hx
    exact (show k < ut (x : Fin n → ℝ) from hx).le
  rwa [show β = m.restrict B from rfl, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.variation_restrict hBm, Measure.restrict_apply hEm,
    Set.inter_eq_left.2 hEB, ← SignedMeasure.totalVariation_eq_variation] at hE


private theorem positiveSource {n : ℕ} (P : Problem)
 (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(P.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k))
    (ut : (Fin n → ℝ) → ℝ) (hut : Measurable ut)
    (hrep : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (k : ℝ) (hk : 0 < k) :
    (∀ E : Set ↥(P.carrier Ω), MeasurableSet E →
      0 ≤ (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)} E) ∧
    SignedMeasure.totalVariation ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)})
      {x | ut (x : Fin n → ℝ) ≠ k} = 0 := by
  classical
  let dx := volume.restrict (Ω : Set (Fin n → ℝ))
  let X := ↥(P.carrier Ω)
  have : IsFiniteMeasure dx := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₁ : 1 ≤ p := Fact.out
  have hS := cutoffCarrierMeasurable P Ω
  have := locallyCompactSpace_problemCarrier P Ω
  let B := {x : X | k ≤ ut (x : Fin n → ℝ)}
  have hBm : MeasurableSet B := (hut.comp measurable_subtype_coe) measurableSet_Ici
  let β : SignedMeasure X := (m k).restrict B
  have hEq := (eq_T_eq P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
    u _hu M₀ _hT).2.1 m _hm
  have hdiff := (hEq k hk).2.2.2.2.1
  have hC := (eq_a0.calculus Ω p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0).1
  obtain ⟨wk, hwk, hTest⟩ := _hT k hk
  let w : SobolevSpace Ω p := wk
  let A := fun x => a x (WithLp.ofLp (w.grad x))
  have hA0 : ∀ᵐ x ∂dx, k ≤ |u x| → A x = 0 := by
    have hc := grad_zero_on_null_preimage hp₁ (memSobolevLoc_of_sobolevSpace hp₁ w)
      (Z := {k, -k}) (by
        rw [show ({k, -k} : Set ℝ) = {k} ∪ {-k} from rfl, measure_union_null
          (measure_singleton k) (measure_singleton (-k))])
    filter_upwards [hwk, hc, _ha0] with x hx hzero hcenter hux
    have hcl : trunc k hk (u x) ∈ ({k, -k} : Set ℝ) := by
      rcases le_abs.1 hux with h | h
      · have : trunc k hk (u x) = k := by
          unfold trunc
          rw [min_eq_right h, max_eq_right (by linarith : -k ≤ k)]
        simp [this]
      · have : trunc k hk (u x) = -k := by
          unfold trunc
          rw [min_eq_left (by linarith : u x ≤ k), max_eq_left (by linarith : u x ≤ -k)]
        simp [this]
    change a x (WithLp.ofLp (w.grad x)) = 0
    have hg : WithLp.ofLp (w.grad x) = 0 := hzero (hx ▸ hcl)
    rw [hg, hcenter]
  have hPos : ∀ E : Set X, MeasurableSet E → 0 ≤ β E := by
    apply sourceSmoothPos P Ω hΩb β
    intro φ hφ hφp
    obtain ⟨hφc, C, hφC⟩ := sourceSmoothBound P Ω hΩb hφ
    have hvol : ∀ᵐ x ∂dx, 0 ≤ φ x := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact hφp ⟨x, by cases P <;> first | exact hx | exact subset_closure hx⟩
    let ε := fun j : ℕ => k / ((j : ℝ) + 2)
    let κ := fun j => k - ε j
    have hε (j : ℕ) : 0 < ε j := div_pos hk (by positivity)
    have hεκ (j : ℕ) : 0 < κ j := by
      dsimp [κ, ε]
      have h := (div_lt_iff₀ (show 0 < (j : ℝ) + 2 by positivity)).2
        (show k < k * ((j : ℝ) + 2) by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
    have hκε (j : ℕ) : κ j + ε j = k := by dsimp [κ]; ring
    let F := fun j => ramp (κ j) (ε j) (hε j)
    have hF (j : ℕ) : ∃ K : NNReal, LipschitzWith K (F j) := positiveRamp_lip _ _ _
    have hFB (j : ℕ) (t : ℝ) : |F j t| ≤ 1 :=
      abs_le.2 ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (positiveRamp_bound _ _ (hε j) t).1,
        (positiveRamp_bound _ _ (hε j) t).2⟩
    let Q := fun x => dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1))
    have hQ : Integrable Q dx := (hTest φ hφ).1
    have hI (j : ℕ) :
        (∫ x, F j (w.value x) * Q x ∂dx) ≤ ∫ᵛ x : X, φ x * F j (ut x) ∂<•(m k) := by
      obtain ⟨K, hFj⟩ := hF j
      obtain ⟨z, f, hzB, hzf, hq, _, hzg⟩ :=
        cutoff_product P Ω hΩb _hΩc hΩL hp hpn w (hrep k hk w hwk) hFj (hFB j) hφ
      have hq' : QuasiEverywhereOn p (P.carrier Ω) (fun x => f x = φ x * F j (ut x)) := by
        have hclip := positiveRamp_clip k (ε j) hk (hε j) (κ j) (by linarith [hεκ j]) (hκε j).le
        simpa only [F, hclip] using hq
      obtain ⟨hiz, _, hzi⟩ := (hEq k hk).2.2.2.2.2 w hwk z hzB f hzf
      rw [← cutoff_qe_signed (by linarith) hS _ hdiff hq', ← hzi]
      refine integral_mono_ae (hQ.norm.mono' ?_ ?_) hiz ?_
      · exact (hFj.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _)).mul hQ.aestronglyMeasurable
      · exact Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (hFB j _)
      · filter_upwards [hzg, hvol, hC] with x hx hφx hcx
        simp only [hx, dot_add_right, dot_smul]
        have hnon : 0 ≤ dot (A x) (WithLp.ofLp (w.grad x)) :=
          (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hcx _)
        have hd : 0 ≤ deriv (F j) (w.value x) := (positiveRamp_mono _ _ (hε j)).deriv_nonneg
        change F j (w.value x) * Q x ≤
          φ x * (deriv (F j) (w.value x) * dot (A x) (WithLp.ofLp (w.grad x))) + F j (w.value x)
              * Q x
        linarith [mul_nonneg hφx (mul_nonneg hd hnon)]
    have hkappa : Tendsto κ atTop (𝓝 k) := by
      have htop : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have hInv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp htop
      have hMul := (tendsto_const_nhds (x := k) (f := atTop)).mul hInv
      rw [mul_zero] at hMul
      have hεLim : Tendsto ε atTop (𝓝 0) := by
        simpa only [ε, div_eq_mul_inv] using hMul
      have hSub := (tendsto_const_nhds (x := k) (f := atTop)).sub hεLim
      rw [sub_zero] at hSub
      exact hSub
    have hleft : Tendsto (fun j => ∫ x, F j (w.value x) * Q x ∂dx) atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence (μ := dx)
        (F := fun j x => F j (w.value x) * Q x) (f := fun _ => (0 : ℝ))
        (fun x => ‖Q x‖) ?_ hQ.norm ?_ ?_
      · simpa only [integral_zero] using hlim
      · intro j
        obtain ⟨_, hFj⟩ := hF j
        exact (hFj.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _)).mul hQ.aestronglyMeasurable
      · intro j
        exact Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (hFB j _)
      · filter_upwards [hwk, hA0] with x hx hA
        apply tendsto_const_nhds.congr'
        by_cases h : |u x| < k
        · have hv : w.value x < k := by
            rw [hx, T6_trunc_eq_self k hk h.le]
            exact (le_abs_self _).trans_lt h
          filter_upwards [hkappa.eventually (Ioi_mem_nhds hv)] with j hj
          rw [show F j (w.value x) = 0 from (ramp_spec _ _ (hε j)).1 _ (le_of_lt hj), zero_mul]
        · exact Eventually.of_forall fun j => by simp [Q, hA (le_of_not_gt h), dot]
    have hright : Tendsto (fun j => ∫ᵛ x : X, φ x * F j (ut x) ∂<•(m k)) atTop
        (𝓝 (∫ᵛ x : X, φ x ∂<•β)) := by
      have : IsFiniteMeasure (m k).variation := by
        rw [← SignedMeasure.totalVariation_eq_variation]
        infer_instance
      change Tendsto _ _ (𝓝 (∫ᵛ x : X, φ x ∂<•(m k).restrict B))
      rw [← VectorMeasure.integral_indicator hBm]
      refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C) ?_
        (integrable_const _) ?_ ?_
      · intro j
        obtain ⟨_, hFj⟩ := hF j
        exact ((hφc.measurable.comp measurable_subtype_coe).mul
          (hFj.continuous.measurable.comp (hut.comp measurable_subtype_coe))).aestronglyMeasurable
      · intro j
        exact Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs (F j (ut x))]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hFB j _)).trans (hφC x)
      · exact Eventually.of_forall fun x => by
          apply tendsto_const_nhds.congr'
          by_cases h : x ∈ B
          · exact Eventually.of_forall fun j => by
              change B.indicator (fun x : X => φ x) x = φ x * F j (ut x)
              rw [Set.indicator_of_mem h, show F j (ut x) = 1 from
                (ramp_spec _ _ (hε j)).2.1 _ ((hκε j).trans_le h), mul_one]
          · have hx : ut (x : Fin n → ℝ) < k := lt_of_not_ge h
            filter_upwards [hkappa.eventually (Ioi_mem_nhds hx)] with j hj
            change B.indicator (fun x : X => φ x) x = φ x * F j (ut x)
            rw [Set.indicator_of_notMem h,
              show F j (ut x) = 0 from (ramp_spec _ _ (hε j)).1 _ (le_of_lt hj), mul_zero]
    exact le_of_tendsto_of_tendsto' hleft hright hI
  refine ⟨hPos, ?_⟩
  let J := fun t => ramp k 1 zero_lt_one t
  have hJ0 (t : ℝ) (ht : t ≤ k) : J t = 0 := (ramp_spec k 1 zero_lt_one).1 t ht
  have hJnon (t : ℝ) : 0 ≤ J t := (positiveRamp_bound k 1 zero_lt_one t).1
  have hJb (t : ℝ) : |J t| ≤ 1 := by
    rw [abs_of_nonneg (hJnon t)]
    exact (positiveRamp_bound k 1 zero_lt_one t).2
  have hzero (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
      ∫ᵛ x : X, φ x * J (ut x) ∂<•β = 0 := by
    obtain ⟨w', hw', _⟩ := _hT (k + 1) (by linarith)
    obtain ⟨K, hJlip⟩ : ∃ K : NNReal, LipschitzWith K J := positiveRamp_lip k 1 zero_lt_one
    obtain ⟨z, f, hzB, hzf, hq, hzv, _⟩ :=
      cutoff_product P Ω hΩb _hΩc hΩL hp hpn (w' : SobolevSpace Ω p)
        (hrep (k + 1) (by linarith) _ hw') hJlip hJb hφ
    have hclip (t : ℝ) : J (trunc (k + 1) (by linarith) t) = J t :=
      positiveRamp_clip (k + 1) 1 (by linarith) zero_lt_one k (by linarith) le_rfl t
    have hq' : QuasiEverywhereOn p (P.carrier Ω) (fun x => f x = φ x * J (ut x)) := by
      simpa only [hclip] using hq
    have hEqk := (hEq k hk).2.2.2.2.2 w hwk z hzB f hzf
    have hzero' : ∀ᵐ x ∂dx, |u x| < k → (z : SobolevSpace Ω p).value x = 0 := by
      filter_upwards [hzv, hw'] with x hx hx' hux
      rw [hx, hx', hclip, hJ0 _ ((le_abs_self _).trans hux.le), mul_zero]
    have hgrad0 := grad_zero_on_null_preimage hp₁
      (memSobolevLoc_of_sobolevSpace hp₁ (z : SobolevSpace Ω p)) (Z := {0}) (measure_singleton _)
    change ∫ᵛ x : X, φ x * J (ut x) ∂<•(m k).restrict B = 0
    rw [← VectorMeasure.integral_indicator hBm]
    have heq : B.indicator (fun x : X => φ x * J (ut x)) = fun x : X => φ x * J (ut x) := by
      funext x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hJ0 _ (le_of_not_ge hx), mul_zero]
    rw [heq, ← cutoff_qe_signed (by linarith) hS _ hdiff hq', ← hEqk.2.2]
    apply integral_eq_zero_of_ae
    filter_upwards [hA0, hzero', hgrad0] with x ha hz hg
    by_cases h : |u x| < k
    · have hz' : WithLp.ofLp ((z : SobolevSpace Ω p).grad x) = 0 :=
        hg (Set.mem_singleton_iff.2 (hz h))
      simp only [hz', dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    · change dot (A x) _ = 0
      simp only [ha (le_of_not_gt h), dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  exact positive_source_level_support P Ω hΩb (m k) hut k hPos hzero

/-- `lem:trunc#source-support`: positivity, diffuseness, exact-level support, and both
decompositions. -/
theorem lem_trunc.source_support {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(P.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k))
    (mstar : SignedMeasure ↥(P.carrier Ω))
    (ut : (Fin n → ℝ) → ℝ) (hut : Measurable ut)
    (hrep : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (hstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k}) :
          (∀ k : ℝ, 0 < k →
            -- `β_k^± ≥ 0`
            (∀ E : Set ↥(P.carrier Ω), MeasurableSet E →
              0 ≤ (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)} E ∧
              0 ≤ (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}) E) ∧
            -- `β_k^±` do not charge polar sets
            (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
              SignedMeasure.totalVariation
                ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}) E = 0 ∧
              SignedMeasure.totalVariation
                (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}) E = 0) ∧
            -- `β_k^+` is carried by `{ū̃ = k}`, `β_k^-` by `{ū̃ = -k}`
            SignedMeasure.totalVariation ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)})
                {x | ut (x : Fin n → ℝ) ≠ k} = 0 ∧
            SignedMeasure.totalVariation (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k})
                {x | ut (x : Fin n → ℝ) ≠ -k} = 0 ∧
            -- (eq:mk-dec)
            m k = mstar.restrict {x | |ut (x : Fin n → ℝ)| < k} +
                (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)} -
                (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}) ∧
            (m k).totalVariation Set.univ =
              mstar.totalVariation {x | |ut (x : Fin n → ℝ)| < k} +
                SignedMeasure.totalVariation
                  ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}) Set.univ +
                SignedMeasure.totalVariation
                  (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}) Set.univ) := by
  classical
  intro k hk
  let X := ↥(P.carrier Ω)
  let A := {x : X | |ut x| < k}
  let B := {x : X | k ≤ ut x}
  let C := {x : X | ut x ≤ -k}
  let mₖ := m k
  have hm : Measurable (fun x : X => ut (x : Fin n → ℝ)) := hut.comp measurable_subtype_coe
  have hA : MeasurableSet A := (continuous_abs.measurable.comp hm) measurableSet_Iio
  have hB : MeasurableSet B := hm measurableSet_Ici
  have hC : MeasurableSet C := hm measurableSet_Iic
  have hEq := (eq_T_eq P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
    u _hu M₀ _hT).2.1 m _hm
  have hdiff (E : Set X) (hE : MeasurableSet E) (hpol : IsPolar p (Subtype.val '' E))
      (D : Set X) (hD : MeasurableSet D) :
      SignedMeasure.totalVariation (mₖ.restrict D) E = 0 := by
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict hD,
      Measure.restrict_apply hE, ← SignedMeasure.totalVariation_eq_variation]
    exact (hEq k hk).2.2.2.2.1 _ (hE.inter hD)
      (isPolar_mono (Set.image_mono Set.inter_subset_left) hpol)
  obtain ⟨hpos, hposS⟩ := positiveSource P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a
    _ha _hgrowth _ha0 u _hu M₀ _hT m _hm ut hut hrep k hk
  obtain ⟨ha', hg', hz', ⟨hu', hT'⟩, hm', _, hrefl⟩ :=
    lem_trunc.reflection P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
      u _hu M₀ _hT m _hm
  obtain ⟨hnegRep, hswap⟩ := hrefl ut hut hrep
  obtain ⟨hneg, hnegS⟩ := positiveSource P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ (conjugateField a)
    ha' hg' hz' (fun x => -u x) hu' M₀ hT' (fun j => -(m j)) hm' (fun x => -ut x)
    hut.neg hnegRep k hk
  have hswap' : (-(m k)).restrict {x | k ≤ -ut (x : Fin n → ℝ)} = -(mₖ.restrict C) :=
    (hswap mstar hstar k hk).2.1
  have hnegS' : SignedMeasure.totalVariation (-(mₖ.restrict C))
      {x | ut (x : Fin n → ℝ) ≠ -k} = 0 := by
    rw [hswap'] at hnegS
    convert hnegS using 2
    ext x
    change ut (x : Fin n → ℝ) ≠ -k ↔ -ut (x : Fin n → ℝ) ≠ k
    constructor <;> intro he h <;> apply he <;> linarith
  have hBC : Disjoint B C := by
    refine Set.disjoint_left.2 fun x hx hy => ?_
    change k ≤ ut x at hx
    change ut x ≤ -k at hy
    linarith
  have hABC : Aᶜ = B ∪ C := by
    ext x
    change ¬ |ut x| < k ↔ k ≤ ut x ∨ ut x ≤ -k
    rw [not_lt, le_abs]
    exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith)
  refine ⟨fun E hE => ⟨hpos E hE, ?_⟩, fun E hE hpol => ⟨hdiff E hE hpol B hB, ?_⟩,
    hposS, hnegS', ?_, ?_⟩
  · rw [← hswap']
    exact hneg E hE
  · rw [SignedMeasure.totalVariation_neg]
    exact hdiff E hE hpol C hC
  · have he := VectorMeasure.restrict_add_restrict_compl (v := mₖ) hA
    rw [hABC, VectorMeasure.restrict_union hBC hB hC, hstar k hk] at he
    simpa only [sub_neg_eq_add, add_assoc] using he.symm
  · have hpart : mₖ.totalVariation A + mₖ.totalVariation (B ∪ C) =
        mₖ.totalVariation Set.univ := by
      rw [← hABC, measure_add_measure_compl hA]
    have hvar (s : SignedMeasure X) (D : Set X) (hD : MeasurableSet D) :
        SignedMeasure.totalVariation (s.restrict D) Set.univ = s.totalVariation D := by
      rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict hD,
        Measure.restrict_apply_univ, ← SignedMeasure.totalVariation_eq_variation]
    rw [SignedMeasure.totalVariation_neg, hvar _ _ hB, hvar _ _ hC]
    have hr : mₖ.totalVariation A = mstar.totalVariation A := by
      rw [← hvar mₖ A hA, hstar k hk, hvar mstar A hA]
    rw [measure_union hBC hC, hr] at hpart
    simpa only [add_assoc] using hpart.symm

end PLaplace.Paper

end
