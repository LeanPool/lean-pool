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
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.SignedRiesz
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Trunc: Sublevel Gluing -/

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

private theorem truncSmoothIntegralExt {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (m m' : SignedMeasure ↥(P.carrier Ω))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•m) = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•m') : m = m' := by
  have := locallyCompactSpace_problemCarrier P Ω
  obtain ⟨L, hL⟩ := Radon.c0Action_bijective.1 m
  obtain ⟨L', hL'⟩ := Radon.c0Action_bijective.1 m'
  have heq : ∀ f ∈ smoothTestSubmodule P Ω hb, L f = L' f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨φ, hφ, hφf⟩ := hf
      rw [hL, hL']
      simp_rw [hφf]
      exact h φ hφ
    | zero => simp
    | add f g _ _ hf hg => simp only [map_add, hf, hg]
    | smul c f _ hf => simp only [map_smul, hf]
  have hclosed : IsClosed {g : C₀(P.carrier Ω, ℝ) | L g = L' g} :=
    isClosed_eq L.continuous L'.continuous
  apply Radon.R3_ext
  intro g
  rw [← hL, ← hL']
  exact hclosed.closure_subset_iff.2 heq (dense_smooth_testSpace P Ω hb g)

private noncomputable def truncOpenCutoff (k : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  min 1 (((j : ℝ) + 1) * max (k - |t|) 0)

private theorem truncOpenCutoff_lipschitz (k : ℝ) (j : ℕ) :
    ∃ K : NNReal, LipschitzWith K (truncOpenCutoff k j) := by
  let b := ((j : ℝ) + 1)
  have ha : LipschitzWith 1 (fun t : ℝ => |t|) := by
    apply lipschitzWith_iff_dist_le_mul.2
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_abs_sub_abs_le _ _
  have hf : LipschitzWith 1 (fun t : ℝ => k - |t|) :=
    (LipschitzWith.const k).sub ha |>.weaken (by simp)
  let K : NNReal := ⟨b, by dsimp [b]; positivity⟩
  have hg : LipschitzWith K (fun t : ℝ => b * t) := by
    apply lipschitzWith_iff_dist_le_mul.2
    intro x y
    simp only [Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by dsimp [b]; positivity : 0 ≤ b)]
    rfl
  exact ⟨_, (hg.comp (hf.max_const 0)).const_min 1⟩

private theorem truncOpenCutoff_bounds (k : ℝ) (j : ℕ) (t : ℝ) :
    0 ≤ truncOpenCutoff k j t ∧ truncOpenCutoff k j t ≤ 1 := by
  unfold truncOpenCutoff
  exact ⟨le_min zero_le_one (mul_nonneg (by positivity) (le_max_right _ _)), min_le_left _ _⟩

private theorem truncOpenCutoff_zero {k t : ℝ} (h : k ≤ |t|) (j : ℕ) :
    truncOpenCutoff k j t = 0 := by
  simp [truncOpenCutoff, max_eq_right (sub_nonpos.2 h)]

private theorem truncOpenCutoff_clip {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (hkl : k ≤ l)
    (j : ℕ) (t : ℝ) : truncOpenCutoff k j (trunc l hl t) = truncOpenCutoff k j t := by
  by_cases ht : |t| < k
  · rw [T6_trunc_eq_self l hl (ht.le.trans hkl)]
  · rw [truncOpenCutoff_zero (not_lt.1 ht), truncOpenCutoff_zero _ j]
    exact not_lt.1 (fun hc => ht ((DMOP.DP1_abs_trunc_lt_iff hk hl hkl t).1 hc))

private theorem truncOpenCutoff_integral {X : Type*} [MeasurableSpace X] (m : SignedMeasure X)
    {v φ : X → ℝ} (hv : Measurable v) (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C)
    (k : ℝ) :
    Tendsto (fun j : ℕ => ∫ᵛ x, φ x * truncOpenCutoff k j (v x) ∂<•m) atTop
      (𝓝 (∫ᵛ x, φ x ∂<•(m.restrict {x | |v x| < k}))) := by
  have : IsFiniteMeasure m.variation := by rw [← m.totalVariation_eq_variation]; infer_instance
  have hS : MeasurableSet {x | |v x| < k} :=
    (continuous_abs.measurable.comp hv) measurableSet_Iio
  rw [← VectorMeasure.integral_indicator hS]
  refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C) ?_
    (integrable_const _) ?_ ?_
  · intro j
    obtain ⟨_, hlip⟩ := truncOpenCutoff_lipschitz k j
    exact (hφ.mul (hlip.continuous.measurable.comp hv)).aestronglyMeasurable
  · exact fun j => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_of_nonneg (truncOpenCutoff_bounds k j (v x)).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (truncOpenCutoff_bounds k j (v x)).2).trans
          (hC x)
  · exact Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      by_cases hx : |v x| < k
      · have hkx : 0 < k - |v x| := sub_pos.2 hx
        have hN : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        filter_upwards [hN.eventually (eventually_ge_atTop (1 / (k - |v x|)))] with j hj
        have h1 : 1 ≤ ((j : ℝ) + 1) * max (k - |v x|) 0 := by
          rw [max_eq_left hkx.le]
          exact (div_le_iff₀ hkx).1 hj
        rw [Set.indicator_of_mem (show x ∈ {y | |v y| < k} from hx),
          truncOpenCutoff, min_eq_left h1, mul_one]
      · exact Eventually.of_forall fun j => by
          change {y | |v y| < k}.indicator φ x = φ x * truncOpenCutoff k j (v x)
          rw [Set.indicator_of_notMem (show x ∉ {y | |v y| < k} from hx),
            truncOpenCutoff_zero (not_lt.1 hx) j, mul_zero]

private theorem truncRestrictEqAE {X : Type*} [MeasurableSpace X] (s : SignedMeasure X)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (heq : A =ᵐ[s.totalVariation] B) :
    s.restrict A = s.restrict B := by
  ext E hE
  rw [VectorMeasure.restrict_apply _ hA hE, VectorMeasure.restrict_apply _ hB hE]
  have hEAB : E ∩ A =ᵐ[s.totalVariation] E ∩ B := by
    filter_upwards [heq] with x hx
    exact congrArg (fun z : Prop => x ∈ E ∧ z) hx
  have hI {T : Set X} (hT : MeasurableSet T) :
      (∫ᵛ x, T.indicator (fun _ : X => (1 : ℝ)) x ∂<•s) = s T := by
    rw [VectorMeasure.integral_indicator hT, M5_integral_one,
      VectorMeasure.restrict_apply _ hT MeasurableSet.univ, Set.univ_inter]
  rw [← hI (hE.inter hA), ← hI (hE.inter hB)]
  apply VectorMeasure.integral_congr_ae
  rw [← SignedMeasure.totalVariation_eq_variation]
  filter_upwards [hEAB] with x hx
  by_cases h : x ∈ E ∩ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hx ▸ h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (hx ▸ h)]

/-- `lem:trunc#sublevel-gluing`: a single diffuse signed measure with all the open-sublevel
restrictions. -/
theorem lem_trunc.sublevel_gluing {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    (ut₀ : (Fin n → ℝ) → ℝ) (hut₀ : Measurable ut₀)
    (hrep₀ : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut₀ x))) :
      ∃ mstar : SignedMeasure ↥(P.carrier Ω),
        mstar.totalVariation Set.univ ≤ ENNReal.ofReal M₀ ∧
        (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
          mstar.totalVariation E = 0) ∧
        (∀ ut : (Fin n → ℝ) → ℝ, Measurable ut →
          (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
            w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
            IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
          ∀ k : ℝ, 0 < k →
            (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
              mstar.restrict {x | |ut (x : Fin n → ℝ)| < k}) := by
  classical
  let dx := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure dx := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₁ : 1 ≤ p := Fact.out
  have hS := cutoffCarrierMeasurable P Ω
  have := locallyCompactSpace_problemCarrier P Ω
  let X := ↥(P.carrier Ω)
  let A := fun k : ℝ => {x : X | |ut₀ x| < k}
  have hAm (k : ℝ) : MeasurableSet (A k) :=
    ((continuous_abs.measurable.comp hut₀).comp measurable_subtype_coe) measurableSet_Iio
  have hAmn : Monotone A := fun _ _ hkl _ hx => lt_of_lt_of_le hx hkl
  have hEq := (eq_T_eq P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
    u _hu M₀ _hT).2.1 m _hm
  have hdiff (k : ℝ) (hk : 0 < k) :
      ∀ E : Set X, MeasurableSet E → IsPolar p (Subtype.val '' E) → (m k).totalVariation E = 0 :=
    (hEq k hk).2.2.2.2.1
  have hpair (k l : ℝ) (hk : 0 < k) (hkl : k < l) : (m k).restrict (A k) = (m l).restrict (A k)
      := by
    have hl := hk.trans hkl
    obtain ⟨w, hw, _⟩ := _hT k hk
    obtain ⟨v, hv, _⟩ := _hT l hl
    let wk : SobolevSpace Ω p := w
    let wl : SobolevSpace Ω p := v
    have hgg : ∀ᵐ x ∂dx, |u x| < k → wk.grad x = wl.grad x := by
      obtain ⟨v', hv', _⟩ := exists_truncation k hk wl
      have hvv : v'.value =ᵐ[dx] wk.value := by
        filter_upwards [hv'.1, hw, hv] with x hvx hwx hvl
        rw [hvx, hwx, hvl]
        by_cases ht : |u x| ≤ l
        · rw [T6_trunc_eq_self l hl ht]
        · unfold trunc
          have hlt : l < |u x| := lt_of_not_ge ht
          rcases lt_abs.1 hlt with ht | ht
          · rw [min_eq_right ht.le, max_eq_right (by linarith : -l ≤ l), min_eq_right hkl.le,
              min_eq_right (by linarith : k ≤ u x)]
          · rw [min_eq_left (by linarith : u x ≤ l), max_eq_left (by linarith : u x ≤ -l),
              min_eq_left (by linarith : -l ≤ k), max_eq_left (by linarith : -l ≤ -k),
              min_eq_left (by linarith : u x ≤ k), max_eq_left (by linarith : u x ≤ -k)]
      filter_upwards [sobolev_grad_ae_eq hvv, hv'.2, hv] with x hx hx' hxl hux
      rw [← hx, hx', hxl, T6_trunc_eq_self l hl (hux.le.trans hkl.le), ite_eq_left hux]
    apply truncSmoothIntegralExt P Ω hΩb
    intro φ hφ
    have hφs : ContDiff ℝ ∞ φ := by cases P <;> first | exact hφ.1 | exact hφ
    obtain ⟨C, hC⟩ := (hΩb.isCompact_closure.image hφs.continuous.norm).bddAbove
    have hC' (x : X) : ‖φ (x : Fin n → ℝ)‖ ≤ C := by
      apply hC
      refine ⟨x, ?_, rfl⟩
      cases P
      · exact subset_closure x.2
      · exact x.2
    have he (j : ℕ) :
        (∫ᵛ x : X, φ x * truncOpenCutoff k j (ut₀ x) ∂<•(m k)) =
          ∫ᵛ x : X, φ x * truncOpenCutoff k j (ut₀ x) ∂<•(m l) := by
      obtain ⟨K, hF⟩ := truncOpenCutoff_lipschitz k j
      obtain ⟨z, f, hzB, hzf, hq, hzv, _⟩ :=
        cutoff_product P Ω hΩb _hΩc hΩL hp hpn wl (hrep₀ l hl wl hv) (K := K) hF
          (fun t => abs_le.2 ⟨by linarith [(truncOpenCutoff_bounds k j t).1],
            (truncOpenCutoff_bounds k j t).2⟩) hφ
      have hq' : QuasiEverywhereOn p (P.carrier Ω)
          (fun x => f x = φ x * truncOpenCutoff k j (ut₀ x)) := by
        simpa only [truncOpenCutoff_clip hk hl hkl.le] using hq
      have hkint := (hEq k hk).2.2.2.2.2 wk hw z hzB f hzf
      have hlint := (hEq l hl).2.2.2.2.2 wl hv z hzB f hzf
      have hzero : ∀ᵐ x ∂dx, k ≤ |u x| → (z : SobolevSpace Ω p).value x = 0 := by
        filter_upwards [hzv, hv] with x hx hvx hux
        rw [hx, hvx, truncOpenCutoff_clip hk hl hkl.le, truncOpenCutoff_zero hux, mul_zero]
      have hzeroG := grad_zero_on_null_preimage hp₁
        (memSobolevLoc_of_sobolevSpace hp₁ (z : SobolevSpace Ω p))
        (Z := {0}) (by simp)
      rw [← cutoff_qe_signed (by linarith) hS _ (hdiff k hk) hq',
        ← cutoff_qe_signed (by linarith) hS _ (hdiff l hl) hq', ← hkint.2.2, ← hlint.2.2]
      apply integral_congr_ae
      filter_upwards [hgg, hzero, hzeroG] with x hgx hzv' hzg'
      by_cases hx : |u x| < k
      · rw [hgx hx]
      · have hz' : WithLp.ofLp ((z : SobolevSpace Ω p).grad x) = 0 :=
          hzg' (Set.mem_singleton_iff.2 (hzv' (le_of_not_gt hx)))
        simp only [hz', dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hT (s : SignedMeasure X) := truncOpenCutoff_integral s
      (hut₀.comp measurable_subtype_coe) (hφs.continuous.measurable.comp measurable_subtype_coe)
          hC' k
    exact tendsto_nhds_unique (hT (m k)) ((hT (m l)).congr (fun j => (he j).symm))
  let level := fun j : ℕ => (j : ℝ) + 1
  have hpos (j : ℕ) : 0 < level j := by dsimp [level]; positivity
  have hmono : Monotone level := fun _ _ h => by dsimp [level]; exact add_le_add_left
      (Nat.cast_le.2 h) _
  let M := max M₀ 0
  let r : ℕ → SignedMeasure X := fun j => (m (level j)).restrict (A (level j))
  have hr (i j : ℕ) (hij : i ≤ j) :
      (r j).restrict (A (level i)) = r i := by
    rcases lt_or_eq_of_le hij with h | rfl
    · rw [show r j = (m (level j)).restrict (A (level j)) from rfl,
        VectorMeasure.restrict_restrict _ (hAm _) (hAm _),
        Set.inter_eq_left.2 (hAmn (hmono hij))]
      exact (hpair (level i) (level j) (hpos i) (by dsimp [level]; exact_mod_cast
          Nat.add_lt_add_right h 1)).symm
    · rw [show r i = (m (level i)).restrict (A (level i)) from rfl,
        VectorMeasure.restrict_restrict _ (hAm _) (hAm _), Set.inter_self]
  have hvar (s : SignedMeasure X) (k : ℝ) :
      SignedMeasure.totalVariation (s.restrict (A k)) = s.totalVariation.restrict (A k) := by
    simp only [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict (hAm k)]
  let b := fun j => (r j).totalVariation.real Set.univ
  have hb (j : ℕ) : b j ≤ M := by
    have h := (hEq (level j) (hpos j)).1
    dsimp [b, r, M]
    rw [hvar, measureReal_def, Measure.restrict_apply_univ]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono (Set.subset_univ _)).trans
        h)).trans_eq
      ENNReal.toReal_ofReal'
  have hbm : Monotone b := by
    intro i j hij
    change (r i).totalVariation.real Set.univ ≤ _
    rw [← hr i j hij, hvar, measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have hbLim := tendsto_atTop_ciSup hbm (show BddAbove (Set.range b) from ⟨M, by rintro _ ⟨j,
      rfl⟩; exact hb j⟩)
  choose L hL using (Radon.c0Action_bijective (X := X)).1
  have hLin (s s' : SignedMeasure X) : L (s - s') = L s - L s' := by
    ext f
    simp only [hL, _root_.sub_apply]
    apply VectorMeasure.integral_sub_vectorMeasure
    · exact Radon.R2_integrable_of_bound s f.continuous.measurable ‖f‖ (fun x => by
        rw [← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f)]
        exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x)
    · exact Radon.R2_integrable_of_bound s' f.continuous.measurable ‖f‖ (fun x => by
        rw [← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f)]
        exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x)
  have hnormDiff (i j : ℕ) (hij : i ≤ j) :
      ‖L (r j) - L (r i)‖ = b j - b i := by
    have hcompl : r j - r i = (r j).restrict (A (level i))ᶜ := by
      rw [← hr i j hij, sub_eq_iff_eq_add, add_comm, VectorMeasure.restrict_add_restrict_compl
          (hAm _)]
    have hrvar : (r i).totalVariation.real Set.univ = (r j).totalVariation.real (A (level i)) := by
      calc
        _ = (SignedMeasure.totalVariation ((r j).restrict (A (level i)))).real Set.univ :=
          congrArg (fun z : SignedMeasure X => z.totalVariation.real Set.univ) (hr i j hij).symm
        _ = _ := by rw [hvar, measureReal_def, Measure.restrict_apply_univ, measureReal_def]
    rw [← hLin, Radon.norm_c0Action _ _ (hL _)]
    rw [hcompl, SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict (hAm
        _).compl,
      measureReal_def, Measure.restrict_apply_univ, ← SignedMeasure.totalVariation_eq_variation]
    rw [measure_compl (hAm _) (measure_ne_top _ _), ENNReal.toReal_sub_of_le
      (measure_mono (Set.subset_univ _)) (measure_ne_top _ _)]
    change (r j).totalVariation.real Set.univ - (r j).totalVariation.real (A (level i)) = b j - b i
    rw [← hrvar]
  have hscalar (f : C₀(X, ℝ)) : CauchySeq (fun j => L (r j) f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ := ε / (‖f‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hbLim.cauchySeq δ hδ
    have bound (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (hij : i ≤ j) :
        dist (L (r j) f) (L (r i) f) < ε := by
      have hb₁ := hN j hj i hi
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hbm hij))] at hb₁
      rw [dist_eq_norm]
      change ‖(L (r j) - L (r i)) f‖ < ε
      refine ((L (r j) - L (r i)).le_opNorm f).trans_lt ?_
      rw [hnormDiff i j hij]
      apply (mul_le_mul_of_nonneg_right hb₁.le (norm_nonneg _)).trans_lt
      dsimp [δ]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)
    refine ⟨N, fun i hi j hj => ?_⟩
    rcases le_total i j with hij | hij
    · rw [dist_comm]
      exact bound i j hi hj hij
    · exact bound j i hj hi hij
  choose t ht using fun f => cauchySeq_tendsto_of_complete (hscalar f)
  let T : C₀(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := t
      map_add' := fun f g => tendsto_nhds_unique (ht (f + g))
        (by simpa only [map_add] using (ht f).add (ht g))
      map_smul' := fun c f => tendsto_nhds_unique (ht (c • f))
        (by simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using
          tendsto_const_nhds.mul (ht f)) }
  have hT (f : C₀(X, ℝ)) : ‖T f‖ ≤ M * ‖f‖ := by
    apply le_of_tendsto' (ht f).norm
    intro j
    refine ((L (r j)).le_opNorm f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Radon.norm_c0Action _ _ (hL _)]
    exact hb j
  let Lstar := T.mkContinuous M hT
  have hNormBound : ‖Lstar‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) hT
  obtain ⟨mstar, hmstar, _⟩ := Radon.c0Action_bijective.2 Lstar
  have hLL : L mstar = Lstar := by ext f; rw [hL, hmstar]
  have hSup (j : ℕ) : b j ≤ ⨆ i, b i := le_ciSup (show BddAbove (Set.range b) from
    ⟨M, by rintro _ ⟨i, rfl⟩; exact hb i⟩) j
  have hD (j : ℕ) : ‖L (r j) - L mstar‖ ≤ (⨆ i, b i) - b j := by
    rw [hLL]
    apply ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.2 (hSup j))
    intro f
    change ‖L (r j) f - t f‖ ≤ _
    have hl := (tendsto_const_nhds (x := L (r j) f) (f := atTop)).sub (ht f)
    apply le_of_tendsto hl.norm
    filter_upwards [eventually_ge_atTop j] with i hi
    change ‖L (r j) f - L (r i) f‖ ≤ _
    rw [← norm_neg (L (r j) f - L (r i) f), neg_sub]
    change ‖(L (r i) - L (r j)) f‖ ≤ _
    apply ((L (r i) - L (r j)).le_opNorm f).trans
    rw [hnormDiff j i hi]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hSup i) _) (norm_nonneg _)
  have hnormLim : Tendsto (fun j => ‖L (r j) - L mstar‖) atTop (𝓝 0) := by
    have hl := (tendsto_const_nhds (x := ⨆ i, b i) (f := atTop)).sub hbLim
    rw [sub_self] at hl
    exact squeeze_zero (fun _ => ContinuousLinearMap.opNorm_nonneg _) hD hl
  have happly (E : Set X) (hE : MeasurableSet E) : Tendsto (fun j => r j E) atTop (𝓝 (mstar E))
      := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hnormLim
    rw [dist_eq_norm, ← hLin, Radon.norm_c0Action _ _ (hL _)]
    have hh := VectorMeasure.eNorm_measure_le_variation (r j - mstar) E
    rw [← SignedMeasure.totalVariation_eq_variation] at hh
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (hh.trans (measure_mono (Set.subset_univ _)))
    rw [toReal_eNorm] at h
    exact h
  have hmsB : mstar.totalVariation Set.univ ≤ ENNReal.ofReal M₀ := by
    rw [← hLL, Radon.norm_c0Action _ _ (hL _), measureReal_def] at hNormBound
    rw [← ENNReal.ofReal_toReal (measure_ne_top mstar.totalVariation Set.univ)]
    refine (ENNReal.ofReal_le_ofReal hNormBound).trans_eq ?_
    simp [M]
  have hmsD (E : Set X) (hE : MeasurableSet E) (hpol : IsPolar p (Subtype.val '' E)) :
      mstar.totalVariation E = 0 := by
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_eq_zero hE]
    intro U hU hUm
    refine tendsto_nhds_unique (happly U hUm) ?_
    apply tendsto_const_nhds.congr
    intro j
    have hsubset : U ∩ A (level j) ⊆ E := Set.inter_subset_left.trans hU
    have hPi := hdiff (level j) (hpos j) E hE hpol
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_eq_zero hE] at hPi
    exact ((VectorMeasure.restrict_apply _ (hAm _) hUm).trans (hPi _ hsubset (hUm.inter (hAm
        _)))).symm
  have hRestrict (k : ℝ) (hk : 0 < k) : (m k).restrict (A k) = mstar.restrict (A k) := by
    ext E hE
    rw [VectorMeasure.restrict_apply _ (hAm _) hE, VectorMeasure.restrict_apply _ (hAm _) hE]
    refine tendsto_nhds_unique ?_ (happly _ (hE.inter (hAm _)))
    apply tendsto_const_nhds.congr'
    have htop : Tendsto level atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [htop.eventually (eventually_gt_atTop k)] with j hj
    have h := hpair k (level j) hk hj
    have he := congrFun (congrArg (fun σ : SignedMeasure X => ⇑σ) h) E
    rw [VectorMeasure.restrict_apply _ (hAm _) hE, VectorMeasure.restrict_apply _ (hAm _) hE] at he
    change _ = (m (level j)).restrict (A (level j)) (E ∩ A k)
    rw [VectorMeasure.restrict_eq_self _ (hAm _) (hE.inter (hAm _))
      (Set.inter_subset_right.trans (hAmn hj.le))]
    exact he
  refine ⟨mstar, hmsB, hmsD, ?_⟩
  intro ut hut hrep k hk
  let B := {x : X | |ut x| < k}
  have hBm : MeasurableSet B :=
    ((continuous_abs.measurable.comp hut).comp measurable_subtype_coe) measurableSet_Iio
  obtain ⟨w, hw, _⟩ := _hT k hk
  have hwt : MemLp (w : SobolevSpace Ω p).value ⊤ dx := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) k ?_
    filter_upwards [hw] with x hx
    rw [hx, Real.norm_eq_abs]
    exact abs_trunc_le_height k hk _
  obtain ⟨f, _, _, _, huniq⟩ :=
    lem_qc.borel_version p hp hpn P Ω hΩb _hΩc hΩL w hwt
  have hqe := cutoff_qe_trans (by linarith : 1 < p)
    (f := fun x => trunc k hk (ut₀ x)) (g := f) (h := fun x => trunc k hk (ut x)) ?_
    (huniq _ (hrep k hk _ hw))
  · have hae (s : SignedMeasure X) (hs : ∀ E : Set X, MeasurableSet E →
        IsPolar p (Subtype.val '' E) → s.totalVariation E = 0) :
        A k =ᵐ[s.totalVariation] B := by
      apply Capacity.ae_of_qe_of_diffuse (by linarith : 1 < p) (P.carrier Ω) hS hs
      refine isPolar_mono ?_ hqe
      rintro x ⟨y, hy, rfl⟩
      refine ⟨y.2, fun he => hy ?_⟩
      change (|ut₀ (y : Fin n → ℝ)| < k) = (|ut (y : Fin n → ℝ)| < k)
      rw [← DMOP.DP1_abs_trunc_lt_iff hk hk le_rfl (ut₀ y),
        ← DMOP.DP1_abs_trunc_lt_iff hk hk le_rfl (ut y), he]
    rw [← truncRestrictEqAE _ (hAm _) hBm (hae _ (hdiff k hk)),
      ← truncRestrictEqAE _ (hAm _) hBm (hae _ hmsD)]
    exact hRestrict k hk
  · have hq := huniq _ (hrep₀ k hk _ hw)
    unfold QuasiEverywhereOn at hq ⊢
    refine isPolar_mono ?_ hq
    rintro x ⟨hx, hne⟩
    exact ⟨hx, fun he => hne he.symm⟩

end PLaplace.Paper

end
