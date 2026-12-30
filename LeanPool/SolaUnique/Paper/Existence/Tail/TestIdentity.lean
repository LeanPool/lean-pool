/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Tail.Energy
public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Paper.Prelim.Ramps
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Qc.BorelVersion
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.ScalarComposition
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split
import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import Mathlib.Analysis.Calculus.Deriv.CompMul
import LeanPool.SolaUnique.Paper.Existence.Tail.TestIdentityCutoff

/-! # Tail: Test Identity -/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace PLaplace.Paper

section TailTestHelpers

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]
private theorem local_jet {r : ℝ} {hr : 1 ≤ r} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemSobolev Ω r hr u G) :
    MemSobolevLoc Ω r hr u G :=
  ⟨fun _ _ hV => hu.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    fun _ _ hV => hu.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    hu.2.2⟩
private theorem memSobolev_congr {r : ℝ} {hr : 1 ≤ r} {u v : (Fin n → ℝ) → ℝ}
    {G H : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemSobolev Ω r hr u G)
    (hv : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v)
    (hH : G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H) :
    MemSobolev Ω r hr v H :=
  ⟨hu.1.ae_eq hv, hu.2.1.ae_eq hH, hasWeakGradient_congr_ae hu.2.2 hv hH⟩
private theorem eq_of_value_ae {w v : SobolevSpace Ω p}
    (h : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value) : w = v :=
  Subtype.ext (WithLp.ofLp_injective _ (Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))))
private theorem hasWeakGradient_c1 {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ω : Set (Fin n → ℝ))) :
    HasWeakGradient Ω φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) := by
  intro i ψ hψ hψc hψΩ
  let e : Fin n → ℝ := Pi.single i 1
  have hd : ContinuousOn (fun x => fderiv ℝ φ x e) Ω :=
    (hφ.continuousOn_fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply continuousOn_const
  have hdψ : Continuous fun x => fderiv ℝ ψ x e :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI (g a : (Fin n → ℝ) → ℝ) (hg : ContinuousOn g Ω) (ha : Continuous a)
      (hs : tsupport a ⊆ tsupport ψ) : Integrable (fun x => g x * a x) volume := by
    refine ((hg.mul ha.continuousOn).continuous_of_tsupport_subset Ω.isOpen
      (tsupport_mul_subset_right.trans (hs.trans hψΩ))).integrable_of_hasCompactSupport ?_
    exact hψc.mono' fun _ hx => hs (subset_tsupport _ (Function.support_mul_subset_right _ _ hx))
  have I₁ := hI φ _ hφ.continuousOn hdψ (tsupport_directionalDerivative_subset ψ e)
  have I₂ := hI _ ψ hd hψ.continuous subset_rfl
  have I₃ := hI φ ψ hφ.continuousOn hψ.continuous subset_rfl
  refine ⟨I₁.integrableOn, I₂.integrableOn, ?_⟩
  have hψ0 : ∀ x ∉ (Ω : Set (Fin n → ℝ)), ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψΩ h)
  have hdψ0 : ∀ x ∉ (Ω : Set (Fin n → ℝ)), fderiv ℝ ψ x e = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ ψ x e)
      (fun h => hx (hψΩ (tsupport_directionalDerivative_subset ψ e h)))
  change (∫ x in (Ω : Set (Fin n → ℝ)), φ x * fderiv ℝ ψ x e) =
    -(∫ x in (Ω : Set (Fin n → ℝ)), fderiv ℝ φ x e * ψ x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hdψ0 x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hψ0 x hx])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable I₂ I₁ I₃
    (fun x hx => (hφ.differentiableOn (by norm_num) x (hψΩ hx)).differentiableAt
      (Ω.isOpen.mem_nhds (hψΩ hx))) (fun x _ => hψ.differentiable (by simp) x)
private theorem bounded_on_domain {E : Type*} [NormedAddCommGroup E]
    {f : (Fin n → ℝ) → E} (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hf : ContinuousOn f (closure (Ω : Set (Fin n → ℝ)))) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ‖f x‖ ≤ C) ∧
      MemLp f ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hK := hΩb.isCompact_closure
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hf).isBounded.exists_norm_le
  have hbound : ∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ‖f x‖ ≤ max C 0 := fun x hx =>
    (hC (f x) (mem_image_of_mem f hx)).trans (le_max_left _ _)
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine (hf.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
  exact ⟨max C 0, le_max_right _ _, hbound,
    memLp_top_of_bound hmeas _ (by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx using
        hbound x (subset_closure hx))⟩
private theorem qe_phi {P : Problem} (hp : 2 < p) (hpn : p < n)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContinuousOn φ (closure (Ω : Set (Fin n → ℝ)))) {v : SobolevSpace Ω p}
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) :
    IsQuasiRepOn p P Ω hΩb hΩL v φ := by
  have hp₁ : 1 < p := by linarith
  obtain ⟨hf, hcont⟩ := (lem_qc.closure_representative p hp hpn).1 Ω hΩb hΩc hΩL
  obtain ⟨f, hfv, -⟩ := hf v
  have hqe := hcont v φ hφ hv.symm f hfv
  have hsubset : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
    cases P
    · exact subset_closure
    · exact subset_rfl
  refine ⟨?_, hv.symm, fun V F hV hF => ?_⟩
  · intro ε hε
    refine ⟨∅, isOpen_empty, ?_, by simpa using hφ.mono hsubset⟩
    have hz : capacity p (∅ : Set (Fin n → ℝ)) = 0 := isPolar_empty hp₁
    rw [hz]
    exact ENNReal.ofReal_pos.mpr hε
  · have hqF := hfv.2.2 V F hV hF
    refine isPolar_mono (fun x hx => ?_) (isPolar_union hp₁ hqe hqF)
    by_cases h : f x = φ x
    · exact Or.inr ⟨hsubset hx.1, fun h' => hx.2 (h.symm.trans h')⟩
    · exact Or.inl ⟨hsubset hx.1, h⟩
private theorem scalar_jet (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemSobolev Ω 1 le_rfl u G)
    (hk : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x))
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) {k : ℝ} (hk₀ : 0 < k)
    (hupper : ∀ t, k ≤ t → h t = h k) (hlower : ∀ t, t ≤ -k → h t = h (-k)) :
    MemSobolev Ω p Fact.out (fun x => h (u x)) (fun x => deriv h (u x) • G x) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨v, hv⟩ := hk k hk₀
  have hb : MemLp (h ∘ ⇑v.value) ⊤ m :=
    memLp_top_of_bound (hL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (|h 0| + L * k) (Eventually.of_forall fun x => by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using
          abs_le_of_lipschitz_constOutside hL hk₀ hupper hlower (v.value x))
  have hj := lipschitz_comp_jet Fact.out (memSobolev_of_sobolevSpace v) hL (hb.mono_exponent le_top)
  have hval : h ∘ ⇑v.value =ᵐ[m] (fun x => h (u x)) := by
    filter_upwards [hv] with x hx
    exact (congrArg h hx).trans (comp_trunc_eq_of_constOutside hk₀ hupper hlower (u x))
  have hj' := memSobolev_congr hj hval (EventuallyEq.refl _ _)
  have hd := weakGradient_ae_eq_of_memLpLoc (local_jet hj')
    (lipschitz_comp_locJet le_rfl (local_jet hu) hL)
  exact memSobolev_congr hj' (EventuallyEq.refl _ _) hd
private theorem ramp_bounded (κ ℓ : ℝ) (hℓ : 0 < ℓ) (s : ℝ) : |ramp κ ℓ hℓ s| ≤ 1 := by
  have h0 : 0 ≤ ramp κ ℓ hℓ s := le_min zero_le_one (div_nonneg (le_max_right _ _) hℓ.le)
  rw [abs_of_nonneg h0]
  exact min_le_left _ _
private theorem ramp_lipschitz (κ ℓ : ℝ) (hℓ : 0 < ℓ) (σ : ℝ) :
    ∃ L, LipschitzWith L (fun s => ramp κ ℓ hℓ (σ * s)) := by
  have hscale := lipschitzWith_smul (β := ℝ) ℓ⁻¹
  have hs := ((hscale.comp (lipschitzWith_shifted_posPart κ)).const_min 1).comp
    (lipschitzWith_smul (β := ℝ) σ)
  refine ⟨‖ℓ⁻¹‖₊ * 1 * ‖σ‖₊, ?_⟩
  have he : (fun s => ramp κ ℓ hℓ (σ * s)) =
      (fun x : ℝ => min 1 (((fun x : ℝ => ℓ⁻¹ • x) ∘ fun s => max (s - κ) 0) x)) ∘
        (fun x : ℝ => σ • x) := by
    funext s
    simp only [Function.comp_apply, ramp, smul_eq_mul, div_eq_inv_mul]
  rw [he]
  exact hs
private theorem ramp_deriv (κ ℓ : ℝ) (hℓ : 0 < ℓ) (s : ℝ) :
    deriv (ramp κ ℓ hℓ) s = if κ < s ∧ s < κ + ℓ then ℓ⁻¹ else 0 := by
  obtain ⟨hz, ho, hd⟩ := ramp_spec κ ℓ hℓ
  by_cases hs : κ < s ∧ s < κ + ℓ
  · simpa only [ite_eq_left hs, one_div] using (hd s hs.1 hs.2).deriv
  · rw [ite_eq_right hs]
    rcases not_and_or.mp hs with h | h
    · have hmin : IsLocalMin (ramp κ ℓ hℓ) s := Eventually.of_forall fun x => by
        rw [hz s (le_of_not_gt h)]
        exact le_min zero_le_one (div_nonneg (le_max_right _ _) hℓ.le)
      exact hmin.deriv_eq_zero
    · have hmax : IsLocalMax (ramp κ ℓ hℓ) s := Eventually.of_forall fun x => by
        rw [ho s (le_of_not_gt h)]
        exact min_le_left _ _
      exact hmax.deriv_eq_zero

private theorem ramp_jet (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemSobolev Ω 1 le_rfl u G)
    (hk : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x))
    (κ ℓ : ℝ) (hℓ : 0 < ℓ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => ramp κ ℓ hℓ (σ * u x)) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => (σ * ℓ⁻¹) • {x | κ < σ * u x ∧ σ * u x < κ + ℓ}.indicator G x := by
  obtain ⟨L, hL⟩ := ramp_lipschitz κ ℓ hℓ σ
  let k := |κ| + ℓ + 1
  have hk₀ : 0 < k := by dsimp [k]; linarith [abs_nonneg κ]
  obtain ⟨hz, ho, -⟩ := ramp_spec κ ℓ hℓ
  have hc : (∀ t, k ≤ t → ramp κ ℓ hℓ (σ * t) = ramp κ ℓ hℓ (σ * k)) ∧
      ∀ t, t ≤ -k → ramp κ ℓ hℓ (σ * t) = ramp κ ℓ hℓ (σ * (-k)) := by
    rcases hσ with rfl | rfl
    · simp only [one_mul]
      exact ⟨fun t ht => (ho t (by dsimp [k] at ht; linarith [le_abs_self κ])).trans
          (ho k (by dsimp [k]; linarith [le_abs_self κ])).symm,
        fun t ht => (hz t (by dsimp [k] at ht; linarith [neg_le_abs κ])).trans
          (hz (-k) (by dsimp [k]; linarith [neg_le_abs κ])).symm⟩
    · simp only [neg_mul, one_mul, neg_neg]
      exact ⟨fun t ht => (hz (-t) (by dsimp [k] at ht; linarith [neg_le_abs κ])).trans
          (hz (-k) (by dsimp [k]; linarith [neg_le_abs κ])).symm,
        fun t ht => (ho (-t) (by dsimp [k] at ht; linarith [le_abs_self κ])).trans
          (ho k (by dsimp [k]; linarith [le_abs_self κ])).symm⟩
  have hw := scalar_jet hΩb hu hk hL hk₀ hc.1 hc.2
  obtain ⟨w, hv, hg⟩ := exists_sobolev_of_memSobolev_fact hw
  refine ⟨w, hv, hg.mono fun x hx => ?_⟩
  change WithLp.ofLp (w.grad x) =
    (σ * ℓ⁻¹) • {x | κ < σ * u x ∧ σ * u x < κ + ℓ}.indicator G x
  change WithLp.ofLp (w.grad x) = deriv (fun s => ramp κ ℓ hℓ (σ * s)) (u x) • G x at hx
  rw [hx]
  rw [deriv_comp_mul_left, ramp_deriv]
  by_cases h : κ < σ * u x ∧ σ * u x < κ + ℓ
  · rw [ite_eq_left h, indicator_of_mem (show x ∈ {y | κ < σ * u y ∧ σ * u y < κ + ℓ} from h)]
    rfl
  · rw [ite_eq_right h, indicator_of_notMem (show x ∉ {y | κ < σ * u y ∧ σ * u y < κ + ℓ} from h)]
    simp
private theorem split_unique {P : Problem} (hp : 1 < p)
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {μ a b : SignedMeasure ↥(P.carrier Ω)} {a₁ a₂ b₁ b₂ : FiniteMeasure ↥(P.carrier Ω)}
    (ha : IsCapacitaryDecomposition p P Ω hΩb μ a a₁ a₂)
    (hb : IsCapacitaryDecomposition p P Ω hΩb μ b b₁ b₂) :
    a = b ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  obtain ⟨ha, ha', ha'', ha₁, ha₂⟩ := ha
  obtain ⟨hb, hb', hb'', hb₁, hb₂⟩ := hb
  refine DMOP.DD1_unique_split (fun E => IsPolar p (Subtype.val '' E)) ?_ ?_
    ha ha' ha'' ha₁ ha₂ hb hb' hb'' hb₁ hb₂
  · intro E F hE hF
    rw [image_union]
    exact isPolar_union hp hE hF
  · exact fun E F hEF hF => isPolar_mono (image_mono hEF) hF
private theorem eq_ae_diffuse_of_trunc {P : Problem} (hp : 2 < p) (hpn : p < n)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {u a b : (Fin n → ℝ) → ℝ}
    (hk : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x))
    (ha : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (a x)))
    (hb : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (b x)))
    (μ : Measure ↥(P.carrier Ω))
    (hμ : ∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0) :
    (fun x : ↥(P.carrier Ω) => a x) =ᵐ[μ] fun x => b x := by
  let k (j : ℕ) : ℝ := j + 1
  have hk₀ (j : ℕ) : 0 < k j := by dsimp [k]; positivity
  have hT (j : ℕ) : ∀ᵐ x : ↥(P.carrier Ω) ∂μ, trunc (k j) (hk₀ j) (a x) = trunc (k j) (hk₀ j) (b
      x) := by
    obtain ⟨v, hv⟩ := hk _ (hk₀ j)
    have hbound : MemLp v.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      memLp_top_of_bound (Lp.aestronglyMeasurable _) _ (by
        filter_upwards [hv] with x hx
        rw [Real.norm_eq_abs, hx]
        exact abs_trunc_le_height _ _ _)
    obtain ⟨f, -, -, -, hf⟩ := lem_qc.borel_version p hp hpn P Ω hΩb hΩc hΩL v hbound
    have qa := hf _ (ha _ _ v hv)
    have qb := hf _ (hb _ _ v hv)
    have hp₁ : 1 < p := by linarith
    have hm : MeasurableSet (P.carrier Ω) := by
      cases P
      · exact Ω.isOpen.measurableSet
      · exact isClosed_closure.measurableSet
    refine Capacity.ae_of_qe_of_diffuse hp₁ _ hm hμ (isPolar_mono ?_ (isPolar_union hp₁ qa qb))
    rintro x ⟨y, hy, rfl⟩
    by_cases h : f y = trunc (k j) (hk₀ j) (a y)
    · exact Or.inr ⟨y.property, fun h' => hy (h.symm.trans h')⟩
    · exact Or.inl ⟨y.property, h⟩
  filter_upwards [ae_all_iff.2 hT] with x hx
  obtain ⟨j, hj⟩ := exists_nat_gt (max |a x| |b x|)
  have ht (s : ℝ) (hs : |s| ≤ k j) : trunc (k j) (hk₀ j) s = s := by
    obtain ⟨hl, hr⟩ := abs_le.mp hs
    rw [trunc, min_eq_left hr, max_eq_right hl]
  simpa only [ht (a x) (le_trans (le_max_left _ _) (by dsimp [k]; linarith)),
    ht (b x) (le_trans (le_max_right _ _) (by dsimp [k]; linarith))] using hx j
private theorem energy_on_sublevel (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 1 < p)
    {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsCaratheodory Ω B)
    {Λ : ℝ} (hgrowth : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z,
      len (B x z) ≤ Λ * (1 + len z ^ (p - 1)))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemSobolev Ω 1 le_rfl u G)
    {k : ℝ} (hk : 0 < k) (w : SobolevSpace Ω p)
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) :
    IntegrableOn (fun x => dot (B x (G x)) (G x)) {x | |u x| < k}
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let S := {x | |u x| < k}
  have hw' := memSobolev_congr (memSobolev_of_sobolevSpace w) hw (EventuallyEq.refl _ _)
  have heq := weakGradient_ae_eq_of_memLpLoc (local_jet hw') (trunc_locJet le_rfl k hk
      (local_jet hu))
  have hS : NullMeasurableSet S m :=
    nullMeasurableSet_lt
      (continuous_abs.measurable.comp_aemeasurable hu.1.aestronglyMeasurable.aemeasurable)
      aemeasurable_const
  have hG := (memSobolev_of_sobolevSpace w).2.1
  have hBmem := memLp_flux hp hB.1 hB.2 (memLp_const (1 : ℝ)) hgrowth (Lp.memLp w.grad)
  have hBcoord : MemLp (fun x => B x (WithLp.ofLp (w.grad x))) (ENNReal.ofReal (p / (p - 1))) m :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hBmem
  let : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  refine (integrable_dot hBcoord hG).restrict.congr ?_
  have hEq : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[m.restrict S] fun x =>
      if |u x| < k then G x else 0 := ae_mono Measure.restrict_le_self heq
  filter_upwards [hEq, ae_restrict_mem₀ hS] with x hx hs
  rw [hx, ite_eq_left (show |u x| < k from hs)]

omit [Fact (1 ≤ p)] in
private theorem flux_integrable (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 1 < p) {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsCaratheodory Ω B)
    {Λ : ℝ}
    (hgrowth : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z,
      len (B x z) ≤ Λ * (1 + len z ^ (p - 1)))
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : MemLp G (ENNReal.ofReal (p - 1)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hH : MemLp H ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Integrable (fun x => dot (B x (G x)) (H x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₀ : 0 < p - 1 := sub_pos.mpr hp
  have hpow : Integrable (fun x => len (G x) ^ (p - 1)) m := by
    have := (memLp_len hG).integrable_norm_rpow ((ENNReal.ofReal_pos.mpr hp₀).ne')
        ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp₀.le, Real.norm_eq_abs, abs_of_nonneg (len_nonneg _)]
        using this
  have hm := aestronglyMeasurable_flux hB hG.aestronglyMeasurable
  have hlen : Integrable (fun x => len (B x (G x))) m := by
    refine ((integrable_const (1 : ℝ)).add hpow).const_mul Λ |>.mono'
      (continuous_len.comp_aestronglyMeasurable hm) ?_
    filter_upwards [hgrowth] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (len_nonneg _), Pi.add_apply] using hx (G x)
  have hi : Integrable (fun x => B x (G x)) m :=
    hlen.mono' hm (Eventually.of_forall fun x => norm_le_len _)
  let : (1 : ENNReal).HolderConjugate ⊤ := inferInstance
  exact integrable_dot (memLp_one_iff_integrable.mpr hi) hH
private noncomputable abbrev tailVolume (Ω : TopologicalSpace.Opens (Fin n → ℝ)) : Measure (Fin
    n → ℝ) :=
  volume.restrict (Ω : Set (Fin n → ℝ))

private noncomputable abbrev signedRamp (κ ℓ : ℝ) (hℓ : 0 < ℓ) (σ : ℝ) : ℝ → ℝ :=
  fun s => ramp κ ℓ hℓ (σ * s)

open Classical in
private theorem band_limit_for_test {P : Problem} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (v e φ : (Fin n → ℝ) → ℝ) (φc : ↥(P.carrier Ω) →ᵇ ℝ) (hφc : ∀ x, φc x = φ x)
    (τ : FiniteMeasure ↥(P.carrier Ω))
    (hb : Tendsto (fun N => N⁻¹ * ∫ x, {y | N < v y ∧ v y < 2 * N}.indicator e x *
        (if hx : x ∈ P.carrier Ω then φc ⟨x, hx⟩ else 0) ∂(tailVolume Ω)) atTop
      (𝓝 (∫ x, φc x ∂(τ : Measure ↥(P.carrier Ω))))) :
    Tendsto (fun N => N⁻¹ * ∫ x, {y | N < v y ∧ v y < N + N}.indicator
      (fun x => φ x * e x) x ∂(tailVolume Ω)) atTop (𝓝 (∫ x, φ x ∂(τ : Measure ↥(P.carrier Ω))))
          := by
  classical
  have hc : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
    cases P
    · exact subset_rfl
    · exact subset_closure
  rw [integral_congr_ae (Eventually.of_forall hφc)] at hb
  refine hb.congr fun N => congrArg (N⁻¹ * ·) (integral_congr_ae ?_)
  rw [two_mul]
  let S := {y | N < v y ∧ v y < N + N}
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [dite_eq_left (hc hx), hφc]
  by_cases h : x ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h, mul_comm]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

private noncomputable abbrev gradientPair (F : (Fin n → ℝ) → (Fin n → ℝ)) (w : SobolevSpace Ω p)
    (x : Fin n → ℝ) : ℝ := dot (F x) (WithLp.ofLp (w.grad x))

private theorem gradient_pair_sub {P : Problem} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (v w : ↥(P.testSubmodule Ω p)) :
    gradientPair F (↑(v - w) : SobolevSpace Ω p) =ᵐ[tailVolume Ω]
      gradientPair F (v : SobolevSpace Ω p) - gradientPair F (w : SobolevSpace Ω p) := by
  let V := (v : SobolevSpace Ω p)
  let W := (w : SobolevSpace Ω p)
  filter_upwards [Lp.coeFn_sub V.grad W.grad] with x hx
  change dot (F x) (WithLp.ofLp ((V.grad - W.grad) x)) = _
  rw [hx, Pi.sub_apply, WithLp.ofLp_sub, sub_eq_add_neg, dot_add_right]
  change _ = gradientPair F V x - gradientPair F W x
  rw [← neg_one_smul ℝ (WithLp.ofLp (W.grad x)), dot_smul]
  dsimp only [gradientPair]
  ring

private theorem gradient_pair_smul {P : Problem} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (c : ℝ) (v : ↥(P.testSubmodule Ω p)) :
    gradientPair F (↑(c • v) : SobolevSpace Ω p) =ᵐ[tailVolume Ω]
      fun x => c * gradientPair F (v : SobolevSpace Ω p) x := by
  let V := (v : SobolevSpace Ω p)
  filter_upwards [Lp.coeFn_smul c V.grad] with x hx
  change dot (F x) (WithLp.ofLp ((c • V.grad) x)) = _
  rw [hx, Pi.smul_apply, WithLp.ofLp_smul, dot_smul]

omit [Fact (1 ≤ p)] in
private theorem ramp_product_pair {F G H : (Fin n → ℝ) → (Fin n → ℝ)}
    {u φ : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)} {κ ℓ σ : ℝ} {hℓ : 0 < ℓ}
    {v w : SobolevSpace Ω p} (hw : IsMulOf φ H v w)
    (hv : v.value =ᵐ[tailVolume Ω] signedRamp κ ℓ hℓ σ ∘ u)
    (hg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[tailVolume Ω] fun x => (σ * ℓ⁻¹) • S.indicator G x)
    (hE : Integrable (S.indicator (fun x => φ x * dot (F x) (G x))) (tailVolume Ω))
    (hD : Integrable (fun x => signedRamp κ ℓ hℓ σ (u x) * dot (F x) (H x)) (tailVolume Ω)) :
    Integrable (gradientPair F w) (tailVolume Ω) ∧
      ∫ x, gradientPair F w x ∂(tailVolume Ω) =
        (σ * ℓ⁻¹) * (∫ x, S.indicator (fun x => φ x * dot (F x) (G x)) x ∂(tailVolume Ω)) +
        ∫ x, signedRamp κ ℓ hℓ σ (u x) * dot (F x) (H x) ∂(tailVolume Ω) := by
  have he : gradientPair F w =ᵐ[tailVolume Ω] fun x =>
      (σ * ℓ⁻¹) * S.indicator (fun x => φ x * dot (F x) (G x)) x +
        signedRamp κ ℓ hℓ σ (u x) * dot (F x) (H x) := by
    filter_upwards [hw.2, hv, hg] with x hx hV hG
    change dot (F x) (WithLp.ofLp (w.grad x)) = _
    change v.value x = signedRamp κ ℓ hℓ σ (u x) at hV
    change WithLp.ofLp (v.grad x) = (σ * ℓ⁻¹) • S.indicator G x at hG
    rw [hx, hV, hG, dot_add_right, dot_smul, dot_smul, dot_smul]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h]
      ring
    · simp only [indicator_of_notMem h, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add]
  have hi := hE.const_mul (σ * ℓ⁻¹)
  exact ⟨(hi.add hD).congr he.symm, by rw [integral_congr_ae he, integral_add hi hD,
      integral_const_mul]⟩

private theorem spatial_multiplier {P : Problem}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {φ : (Fin n → ℝ) → ℝ}
    (hQ : ∃ O : Set (Fin n → ℝ), IsOpen O ∧
        closure (Ω : Set (Fin n → ℝ)) ⊆ O ∧ ContDiffOn ℝ 1 φ O)
    (hφsupport : P = .dirichlet → HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) :
    let H := fun x i => fderiv ℝ φ x (Pi.single i 1)
    ContinuousOn φ (closure (Ω : Set (Fin n → ℝ))) ∧
    (∃ C : ℝ, (∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ‖φ x‖ ≤ C) ∧ MemLp φ ⊤ (tailVolume Ω)) ∧
    MemSobolev Ω p Fact.out φ H ∧ MemLp H ⊤ (tailVolume Ω) ∧
    ∃ M : SobolevSpace Ω p →L[ℝ] SobolevSpace Ω p,
      (∀ v, IsMulOf φ H v (M v)) ∧ (∀ v, M v ∈ P.testSubmodule Ω p) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨O, hO, hΩO, hφO⟩ := hQ
  let H (x : Fin n → ℝ) (i : Fin n) := fderiv ℝ φ x (Pi.single i 1)
  have hφcont := hφO.continuousOn.mono hΩO
  have hHcont : ContinuousOn H (closure (Ω : Set (Fin n → ℝ))) :=
    (continuousOn_pi.2 fun i =>
      (hφO.continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply continuousOn_const).mono hΩO
  obtain ⟨Cφ, _, hφbound, hφLp⟩ := bounded_on_domain hΩb hφcont
  obtain ⟨_, _, _, hHLp⟩ := bounded_on_domain hΩb hHcont
  have hwφ : HasWeakGradient Ω φ H :=
    hasWeakGradient_c1 (hφO.mono (subset_closure.trans hΩO))
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := p) hφLp hHLp hwφ
  have hMtest (v : SobolevSpace Ω p) : M v ∈ P.testSubmodule Ω p := by
    cases P
    · change M v ∈ zeroTraceSubspace Ω p
      obtain ⟨hc, hs⟩ := hφsupport rfl
      refine mem_zeroTraceSubspace_of_isCompact _ hc.isCompact hs ?_
      filter_upwards [(hM v).1] with x hx hxs
      rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_mul]
    · exact Submodule.mem_top
  exact ⟨hφcont, ⟨Cφ, hφbound, hφLp⟩,
    ⟨hφLp.mono_exponent le_top, hHLp.mono_exponent le_top, hwφ⟩, hHLp, M, hM, hMtest⟩

private theorem distribution_from_one {P : Problem} {μ μd : SignedMeasure ↥(P.carrier Ω)}
    {μp μm : FiniteMeasure ↥(P.carrier Ω)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    (hdec : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    {φ : (Fin n → ℝ) → ℝ} (φc : ↥(P.carrier Ω) →ᵇ ℝ) (hφc : ∀ x, φc x = φ x)
    {A : ↥(P.testSubmodule Ω p) → (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → ℝ}
    (hA : ∀ w : ↥(P.testSubmodule Ω p), (w : SobolevSpace Ω p).value =ᵐ[tailVolume Ω] φ → A w
        =ᵐ[tailVolume Ω] D)
    (htail : (∃ w : ↥(P.testSubmodule Ω p), (w : SobolevSpace Ω p).value =ᵐ[tailVolume Ω]
          (fun x => (1 : ℝ) * φ x)) ∧
      ∀ w : ↥(P.testSubmodule Ω p), (w : SobolevSpace Ω p).value =ᵐ[tailVolume Ω]
          (fun x => (1 : ℝ) * φ x) →
        Integrable (A w) (tailVolume Ω) ∧ μd.Integrable (fun x => (1 : ℝ) * φ x) ∧
          ∫ x, A w x ∂(tailVolume Ω) =
            (∫ᵛ x, (1 : ℝ) * φ x ∂<•μd) + ℒ w + 1 * (∫ x, φ x ∂(μp : Measure ↥(P.carrier Ω))) -
              1 * (∫ x, φ x ∂(μm : Measure ↥(P.carrier Ω)))) :
    (∃ w : ↥(P.testSubmodule Ω p), (w : SobolevSpace Ω p).value =ᵐ[tailVolume Ω] φ) ∧
      ∀ w : ↥(P.testSubmodule Ω p), (w : SobolevSpace Ω p).value =ᵐ[tailVolume Ω] φ →
        ∫ x, D x ∂(tailVolume Ω) = (∫ᵛ x, φ x ∂<•μ) + ℒ w := by
  obtain ⟨⟨w, hw⟩, hi⟩ := htail
  refine ⟨⟨w, by simpa only [one_mul] using hw⟩, fun z hz => ?_⟩
  obtain ⟨_, hd, hI⟩ := hi z (by simpa only [one_mul] using hz)
  have hInt (τ : FiniteMeasure ↥(P.carrier Ω)) :
      (τ : Measure ↥(P.carrier Ω)).toSignedMeasure.Integrable (fun x => φ x) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact (Integrable.of_bound φc.continuous.aestronglyMeasurable ‖φc‖
      (Eventually.of_forall φc.norm_coe_le_norm)).congr (Eventually.of_forall hφc)
  have hdiff : μd.Integrable (fun x : ↥(P.carrier Ω) => φ x) := by simpa only [one_mul] using hd
  rw [← integral_congr_ae (hA z hz), hI, hdec.1,
    VectorMeasure.integral_sub_vectorMeasure (hdiff.add_vectorMeasure (hInt μp)) (hInt μm),
    VectorMeasure.integral_add_vectorMeasure hdiff (hInt μp)]
  simp only [one_mul, VectorMeasure.integral_toSignedMeasure]
  ring

private theorem ramp_tail_properties (κ ℓ : ℝ) (hℓ : 0 < ℓ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    HasCompactSupport (deriv (signedRamp κ ℓ hℓ σ)) ∧
      Tendsto (signedRamp κ ℓ hℓ σ) atTop (𝓝 (if σ = 1 then 1 else 0)) ∧
      Tendsto (signedRamp κ ℓ hℓ σ) atBot (𝓝 (if σ = 1 then 0 else 1)) := by
  constructor
  · let k := |κ| + ℓ
    refine (isCompact_Icc (a := -k) (b := k)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun s hs => ?_) isClosed_Icc)
    by_contra ht
    apply hs
    change deriv (fun s => ramp κ ℓ hℓ (σ * s)) s = 0
    rw [deriv_comp_mul_left, ramp_deriv]
    have hn : ¬ (κ < σ * s ∧ σ * s < κ + ℓ) := by
      intro h
      have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      apply ht
      apply abs_le.mp
      rw [← one_mul |s|, ← hσabs, ← abs_mul]
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith only [h.1, neg_le_abs κ, hℓ]
      · linarith only [h.2, le_abs_self κ]
    rw [ite_eq_right hn, smul_zero]
  · obtain ⟨hz, ho, -⟩ := ramp_spec κ ℓ hℓ
    rcases hσ with rfl | rfl
    · have hp : Tendsto (ramp κ ℓ hℓ) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop (κ + ℓ)).mono fun s hs => (ho s hs).symm)
      have hm : Tendsto (ramp κ ℓ hℓ) atBot (𝓝 0) :=
        tendsto_const_nhds.congr' ((eventually_le_atBot κ).mono fun s hs => (hz s hs).symm)
      have he : signedRamp κ ℓ hℓ 1 = ramp κ ℓ hℓ :=
        funext fun s => congrArg (ramp κ ℓ hℓ) (one_mul s)
      rw [he]
      simpa using And.intro hp hm
    · have hp : Tendsto (fun s => ramp κ ℓ hℓ (-s)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop (-κ)).mono fun s hs =>
          (hz (-s) (by linarith only [hs])).symm)
      have hm : Tendsto (fun s => ramp κ ℓ hℓ (-s)) atBot (𝓝 1) :=
        tendsto_const_nhds.congr' ((eventually_le_atBot (-(κ + ℓ))).mono fun s hs =>
          (ho (-s) (by linarith only [hs])).symm)
      have hne : (-1 : ℝ) ≠ 1 := by norm_num
      have he : signedRamp κ ℓ hℓ (-1) = fun s => ramp κ ℓ hℓ (-s) := by
        funext s
        simp only [signedRamp, neg_mul, one_mul]
      rw [he, ite_eq_right hne, ite_eq_right hne]
      exact ⟨hp, hm⟩


private theorem strip_algebra {σ r J D F L A B J' D' F' L' C : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : (σ * r) * J + D = F + L + (if σ = 1 then 1 else 0) * A -
      (if σ = 1 then 0 else 1) * B)
    (hJ : J' = J) (hD : D = D') (hF : F = F') (hL : L = L')
    (hC : (if σ = 1 then A else B) = C) :
    r * J' = C + σ * F' + σ * L' - σ * D' := by
  rw [hJ, ← hD, ← hF, ← hL, ← hC]
  rcases hσ with rfl | rfl
  · simp at h ⊢
    linarith only [h]
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [hne] at h ⊢
    linarith only [h]

private theorem strip_subset_sublevel {α : Type*} {u : α → ℝ} (κ : ℝ) {ℓ σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    {x | κ < σ * u x ∧ σ * u x < κ + ℓ} ⊆ {x | |u x| < |κ| + ℓ + 1} := by
  intro x hx
  change κ < σ * u x ∧ σ * u x < κ + ℓ at hx
  change |u x| < |κ| + ℓ + 1
  apply abs_lt.mpr
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hx
    constructor <;> linarith only [hx.1, hx.2, le_abs_self κ, neg_le_abs κ]
  · simp only [neg_mul, one_mul] at hx
    constructor <;> linarith only [hx.1, hx.2, le_abs_self κ, neg_le_abs κ]

/-- A function that is continuous and bounded on the closure restricts to a bounded continuous
function on the carrier. -/
private theorem exists_carrier_restriction {P : Problem} {φ : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hφ : ContinuousOn φ (closure (Ω : Set (Fin n → ℝ))))
    (hC : ∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ‖φ x‖ ≤ C) :
    (∀ x : ↥(P.carrier Ω), ‖φ x‖ ≤ C) ∧
      ∃ φc : ↥(P.carrier Ω) →ᵇ ℝ, ∀ x : ↥(P.carrier Ω), φc x = φ x := by
  have hcar : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
    cases P
    · exact subset_closure
    · exact subset_rfl
  refine ⟨fun x => hC x (hcar x.property), BoundedContinuousFunction.mkOfBound
    ⟨fun x => φ x, (hφ.mono hcar).domRestrict⟩ (2 * C) (fun x y => ?_), fun _ => rfl⟩
  change dist (φ x) (φ y) ≤ 2 * C
  rw [two_mul]
  exact (dist_le_norm_add_norm _ _).trans (add_le_add (hC x (hcar x.property))
    (hC y (hcar y.property)))

/-- Test functions of both problems are `C¹` near the closure, and compactly supported in the
domain for the Dirichlet problem. -/
private theorem test_near_closure {P : Problem} {φ : (Fin n → ℝ) → ℝ}
    (hφ : match P with
      | .dirichlet => Problem.dirichlet.IsSmoothTest Ω φ
      | .neumann => ∃ O : Set (Fin n → ℝ), IsOpen O ∧
          closure (Ω : Set (Fin n → ℝ)) ⊆ O ∧ ContDiffOn ℝ 1 φ O) :
    (∃ O : Set (Fin n → ℝ), IsOpen O ∧
      closure (Ω : Set (Fin n → ℝ)) ⊆ O ∧ ContDiffOn ℝ 1 φ O) ∧
    (P = .dirichlet → HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) := by
  constructor
  · cases P
    · exact ⟨univ, isOpen_univ, subset_univ _, (hφ.1.of_le (by simp)).contDiffOn⟩
    · exact hφ
  · intro h
    subst P
    exact hφ.2

/-- The energy density times a bounded multiplier is integrable on each strip. -/
private theorem integrable_strip_energy (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 1 < p) {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsCaratheodory Ω B)
    {Λ : ℝ} (hgrowth : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z,
      len (B x z) ≤ Λ * (1 + len z ^ (p - 1)))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemSobolev Ω 1 le_rfl u G)
    (hk : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x))
    {φ : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hφ : ∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ‖φ x‖ ≤ C)
    (κ : ℝ) {ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1) :
    Integrable ({x | κ < σ * u x ∧ σ * u x < κ + ℓ}.indicator
      fun x => φ x * dot (B x (G x)) (G x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hφae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ C := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simpa only [Real.norm_eq_abs] using hφ x (subset_closure hx)
  have hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hu.1.aestronglyMeasurable.aemeasurable
  have hS : NullMeasurableSet {x | κ < σ * u x ∧ σ * u x < κ + ℓ}
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.mul hum)).inter
      (nullMeasurableSet_lt (aemeasurable_const.mul hum) aemeasurable_const)
  have hk₀ : 0 < |κ| + ℓ + 1 := by linarith [abs_nonneg κ]
  obtain ⟨v, hv⟩ := hk _ hk₀
  have he := (energy_on_sublevel hΩb hp hB hgrowth hu hk₀ v hv).mono_set
    (strip_subset_sublevel κ hσ)
  have hmul := he.bdd_mul (hφm.mono_measure Measure.restrict_le_self)
    (ae_mono Measure.restrict_le_self hφae)
  exact (integrable_indicator_iff₀ hS).mpr hmul

private theorem indicator_energy_congr {μ : Measure (Fin n → ℝ)} {S : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {G G₀ : (Fin n → ℝ) → (Fin n → ℝ)} (h : G =ᵐ[μ] G₀) :
    S.indicator (fun y => φ y * dot (B y (G y)) (G y)) =ᵐ[μ]
      S.indicator (fun y => φ y * dot (B y (G₀ y)) (G₀ y)) := by
  filter_upwards [h] with x hx
  by_cases hS : x ∈ S
  · rw [indicator_of_mem hS, indicator_of_mem hS, hx]
  · rw [indicator_of_notMem hS, indicator_of_notMem hS]

private theorem integrable_ramp_mul {μ : Measure (Fin n → ℝ)} {u D : (Fin n → ℝ) → ℝ}
    (hu : AEStronglyMeasurable u μ) (hD : Integrable D μ) (κ ℓ : ℝ) (hℓ : 0 < ℓ) (σ : ℝ) :
    Integrable (fun x => ramp κ ℓ hℓ (σ * u x) * D x) μ := by
  obtain ⟨L, hL⟩ := ramp_lipschitz κ ℓ hℓ σ
  exact hD.bdd_mul (hL.continuous.comp_aestronglyMeasurable hu)
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using ramp_bounded κ ℓ hℓ (σ * u x))

end TailTestHelpers

section TailTestIdentity

variable {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)

include P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ ℒ u

/-- `lem:tail#test-identity`: the signed tail identity,
its distributional specialization, and the two strip identities. -/
theorem lem_tail.test_identity
    (hu : match P, μ, ℒ with
      | .dirichlet, μ, ℒ => ∃ g : TraceSpace Ω hΩb hΩL p,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ ℒ g u
      | .neumann, μ, ℒ => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ ℒ u)
    (henergy : ∃ Cu : ℝ, ∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl u G →
      (∀ N : ℝ, 1 ≤ N →
        ∫⁻ x in {x | N < |u x| ∧ |u x| < 2 * N}, ENNReal.ofReal (len (G x) ^ p)
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (Cu * N)) ∧
      ∀ t : ℝ, 0 < t →
        ∫⁻ x in {x | |u x| < t}, ENNReal.ofReal (len (G x) ^ p)
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (Cu * (1 + t))) :
    (∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl u G →
     ∀ ut : (Fin n → ℝ) → ℝ,
      (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
     ∀ (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω)),
      IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm →
     ∀ φ : (Fin n → ℝ) → ℝ,
      (match P with
        | .dirichlet => Problem.dirichlet.IsSmoothTest Ω φ
        | .neumann => ∃ O : Set (Fin n → ℝ), IsOpen O ∧
            closure (Ω : Set (Fin n → ℝ)) ⊆ O ∧ ContDiffOn ℝ 1 φ O) →
      -- (eq:tail-id)
      (∀ h : ℝ → ℝ, (∃ K, LipschitzWith K h) → (∃ M : ℝ, ∀ s, |h s| ≤ M) →
        HasCompactSupport (deriv h) →
        ∀ hplus hminus : ℝ, Tendsto h atTop (𝓝 hplus) → Tendsto h atBot (𝓝 hminus) →
        (∃ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => h (u x) * φ x)) ∧
        ∀ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => h (u x) * φ x) →
          Integrable (fun x => dot (B x (G x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          μd.Integrable (fun x => h (ut (x : Fin n → ℝ)) * φ (x : Fin n → ℝ)) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)),
              dot (B x (G x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
            (∫ᵛ x, h (ut (x : Fin n → ℝ)) * φ (x : Fin n → ℝ) ∂<•μd) + ℒ w +
              hplus * (∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(P.carrier Ω))) -
              hminus * ∫ x, φ (x : Fin n → ℝ) ∂(μm : Measure ↥(P.carrier Ω))) ∧
      -- (distr) for `B`
      (Integrable (fun x => dot (B x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (∃ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) ∧
        ∀ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (B x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ) + ℒ w) ∧
      -- (eq:strip-id)
      (∀ (κ ℓ : ℝ) (hℓ : 0 < ℓ), 0 ≤ κ → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        Integrable (fun x => {y | κ < σ * u y ∧ σ * u y < κ + ℓ}.indicator
            (fun y => φ y * dot (B y (G y)) (G y)) x)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable (fun x => ramp κ ℓ hℓ (σ * u x) *
            dot (B x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μd.Integrable (fun x => ramp κ ℓ hℓ (σ * ut (x : Fin n → ℝ)) * φ (x : Fin n → ℝ)) ∧
        (∃ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => ramp κ ℓ hℓ (σ * u x) * φ x)) ∧
        ∀ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => ramp κ ℓ hℓ (σ * u x) * φ x) →
          ℓ⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), {y | κ < σ * u y ∧ σ * u y < κ + ℓ}.indicator
              (fun y => φ y * dot (B y (G y)) (G y)) x =
            (∫ x, φ (x : Fin n → ℝ)
              ∂(if σ = 1 then (μp : Measure ↥(P.carrier Ω)) else (μm : Measure ↥(P.carrier Ω)))) +
            σ * (∫ᵛ x, ramp κ ℓ hℓ (σ * ut (x : Fin n → ℝ)) * φ (x : Fin n → ℝ) ∂<•μd) +
            σ * ℒ w -
            σ * ∫ x in (Ω : Set (Fin n → ℝ)), ramp κ ℓ hℓ (σ * u x) *
              dot (B x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))) := by
  classical
  have hsolution : SatisfiesAbsoluteRenormalizedConditions P Ω hΩb hΩL p hp hpn B μ ℒ u := by
    cases P
    · exact hu.choose_spec.1
    · exact hu
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₁ : 1 < p := by linarith
  obtain ⟨humeas, G₀, ut₀, μd₀, μp₀, μm₀, hdec₀, hs, hk, hrep₀, hR4, hR5p, hR5m⟩ := hsolution
  have hG₀ := hs 1 le_rfl ((show (1 : ℝ) < p - 1 by linarith).trans (sStar_spec n p hp hpn).1)
  let hF (x : Fin n → ℝ) := B x (G₀ x)
  let e (x : Fin n → ℝ) := dot (hF x) (G₀ x)
  obtain ⟨Cu, hCu⟩ := henergy
  intro G hG ut hut μd μp μm hdec φ hφ
  obtain ⟨hQ, hφsupport⟩ := test_near_closure (P := P) (Ω := Ω) (φ := φ) (by cases P <;> exact hφ)
  let H (x : Fin n → ℝ) (i : Fin n) := fderiv ℝ φ x (Pi.single i 1)
  obtain ⟨hφcont, ⟨Cφ, hφbound, hφLp⟩, hφJet, hHLp, M, hM, hMtest⟩ :=
    spatial_multiplier (P := P) (p := p) (φ := φ) hΩb hQ hφsupport
  obtain ⟨hd, hpos, hneg⟩ := split_unique hp₁ hdec hdec₀
  subst μd μp μm
  have hGae := weakGradient_ae_eq_of_memLpLoc (local_jet hG) (local_jet hG₀)
  have hGident : (fun x => B x (G x)) =ᵐ[m] hF :=
    hGae.mono fun x hx => congrArg (B x) hx
  obtain ⟨η, hη, hηg⟩ := exists_sobolev_of_memSobolev_fact hφJet
  have hηt := qe_phi (P := P) hp hpn hΩb hΩc hΩL hφcont hη
  let T (v : SobolevSpace Ω p) : ↥(P.testSubmodule Ω p) := ⟨M v, hMtest v⟩
  have hT : Continuous T := M.continuous.subtype_mk _
  have hTval (v : SobolevSpace Ω p) : (T v : SobolevSpace Ω p).value =ᵐ[m]
      fun x => φ x * v.value x := (hM v).1
  have htest_eq {w v : ↥(P.testSubmodule Ω p)}
      (h : (w : SobolevSpace Ω p).value =ᵐ[m] (v : SobolevSpace Ω p).value) : w = v :=
    Subtype.ext (eq_of_value_ae h)
  obtain ⟨hφcar, φc, hφc⟩ := exists_carrier_restriction (P := P) hφcont hφbound
  have hgrow : ∀ᵐ x ∂m, ∀ z, len (B x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
    filter_upwards [hgrowth] with x hx z using (hx z 0 0).1
  let D (x : Fin n → ℝ) := dot (hF x) (H x)
  have hD : Integrable D m := flux_integrable hΩb hp₁ hB hgrow
    (hs (p - 1) (by linarith) (sStar_spec n p hp hpn).1).2.1 hHLp
  have hUt := eq_ae_diffuse_of_trunc hp hpn hΩb hΩc hΩL hk hrep₀ hut μd₀.totalVariation hdec₀.2.1
  have hUt' : (fun x : ↥(P.carrier Ω) => ut₀ x) =ᵐ[μd₀.variation] fun x => ut x := by
    rwa [← SignedMeasure.totalVariation_eq_variation]
  let S (κ ℓ σ : ℝ) := {x | κ < σ * u x ∧ σ * u x < κ + ℓ}
  let E (κ ℓ σ : ℝ) := (S κ ℓ σ).indicator (fun x => φ x * e x)
  have hE (κ ℓ σ : ℝ) (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1) : Integrable (E κ ℓ σ) m :=
    integrable_strip_energy hΩb hp₁ hB hgrow hG₀ hk hφLp.aestronglyMeasurable hφbound κ hℓ hσ
  let R (κ ℓ : ℝ) (hℓ : 0 < ℓ) (σ : ℝ) := fun s => ramp κ ℓ hℓ (σ * s)
  let A (w : ↥(P.testSubmodule Ω p)) := gradientPair hF (w : SobolevSpace Ω p)
  have hRtest (κ ℓ : ℝ) (hℓ : 0 < ℓ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      ∃ v : SobolevSpace Ω p,
        v.value =ᵐ[m] (R κ ℓ hℓ σ ∘ u) ∧
        (fun x => WithLp.ofLp (v.grad x)) =ᵐ[m] fun x => (σ * ℓ⁻¹) • (S κ ℓ σ).indicator G₀ x :=
    ramp_jet hΩb hG₀ hk κ ℓ hℓ hσ
  have hRD (κ ℓ : ℝ) (hℓ : 0 < ℓ) (σ : ℝ) : Integrable (fun x => R κ ℓ hℓ σ (u x) * D x) m :=
    integrable_ramp_mul hG₀.1.aestronglyMeasurable hD κ ℓ hℓ σ
  have hRv {κ ℓ : ℝ} {hℓ : 0 < ℓ} {σ : ℝ} {v : SobolevSpace Ω p}
      (hv : v.value =ᵐ[m] R κ ℓ hℓ σ ∘ u) :
      (T v : SobolevSpace Ω p).value =ᵐ[m] fun x => R κ ℓ hℓ σ (u x) * φ x := by
    filter_upwards [hTval v, hv] with x hx hvx
    simp only [Function.comp_apply, hx, hvx, mul_comm]
  have hRint {κ ℓ : ℝ} {hℓ : 0 < ℓ} {σ : ℝ} {v : SobolevSpace Ω p}
      (hσ : σ = 1 ∨ σ = -1) (hv : v.value =ᵐ[m] R κ ℓ hℓ σ ∘ u)
      (hg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[m]
        fun x => (σ * ℓ⁻¹) • (S κ ℓ σ).indicator G₀ x) :
      Integrable (A (T v)) m ∧
      ∫ x, A (T v) x ∂m = (σ * ℓ⁻¹) * (∫ x, E κ ℓ σ x ∂m) +
        ∫ x, R κ ℓ hℓ σ (u x) * D x ∂m :=
    ramp_product_pair (hM v) hv hg (hE κ ℓ σ hℓ hσ) (hRD κ ℓ hℓ σ)
  have hbP := band_limit_for_test Ω u e φ φc hφc μp₀ (hR5p φc).2
  have hbM := band_limit_for_test Ω (fun x => -u x) e φ φc hφc μm₀ (hR5m φc).2
  have hTscalar (h : ℝ → ℝ) (L : NNReal) (k : ℝ) (hL : LipschitzWith L h) (hk₀ : 0 < k)
      (hp : ∀ s, k ≤ s → h s = h k) (hm : ∀ s, s ≤ -k → h s = h (-k)) :
      ∃ w : ↥(P.testSubmodule Ω p), (w : SobolevSpace Ω p).value =ᵐ[m] (fun x => h (u x) * φ x)
          := by
    obtain ⟨v, hv, -⟩ := exists_sobolev_of_memSobolev_fact (scalar_jet hΩb hG₀ hk hL hk₀ hp hm)
    exact ⟨T v, (hTval v).trans (hv.mono fun x hx => by dsimp at hx ⊢; rw [hx, mul_comm])⟩
  have htail := lem_tail.test_identity.cutoff_limit hΩb hp₁ humeas hTscalar
    (fun N hN σ => hRtest N N hN σ) ramp_lipschitz ramp_bounded (hCu G₀ hG₀).1
    hφcar μd₀ μp₀ μm₀ ℒ T hT (Subtype.ext M.map_zero)
    hTval A (gradient_pair_sub hF) (gradient_pair_smul hF) D hD E hRD
    (fun N hN σ hσ v hv hg => @hRint N N hN σ v hσ hv hg)
    (by simpa only [E, S, one_mul] using hbP)
    (by simpa only [E, S, neg_mul, one_mul] using hbM)
    (fun f hf w hw => hR4 f hf.1 hf.2 η (hφLp.ae_eq hη.symm) w
      (hw.trans (hη.mono fun x hx => congrArg (f (u x) * ·) hx.symm)) φ hηt)
  have heq_diff (h : ℝ → ℝ) : (fun x : ↥(P.carrier Ω) => h (ut₀ x) * φ x) =ᵐ[μd₀.variation]
      fun x => h (ut x) * φ x :=
    hUt'.mono fun x hx => congrArg (fun s => h s * φ x) hx
  have hAeq (w : ↥(P.testSubmodule Ω p)) :
      (fun x => dot (B x (G x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) =ᵐ[m] A w :=
    hGident.mono fun x hx => congrArg (fun z => dot z (WithLp.ofLp ((w : SobolevSpace Ω p).grad
        x))) hx
  have hDeq : (fun x => dot (B x (G x)) (H x)) =ᵐ[m] D :=
    hGident.mono fun x hx => congrArg (fun z => dot z (H x)) hx
  refine ⟨?_, ?_, ?_⟩
  · intro h hL hb hc hp' hm' htp htm
    obtain ⟨hex, htest⟩ := htail h hL hb hc hp' hm' htp htm
    refine ⟨hex, fun w hw => ?_⟩
    obtain ⟨hi, hd, he⟩ := htest w hw
    refine ⟨hi.congr (hAeq w).symm, hd.congr (heq_diff h), (integral_congr_ae (hAeq w)).trans ?_⟩
    rwa [VectorMeasure.integral_congr_ae (heq_diff h)] at he
  · have hD₁ := distribution_from_one hdec₀ ℒ φc hφc (A := A) (D := D)
      (fun z hz => ((sobolev_ofLp_grad_ae_eq (hz.trans hη.symm)).trans hηg).mono
        fun x hx => congrArg (dot (hF x)) hx)
      (htail (fun _ => 1) ⟨0, LipschitzWith.const _⟩ ⟨1, fun _ => abs_one.le⟩
        (by rw [deriv_const']; exact HasCompactSupport.zero)
        1 1 tendsto_const_nhds tendsto_const_nhds)
    exact ⟨hD.congr hDeq.symm, hD₁.1, fun w hw => (integral_congr_ae hDeq).trans (hD₁.2 w hw)⟩
  · intro κ ℓ hℓ _ σ hσ
    obtain ⟨v, hv, hg⟩ := hRtest κ ℓ hℓ σ hσ
    have hEeq :
        (fun x => {y | κ < σ * u y ∧ σ * u y < κ + ℓ}.indicator
          (fun y => φ y * dot (B y (G y)) (G y)) x) =ᵐ[m] E κ ℓ σ :=
      indicator_energy_congr hGae
    have hRD_eq : (fun x => R κ ℓ hℓ σ (u x) * dot (B x (G x)) (H x)) =ᵐ[m]
        fun x => R κ ℓ hℓ σ (u x) * D x :=
      hDeq.mono fun x hx => congrArg (fun q => R κ ℓ hℓ σ (u x) * q) hx
    obtain ⟨hsupp, hpp, hmm⟩ := ramp_tail_properties κ ℓ hℓ hσ
    obtain ⟨_, hd, hI⟩ := (htail (R κ ℓ hℓ σ) (ramp_lipschitz κ ℓ hℓ σ)
      ⟨1, fun _ => ramp_bounded κ ℓ hℓ _⟩ hsupp _ _ hpp hmm).2 _ (hRv hv)
    refine ⟨(hE κ ℓ σ hℓ hσ).congr hEeq.symm, (hRD κ ℓ hℓ σ).congr hRD_eq.symm,
      hd.congr (heq_diff _), ⟨T v, hRv hv⟩, fun w hw => ?_⟩
    have hwEq : w = T v := htest_eq (hw.trans (hRv hv).symm)
    exact strip_algebra hσ ((hRint hσ hv hg).2.symm.trans hI)
      (integral_congr_ae hEeq) (integral_congr_ae hRD_eq).symm
      (VectorMeasure.integral_congr_ae (heq_diff (R κ ℓ hℓ σ))) (congrArg ℒ hwEq.symm)
      (apply_ite (fun τ : Measure ↥(P.carrier Ω) => ∫ x, φ x ∂τ) (σ = 1) _ _).symm

end TailTestIdentity

end PLaplace.Paper

end
