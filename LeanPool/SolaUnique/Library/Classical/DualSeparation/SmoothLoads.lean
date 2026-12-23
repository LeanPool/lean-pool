/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.DualSeparation.Annihilator
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Data.EReal.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.ConjugateExponent
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics

/-!
# Density of smooth density loads in the dual of the test space

On a bounded open `Ω ⊆ ℝⁿ` and `1 < p < ∞`, the functionals `v ↦ ∫_Ω f · val v` with
`f ∈ C^∞_c(Ω)` are norm dense in the dual of the test space `V = P.testSubmodule Ω p`
`PLaplace.dense_smooth_density_loads`.

* `H3_valueCLM`: the value map `W^{1,p}(Ω) → Lᵖ(Ω)` as a continuous linear map.
* `H3_exists_load`: each `f ∈ C^∞_c(Ω)` defines a continuous load `v ↦ ∫_Ω f · val v` on any
  subspace `V` of `W^{1,p}(Ω)`, by the Hölder pairing of `Lᵖ(Ω)` with the conjugate exponent.
* `H3_loadSubmodule`: these loads form a submodule of `V'` (the tests are a vector space and the
  integrands are integrable by Hölder, `H3_integrable_mul`).
* `H3_eq_zero_of_annihilated`: a `v ∈ W^{1,p}(Ω)` with `∫_Ω f · val v = 0` for every test `f` is
  zero: `val v = 0` a.e. in `Ω` by the fundamental lemma, so the weak-gradient identity gives
  `∫_Ω (grad v)ᵢ φ = 0` for all tests, and `grad v = 0` a.e. `weakGradient_ae_eq`.
* `H3_dense_of_reflexive`: for a complete reflexive `V ⊆ W^{1,p}(Ω)` the loads are dense, by
  `dense_dual_submodule_iff_annihilator`. The target applies it to `W^{1,p}_0(Ω)`
  (`reflexive_w1pZero`, `completeSpace_w1pZero`) and to `⊤` (`reflexive_of_isClosed_submodule`
  with `reflexive_w1p`).
-/

public section

open MeasureTheory

namespace PLaplace

section H3Helpers

open Filter
open scoped ContDiff

/-- The value map `W^{1,p}(Ω) → Lᵖ(Ω)`, `w ↦ w.value`, as a continuous linear map. -/
@[expose] noncomputable def H3_valueCLM {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] :
    SobolevSpace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
  { toFun := fun w => w.value
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (continuous_fst.comp (WithLp.prod_continuous_ofLp _ _ _)).comp
      continuous_subtype_val }

theorem H3_valueCLM_apply {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace Ω p) : H3_valueCLM Ω p w = w.value :=
  rfl

/-- A smooth Dirichlet test lies in every `Lᵠ(Ω)`. -/
theorem H3_memLp_test {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : Problem.dirichlet.IsSmoothTest Ω f) (q : ENNReal) :
    MemLp f q (volume.restrict (Ω : Set (Fin n → ℝ))) :=
  (hf.1.continuous.memLp_of_hasCompactSupport hf.2.1).restrict _

/-- Hölder: a smooth test times the value of a Sobolev element is integrable on `Ω`. -/
theorem H3_integrable_mul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {f : (Fin n → ℝ) → ℝ} (hf : Problem.dirichlet.IsSmoothTest Ω f)
    (w : SobolevSpace Ω p) :
    Integrable (fun x => f x * w.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have h := memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
    (Lp.memLp w.value) (H3_memLp_test hf (ENNReal.ofReal p).conjExponent))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

/-- Each smooth test `f` defines a continuous load `v ↦ ∫_Ω f · val v` on any subspace of
`W^{1,p}(Ω)`. -/
theorem H3_exists_load {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (V : Submodule ℝ (SobolevSpace Ω p)) {f : (Fin n → ℝ) → ℝ}
    (hf : Problem.dirichlet.IsSmoothTest Ω f) :
    ∃ ℓ : StrongDual ℝ V, ∀ v : V,
      ℓ v = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (v : SobolevSpace Ω p).value x := by
  have : Fact (1 ≤ (ENNReal.ofReal p).conjExponent) :=
    ⟨one_le_conjExponent (ENNReal.ofReal p)⟩
  have hfL := H3_memLp_test hf (ENNReal.ofReal p).conjExponent
  refine ⟨(((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (Ω : Set (Fin n → ℝ)))
      (ENNReal.ofReal p) (ENNReal.ofReal p).conjExponent).flip (hfL.toLp f)).comp
      ((H3_valueCLM Ω p).comp V.subtypeL), fun v => ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hfL.coeFn_toLp] with x hx
  rw [hx]
  simp [H3_valueCLM_apply, mul_comm]

theorem H3_isSmoothTest_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → ℝ} (hf : Problem.dirichlet.IsSmoothTest Ω f)
    (hg : Problem.dirichlet.IsSmoothTest Ω g) :
    Problem.dirichlet.IsSmoothTest Ω (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    ((closure_mono (Function.support_add f g)).trans closure_union.le).trans
      (Set.union_subset hf.2.2 hg.2.2)⟩

theorem H3_isSmoothTest_const_mul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : Problem.dirichlet.IsSmoothTest Ω f) (c : ℝ) :
    Problem.dirichlet.IsSmoothTest Ω (fun x => c * f x) :=
  ⟨contDiff_const.mul hf.1, hf.2.1.mul_left, tsupport_mul_subset_right.trans hf.2.2⟩

/-- The smooth density loads on a subspace `V` of `W^{1,p}(Ω)` form a submodule of `V'`. -/
noncomputable def H3_loadSubmodule {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (V : Submodule ℝ (SobolevSpace Ω p)) : Submodule ℝ (StrongDual ℝ V) where
  carrier := {ℓ : StrongDual ℝ V | ∃ f : (Fin n → ℝ) → ℝ,
      Problem.dirichlet.IsSmoothTest Ω f ∧
      ∀ v : V, ℓ v = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (v : SobolevSpace Ω p).value x}
  zero_mem' := ⟨0, isSmoothTest_zero Problem.dirichlet Ω, fun v => by simp⟩
  add_mem' := by
    rintro ℓ₁ ℓ₂ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
    refine ⟨f₁ + f₂, H3_isSmoothTest_add hf₁ hf₂, fun v => ?_⟩
    rw [add_apply, h₁, h₂,
      ← integral_add (H3_integrable_mul hf₁ _) (H3_integrable_mul hf₂ _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  smul_mem' := by
    rintro c ℓ ⟨f, hf, h⟩
    refine ⟨fun x => c * f x, H3_isSmoothTest_const_mul hf c, fun v => ?_⟩
    rw [smul_apply, h, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring

/-- On a bounded `Ω`, an `Lᵖ(Ω)` class (`1 ≤ p`) is locally integrable on `Ω`. -/
theorem H3_locallyIntegrableOn {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {E : Type*} [NormedAddCommGroup E]
    {P : ENNReal} (hP : 1 ≤ P) {u : (Fin n → ℝ) → E}
    (hu : MemLp u P (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    LocallyIntegrableOn u (Ω : Set (Fin n → ℝ)) volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  exact IntegrableOn.locallyIntegrableOn (hu.integrable hP)

/-- A Sobolev value annihilated by all smooth tests vanishes a.e. in `Ω`. -/
theorem H3_value_ae_eq_zero {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (w : SobolevSpace Ω p)
    (h : ∀ f : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f →
      ∫ x in (Ω : Set (Fin n → ℝ)), f x * w.value x = 0) :
    (w.value : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] 0 := by
  have hΩo : IsOpen (Ω : Set (Fin n → ℝ)) := Ω.isOpen
  have h0 := hΩo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (H3_locallyIntegrableOn hΩ Fact.out (Lp.memLp w.value)) (fun g hg hgc hgs => by
      rw [← h g ⟨hg, hgc, hgs⟩, setIntegral_eq_integral_of_forall_compl_eq_zero]
      · rfl
      · intro x hx
        simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hgs h))])
  rw [EventuallyEq, ae_restrict_iff' hΩo.measurableSet]
  filter_upwards [h0] with x hx hxΩ
  exact hx hxΩ

/-- A Sobolev element annihilated by all smooth density loads is zero. -/
theorem H3_eq_zero_of_annihilated {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (w : SobolevSpace Ω p)
    (h : ∀ f : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f →
      ∫ x in (Ω : Set (Fin n → ℝ)), f x * w.value x = 0) :
    w = 0 := by
  have hu := H3_value_ae_eq_zero hΩ w h
  have hP : (1 : ENNReal) ≤ ENNReal.ofReal p := Fact.out
  have hw : HasWeakGradient Ω (⇑w.value) (fun x i => w.grad x i) := w.2
  have hG : (fun x i => w.grad x i) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun _ => (0 : Fin n → ℝ) := by
    refine weakGradient_ae_eq (fun i => ?_) (fun i => ?_) (fun i φ hφ hc hs => ?_)
    · exact H3_locallyIntegrableOn hΩ hP
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp_memLp'
          (Lp.memLp w.grad))
    · simpa using (locallyIntegrableOn_zero (μ := volume) (s := (Ω : Set (Fin n → ℝ))))
    · obtain ⟨-, -, hI⟩ := hw i φ hφ hc hs
      have hz : ∫ x in (Ω : Set (Fin n → ℝ)), w.value x * fderiv ℝ φ x (Pi.single i 1) = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
        · simp
        · filter_upwards [hu] with x hx
          simp [hx]
      rw [hz, eq_comm, neg_eq_zero] at hI
      simpa using hI
  have h1 : w.value = 0 := Lp.ext (hu.trans (Lp.coeFn_zero _ _ _).symm)
  have h2 : w.grad = 0 := by
    refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    filter_upwards [hG] with x hx
    rw [Pi.zero_apply]
    ext i
    simpa using congrFun hx i
  refine Subtype.ext (WithLp.ofLp_injective _ ?_)
  exact Prod.ext h1 h2

/-- For a complete reflexive subspace `V` of `W^{1,p}(Ω)` on a bounded `Ω`, the smooth density
loads are dense in `V'`. -/
theorem H3_dense_of_reflexive {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (V : Submodule ℝ (SobolevSpace Ω p)) [CompleteSpace V]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V)) :
    Dense {ℓ : StrongDual ℝ V | ∃ f : (Fin n → ℝ) → ℝ,
      Problem.dirichlet.IsSmoothTest Ω f ∧
      ∀ v : V, ℓ v = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (v : SobolevSpace Ω p).value x} := by
  refine (@dense_dual_submodule_iff_annihilator V (Submodule.normedAddCommGroup V)
    (Submodule.normedSpace V) _ hV (H3_loadSubmodule Ω p V)).2 fun v hv => ?_
  have h : ∀ f : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f →
      ∫ x in (Ω : Set (Fin n → ℝ)), f x * (v : SobolevSpace Ω p).value x = 0 := by
    intro f hf
    obtain ⟨ℓ, hℓ⟩ := H3_exists_load V hf
    rw [← hℓ v]
    exact hv ⟨ℓ, f, hf, hℓ⟩
  exact Subtype.ext (H3_eq_zero_of_annihilated hΩ _ h)

end H3Helpers

/-- On a bounded open `Ω` and `1 < p < ∞`, the functionals `v ↦ ∫_Ω f · val v`, `f ∈ C^∞_c(Ω)`, are
norm dense in the dual of `W^{1,p}_0(Ω)` (Dirichlet) and of `W^{1,p}(Ω)` (Neumann). -/
theorem dense_smooth_density_loads {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    Dense {ℓ : StrongDual ℝ (P.testSubmodule Ω p) | ∃ f : (Fin n → ℝ) → ℝ,
      Problem.dirichlet.IsSmoothTest Ω f ∧
      ∀ v : P.testSubmodule Ω p,
        ℓ v = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (v : SobolevSpace Ω p).value x} := by
  cases P with
  | dirichlet =>
    have : CompleteSpace (Problem.dirichlet.testSubmodule Ω p) := completeSpace_w1pZero Ω p
    exact H3_dense_of_reflexive hΩ _ (reflexive_w1pZero Ω p hp)
  | neumann =>
    have hc : IsClosed ((⊤ : Submodule ℝ (SobolevSpace Ω p)) : Set (SobolevSpace Ω p)) := by
      simp
    have : CompleteSpace (Problem.neumann.testSubmodule Ω p) := hc.isComplete.completeSpace_coe
    exact H3_dense_of_reflexive hΩ _
      (reflexive_of_isClosed_submodule (reflexive_w1p Ω p hp) ⊤ (by simp))

end PLaplace

end
