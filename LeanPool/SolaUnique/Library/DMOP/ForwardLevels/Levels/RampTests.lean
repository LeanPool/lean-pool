/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityRepresentatives
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Dual
public import LeanPool.SolaUnique.Library.Sobolev.Product.BoundedZero

/-!
# Smooth flux tests and level ramps

Build the smooth-test functionals and establish gradient identities for
products with Lipschitz level ramps.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

open scoped ZeroAtInfty NNReal CompactlySupported BoundedContinuousFunction

/-! ### Smooth tests and flux functionals -/

/-- Two Sobolev elements on a bounded `Ω` with a.e. equal values are equal. -/
theorem DL1_ext_of_value {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {v w : SobolevSpace Ω p}
    (h : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) : v = w := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq_of_isBounded hΩ v w h))

/-- A smooth test, restricted to the Dirichlet carrier `Ω`, as an element of `C₀(Ω)`. -/
@[expose] noncomputable def dl1TestC0 {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (φ : (Fin n → ℝ) → ℝ) (hφ : Problem.dirichlet.IsSmoothTest Ω φ) :
    C₀(↥(Problem.dirichlet.carrier Ω), ℝ) where
  toFun := fun x => φ x
  continuous_toFun := hφ.1.continuous.comp continuous_subtypeVal
  zero_at_infty' := by
    have hψcs : HasCompactSupport (fun x : Problem.dirichlet.carrier Ω => φ x) := by
      have hT : IsCompact (Subtype.val ⁻¹' tsupport φ : Set (Problem.dirichlet.carrier Ω)) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
        convert hφ.2.1.isCompact using 1
        exact Set.inter_eq_right.2 hφ.2.2
      exact hT.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset_preimage φ continuous_subtypeVal)
    exact hψcs.is_zero_at_infty

/-- Every element of the span of the smooth tests in `C₀(Ω)` is the restriction of a smooth
test. -/
theorem DL1_span_tests {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))
    (hf : f ∈ smoothTestSubmodule Problem.dirichlet Ω hΩ) :
    ∃ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ ∧
      ∀ x : ↥(Problem.dirichlet.carrier Ω), f x = φ x := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, fun x => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨φ, hφ, hφx⟩ := hf
    obtain ⟨ψ, hψ, hψx⟩ := hg
    refine ⟨fun z => φ z + ψ z, ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
      (tsupport_add φ ψ).trans (Set.union_subset hφ.2.2 hψ.2.2)⟩, fun x => ?_⟩
    rw [add_apply, hφx, hψx]
  | smul c f _ hf =>
    obtain ⟨φ, hφ, hφx⟩ := hf
    refine ⟨fun z => c * φ z, ⟨contDiff_const.mul hφ.1, hφ.2.1.mul_left,
      tsupport_mul_subset_right.trans hφ.2.2⟩, fun x => ?_⟩
    rw [smul_apply, hφx, smul_eq_mul]

/-- The functional `φ ↦ ∫ A·∇φ` only sees the values of `φ` on `Ω`. -/
theorem DL1_flux_congr {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (A : (Fin n → ℝ) → (Fin n → ℝ))
    {φ ψ : (Fin n → ℝ) → ℝ} (h : ∀ x ∈ (Ω : Set (Fin n → ℝ)), φ x = ψ x) :
    ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => ?_
  have he : φ =ᶠ[𝓝 x] ψ := Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) h
  simp only [he.fderiv_eq]

/-- Additivity of `φ ↦ ∫ A·∇φ` on smooth tests. -/
theorem DL1_flux_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (A : (Fin n → ℝ) → (Fin n → ℝ))
    {φ ψ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφi : Integrable (fun x => dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hψi : Integrable (fun x => dot (A x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ (fun z => φ z + ψ z) x
        (Pi.single i 1)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1))) +
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
  rw [← integral_add hφi hψi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hD : (fun i => fderiv ℝ (fun z => φ z + ψ z) x (Pi.single i 1)) =
      (fun i => fderiv ℝ φ x (Pi.single i 1)) + fun i => fderiv ℝ ψ x (Pi.single i 1) := by
    rw [show (fun z => φ z + ψ z) = φ + ψ from rfl,
      fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
    rfl
  simp only [hD, PLaplace.dot_add_right]

/-- Homogeneity of `φ ↦ ∫ A·∇φ` on smooth tests. -/
theorem DL1_flux_smul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (A : (Fin n → ℝ) → (Fin n → ℝ))
    (c : ℝ) {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ (fun z => c * φ z) x
        (Pi.single i 1)) =
      c * ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hD : (fun i => fderiv ℝ (fun z => c * φ z) x (Pi.single i 1)) =
      c • fun i => fderiv ℝ φ x (Pi.single i 1) := by
    rw [fderiv_const_mul (hφ.differentiable (by simp) x)]
    rfl
  simp only [hD, PLaplace.dot_smul]

/-- The measure of a flux functional: if `|∫ A·∇φ| ≤ C L` for all smooth tests with `|φ| ≤ L`,
then `∫ A·∇φ = ∫ φ dλ` for a finite signed measure `λ` on `Ω` of total variation at most `C`
by Riesz representation and density of smooth tests. -/
theorem DL1_measure_of_bound {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (A : (Fin n → ℝ) → (Fin n → ℝ))
    (hA : ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ →
      Integrable (fun x => dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ → ∀ L : ℝ, 0 < L →
      (∀ x, |φ x| ≤ L) →
      |∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤ C * L) :
    ∃ s : SignedMeasure ↥(Problem.dirichlet.carrier Ω),
      (∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ x ∂<•s) ∧
      s.totalVariation.real Set.univ ≤ C := by
  choose φf hφf hφfx using fun f : smoothTestSubmodule Problem.dirichlet Ω hΩ =>
    DL1_span_tests hΩ f f.property
  have hval : ∀ (f : smoothTestSubmodule Problem.dirichlet Ω hΩ) (x : Fin n → ℝ)
      (hx : x ∈ (Ω : Set (Fin n → ℝ))),
      φf f x = (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ)) ⟨x, hx⟩ := fun f x hx =>
    (hφfx f ⟨x, hx⟩).symm
  let T : smoothTestSubmodule Problem.dirichlet Ω hΩ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (A x) (fun i => fderiv ℝ (φf f) x (Pi.single i 1))
      map_add' := fun f g => by
        rw [DL1_flux_congr A (ψ := fun z => φf f z + φf g z) fun x hx => by
          rw [hval _ x hx, hval f x hx, hval g x hx]
          rfl]
        exact DL1_flux_add A (hφf f).1 (hφf g).1 (hA _ (hφf f)) (hA _ (hφf g))
      map_smul' := fun c f => by
        rw [DL1_flux_congr A (ψ := fun z => c * φf f z) fun x hx => by
          rw [hval _ x hx, hval f x hx]
          rfl]
        exact DL1_flux_smul A c (hφf f).1 }
  have hT : ∀ f, |T f| ≤ (C.toNNReal : ℝ) * ‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ := by
    intro f
    rw [Real.coe_toNNReal C hC0]
    have hb : ∀ x, |φf f x| ≤ ‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ := by
      intro x
      by_cases hx : x ∈ (Ω : Set (Fin n → ℝ))
      · rw [hval f x hx, ← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm
          (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ)).toBCF ⟨x, hx⟩
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((hφf f).2.2 h)), abs_zero]
        exact norm_nonneg _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := hC _ (hφf f) (‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ + ε / (C + 1))
      (by positivity) fun x => (hb x).trans (le_add_of_nonneg_right (by positivity))
    have h2 : C * (ε / (C + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc |T f| ≤ C * (‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ + ε / (C + 1)) := h
      _ ≤ _ := by rw [mul_add]; linarith
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) :=
    show LocallyCompactSpace ↥(Ω : Set (Fin n → ℝ)) from Ω.isOpen.locallyCompactSpace
  obtain ⟨s, hs, hsC, -⟩ := Radon.existsUnique_of_dense_tests _
    (dense_smooth_testSpace Problem.dirichlet Ω hΩ) T C.toNNReal hT
  refine ⟨s, fun φ hφ => ?_, by rwa [Real.coe_toNNReal C hC0] at hsC⟩
  have hmem : dl1TestC0 φ hφ ∈ smoothTestSubmodule Problem.dirichlet Ω hΩ :=
    Submodule.subset_span ⟨φ, hφ, fun x => rfl⟩
  have h1 := hs ⟨_, hmem⟩
  have h2 : T ⟨_, hmem⟩ = ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)) :=
    DL1_flux_congr A fun x hx => by rw [hval _ x hx]; rfl
  rw [← h2, ← h1]
  rfl

/-- Weak gradients add. -/
theorem DL1_hasWeakGradient_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)} (hu : HasWeakGradient Ω u G)
    (hv : HasWeakGradient Ω v H) :
    HasWeakGradient Ω (fun x => u x + v x) (fun x => G x + H x) := by
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := hu i φ hφ hc hs
  obtain ⟨h1', h2', h3'⟩ := hv i φ hφ hc hs
  refine ⟨?_, ?_, ?_⟩
  · exact (h1.add h1').congr (Eventually.of_forall fun x => by simp [add_mul])
  · exact (h2.add h2').congr (Eventually.of_forall fun x => by simp [add_mul])
  · simp only [add_mul, Pi.add_apply]
    rw [integral_add h1 h1', integral_add h2 h2', h3, h3']
    ring

/-- Two integrable weak gradients of one function agree a.e. -/
theorem DL1_weakGradient_ae_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)} (hG : HasWeakGradient Ω f G)
    (hH : HasWeakGradient Ω f H) (hGi : Integrable G (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hHi : Integrable H (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H := by
  have hi : ∀ i, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), G x i = H x i := by
    intro i
    have hGi' : Integrable (fun x => G x i) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hGi
    have hHi' : Integrable (fun x => H x i) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hHi
    have h0 := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := volume.restrict (Ω : Set (Fin n → ℝ))) (f := fun x => G x i - H x i)
      ((hGi'.sub hHi').locallyIntegrable.locallyIntegrableOn _) (fun g hg hgc hgs => by
        obtain ⟨-, hGg, hGe⟩ := hG i g hg hgc hgs
        obtain ⟨-, hHg, hHe⟩ := hH i g hg hgc hgs
        have heq : ∫ x in (Ω : Set (Fin n → ℝ)), G x i * g x =
            ∫ x in (Ω : Set (Fin n → ℝ)), H x i * g x := by linarith
        calc ∫ x, g x • (G x i - H x i) ∂(volume.restrict (Ω : Set (Fin n → ℝ))) =
            ∫ x in (Ω : Set (Fin n → ℝ)), (G x i * g x - H x i * g x) :=
              integral_congr_ae (Eventually.of_forall fun x => by
                simp only [smul_eq_mul]
                ring)
          _ = 0 := by rw [integral_sub hGg hHg, heq, sub_self])
    filter_upwards [h0, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    exact sub_eq_zero.1 (hx hxΩ)
  filter_upwards [ae_all_iff.2 hi] with x hx
  funext i
  exact hx i

/-- Locality of the weak gradient: a `W^{1,1}(Ω)` function has gradient zero a.e. on its zero
set. -/
theorem DL1_grad_eq_zero {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ}
    {Df : (Fin n → ℝ) → (Fin n → ℝ)} (hf : MemSobolev Ω 1 le_rfl f Df) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), f x = 0 → Df x = 0 := by
  set F₁ : ℝ → ℝ := fun t => max t 0 with hF₁
  set F₂ : ℝ → ℝ := fun t => min t 0 with hF₂
  have hL₁ : LipschitzWith 1 F₁ := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [F₁, Real.dist_eq] using abs_max_sub_max_le_abs a b 0
  have hL₂ : LipschitzWith 1 F₂ := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [F₂, Real.dist_eq] using abs_min_sub_min_le_max a 0 b 0
  have hm₁ : MemLp (F₁ ∘ f) (ENNReal.ofReal 1) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hf.1.of_le (hL₁.continuous.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        simp only [Function.comp_apply, Real.norm_eq_abs, F₁]
        rcases le_total (f x) 0 with h | h
        · rw [max_eq_right h, abs_zero]
          exact abs_nonneg _
        · rw [max_eq_left h])
  have hm₂ : MemLp (F₂ ∘ f) (ENNReal.ofReal 1) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hf.1.of_le (hL₂.continuous.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        simp only [Function.comp_apply, Real.norm_eq_abs, F₂]
        rcases le_total (f x) 0 with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, abs_zero]
          exact abs_nonneg _)
  have h₁ := lipschitz_comp_jet le_rfl hf hL₁ hm₁
  have h₂ := lipschitz_comp_jet le_rfl hf hL₂ hm₂
  have hsum := DL1_hasWeakGradient_add h₁.2.2 h₂.2.2
  have hfun : (fun x => (F₁ ∘ f) x + (F₂ ∘ f) x) = f := by
    funext x
    simp only [Function.comp_apply, F₁, F₂]
    have := max_add_min (f x) 0
    linarith
  rw [hfun] at hsum
  have hone : ENNReal.ofReal 1 = 1 := ENNReal.ofReal_one
  have hDi : Integrable Df (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_one_iff_integrable.1 (hone ▸ hf.2.1)
  have hSi : Integrable (fun x => deriv F₁ (f x) • Df x + deriv F₂ (f x) • Df x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (memLp_one_iff_integrable.1 (hone ▸ h₁.2.1)).add
      (memLp_one_iff_integrable.1 (hone ▸ h₂.2.1))
  filter_upwards [DL1_weakGradient_ae_eq hf.2.2 hsum hDi hSi] with x hx h0
  rw [hx, h0]
  have e₁ : deriv F₁ 0 = 0 := deriv_posPart_zero
  have e₂ : deriv F₂ 0 = 0 := deriv_negPart_zero
  rw [e₁, e₂]
  simp

/-! ### Level sets, ramps and product tests -/

/-- A truncation below its height is the identity. -/
theorem DL1_trunc_of_abs_lt {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : |t| < m) : trunc m hm t = t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  unfold trunc
  rw [min_eq_left h2.le, max_eq_right h1.le]

/-- A truncation is bounded by its height. -/
theorem DL1_abs_trunc_le {m : ℝ} (hm : 0 < m) (t : ℝ) : |trunc m hm t| ≤ m :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The gradient `G` of a compatible truncation representative vanishes a.e. on every level set
`{u = c}`: locality of the weak gradient of `T_m u - c`, `m = |c| + 1`. -/
theorem DL1_grad_zero_level {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : TruncationRep hn Ω hΩ p hp u G U) (c : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), u x = c → G x = 0 := by
  have hm : 0 < |c| + 1 := by positivity
  obtain ⟨v, -, hvv, hvg, -⟩ := hT.2.2.2.2 (|c| + 1) hm
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp.le
  have hval : MemLp (fun x => v.value x - c) (ENNReal.ofReal 1)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((Lp.memLp v.value).mono_exponent hp1).sub (memLp_const c)
  have hgrad : MemLp (fun x => WithLp.ofLp (v.grad x)) (ENNReal.ofReal 1)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      (Lp.memLp v.grad)).mono_exponent hp1
  have hw : HasWeakGradient Ω (fun x => v.value x - c) (fun x => WithLp.ofLp (v.grad x)) := by
    have h1 : HasWeakGradient Ω (⇑v.value) (fun x i => v.grad x i) := v.property
    have h2 := hasWeakGradient_of_contDiff (Ω := Ω) (contDiff_const (c := -c))
    refine hasWeakGradient_congr_of_aeEq (DL1_hasWeakGradient_add h1 h2)
      (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · simp [sub_eq_add_neg]
    · funext i
      simp
  have h0 := DL1_grad_eq_zero (Ω := Ω) ⟨hval, hgrad, hw⟩
  filter_upwards [h0, hvv, hvg] with x h1 h2 h3 hux
  have hlt : |u x| < |c| + 1 := by rw [hux]; linarith
  have e1 : ({x | |u x| < |c| + 1}.indicator G x) = G x :=
    Set.indicator_of_mem (show x ∈ {x | |u x| < |c| + 1} from hlt) _
  rw [← e1, ← h3]
  refine h1 ?_
  rw [h2, DL1_trunc_of_abs_lt hm hlt, hux, sub_self]

/-- The ramp `t ↦ max 0 (min 1 ((t - a) / (b - a)))`: `0` below `a`, `1` above `b`. -/
@[expose] noncomputable def dl1Cut (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

theorem DL1_cut_nonneg (a b t : ℝ) : 0 ≤ dl1Cut a b t := le_max_left _ _

theorem DL1_cut_le_one (a b t : ℝ) : dl1Cut a b t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem DL1_cut_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : dl1Cut a b t = 0 := by
  unfold dl1Cut
  have : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans this)

theorem DL1_cut_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : dl1Cut a b t = 1 := by
  unfold dl1Cut
  have : 1 ≤ (t - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem DL1_cut_mid {a b t : ℝ} (hab : a < b) (h1 : a ≤ t) (h2 : t ≤ b) :
    dl1Cut a b t = (t - a) / (b - a) := by
  unfold dl1Cut
  have e1 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  have e2 : (t - a) / (b - a) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [min_eq_right e2, max_eq_right e1]

theorem DL1_continuous_cut (a b : ℝ) : Continuous (dl1Cut a b) := by
  unfold dl1Cut
  fun_prop

theorem DL1_lipschitz_cut {a b : ℝ} (hab : a < b) :
    LipschitzWith (Real.toNNReal (b - a)⁻¹) (dl1Cut a b) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.2 (by linarith))]
  unfold dl1Cut
  have h1 := abs_max_sub_max_le_abs (min 1 ((s - a) / (b - a))) (min 1 ((t - a) / (b - a))) 0
  have h2 := abs_min_sub_min_le_max (1 : ℝ) ((s - a) / (b - a)) 1 ((t - a) / (b - a))
  have h3 : |(s - a) / (b - a) - (t - a) / (b - a)| = (b - a)⁻¹ * |s - t| := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < b - a), sub_sub_sub_cancel_right,
      div_eq_inv_mul]
  rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
  rw [sub_self, abs_zero, h3] at h2
  have h4 : max 0 ((b - a)⁻¹ * |s - t|) = (b - a)⁻¹ * |s - t| :=
    max_eq_right (mul_nonneg (inv_nonneg.2 (by linarith)) (abs_nonneg _))
  rw [h4] at h2
  exact h1.trans h2

/-- The ramp has derivative `(b - a)⁻¹` on `(a, b)` and `0` off `[a, b]`. -/
theorem DL1_hasDerivAt_cut {a b t : ℝ} (hab : a < b) (hta : t ≠ a) (htb : t ≠ b) :
    HasDerivAt (dl1Cut a b) (if a < t ∧ t < b then (b - a)⁻¹ else 0) t := by
  rcases lt_or_gt_of_ne hta with h | h
  · have hev : dl1Cut a b =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact DL1_cut_of_le hab (le_of_lt hs)
    have hc : ¬ (a < t ∧ t < b) := fun h' => by linarith [h'.1]
    simp only [hc, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne htb with h' | h'
    · have hev : dl1Cut a b =ᶠ[𝓝 t] fun s => (s - a) / (b - a) := by
        filter_upwards [Ioo_mem_nhds h h'] with s hs
        exact DL1_cut_mid hab hs.1.le hs.2.le
      have hc : a < t ∧ t < b := ⟨h, h'⟩
      simp only [hc, and_self, ↓reduceIte]
      have hd := ((hasDerivAt_id t).sub_const a).div_const (b - a)
      rw [one_div] at hd
      exact hd.congr_of_eventuallyEq hev
    · have hev : dl1Cut a b =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h'] with s hs
        exact DL1_cut_of_ge hab (le_of_lt hs)
      have hc : ¬ (a < t ∧ t < b) := fun h'' => by linarith [h''.2]
      simp only [hc, ↓reduceIte]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

/-- For `m > 0`, a Lipschitz `h` and a smooth test `ψ`, the product `h(T_m u) ψ` is a bounded
element of `W^{1,p}_0(Ω)` with gradient `h'(T_m u) ψ 1_{|u| < m} G + h(T_m u) Dψ` by the chain
rule and the bounded zero-trace product rule. -/
theorem DL1_test {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {m : ℝ} (hm : 0 < m)
    (v : SobolevSpace Ω p)
    (hvv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc m hm (u x)))
    (hvg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < m}.indicator G)
    {h : ℝ → ℝ} {K : NNReal} (hh : LipschitzWith K h)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∃ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p ∧
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => h (trunc m hm (u x)) * ψ x) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => (deriv h (trunc m hm (u x)) * ψ x) • {x | |u x| < m}.indicator G x +
          h (trunc m hm (u x)) • (fun i => fderiv ℝ ψ x (Pi.single i 1))) := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hB : ∀ t : ℝ, |t| ≤ m → |h t| ≤ |h 0| + K * m := by
    intro t ht
    have h1 := hh.dist_le_mul t 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have h2 : |h t| ≤ |h 0| + |h t - h 0| := by
      have := abs_add_le (h 0) (h t - h 0)
      rwa [add_sub_cancel] at this
    nlinarith [K.coe_nonneg]
  have hsob : MemSobolev Ω p hp1 v.value (fun x => WithLp.ofLp (v.grad x)) :=
    ⟨Lp.memLp _, (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      (Lp.memLp v.grad), v.property⟩
  have hhv : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      |h (v.value x)| ≤ |h 0| + K * m := by
    filter_upwards [hvv] with x hx
    rw [hx]
    exact hB _ (DL1_abs_trunc_le hm _)
  have hcm : MemLp (h ∘ v.value) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    MemLp.of_bound (hh.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (|h 0| + K * m) (hhv.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
  obtain ⟨c, hcv, hcg⟩ := exists_sobolev_of_memSobolev hp1 (lipschitz_comp_jet hp1 hsob hh hcm)
  -- the factor `ψ`
  obtain ⟨C1, hC1⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨C2, hC2⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv (𝕜 := ℝ))
  set C := max C1 C2
  have hψC : ∀ x, |ψ x| ≤ C := fun x => by
    rw [← Real.norm_eq_abs]; exact (hC1 x).trans (le_max_left _ _)
  have hDψC : ∀ x, ‖fderiv ℝ ψ x‖ ≤ C := fun x => (hC2 x).trans (le_max_right _ _)
  obtain ⟨b, hbv, hbg⟩ :=
    exists_sobolev_of_memSobolev hp1 (memSobolev_of_bounded_smooth hΩ hp1 hψ hψC hDψC)
  have hb0 : b ∈ zeroTraceSubspace Ω p :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ, hψ, hψc, hψs, hbv, hbg⟩)
  have hbtop : MemLp b.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) C (hbv.mono fun x hx => by
      rw [hx, Real.norm_eq_abs]; exact hψC x)
  have hctop : MemLp c.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) (|h 0| + K * m)
      ((hcv.and hhv).mono fun x hx => by
        rw [hx.1, Real.norm_eq_abs]; exact hx.2)
  obtain ⟨z, hz⟩ := mul_memW10_of_bounded ⟨b, hb0⟩ c hbtop hctop
  refine ⟨z, z.property, ?_, ?_, ?_⟩
  · refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (C * (|h 0| + K * m))
      ((hz.1.and (hbv.and (hcv.and hhv))).mono fun x hx => ?_)
    rw [hx.1, Real.norm_eq_abs, abs_mul, hx.2.1, hx.2.2.1]
    exact mul_le_mul (hψC x) hx.2.2.2 (abs_nonneg _) ((abs_nonneg _).trans (hψC x))
  · filter_upwards [hz.1, hbv, hcv, hvv] with x h1 h2 h3 h4
    rw [h1, h2, h3, Function.comp_apply, h4, mul_comm]
  · filter_upwards [hz.2, hbv, hbg, hcv, hcg, hvv, hvg] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, h4, h5, Function.comp_apply, h6, h7, smul_smul, mul_comm (ψ x)]

/-- For `m > 0`, a Lipschitz `h` and `y ∈ W^{1,p}_0(Ω)` with value `h(T_m u)`, `y` is bounded with
gradient `h'(T_m u) 1_{|u| < m} G` by the chain rule and uniqueness of the graph element. -/
theorem DL1_test_one {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {m : ℝ} (hm : 0 < m)
    (v : SobolevSpace Ω p)
    (hvv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc m hm (u x)))
    (hvg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < m}.indicator G)
    {h : ℝ → ℝ} {K : NNReal} (hh : LipschitzWith K h) (y : SobolevSpace Ω p)
    (hyv : y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (trunc m hm (u x)))) :
    MemLp y.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (fun x => WithLp.ofLp (y.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => deriv h (trunc m hm (u x)) • {x | |u x| < m}.indicator G x) := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hB : ∀ t : ℝ, |t| ≤ m → |h t| ≤ |h 0| + K * m := by
    intro t ht
    have h1 := hh.dist_le_mul t 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have h2 : |h t| ≤ |h 0| + |h t - h 0| := by
      have := abs_add_le (h 0) (h t - h 0)
      rwa [add_sub_cancel] at this
    nlinarith [K.coe_nonneg]
  have hsob : MemSobolev Ω p hp1 v.value (fun x => WithLp.ofLp (v.grad x)) :=
    ⟨Lp.memLp _, (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      (Lp.memLp v.grad), v.property⟩
  have hhv : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      |h (v.value x)| ≤ |h 0| + K * m := by
    filter_upwards [hvv] with x hx
    rw [hx]
    exact hB _ (DL1_abs_trunc_le hm _)
  have hcm : MemLp (h ∘ v.value) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    MemLp.of_bound (hh.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (|h 0| + K * m) (hhv.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
  obtain ⟨c, hcv, hcg⟩ := exists_sobolev_of_memSobolev hp1 (lipschitz_comp_jet hp1 hsob hh hcm)
  have hcy : c = y := DL1_ext_of_value hΩ (by
    filter_upwards [hcv, hvv, hyv] with x h1 h2 h3
    rw [h1, Function.comp_apply, h2, h3])
  subst hcy
  refine ⟨memLp_top_of_bound (Lp.aestronglyMeasurable _) (|h 0| + K * m)
      ((hcv.and hhv).mono fun x hx => by rw [hx.1, Real.norm_eq_abs]; exact hx.2), ?_⟩
  filter_upwards [hcg, hvv, hvg] with x h1 h2 h3
  rw [h1, h2, h3]

/-- The bounded action on a product test: if `α` charges no Borel set with polar image and acts on
bounded `W^{1,p}_0(Ω)` elements through their quasi continuous versions by `L`, then for bounded
`w ∈ W^{1,p}_0(Ω)` with value `h(T_m u) ψ`, `∫ h(T_m U) ψ dα = L w`. -/
theorem DL1_action {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : TruncationRep hn Ω hΩ p hp u G U)
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hαd : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → α.totalVariation E = 0)
    (L : SobolevSpace Ω p → ℝ)
    (hαw : ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧ ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = L w)
    {m : ℝ} (hm : 0 < m) {h : ℝ → ℝ} (hhc : Continuous h) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : Continuous ψ) (w : SobolevSpace Ω p) (hw0 : w ∈ zeroTraceSubspace Ω p)
    (hwb : MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hwv : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => h (trunc m hm (u x)) * ψ x)) :
    α.Integrable (fun x => h ((max ((-m : ℝ) : EReal) (min (m : EReal)
        (U (x : Fin n → ℝ)))).toReal) * ψ x) ∧
      ∫ᵛ x, h ((max ((-m : ℝ) : EReal) (min (m : EReal) (U (x : Fin n → ℝ)))).toReal) *
        ψ x ∂<•α = L w := by
  obtain ⟨v, hv0, hvv, -, hqe⟩ := hT.2.2.2.2 m hm
  obtain ⟨f, hfq, hff⟩ := exists_quasiContinuous_zeroTrace_rep (by omega) hp Ω v hv0
  have hfU := hqe f hfq hff
  set wt : (Fin n → ℝ) → ℝ := fun x => h (f x) * ψ x with hwt_def
  have hwtq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt := by
    intro ε hε
    obtain ⟨O, hO, hOc, hfc⟩ := hfq ε hε
    exact ⟨O, hO, hOc, (hhc.comp_continuousOn hfc).mul hψ.continuousOn⟩
  have hwtw : wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := by
    filter_upwards [hff, hvv, hwv] with x h1 h2 h3
    rw [h3, hwt_def]
    change h (f x) * ψ x = _
    rw [h1, h2]
  obtain ⟨hI, hL⟩ := hαw w hw0 hwb wt hwtq hwtw
  have hae : (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x) =ᵐ[α.variation]
      fun x => h ((max ((-m : ℝ) : EReal) (min (m : EReal) (U (x : Fin n → ℝ)))).toReal) *
        ψ x := by
    have hvar : α.variation = α.totalVariation :=
      (SignedMeasure.totalVariation_eq_variation α).symm
    have hset : Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
        ¬ f x = (max ((-m : ℝ) : EReal) (min (m : EReal) (U (x : Fin n → ℝ)))).toReal} =
        {y | y ∈ (Ω : Set (Fin n → ℝ)) ∧
          ¬ f y = (max ((-m : ℝ) : EReal) (min (m : EReal) (U y))).toReal} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, hx⟩
      · rintro ⟨hy, hne⟩
        exact ⟨⟨y, hy⟩, hne, rfl⟩
    have hq : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
        ¬ f x = (max ((-m : ℝ) : EReal) (min (m : EReal) (U (x : Fin n → ℝ)))).toReal}) := by
      rw [hset]
      exact hfU
    have hae0 := ae_of_isPolar_exception (ρ := α.totalVariation) hαd hq
    rw [hvar]
    filter_upwards [hae0] with x hx
    change h (f x) * ψ x = _
    rw [hx]
  refine ⟨?_, ?_⟩
  · exact (show Integrable _ α.variation from hI).congr hae
  · rw [← VectorMeasure.integral_congr_ae hae]
    exact hL

/-- The flux pairing of a product test, pointwise: with `F = 1_{|u| < k} a(x, G)` and `k ≤ m`,
`F · (c ψ 1_{|u| < m} G + d Dψ) = 1_{|u| < k} (c ψ a·G + d a·Dψ)`. -/
theorem DL1_dot_indicator {n : ℕ} {u : (Fin n → ℝ) → ℝ} {A G D : (Fin n → ℝ) → (Fin n → ℝ)}
    {k m : ℝ} (hkm : k ≤ m) (c d ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    dot ({x | |u x| < k}.indicator A x) ((c x * ψ x) • {x | |u x| < m}.indicator G x +
        d x • D x) =
      {x | |u x| < k}.indicator (fun x => c x * ψ x * dot (A x) (G x) + d x * dot (A x) (D x))
        x := by
  by_cases hx : |u x| < k
  · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx),
      Set.indicator_of_mem (show x ∈ {x | |u x| < m} from lt_of_lt_of_le hx hkm),
      Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx), PLaplace.dot_add_right,
      PLaplace.dot_smul, PLaplace.dot_smul]
  · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx),
      Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx)]
    simp [dot]

/-- The ramp action: for `k ≤ m`, a Lipschitz `h` and a smooth test `ψ`, the level datum `α`
(acting on bounded `W^{1,p}_0(Ω)` by the flux `F = 1_{|u| < k} a(x, G)`) satisfies
`∫ h(T_m U) ψ dα = ∫_{|u| < k} (h'(u) ψ a(x,G)·G + h(u) a(x,G)·Dψ)`. -/
theorem DL1_ramp_action {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : TruncationRep hn Ω hΩ p hp u G U) {k : ℝ}
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hαd : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → α.totalVariation E = 0)
    (hαw : ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
          (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    {m : ℝ} (hm : 0 < m) (hkm : k ≤ m) {h : ℝ → ℝ} {K : NNReal} (hh : LipschitzWith K h)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) :
    α.Integrable (fun x => h ((max ((-m : ℝ) : EReal) (min (m : EReal)
        (U (x : Fin n → ℝ)))).toReal) * ψ x) ∧
      Integrable ({x | |u x| < k}.indicator (fun x => deriv h (u x) * ψ x *
        dot (a x (G x)) (G x) + h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, h ((max ((-m : ℝ) : EReal) (min (m : EReal) (U (x : Fin n → ℝ)))).toReal) *
        ψ x ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)), {x | |u x| < k}.indicator (fun x =>
          deriv h (u x) * ψ x * dot (a x (G x)) (G x) +
            h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x := by
  obtain ⟨v, -, hvv, hvg, -⟩ := hT.2.2.2.2 m hm
  obtain ⟨w, hw0, hwb, hwv, hwg⟩ := DL1_test hΩ hm v hvv hvg hh hψ hψc hψs
  have hL := fun w hw0 hwb wt hwt hwtw => (hαw w hw0 hwb wt hwt hwtw).1
  obtain ⟨hI, hEq⟩ := DL1_action hT α hαd
    (fun w => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    (fun w hw0 hwb wt hwt hwtw => ⟨hL w hw0 hwb wt hwt hwtw,
      (hαw w hw0 hwb wt hwt hwtw).2.2⟩)
    hm hh.continuous hψ.continuous w hw0 hwb hwv
  -- the flux pairing of `w`
  have hpt : (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
      (WithLp.ofLp (w.grad x))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < k}.indicator (fun x => deriv h (u x) * ψ x * dot (a x (G x)) (G x) +
        h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) := by
    filter_upwards [hwg] with x hx
    rw [hx]
    refine (DL1_dot_indicator (A := fun x => a x (G x))
      (D := fun x i => fderiv ℝ ψ x (Pi.single i 1)) hkm (fun x => deriv h (trunc m hm (u x)))
      (fun x => h (trunc m hm (u x))) ψ x).trans ?_
    by_cases hxk : |u x| < k
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hxk),
        Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hxk),
        DL1_trunc_of_abs_lt hm (lt_of_lt_of_le hxk hkm)]
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hxk),
        Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hxk)]
  obtain ⟨fw, hfwq, hfw⟩ := exists_quasiContinuous_zeroTrace_rep (by omega) hp Ω w hw0
  obtain ⟨-, hDi, -⟩ := hαw w hw0 hwb fw hfwq hfw
  refine ⟨hI, hDi.congr hpt, ?_⟩
  rw [hEq]
  exact integral_congr_ae hpt

end PLaplace.DMOP
