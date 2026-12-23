/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Defs
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Jacobian
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Integral
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.MeyersSerrin
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Boxes
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import LeanPool.SolaUnique.Library.Common.WeakGradient
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# The Sobolev pullback isomorphism of a bi-Lipschitz chart

For a chart `Ψ` with `LipPair Ψ L₁ L₂`, composition with `Ψ` is a continuous linear isomorphism
`W^{1,r}(Ψ.target) ≃L[ℝ] W^{1,r}(Ψ.source)` with inverse the composition with `Ψ.symm`, the
gradients being transformed by the transposed Jacobians, and both directions are bounded by a
constant depending only on `n`, `r`, `L₁`, `L₂` (`PLaplace.exists_pullbackEquiv`).

The proof works on the frozen graph `W^{1,r} ⊆ Lʳ × Lʳ(ℝⁿ)`:

* `X3_lintegral_comp_le`, `X3_eLpNorm_comp_le`: change of variables (`integral_chart`) and the
a.e. bound
  `|det DΨ| ≥ (n! L₂ⁿ)⁻¹` (from the inverse identity and the operator bound of `DΨ⁻¹` for the
  bi-Lipschitz chart,
  with `|det A| ≤ n! (max |Aᵢⱼ|)ⁿ`) give `∫_src |a ∘ Ψ|ʳ ≤ n! L₂ⁿ ∫_tgt |a|ʳ`.
* `X3_lpMap`, `X3_pv`, `X3_pg`: the bounded operators `u ↦ u ∘ Ψ` and `G ↦ (DΨ)ᵀ (G ∘ Ψ)` on
  `Lʳ` classes (well defined since `Ψ` pulls back null sets to null sets, `X3_ae_comp`), with
  `‖(DΨ)ᵀ v‖ ≤ L₁ ‖v‖` a.e. `X3_len_transpose_le`.
* `X3_hasWeakGradient_comp`: for `f` of class `C¹` on the target, `f ∘ Ψ` has weak gradient
  `(DΨ)ᵀ (∇f ∘ Ψ)` on the source. For a test `φ`, `f ∘ Ψ` is Lipschitz on a compact
  neighbourhood of `tsupport φ` in the source, extends to a Lipschitz function on `ℝⁿ` (McShane),
  and Mathlib's integration by parts for Lipschitz functions applies; the line derivative is the
  chain-rule gradient at the a.e. points where `Ψ` is differentiable.
* `X3_mem_of_smooth`, `X3_pairL_mem`: for `w` with a representative smooth on the target the
  pulled-back pair lies in the graph (uniqueness of weak gradients identifies `w.grad` with the
  classical gradient); all `w`
  follow by Meyers–Serrin density (smooth density on open sets) and closedness of the graph in the
  Sobolev graph norm.
* `X3_pull_pull_symm`: the pullbacks by `Ψ` and `Ψ.symm` are mutually inverse (inverse identity
  `DΨ⁻¹(Ψ y) DΨ(y) = 1` from the bi-Lipschitz chart estimates, `Ψ.symm (Ψ y) = y` on the source);
  `ContinuousLinearEquiv.equivOfInverse` assembles the isomorphism.

The constant is `C = 1 + max ((1 + L₁) (n! L₂ⁿ)^{1/r}) ((1 + L₂) (n! L₁ⁿ)^{1/r})`, symmetric in
the two directions, as the statement's `∃ C` allows.

`hasWeakGradient_of_contDiffOn` uses Mathlib’s `tsupport_fderiv_apply_subset`.
-/

public section

open MeasureTheory
open scoped NNReal Matrix

namespace PLaplace

section X3Helpers

open Filter Topology Set Metric
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- A map that is `L`-Lipschitz on `s` for the Euclidean length is, conjugated by the
identification with `EuclideanSpace`, `L`-Lipschitz on the corresponding set. -/
theorem X3_lipschitzOnWith_conj {f : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    {L : ℝ≥0} (hf : ∀ x ∈ s, ∀ y ∈ s, len (f x - f y) ≤ (L : ℝ) * len (x - y)) :
    LipschitzOnWith L
      ((EuclideanSpace.equiv (Fin n) ℝ).symm ∘ f ∘ (EuclideanSpace.equiv (Fin n) ℝ))
      ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' s) := by
  set e := (EuclideanSpace.equiv (Fin n) ℝ).symm with he
  have key : ∀ w, ‖e w‖ = len w := fun w => (PLaplace.len_eq_euclideanNorm w).symm
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖e (f (e.symm a)) - e (f (e.symm b))‖ = ‖e (f (e.symm a) - f (e.symm b))‖ := by
        rw [map_sub]
    _ = len (f (e.symm a) - f (e.symm b)) := key _
    _ ≤ (L : ℝ) * len (e.symm a - e.symm b) := hf _ ha _ hb
    _ = (L : ℝ) * ‖a - b‖ := by
        rw [← key, map_sub, e.apply_symm_apply, e.apply_symm_apply]

/-- A map that is Lipschitz on `s` for the Euclidean length is Lipschitz on `s` for the sup
norm of `Fin n → ℝ`, with some constant. -/
theorem X3_exists_lipschitzOnWith {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {s : Set (Fin n → ℝ)} {L : ℝ≥0}
    (hf : ∀ x ∈ s, ∀ y ∈ s, len (f x - f y) ≤ (L : ℝ) * len (x - y)) :
    ∃ K : ℝ≥0, LipschitzOnWith K f s := by
  have hg := X3_lipschitzOnWith_conj hf
  have H := ((EuclideanSpace.equiv (Fin n) ℝ).lipschitzWith.comp_lipschitzOnWith hg).comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm.lipschitzWith.lipschitzOnWith
    (s := s) (fun x hx => by
      rw [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
      exact hx)
  have hfun : ((EuclideanSpace.equiv (Fin n) ℝ) ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm ∘ f ∘
      (EuclideanSpace.equiv (Fin n) ℝ)) ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm = f := by
    funext x
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hfun] at H
  exact ⟨_, H⟩

/-- The coordinate Jacobian matrix of `f` at `y`. -/
@[expose] noncomputable def X3_jac (f : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ f y (Pi.single j 1) i

/-- The classical gradient of `f` at `x`, as a coordinate vector. -/
@[expose] noncomputable def X3_grad (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k => fderiv ℝ f x (Pi.single k 1)

/-- A linear functional on coordinate space is the sum of its values on the unit vectors,
weighted by the coordinates. -/
theorem X3_clm_apply_eq_sum (A : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    A v = ∑ k, v k * A (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (Pi.single k (v k) : Fin n → ℝ) = v k • (Pi.single k 1 : Fin n → ℝ) := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [this, map_smul, smul_eq_mul]

/-- Chain rule at a point: the `i`-th partial derivative of `f ∘ Ψ` is the `i`-th entry of
`(DΨ)ᵀ (∇f ∘ Ψ)`. -/
theorem X3_fderiv_comp_apply {Ψ : (Fin n → ℝ) → (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (y : Fin n → ℝ) (i : Fin n) :
    ((fderiv ℝ f (Ψ y)).comp (fderiv ℝ Ψ y)) (Pi.single i 1) =
      ((X3_jac Ψ y)ᵀ *ᵥ X3_grad f (Ψ y)) i := by
  rw [ContinuousLinearMap.comp_apply, X3_clm_apply_eq_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, X3_jac, Matrix.of_apply,
    X3_grad]

/-- Weak chain rule for a `C¹` function composed with a bi-Lipschitz chart: `f ∘ Ψ` has weak
gradient `(DΨ)ᵀ (∇f ∘ Ψ)` on the source. -/
theorem X3_hasWeakGradient_comp {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f Ψ.target) :
    HasWeakGradient ⟨Ψ.source, Ψ.open_source⟩ (fun y => f (Ψ y))
      (fun y => (X3_jac Ψ y)ᵀ *ᵥ X3_grad f (Ψ y)) := by
  intro i φ hφ hφc hφs
  change tsupport φ ⊆ Ψ.source at hφs
  change Integrable _ (volume.restrict Ψ.source) ∧ Integrable _ (volume.restrict Ψ.source) ∧
    ∫ x in Ψ.source, _ = -∫ x in Ψ.source, _
  set e : Fin n → ℝ := Pi.single i 1 with he
  set K := tsupport φ with hK
  have hKc : IsCompact K := hφc
  obtain ⟨δ, hδ, hδs⟩ := hKc.exists_cthickening_subset_open Ψ.open_source hφs
  have hLc : IsCompact (cthickening δ K) := hKc.cthickening
  have hLn : ∀ x ∈ K, cthickening δ K ∈ 𝓝 x := fun x hx =>
    mem_nhdsSet_iff_forall.1 (cthickening_mem_nhdsSet K hδ) x hx
  -- `f ∘ Ψ` is locally Lipschitz on the source, hence Lipschitz on `cthickening δ K`
  obtain ⟨KΨ, hKΨ⟩ := X3_exists_lipschitzOnWith h.1
  have hfd : ∀ x ∈ Ψ.target, ContDiffAt ℝ 1 f x := fun x hx =>
    hf.contDiffAt (Ψ.open_target.mem_nhds hx)
  have hloc : LocallyLipschitzOn Ψ.source (fun y => f (Ψ y)) := by
    intro y hy
    obtain ⟨K', t, ht, hft⟩ := (hfd _ (Ψ.map_source hy)).exists_lipschitzOnWith
    refine ⟨K' * KΨ, Ψ.source ∩ Ψ ⁻¹' t, ?_,
      hft.comp (hKΨ.mono inter_subset_left) fun z hz => hz.2⟩
    exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((Ψ.continuousAt hy).preimage_mem_nhds ht))
  obtain ⟨Kg, hKg⟩ := (hloc.mono hδs).exists_lipschitzOnWith_of_compact hLc
  obtain ⟨F, hF, hFg⟩ := hKg.extend_real
  -- the test function
  obtain ⟨Cφ, hφL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  have hφdiff : ∀ x, DifferentiableAt ℝ φ x := fun x => hφ.differentiable (by simp) x
  have hlφ : ∀ x, lineDeriv ℝ φ x (-e) = -fderiv ℝ φ x e := fun x => by
    rw [(hφdiff x).lineDeriv_eq_fderiv, map_neg]
  have hIBP := hF.integral_lineDeriv_mul_eq (μ := volume) hφL hφc e
  -- the line derivative of `F` is the pulled-back gradient a.e. on `K`
  have hpt : ∀ x ∈ K, DifferentiableAt ℝ Ψ x →
      lineDeriv ℝ F x e = ((X3_jac Ψ x)ᵀ *ᵥ X3_grad f (Ψ x)) i := by
    intro x hx hΨx
    have hxs : x ∈ Ψ.source := hφs hx
    have hFg' : F =ᶠ[𝓝 x] fun y => f (Ψ y) :=
      Filter.mem_of_superset (hLn x hx) fun y hy => (hFg hy).symm
    have hD : HasFDerivAt (fun y => f (Ψ y)) ((fderiv ℝ f (Ψ x)).comp (fderiv ℝ Ψ x)) x :=
      ((hfd _ (Ψ.map_source hxs)).differentiableAt one_ne_zero).hasFDerivAt.comp x
        hΨx.hasFDerivAt
    rw [((hD.congr_of_eventuallyEq hFg').hasLineDerivAt e).lineDeriv]
    exact X3_fderiv_comp_apply x i
  obtain ⟨-, -, -, hae⟩ := jacobian_inverse_ae h
  have hae' : (fun x => ((X3_jac Ψ x)ᵀ *ᵥ X3_grad f (Ψ x)) i * φ x)
      =ᵐ[volume.restrict Ψ.source] fun x => lineDeriv ℝ F x e * φ x := by
    filter_upwards [hae] with x hx
    by_cases hxK : x ∈ K
    · rw [hpt x hxK hx.1]
    · rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero, mul_zero]
  have hφ0 : ∀ x, x ∉ Ψ.source → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφs h)
  have hdφ0 : ∀ x, x ∉ K → fderiv ℝ φ x e = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x e)
      fun h => hx (tsupport_fderiv_apply_subset ℝ e h)
  have hval : ∀ x, f (Ψ x) * fderiv ℝ φ x e = F x * fderiv ℝ φ x e := by
    intro x
    by_cases hxK : x ∈ K
    · rw [show f (Ψ x) = F x from hFg (self_subset_cthickening K hxK)]
    · rw [hdφ0 x hxK, mul_zero, mul_zero]
  -- integrability
  have hdφc : Continuous fun x => fderiv ℝ φ x e :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI1 : Integrable (fun x => F x * fderiv ℝ φ x e) volume := by
    refine (hF.continuous.mul hdφc).integrable_of_hasCompactSupport ?_
    exact (hφc.fderiv_apply (𝕜 := ℝ) e).mul_left
  have hI2 : Integrable (fun x => lineDeriv ℝ F x e * φ x) volume :=
    (hφ.continuous.integrable_of_hasCompactSupport hφc).bdd_mul
      (aestronglyMeasurable_lineDeriv hF.continuous volume)
      (Eventually.of_forall fun x => norm_lineDeriv_le_of_lipschitz ℝ hF)
  refine ⟨?_, ?_, ?_⟩
  · exact (hI1.integrableOn).congr_fun (fun x _ => (hval x).symm) Ψ.open_source.measurableSet
  · exact hI2.integrableOn.congr_fun_ae hae'.symm
  · have h1 : ∫ x in Ψ.source, f (Ψ x) * fderiv ℝ φ x e = ∫ x, F x * fderiv ℝ φ x e := by
      rw [setIntegral_congr_fun Ψ.open_source.measurableSet (fun x _ => hval x)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hdφ0 x (fun h => hx (hφs h)), mul_zero]
    have h2 : ∫ x in Ψ.source, ((X3_jac Ψ x)ᵀ *ᵥ X3_grad f (Ψ x)) i * φ x =
        ∫ x, lineDeriv ℝ F x e * φ x := by
      rw [integral_congr_ae hae']
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ0 x hx, mul_zero]
    have h3 : ∫ x, lineDeriv ℝ F x e * φ x = -∫ x, F x * fderiv ℝ φ x e := by
      rw [hIBP, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hlφ]
      ring
    rw [h1, h2, h3, neg_neg]

/-- The inverse of a bi-Lipschitz chart is a bi-Lipschitz chart with the constants swapped. -/
theorem X3_lipPair_symm {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) : LipPair Ψ.symm L₂ L₁ :=
  ⟨h.2, h.1⟩

/-- The clauses of `jacobian_inverse_ae` used here, with the Jacobian written `X3_jac`. -/
theorem X3_jacobian_ae {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) :
    (∀ N : Set (Fin n → ℝ), N ⊆ Ψ.target → volume N = 0 → volume (Ψ.symm '' N) = 0) ∧
    (∀ i j : Fin n, Measurable fun y => X3_jac Ψ y i j) ∧
    ∀ᵐ y ∂(volume.restrict Ψ.source), DifferentiableAt ℝ Ψ y ∧
      X3_jac Ψ.symm (Ψ y) * X3_jac Ψ y = 1 ∧
      (∀ v : Fin n → ℝ, len (X3_jac Ψ y *ᵥ v) ≤ (L₁ : ℝ) * len v) ∧
      ∀ v : Fin n → ℝ, len (X3_jac Ψ.symm (Ψ y) *ᵥ v) ≤ (L₂ : ℝ) * len v := by
  obtain ⟨-, h2, h3, h4⟩ := jacobian_inverse_ae h
  refine ⟨h2, fun i j => (h3 i j).1, ?_⟩
  filter_upwards [h4] with y hy
  exact ⟨hy.1, hy.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2⟩

/-- A property holding a.e. on the target holds at `Ψ y` for a.e. `y` in the source. -/
theorem X3_ae_comp {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) {P : (Fin n → ℝ) → Prop}
    (hP : ∀ᵐ x ∂(volume.restrict Ψ.target), P x) :
    ∀ᵐ y ∂(volume.restrict Ψ.source), P (Ψ y) := by
  have hN := (X3_jacobian_ae h).1
  rw [ae_restrict_iff' Ψ.open_target.measurableSet, ae_iff] at hP
  rw [ae_restrict_iff' Ψ.open_source.measurableSet, ae_iff]
  refine measure_mono_null ?_ (hN _ ?_ hP)
  · intro y hy
    simp only [Set.mem_ofPred_eq, not_imp] at hy
    exact ⟨Ψ y, fun hz => hy.2 (hz (Ψ.map_source hy.1)), Ψ.left_inv hy.1⟩
  · intro x hx
    simp only [Set.mem_ofPred_eq, not_imp] at hx
    exact hx.1

/-- A coordinate is bounded by the Euclidean length. -/
theorem X3_abs_le_len (z : Fin n → ℝ) (i : Fin n) : |z i| ≤ len z := by
  unfold len dot
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun k => z k * z k) (fun k _ => mul_self_nonneg (z k))
    (Finset.mem_univ i)

/-- The squared Euclidean length is the dot product. -/
theorem X3_len_sq (z : Fin n → ℝ) : len z ^ 2 = dot z z := by
  unfold len
  rw [Real.sq_sqrt]
  unfold dot
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (z k)

/-- The unit vectors have length one. -/
theorem X3_len_single (j : Fin n) : len (Pi.single j 1 : Fin n → ℝ) = 1 := by
  unfold len dot
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- Cauchy–Schwarz for the dot product. -/
theorem X3_dot_le (z w : Fin n → ℝ) : dot z w ≤ len z * len w := by
  unfold dot len dot
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ z w
  simpa [sq] using this

/-- An operator bound for the Euclidean length passes to the transpose. -/
theorem X3_len_transpose_le {A : Matrix (Fin n) (Fin n) ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hA : ∀ v, len (A *ᵥ v) ≤ L * len v) (v : Fin n → ℝ) : len (Aᵀ *ᵥ v) ≤ L * len v := by
  set w := Aᵀ *ᵥ v with hw
  have hw0 : 0 ≤ len w := Real.sqrt_nonneg _
  have hv0 : 0 ≤ len v := Real.sqrt_nonneg _
  have key : len w ^ 2 ≤ len v * (L * len w) := by
    rw [X3_len_sq]
    have e : dot w w = dot v (A *ᵥ w) := by
      change w ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w)
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    rw [e]
    exact (X3_dot_le v _).trans (mul_le_mul_of_nonneg_left (hA w) hv0)
  rcases hw0.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · nlinarith

/-- A matrix with Euclidean operator bound `L` has `|det| ≤ n! Lⁿ`. -/
theorem X3_abs_det_le {A : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hA : ∀ v, len (A *ᵥ v) ≤ L * len v) : |A.det| ≤ n.factorial * L ^ n := by
  have hx : ∀ i j, AbsoluteValue.abs (A i j) ≤ L := by
    intro i j
    have h1 := hA (Pi.single j 1)
    rw [X3_len_single, mul_one, Matrix.mulVec_single_one] at h1
    exact (X3_abs_le_len _ i).trans h1
  have := Matrix.det_le hx
  simpa [nsmul_eq_mul] using this

/-- `|det DΨ| ≥ (n! L₂ⁿ)⁻¹` a.e. on the source. -/
theorem X3_one_le_mul_abs_det {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) :
    ∀ᵐ y ∂(volume.restrict Ψ.source),
      1 ≤ (n.factorial * (L₂ : ℝ) ^ n) * |(X3_jac Ψ y).det| := by
  filter_upwards [(X3_jacobian_ae h).2.2] with y hy
  obtain ⟨-, h1, -, h2⟩ := hy
  have hd : (X3_jac Ψ.symm (Ψ y)).det * (X3_jac Ψ y).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  calc (1 : ℝ) = |(X3_jac Ψ.symm (Ψ y)).det| * |(X3_jac Ψ y).det| := by
        rw [← abs_mul, hd, abs_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (X3_abs_det_le h2) (abs_nonneg _)

/-- Pulling back through the chart costs at most the factor `n! L₂ⁿ` in `∫ |·|ʳ`. -/
theorem X3_lintegral_comp_le {E : Type*} [NormedAddCommGroup E]
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂)
    {r : ℝ} (hr : 0 < r) {a : (Fin n → ℝ) → E}
    (ha : MemLp a (ENNReal.ofReal r) (volume.restrict Ψ.target)) :
    ∫⁻ y in Ψ.source, ‖a (Ψ y)‖ₑ ^ r ≤
      ENNReal.ofReal (n.factorial * (L₂ : ℝ) ^ n) * ∫⁻ x in Ψ.target, ‖a x‖ₑ ^ r := by
  set M : ℝ := n.factorial * (L₂ : ℝ) ^ n with hM
  have hM0 : 0 ≤ M := by positivity
  have hq : IntegrableOn (fun x => ‖a x‖ ^ r) Ψ.target volume := by
    have := ha.integrable_norm_rpow (by simpa using hr) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le] at this
    exact this
  obtain ⟨hint, heq⟩ : IntegrableOn (fun y => |(X3_jac Ψ y).det| * ‖a (Ψ y)‖ ^ r)
      Ψ.source volume ∧
      (∫ x in Ψ.target, ‖a x‖ ^ r) = ∫ y in Ψ.source, |(X3_jac Ψ y).det| * ‖a (Ψ y)‖ ^ r :=
    integral_chart h _ hq
  have e1 : ∫⁻ x in Ψ.target, ‖a x‖ₑ ^ r = ENNReal.ofReal (∫ x in Ψ.target, ‖a x‖ ^ r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hq (Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  have e2 : ∫⁻ y in Ψ.source, ENNReal.ofReal (|(X3_jac Ψ y).det| * ‖a (Ψ y)‖ ^ r) =
      ENNReal.ofReal (∫ y in Ψ.source, |(X3_jac Ψ y).det| * ‖a (Ψ y)‖ ^ r) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y => by positivity)).symm
  calc ∫⁻ y in Ψ.source, ‖a (Ψ y)‖ₑ ^ r
      ≤ ∫⁻ y in Ψ.source,
          ENNReal.ofReal M * ENNReal.ofReal (|(X3_jac Ψ y).det| * ‖a (Ψ y)‖ ^ r) := by
        refine lintegral_mono_ae ?_
        filter_upwards [X3_one_le_mul_abs_det h] with y hy
        rw [← ENNReal.ofReal_mul hM0, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖a (Ψ y)‖ ^ r = 1 * ‖a (Ψ y)‖ ^ r := (one_mul _).symm
          _ ≤ (M * |(X3_jac Ψ y).det|) * ‖a (Ψ y)‖ ^ r :=
              mul_le_mul_of_nonneg_right hy (by positivity)
          _ = M * (|(X3_jac Ψ y).det| * ‖a (Ψ y)‖ ^ r) := mul_assoc _ _ _
    _ = ENNReal.ofReal M * ∫⁻ x in Ψ.target, ‖a x‖ₑ ^ r := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e2, e1, heq]

/-- The `Lʳ` norm of `a ∘ Ψ` on the source is at most `(n! L₂ⁿ)^{1/r}` times that of `a` on the
target. -/
theorem X3_eLpNorm_comp_le {E : Type*} [NormedAddCommGroup E]
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂)
    {r : ℝ} (hr : 0 < r) {a : (Fin n → ℝ) → E}
    (ha : MemLp a (ENNReal.ofReal r) (volume.restrict Ψ.target))
    (hc : AEStronglyMeasurable (fun y => a (Ψ y)) (volume.restrict Ψ.source)) :
    eLpNorm (fun y => a (Ψ y)) (ENNReal.ofReal r) (volume.restrict Ψ.source) ≤
      ENNReal.ofReal (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r) *
        eLpNorm a (ENNReal.ofReal r) (volume.restrict Ψ.target) := by
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hc,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top ha.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / r)]
  exact ENNReal.rpow_le_rpow (X3_lintegral_comp_le h hr ha) (by positivity)

/-- The pullback of an `Lʳ` class through the chart, twisted by a bounded field of operators,
lies in `Lʳ` of the source, with the norm bound. -/
theorem X3_memLp_lpMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂)
    {r : ℝ} (hr : 0 < r) (Φ : (Fin n → ℝ) → E →L[ℝ] F)
    (hmeas : ∀ a : Lp E (ENNReal.ofReal r) (volume.restrict Ψ.target),
      AEStronglyMeasurable (fun y => Φ y (a (Ψ y))) (volume.restrict Ψ.source))
    {c : ℝ} (hb : ∀ᵐ y ∂(volume.restrict Ψ.source), ‖Φ y‖ ≤ c)
    (a : Lp E (ENNReal.ofReal r) (volume.restrict Ψ.target)) :
    MemLp (fun y => Φ y (a (Ψ y))) (ENNReal.ofReal r) (volume.restrict Ψ.source) ∧
      eLpNorm (fun y => Φ y (a (Ψ y))) (ENNReal.ofReal r) (volume.restrict Ψ.source) ≤
        ENNReal.ofReal c * (ENNReal.ofReal (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r) *
          eLpNorm a (ENNReal.ofReal r) (volume.restrict Ψ.target)) := by
  have hΨ : AEMeasurable Ψ (volume.restrict Ψ.source) :=
    Ψ.continuousOn.aemeasurable Ψ.open_source.measurableSet
  have hcomp : AEStronglyMeasurable (fun y => a (Ψ y)) (volume.restrict Ψ.source) :=
    (Lp.stronglyMeasurable a).aestronglyMeasurable.comp_aemeasurable hΨ
  have h1 : eLpNorm (fun y => Φ y (a (Ψ y))) (ENNReal.ofReal r) (volume.restrict Ψ.source) ≤
      ENNReal.ofReal c * eLpNorm (fun y => a (Ψ y)) (ENNReal.ofReal r)
        (volume.restrict Ψ.source) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmeas a)
      (hb.mono fun y hy => (Φ y).le_of_opNorm_le hy _) _
  have h2 := X3_eLpNorm_comp_le h hr (Lp.memLp a) hcomp
  have h3 : eLpNorm (fun y => Φ y (a (Ψ y))) (ENNReal.ofReal r) (volume.restrict Ψ.source) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r) *
        eLpNorm a (ENNReal.ofReal r) (volume.restrict Ψ.target)) :=
    h1.trans (by gcongr)
  refine ⟨h3.trans_lt ?_, h3⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) (Lp.eLpNorm_lt_top a))

/-- The norm bound for the pulled-back class. -/
theorem X3_norm_toLp_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂)
    {r : ℝ} [Fact (1 ≤ r)] (hr : 0 < r) (Φ : (Fin n → ℝ) → E →L[ℝ] F)
    (hmeas : ∀ a : Lp E (ENNReal.ofReal r) (volume.restrict Ψ.target),
      AEStronglyMeasurable (fun y => Φ y (a (Ψ y))) (volume.restrict Ψ.source))
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ y ∂(volume.restrict Ψ.source), ‖Φ y‖ ≤ c)
    (a : Lp E (ENNReal.ofReal r) (volume.restrict Ψ.target)) :
    ‖(X3_memLp_lpMap h hr Φ hmeas hb a).1.toLp _‖ ≤
      c * (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r) * ‖a‖ := by
  have hM : (0 : ℝ) ≤ n.factorial * (L₂ : ℝ) ^ n := by positivity
  have hfin : ENNReal.ofReal c * (ENNReal.ofReal (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r) *
      eLpNorm a (ENNReal.ofReal r) (volume.restrict Ψ.target)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (Lp.eLpNorm_ne_top a))
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono hfin (X3_memLp_lpMap h hr Φ hmeas hb a).2).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM, Lp.norm_def, mul_assoc]

/-- The pullback operator `a ↦ Φ (a ∘ Ψ)` from `Lʳ` of the target to `Lʳ` of the source. -/
@[expose] noncomputable def X3_lpMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂)
    (r : ℝ) [Fact (1 ≤ r)] (Φ : (Fin n → ℝ) → E →L[ℝ] F)
    (hmeas : ∀ a : Lp E (ENNReal.ofReal r) (volume.restrict Ψ.target),
      AEStronglyMeasurable (fun y => Φ y (a (Ψ y))) (volume.restrict Ψ.source))
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ y ∂(volume.restrict Ψ.source), ‖Φ y‖ ≤ c) :
    Lp E (ENNReal.ofReal r) (volume.restrict Ψ.target) →L[ℝ]
      Lp F (ENNReal.ofReal r) (volume.restrict Ψ.source) :=
  have hr : 0 < r := lt_of_lt_of_le one_pos Fact.out
  LinearMap.mkContinuous
    { toFun := fun a => (X3_memLp_lpMap h hr Φ hmeas hb a).1.toLp _
      map_add' := fun a b => by
        refine Lp.ext ?_
        filter_upwards [(X3_memLp_lpMap h hr Φ hmeas hb (a + b)).1.coeFn_toLp,
          Lp.coeFn_add ((X3_memLp_lpMap h hr Φ hmeas hb a).1.toLp _)
            ((X3_memLp_lpMap h hr Φ hmeas hb b).1.toLp _),
          (X3_memLp_lpMap h hr Φ hmeas hb a).1.coeFn_toLp,
          (X3_memLp_lpMap h hr Φ hmeas hb b).1.coeFn_toLp,
          X3_ae_comp h (Lp.coeFn_add a b)] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]
      map_smul' := fun t a => by
        refine Lp.ext ?_
        filter_upwards [(X3_memLp_lpMap h hr Φ hmeas hb (t • a)).1.coeFn_toLp,
          Lp.coeFn_smul t ((X3_memLp_lpMap h hr Φ hmeas hb a).1.toLp _),
          (X3_memLp_lpMap h hr Φ hmeas hb a).1.coeFn_toLp,
          X3_ae_comp h (Lp.coeFn_smul t a)] with y h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul] }
    (c * (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r)) fun a => X3_norm_toLp_le h hr Φ hmeas hc hb a

theorem X3_lpMap_ae {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂)
    (r : ℝ) [Fact (1 ≤ r)] (Φ : (Fin n → ℝ) → E →L[ℝ] F)
    (hmeas : ∀ a : Lp E (ENNReal.ofReal r) (volume.restrict Ψ.target),
      AEStronglyMeasurable (fun y => Φ y (a (Ψ y))) (volume.restrict Ψ.source))
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ y ∂(volume.restrict Ψ.source), ‖Φ y‖ ≤ c)
    (a : Lp E (ENNReal.ofReal r) (volume.restrict Ψ.target)) :
    ⇑(X3_lpMap h r Φ hmeas hc hb a) =ᵐ[volume.restrict Ψ.source] fun y => Φ y (a (Ψ y)) :=
  (X3_memLp_lpMap h (lt_of_lt_of_le one_pos Fact.out) Φ hmeas hb a).1.coeFn_toLp

theorem X3_lpMap_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂)
    (r : ℝ) [Fact (1 ≤ r)] (Φ : (Fin n → ℝ) → E →L[ℝ] F)
    (hmeas : ∀ a : Lp E (ENNReal.ofReal r) (volume.restrict Ψ.target),
      AEStronglyMeasurable (fun y => Φ y (a (Ψ y))) (volume.restrict Ψ.source))
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ y ∂(volume.restrict Ψ.source), ‖Φ y‖ ≤ c)
    (a : Lp E (ENNReal.ofReal r) (volume.restrict Ψ.target)) :
    ‖X3_lpMap h r Φ hmeas hc hb a‖ ≤ c * (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r) * ‖a‖ :=
  X3_norm_toLp_le h (lt_of_lt_of_le one_pos Fact.out) Φ hmeas hc hb a

/-- `Lᵖ` classes composed with the chart are a.e. strongly measurable on the source. -/
theorem X3_aesm_comp {E : Type*} [NormedAddCommGroup E]
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {p : ℝ≥0∞}
    (a : Lp E p (volume.restrict Ψ.target)) :
    AEStronglyMeasurable (fun y => a (Ψ y)) (volume.restrict Ψ.source) :=
  (Lp.stronglyMeasurable a).aestronglyMeasurable.comp_aemeasurable
    (Ψ.continuousOn.aemeasurable Ψ.open_source.measurableSet)

/-- The transpose of `A`, acting on `EuclideanSpace`. -/
@[expose] noncomputable def X3_tCLM (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp v)
      map_add' := fun v w => by simp [Matrix.mulVec_add]
      map_smul' := fun t v => by simp [Matrix.mulVec_smul] }

theorem X3_tCLM_apply (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    X3_tCLM A v = WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp v) :=
  rfl

/-- The operator norm of `X3_tCLM A` is at most the Euclidean operator bound of `A`. -/
theorem X3_norm_tCLM_le {A : Matrix (Fin n) (Fin n) ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hA : ∀ v, len (A *ᵥ v) ≤ L * len v) : ‖X3_tCLM A‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v => ?_
  rw [X3_tCLM_apply, ← PLaplace.len_eq_euclideanNorm]
  have := X3_len_transpose_le hL hA (WithLp.ofLp v)
  rwa [PLaplace.len_eq_euclideanNorm (WithLp.ofLp v), WithLp.toLp_ofLp] at this

/-- The value part of the pullback, `u ↦ u ∘ Ψ`. -/
@[expose] noncomputable def X3_pv {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)] :
    Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.target) →L[ℝ]
      Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.source) :=
  X3_lpMap h r (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun a => X3_aesm_comp a) zero_le_one
    (Eventually.of_forall fun _ => ContinuousLinearMap.norm_id_le)

/-- Measurability of the pulled-back gradient field. -/
theorem X3_aesm_grad {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) {p : ℝ≥0∞}
    (G : Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ψ.target)) :
    AEStronglyMeasurable (fun y => X3_tCLM (X3_jac Ψ y) (G (Ψ y))) (volume.restrict Ψ.source) := by
  have hG : AEMeasurable (fun y => G (Ψ y)) (volume.restrict Ψ.source) :=
    (X3_aesm_comp G).aemeasurable
  have hJ := (X3_jacobian_ae h).2.1
  have hv : AEMeasurable (fun y => (X3_jac Ψ y)ᵀ *ᵥ WithLp.ofLp (G (Ψ y)))
      (volume.restrict Ψ.source) := by
    refine AEMeasurable.of_eval fun i => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.aemeasurable_fun_sum _ fun k _ => (hJ k i).aemeasurable.mul ?_
    exact (((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).measurable).comp_aemeasurable hG
  exact ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hv).aestronglyMeasurable

/-- The transposed Jacobian is bounded by `L₁` a.e. on the source. -/
theorem X3_pg_bound {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) :
    ∀ᵐ y ∂(volume.restrict Ψ.source), ‖X3_tCLM (X3_jac Ψ y)‖ ≤ (L₁ : ℝ) := by
  filter_upwards [(X3_jacobian_ae h).2.2] with y hy
  exact X3_norm_tCLM_le L₁.2 hy.2.2.1

/-- The gradient part of the pullback, `G ↦ (DΨ)ᵀ (G ∘ Ψ)`. -/
@[expose] noncomputable def X3_pg {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)] :
    Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.target) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.source) :=
  X3_lpMap h r (fun y => X3_tCLM (X3_jac Ψ y)) (fun G => X3_aesm_grad h G) L₁.2
    (X3_pg_bound h)

theorem X3_pv_ae {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)]
    (a : Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.target)) :
    ⇑(X3_pv h r a) =ᵐ[volume.restrict Ψ.source] fun y => a (Ψ y) :=
  X3_lpMap_ae h r (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun a => X3_aesm_comp a) zero_le_one
    (Eventually.of_forall fun _ => ContinuousLinearMap.norm_id_le) a

theorem X3_pg_ae {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)]
    (G : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.target)) :
    (fun y => WithLp.ofLp (X3_pg h r G y)) =ᵐ[volume.restrict Ψ.source]
      fun y => (X3_jac Ψ y)ᵀ *ᵥ WithLp.ofLp (G (Ψ y)) := by
  filter_upwards [X3_lpMap_ae h r (fun y => X3_tCLM (X3_jac Ψ y)) (fun G => X3_aesm_grad h G)
    L₁.2 (X3_pg_bound h) G] with y hy
  change WithLp.ofLp (X3_lpMap h r (fun y => X3_tCLM (X3_jac Ψ y)) (fun G => X3_aesm_grad h G)
    L₁.2 (X3_pg_bound h) G y) = _
  rw [hy, X3_tCLM_apply]

theorem X3_pv_norm {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)]
    (a : Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.target)) :
    ‖X3_pv h r a‖ ≤ 1 * (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r) * ‖a‖ :=
  X3_lpMap_norm h r (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun a => X3_aesm_comp a) zero_le_one
    (Eventually.of_forall fun _ => ContinuousLinearMap.norm_id_le) a

theorem X3_pg_norm {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)]
    (G : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.target)) :
    ‖X3_pg h r G‖ ≤ (L₁ : ℝ) * (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r) * ‖G‖ :=
  X3_lpMap_norm h r (fun y => X3_tCLM (X3_jac Ψ y)) (fun G => X3_aesm_grad h G) L₁.2
    (X3_pg_bound h) G

/-- The pulled-back pair of `(u, G)`. -/
@[expose] noncomputable def X3_pairL {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)] :
    WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.target) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.target)) →L[ℝ]
    WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.source) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.source)) :=
  (WithLp.prodContinuousLinearEquiv _ ℝ _ _).symm.toContinuousLinearMap.comp
    (((X3_pv h r).prodMap (X3_pg h r)).comp
      (WithLp.prodContinuousLinearEquiv _ ℝ _ _).toContinuousLinearMap)

/-- For `w` with a representative smooth on the target, the pulled-back pair lies in the graph
on the source. -/
theorem X3_mem_of_smooth {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) {r : ℝ} [Fact (1 ≤ r)]
    (w : SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ψ.target) (hwf : w.value =ᵐ[volume.restrict Ψ.target] f) :
    X3_pairL h r (w : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.target) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.target))) ∈
      sobolevSubmodule ⟨Ψ.source, Ψ.open_source⟩ r := by
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := Fact.out
  have hcl : HasWeakGradient ⟨Ψ.target, Ψ.open_target⟩ f (X3_grad f) :=
    hasWeakGradient_of_contDiffOn hf
  have hgrad : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict Ψ.target] X3_grad f := by
    refine weakGradient_ae_eq (Ω := ⟨Ψ.target, Ψ.open_target⟩) (fun i => ?_) (fun i => ?_) ?_
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp w.grad)).locallyIntegrable hr1)
    · exact ((hf.continuousOn_fderiv_of_isOpen Ψ.open_target (by simp)).clm_apply
        continuousOn_const).locallyIntegrableOn Ψ.open_target.measurableSet
    · intro i φ hφ hφc hφs
      obtain ⟨-, -, h1⟩ := w.2 i φ hφ hφc hφs
      obtain ⟨-, -, h2⟩ := hcl i φ hφ hφc hφs
      have h1' : ∫ x in Ψ.target, w.value x * fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in Ψ.target, WithLp.ofLp (w.grad x) i * φ x := h1
      have h2' : ∫ x in Ψ.target, f x * fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in Ψ.target, X3_grad f x i * φ x := h2
      have e : ∫ x in Ψ.target, w.value x * fderiv ℝ φ x (Pi.single i 1) =
          ∫ x in Ψ.target, f x * fderiv ℝ φ x (Pi.single i 1) :=
        integral_congr_ae (hwf.mono fun x hx => by simp only [hx])
      change ∫ x in Ψ.target, WithLp.ofLp (w.grad x) i * φ x =
        ∫ x in Ψ.target, X3_grad f x i * φ x
      linarith
  have hcore := X3_hasWeakGradient_comp h (hf.of_le (by simp))
  change HasWeakGradient ⟨Ψ.source, Ψ.open_source⟩ ⇑(X3_pv h r w.value)
    (fun y i => WithLp.ofLp (X3_pg h r w.grad y) i)
  refine hasWeakGradient_congr_components ?_ (fun i => ?_) hcore
  · filter_upwards [X3_pv_ae h r w.value, X3_ae_comp h hwf] with y h1 h2
    rw [h1]
    exact h2.symm
  · filter_upwards [X3_pg_ae h r w.grad, X3_ae_comp h hgrad] with y h1 h2
    rw [h1, h2]

/-- The pulled-back pair of any element of `W^{1,r}` of the target lies in the graph on the
source: the smooth case passes to the limit (Meyers–Serrin and closedness of the graph). -/
theorem X3_pairL_mem {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)]
    (w : SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r) :
    X3_pairL h r (w : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.target) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.target))) ∈
      sobolevSubmodule ⟨Ψ.source, Ψ.open_source⟩ r := by
  have hclosed : IsClosed (sobolevSubmodule ⟨Ψ.source, Ψ.open_source⟩ r :
      Set (WithLp (ENNReal.ofReal r)
        (Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.source) ×
          Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.source)))) :=
    (completeSpace_coe_iff_isComplete.1 (completeSpace_w1p ⟨Ψ.source, Ψ.open_source⟩ r)).isClosed
  have hS : IsClosed {v : SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r |
      X3_pairL h r (v : WithLp (ENNReal.ofReal r)
        (Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.target) ×
          Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.target))) ∈
        sobolevSubmodule ⟨Ψ.source, Ψ.open_source⟩ r} :=
    hclosed.preimage ((X3_pairL h r).continuous.comp continuous_subtype_val)
  obtain ⟨ws, fs, hfs, hlim⟩ := exists_smoothOn_approx ⟨Ψ.target, Ψ.open_target⟩ r w
  exact hS.mem_of_tendsto hlim
    (Eventually.of_forall fun j => X3_mem_of_smooth h (ws j) (hfs j).1 (hfs j).2)

/-- The pullback `W^{1,r}(Ψ.target) → W^{1,r}(Ψ.source)`, `w ↦ (w ∘ Ψ, (DΨ)ᵀ (∇w ∘ Ψ))`. -/
@[expose] noncomputable def X3_pull {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)] :
    SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r →L[ℝ] SobolevSpace ⟨Ψ.source, Ψ.open_source⟩ r :=
  ((X3_pairL h r).comp (sobolevSubmodule ⟨Ψ.target, Ψ.open_target⟩ r).subtypeL).codRestrict
    (sobolevSubmodule ⟨Ψ.source, Ψ.open_source⟩ r) (X3_pairL_mem h r)

theorem X3_pull_value {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)]
    (w : SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r) :
    (X3_pull h r w).value = X3_pv h r w.value :=
  rfl

theorem X3_pull_grad {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)]
    (w : SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r) :
    (X3_pull h r w).grad = X3_pg h r w.grad :=
  rfl

/-- The norm bound of the pullback. -/
theorem X3_pull_norm {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)]
    (w : SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r) :
    ‖X3_pull h r w‖ ≤ (1 + (L₁ : ℝ)) * (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r) * ‖w‖ := by
  set M := (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r) with hM
  have hM0 : 0 ≤ M := by positivity
  have hv : ‖w.value‖ ≤ ‖w‖ := by
    have := WithLp.norm_fst_le (x := (w : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.target) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.target))))
    rwa [← WithLp.ofLp_fst] at this
  have hg : ‖w.grad‖ ≤ ‖w‖ := by
    have := WithLp.norm_snd_le (x := (w : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict Ψ.target) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r) (volume.restrict Ψ.target))))
    rwa [← WithLp.ofLp_snd] at this
  have h1 := X3_pv_norm h r w.value
  have h2 := X3_pg_norm h r w.grad
  have hsplit : ‖X3_pull h r w‖ ≤ ‖X3_pv h r w.value‖ + ‖X3_pg h r w.grad‖ := by
    change ‖WithLp.toLp (ENNReal.ofReal r) (X3_pv h r w.value, X3_pg h r w.grad)‖ ≤ _
    calc ‖WithLp.toLp (ENNReal.ofReal r) (X3_pv h r w.value, X3_pg h r w.grad)‖
        = ‖WithLp.toLp (ENNReal.ofReal r) (X3_pv h r w.value, 0) +
            WithLp.toLp (ENNReal.ofReal r) (0, X3_pg h r w.grad)‖ := by
          rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
      _ ≤ _ := norm_add_le _ _
      _ = _ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
  calc ‖X3_pull h r w‖ ≤ 1 * M * ‖w.value‖ + L₁ * M * ‖w.grad‖ :=
        hsplit.trans (add_le_add h1 h2)
    _ ≤ 1 * M * ‖w‖ + L₁ * M * ‖w‖ := by gcongr
    _ = (1 + L₁) * M * ‖w‖ := by ring

/-- Two elements of `W^{1,r}(Ω)` with a.e. equal values and gradients are equal. -/
theorem X3_ext {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {u v : SobolevSpace Ω r}
    (h1 : u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value)
    (h2 : (fun x => WithLp.ofLp (u.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => WithLp.ofLp (v.grad x)) :
    u = v := by
  have hv : u.value = v.value := Lp.ext h1
  have hg : u.grad = v.grad := Lp.ext (h2.mono fun x hx => WithLp.ofLp_injective 2 hx)
  apply Subtype.ext
  apply WithLp.ofLp_injective _
  exact Prod.ext hv hg

/-- Pulling back through `Ψ.symm` and then through `Ψ` is the identity on `W^{1,r}` of the
source. -/
theorem X3_pull_pull_symm {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L₁ L₂ : ℝ≥0}
    (h : LipPair Ψ L₁ L₂) (r : ℝ) [Fact (1 ≤ r)]
    (u : SobolevSpace ⟨Ψ.source, Ψ.open_source⟩ r) :
    X3_pull h r (X3_pull (X3_lipPair_symm h) r u) = u := by
  have hJ := (X3_jacobian_ae h).2.2
  apply X3_ext
  · change ⇑(X3_pv h r (X3_pv (X3_lipPair_symm h) r u.value)) =ᵐ[volume.restrict Ψ.source]
      ⇑u.value
    filter_upwards [X3_pv_ae h r (X3_pv (X3_lipPair_symm h) r u.value),
      X3_ae_comp h (X3_pv_ae (X3_lipPair_symm h) r u.value),
      ae_restrict_mem Ψ.open_source.measurableSet] with y h1 h2 h3
    exact h1.trans (h2.trans (congrArg (⇑u.value) (Ψ.left_inv h3)))
  · change (fun y => WithLp.ofLp (X3_pg h r (X3_pg (X3_lipPair_symm h) r u.grad) y))
      =ᵐ[volume.restrict Ψ.source] fun y => WithLp.ofLp (u.grad y)
    filter_upwards [X3_pg_ae h r (X3_pg (X3_lipPair_symm h) r u.grad),
      X3_ae_comp h (X3_pg_ae (X3_lipPair_symm h) r u.grad), hJ,
      ae_restrict_mem Ψ.open_source.measurableSet] with y h1 h2 h3 h4
    have key : (X3_jac Ψ y)ᵀ *ᵥ ((X3_jac Ψ.symm (Ψ y))ᵀ *ᵥ
        WithLp.ofLp (u.grad (Ψ.symm (Ψ y)))) = WithLp.ofLp (u.grad y) := by
      rw [Ψ.left_inv h4, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h3.2.1,
        Matrix.transpose_one, Matrix.one_mulVec]
    exact h1.trans ((congrArg ((X3_jac Ψ y)ᵀ *ᵥ ·) h2).trans key)

end X3Helpers

/-- Every bi-Lipschitz chart induces, by composition, a `W^{1,r}` isomorphism between its
target and its source, with transpose-Jacobian gradients a.e. in both directions and norm bounds
by a constant depending only on `n`, `r`, `L₁`, `L₂`. -/
theorem exists_pullbackEquiv {n : ℕ} (r : ℝ) [Fact (1 ≤ r)] (L₁ L₂ : ℝ≥0) :
    let J : ((Fin n → ℝ) → (Fin n → ℝ)) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun f y => Matrix.of fun i j => fderiv ℝ f y (Pi.single j 1) i
    ∃ C : ℝ, 0 < C ∧ ∀ Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ), LipPair Ψ L₁ L₂ →
      ∃ B : SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r ≃L[ℝ]
          SobolevSpace ⟨Ψ.source, Ψ.open_source⟩ r,
        (∀ w : SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r,
          (B w).value =ᵐ[volume.restrict Ψ.source] (fun y => w.value (Ψ y)) ∧
          (fun y => WithLp.ofLp ((B w).grad y)) =ᵐ[volume.restrict Ψ.source]
            fun y => (J Ψ y)ᵀ *ᵥ WithLp.ofLp (w.grad (Ψ y))) ∧
        (∀ u : SobolevSpace ⟨Ψ.source, Ψ.open_source⟩ r,
          (B.symm u).value =ᵐ[volume.restrict Ψ.target] (fun x => u.value (Ψ.symm x)) ∧
          (fun x => WithLp.ofLp ((B.symm u).grad x)) =ᵐ[volume.restrict Ψ.target]
            fun x => (J Ψ.symm x)ᵀ *ᵥ WithLp.ofLp (u.grad (Ψ.symm x))) ∧
        (∀ w, ‖B w‖ ≤ C * ‖w‖) ∧ ∀ u, ‖B.symm u‖ ≤ C * ‖u‖ := by
  intro J
  refine ⟨1 + max ((1 + (L₁ : ℝ)) * (n.factorial * (L₂ : ℝ) ^ n) ^ (1 / r))
    ((1 + (L₂ : ℝ)) * (n.factorial * (L₁ : ℝ) ^ n) ^ (1 / r)), by positivity, fun Ψ h => ?_⟩
  have h' := X3_lipPair_symm h
  let B : SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r ≃L[ℝ]
      SobolevSpace ⟨Ψ.source, Ψ.open_source⟩ r :=
    ContinuousLinearEquiv.equivOfInverse (X3_pull h r) (X3_pull h' r)
      (fun w => X3_pull_pull_symm h' r w) (fun u => X3_pull_pull_symm h r u)
  have hB : ∀ w, B w = X3_pull h r w := fun w => rfl
  refine ⟨B, fun w => ⟨?_, ?_⟩, fun u => ⟨?_, ?_⟩, fun w => ?_, fun u => ?_⟩
  · rw [hB, X3_pull_value]
    exact X3_pv_ae h r w.value
  · rw [hB, X3_pull_grad]
    exact X3_pg_ae h r w.grad
  · exact X3_pv_ae h' r u.value
  · exact X3_pg_ae h' r u.grad
  · rw [hB]
    refine (X3_pull_norm h r w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  · refine (X3_pull_norm h' r u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)

end PLaplace

end
