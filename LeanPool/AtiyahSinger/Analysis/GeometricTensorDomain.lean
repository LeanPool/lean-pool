/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.LinearPMapGraph
public import LeanPool.AtiyahSinger.Analysis.ClosedMetricL2Realization
public import LeanPool.AtiyahSinger.Analysis.ExternalTensorH1Elliptic
public import LeanPool.AtiyahSinger.Analysis.ExternalTensorH1Mixed
public import LeanPool.AtiyahSinger.Analysis.ExternalTensorL2
public import LeanPool.AtiyahSinger.Analysis.GradedTensorSmoothCore
public import LeanPool.AtiyahSinger.Analysis.GradedTensorJointEnergy
public import LeanPool.AtiyahSinger.Analysis.HilbertTensorAmplification
public import LeanPool.AtiyahSinger.Analysis.HilbertTensorOperator
public import Mathlib.Analysis.Normed.Operator.Banach
/-!
# The geometric H1 domain of the elliptic graded product

Public module ID: M0662.

Transport the closed tensor matrix into the exterior-bundle integral L2 spaces
and identify its exact graph with geometric H1. The bounded H1 extension is
specified on the two pure smooth tensor families. No assertion that a factorwise
PDO is an ordinary isotropic product PDO is used.

Sources: SG III.13.5 (13.12)--(13.14), pp.249--250; III.2.14--2.15 and
III.5.2--5.3 for Sobolev estimates. Product-H1 graph comparison is the explicit
functional-analytic supplement. This module concerns the selected first-order
native elliptic representatives; arbitrary K classes are treated piecewise in
the existing finite clopen reduction, and equivariant descent is separate.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory UniformSpace
open scoped Manifold ContDiff TensorProduct

/-- Transport a partial linear map along source and target linear equivalences. -/
def transportPartialLinearMap {E F E' F' : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F']
    (D : E →ₗ.[ℂ] F) (e : E ≃ₗ[ℂ] E') (f : F ≃ₗ[ℂ] F') : E' →ₗ.[ℂ] F' :=
  let dom := D.domain.comap e.symm.toLinearMap
  { domain := dom
    toFun := f.toLinearMap.comp (D.toFun.comp
      ((e.symm.toLinearMap.comp dom.subtype).codRestrict D.domain (fun u ↦ u.property))) }

private theorem graph_transportPartialLinearMap {E F E' F' : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F']
    (D : E →ₗ.[ℂ] F) (e : E ≃ₗ[ℂ] E') (f : F ≃ₗ[ℂ] F') :
    (transportPartialLinearMap D e f).graph = D.graph.map (e.prodCongr f).toLinearMap := by
  let L := transportPartialLinearMap D e f
  apply Submodule.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := L.mem_graph_iff'.mp hz
    let y : D.domain := ⟨e.symm x.val, x.property⟩
    exact ⟨(y.val, D y), D.mem_graph y, Prod.ext (e.apply_symm_apply x.val) rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := D.mem_graph_iff'.mp hz
    have hx : e y.val ∈ L.domain := by
      change e.symm (e y.val) ∈ D.domain
      rw [e.symm_apply_apply]
      exact y.property
    apply L.mem_graph_iff.mpr
    refine ⟨⟨e y.val, hx⟩, rfl, ?_⟩
    exact congrArg (fun v : D.domain ↦ f (D v)) (Subtype.ext (e.symm_apply_apply y.val))

private theorem isClosed_image_of_continuousLinearEquiv
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : U ≃L[ℂ] V) (S : Submodule ℂ U) (hS : IsClosed (S : Set U)) :
    IsClosed (S.map e.toLinearEquiv.toLinearMap : Set V) :=
  e.toHomeomorph.isClosedMap S hS

private theorem ker_transportPartialLinearMap {E F E' F' : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F']
    (D : E →ₗ.[ℂ] F) (e : E ≃ₗ[ℂ] E') (f : F ≃ₗ[ℂ] F') :
    (transportPartialLinearMap D e f).ker = D.ker.map e.toLinearMap := by
  let L := transportPartialLinearMap D e f
  ext x
  constructor
  · intro hx
    obtain ⟨u, rfl, hu⟩ := L.mem_ker_iff.mp hx
    let v : D.domain := ⟨e.symm u.val, u.property⟩
    refine ⟨v.val, D.mem_ker_iff.mpr ⟨v, rfl, ?_⟩, e.apply_symm_apply u.val⟩
    apply f.injective
    exact hu.trans (map_zero f).symm
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, rfl, hzero⟩ := D.mem_ker_iff.mp hx
    have hdom : e v.val ∈ L.domain := by
      change e.symm (e v.val) ∈ D.domain
      rw [e.symm_apply_apply]
      exact v.property
    refine L.mem_ker_iff.mpr ⟨⟨e v.val, hdom⟩, rfl, ?_⟩
    change f (D ⟨e.symm (e v.val), hdom⟩) = 0
    have hv : (⟨e.symm (e v.val), hdom⟩ : D.domain) = v :=
      Subtype.ext (e.symm_apply_apply v.val)
    rw [hv, hzero, map_zero]

private theorem range_transportPartialLinearMap {E F E' F' : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F']
    (D : E →ₗ.[ℂ] F) (e : E ≃ₗ[ℂ] E') (f : F ≃ₗ[ℂ] F') :
    (transportPartialLinearMap D e f).toFun.range = D.toFun.range.map f.toLinearMap := by
  let L := transportPartialLinearMap D e f
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    let v : D.domain := ⟨e.symm u.val, u.property⟩
    exact ⟨D v, ⟨v, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    have hdom : e v.val ∈ L.domain := by
      change e.symm (e v.val) ∈ D.domain
      rw [e.symm_apply_apply]
      exact v.property
    refine ⟨⟨e v.val, hdom⟩, ?_⟩
    exact congrArg (fun w : D.domain ↦ f (D w)) (Subtype.ext (e.symm_apply_apply v.val))

/-- Transport the actual kernel and range quotient along the given coordinate equivalences. -/
theorem transportPartialLinearMap_kernel_quotient {E F E' F' : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F']
    (D : E →ₗ.[ℂ] F) (e : E ≃ₗ[ℂ] E') (f : F ≃ₗ[ℂ] F') :
    let L := transportPartialLinearMap D e f
    ∃ k : D.ker ≃ₗ[ℂ] L.ker,
      ∃ q : (F ⧸ D.toFun.range) ≃ₗ[ℂ] (F' ⧸ L.toFun.range),
        (∀ x, (k x).val = e x.val) ∧ ∀ z, q (D.toFun.range.mkQ z) = L.toFun.range.mkQ (f z) := by
  intro L
  let k := (Submodule.equivMapOfInjective e.toLinearMap e.injective D.ker).trans
    (LinearEquiv.ofEq _ _ (ker_transportPartialLinearMap D e f).symm)
  let q := Submodule.Quotient.equiv D.toFun.range L.toFun.range f
    (range_transportPartialLinearMap D e f).symm
  exact ⟨k, q, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem ext_on_withLp_columns {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {a : Set U} {b : Set V} (ha : Dense (Submodule.span ℂ a : Set U))
    (hb : Dense (Submodule.span ℂ b : Set V)) {S T : WithLp 2 (U × V) →L[ℂ] W}
    (h₁ : ∀ x ∈ a, S (WithLp.toLp 2 (x, 0)) = T (WithLp.toLp 2 (x, 0)))
    (h₂ : ∀ y ∈ b, S (WithLp.toLp 2 (0, y)) = T (WithLp.toLp 2 (0, y))) : S = T := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ U V).symm
  let i₁ := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ U V)
  let i₂ := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ U V)
  have hcol₁ : S.comp i₁ = T.comp i₁ := ContinuousLinearMap.ext_on ha fun x hx ↦ h₁ x hx
  have hcol₂ : S.comp i₂ = T.comp i₂ := ContinuousLinearMap.ext_on hb fun y hy ↦ h₂ y hy
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
  have hsplit : e (x, y) = i₁ x + i₂ y := by
    change WithLp.toLp 2 (x, y) = WithLp.toLp 2 (x, 0) + WithLp.toLp 2 (0, y)
    rw [← WithLp.toLp_add]
    simp
  rw [hsplit, map_add, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun hcol₁ x) (DFunLike.congr_fun hcol₂ y)

private theorem withLp_tensor_apply_of_tmul {E F U V : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : E ⊗[ℂ] F →ₗ[ℂ] WithLp 2 (U × V)) (A : E ⊗[ℂ] F →ₗ[ℂ] U)
    (B : E ⊗[ℂ] F →ₗ[ℂ] V)
    (h : ∀ u v, T (u ⊗ₜ[ℂ] v) = WithLp.toLp 2 (A (u ⊗ₜ[ℂ] v), B (u ⊗ₜ[ℂ] v)))
    (x : E ⊗[ℂ] F) : T x = WithLp.toLp 2 (A x, B x) := by
  let S := (WithLp.prodContinuousLinearEquiv 2 ℂ U V).symm.toLinearEquiv.toLinearMap.comp
    (A.prod B)
  exact LinearMap.congr_fun (TensorProduct.ext' (g := T) (h := S) h) x

private theorem tensor_completion_apply_of_tmul {E F X Y Z : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [AddCommGroup X] [Module ℂ X]
    (U : E ⊗[ℂ] F →ₗ[ℂ] X) (J : X →ₗ[ℂ] Z) (j : E ⊗[ℂ] F →ₗ[ℂ] Y)
    (e : Completion Y ≃ₗᵢ[ℂ] Z)
    (h : ∀ u v, J (U (u ⊗ₜ[ℂ] v)) = e (↑(j (u ⊗ₜ[ℂ] v))))
    (x : E ⊗[ℂ] F) : J (U x) = e (↑(j x)) := by
  let L := e.toLinearEquiv.toLinearMap.comp ((Completion.toComplL (S := ℂ)).toLinearMap.comp j)
  exact LinearMap.congr_fun (TensorProduct.ext' (g := J.comp U) (h := L) h) x

private theorem withLp_column_transfer {X U V : Type*} (K : X → WithLp 2 (U × V))
    {x x' : X} {a a' : U} {b b' : V}
    (hx : x = x') (hK : K x' = WithLp.toLp 2 (a, b)) (ha : a = a') (hb : b = b') :
    K x = WithLp.toLp 2 (a', b') :=
  (congrArg K hx).trans (hK.trans (congrArg (WithLp.toLp 2) (Prod.ext ha hb)))

private theorem isClosed_range_of_prod_norm_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (J : X →L[ℂ] Y) (T : X →L[ℂ] Z) (C : ℝ) (hC : 0 < C)
    (h : ∀ u, ‖u‖ ≤ C * (‖J u‖ + ‖T u‖)) :
    IsClosed ((J.prod T).range : Set (Y × Z)) := by
  let B : NNReal := ⟨2 * C, by positivity⟩
  have hB (u : X) : ‖u‖ ≤ B * ‖(J.prod T) u‖ := by
    have hJ : ‖J u‖ ≤ ‖(J.prod T) u‖ := norm_fst_le (J u, T u)
    have hT : ‖T u‖ ≤ ‖(J.prod T) u‖ := norm_snd_le (J u, T u)
    exact (h u).trans (by
      change C * (‖J u‖ + ‖T u‖) ≤ (2 * C) * ‖(J.prod T) u‖
      nlinarith)
  exact ((J.prod T).antilipschitz_of_bound hB).isClosed_range (J.prod T).uniformContinuous

private theorem two_column_graph_norm_bound
    {C₀ C₁ J T j₀ j₁ a b c d u₀ u₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (hj : J ^ 2 = j₀ ^ 2 + j₁ ^ 2) (ht : T ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    (hu₀ : u₀ ≤ C₀ * (j₀ + a + b)) (hu₁ : u₁ ≤ C₁ * (j₁ + c + d)) :
    u₀ + u₁ ≤ 2 * (C₀ + C₁) * (J + T) := by
  have hj₀ : j₀ ≤ J := by nlinarith [sq_nonneg j₁]
  have hj₁ : j₁ ≤ J := by nlinarith [sq_nonneg j₀]
  have ha : a ≤ T := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hb : b ≤ T := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
  have hc : c ≤ T := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
  have hd : d ≤ T := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  calc
    u₀ + u₁ ≤ C₀ * (J + 2 * T) + C₁ * (J + 2 * T) := add_le_add
      (hu₀.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀))
      (hu₁.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁))
    _ = (C₀ + C₁) * (J + 2 * T) := by ring
    _ ≤ (C₀ + C₁) * (2 * (J + T)) :=
      mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hC₀ hC₁)
    _ = 2 * (C₀ + C₁) * (J + T) := by ring

private theorem mem_closedSubmodule_of_dense_span {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : U →L[ℂ] V) (B : Submodule ℂ V) (hB : IsClosed (B : Set V)) (s : Set U)
    (hDense : Dense (Submodule.span ℂ s : Set U)) (h : ∀ u ∈ s, T u ∈ B) (u : U) :
    T u ∈ B := by
  have hin : Submodule.span ℂ s ≤ B.comap T.toLinearMap := Submodule.span_le.mpr h
  exact (hB.preimage T.continuous).closure_subset_iff.mpr hin (hDense u)

private theorem range_eq_transport_of_dense_columns
    {X Y W Z A B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (L : WithLp 2 (X × Y) →L[ℂ] W) (hL : IsClosed (L.range : Set W))
    (e : Z ≃L[ℂ] W) (c₀ : A → Z) (c₁ : B → Z) (u₀ : A → X) (u₁ : B → Y)
    (h₀ : Dense (Submodule.span ℂ (Set.range u₀) : Set X))
    (h₁ : Dense (Submodule.span ℂ (Set.range u₁) : Set Y))
    (hc₀ : ∀ a, L (WithLp.toLp 2 (u₀ a, 0)) = e (c₀ a))
    (hc₁ : ∀ b, L (WithLp.toLp 2 (0, u₁ b)) = e (c₁ b)) :
    (Submodule.span ℂ (Set.range c₀ ∪ Set.range c₁)).topologicalClosure.map e.toLinearMap =
      L.range := by
  let S := Submodule.span ℂ (Set.range c₀ ∪ Set.range c₁)
  let G := S.topologicalClosure.map e.toLinearMap
  have hG : IsClosed (G : Set W) := isClosed_image_of_continuousLinearEquiv e _
    S.isClosed_topologicalClosure
  let pair := (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm
  let i₀ := pair.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ X Y)
  let i₁ := pair.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ X Y)
  apply le_antisymm
  · apply (S.topologicalClosure_map e.toContinuousLinearMap).trans
    apply (S.map e.toLinearMap).topologicalClosure_minimal _ hL
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨i₀ (u₀ a), hc₀ a⟩
    · exact ⟨i₁ (u₁ b), hc₁ b⟩
  · have hleft (x : X) : L (i₀ x) ∈ G :=
      mem_closedSubmodule_of_dense_span (L.comp i₀) G hG _ h₀ (by
        rintro _ ⟨a, rfl⟩
        exact ⟨c₀ a, S.le_topologicalClosure (Submodule.subset_span (Or.inl ⟨a, rfl⟩)),
          (hc₀ a).symm⟩) x
    have hright (y : Y) : L (i₁ y) ∈ G :=
      mem_closedSubmodule_of_dense_span (L.comp i₁) G hG _ h₁ (by
        rintro _ ⟨b, rfl⟩
        exact ⟨c₁ b, S.le_topologicalClosure (Submodule.subset_span (Or.inr ⟨b, rfl⟩)),
          (hc₁ b).symm⟩) y
    rintro z ⟨w, rfl⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := pair.surjective w
    have heq : pair (x, y) = i₀ x + i₁ y := by
      change WithLp.toLp 2 (x, y) = WithLp.toLp 2 (x, 0) + WithLp.toLp 2 (0, y)
      rw [← WithLp.toLp_add]
      simp
    change L (pair (x, y)) ∈ G
    rw [heq, map_add]
    exact G.add_mem (hleft x) (hright y)

private theorem closed_cokernel_equiv_of_transport {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (A : Submodule ℂ U) (B : Submodule ℂ V) (e : U ≃L[ℂ] V)
    (hB : A.map e.toLinearEquiv.toLinearMap = B) (hclosed : IsClosed (A : Set U))
    (f : W →ₗ[ℂ] U ⧸ A) (hf : Function.Bijective f) :
    IsClosed (B : Set V) ∧
      ∃ (q : (U ⧸ A) ≃ₗ[ℂ] (V ⧸ B)) (φ : W ≃ₗ[ℂ] (V ⧸ B)),
        (∀ z, q (A.mkQ z) = B.mkQ (e z)) ∧ ∀ w, φ w = q (f w) := by
  have hclosedB : IsClosed (B : Set V) := by
    rw [← hB]
    exact e.toHomeomorph.isClosedMap _ hclosed
  let q := Submodule.Quotient.equiv A B e.toLinearEquiv hB
  let φ := (LinearEquiv.ofBijective f hf).trans q
  exact ⟨hclosedB, q, φ, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem normSq_withLp_completionCoordinates {X Y U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : Completion X ≃ₗᵢ[ℂ] U) (f : Completion Y ≃ₗᵢ[ℂ] V) (x : X) (y : Y) :
    ‖WithLp.toLp 2 (e (↑x), f (↑y))‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖e (↑x)‖ ^ 2 + ‖f (↑y)‖ ^ 2 = _
  rw [e.norm_map, f.norm_map, Completion.norm_coe, Completion.norm_coe]

private theorem graph_norm_bound_of_dense_withLp_columns {S T X Y U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (left : S → X) (right : T → Y) (hleft : DenseRange left) (hright : DenseRange right)
    (J : WithLp 2 (X × Y) →L[ℂ] U) (K : WithLp 2 (X × Y) →L[ℂ] V) (C : ℝ)
    (hbound : ∀ s t,
      let w := WithLp.toLp 2 (left s, 0) + WithLp.toLp 2 (0, right t)
      ‖w‖ ≤ C * (‖J w‖ + ‖K w‖)) :
    ∀ w, ‖w‖ ≤ C * (‖J w‖ + ‖K w‖) := by
  let pair := (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm
  have hdense := pair.surjective.denseRange.comp (hleft.prodMap hright) pair.continuous
  have hclosed : IsClosed {w : WithLp 2 (X × Y) | ‖w‖ ≤ C * (‖J w‖ + ‖K w‖)} :=
    isClosed_le continuous_norm (continuous_const.mul (J.continuous.norm.add K.continuous.norm))
  intro w
  refine hdense.induction_on w hclosed ?_
  rintro ⟨s, t⟩
  change ‖WithLp.toLp 2 (left s, right t)‖ ≤
    C * (‖J (WithLp.toLp 2 (left s, right t))‖ + ‖K (WithLp.toLp 2 (left s, right t))‖)
  have h : WithLp.toLp 2 (left s, right t) =
      WithLp.toLp 2 (left s, 0) + WithLp.toLp 2 (0, right t) := by
    rw [← WithLp.toLp_add]
    simp
  rw [h]
  exact hbound s t

private theorem tensor_cross_inner_of_adjoint
    {S T S' T' U U' V V' : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup S'] [Module ℂ S'] [AddCommGroup T'] [Module ℂ T']
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [NormedAddCommGroup U'] [InnerProductSpace ℂ U']
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    (i : S →ₗ[ℂ] U) (i' : S' →ₗ[ℂ] U') (j : T →ₗ[ℂ] V) (j' : T' →ₗ[ℂ] V')
    (p : S →ₗ[ℂ] U') (pa : S' →ₗ[ℂ] U) (q : T →ₗ[ℂ] V') (qa : T' →ₗ[ℂ] V)
    (hp : ∀ u v, inner ℂ (p u) (i' v) = inner ℂ (i u) (pa v))
    (hq : ∀ u v, inner ℂ (q u) (j' v) = inner ℂ (j u) (qa v))
    (x : S ⊗[ℂ] T) (y : S' ⊗[ℂ] T') :
    inner ℂ (TensorProduct.map p j x) (TensorProduct.map i' qa y) =
      inner ℂ (TensorProduct.map i q x) (TensorProduct.map pa j' y) := by
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    induction y using TensorProduct.inductionOn with
    | tmul u' v' => simp only [TensorProduct.map_tmul, TensorProduct.inner_tmul, hp, hq]
    | add x y hx hy => simp only [map_add, inner_add_right, hx, hy]
  | add x y hx hy => simp only [map_add, inner_add_left, hx, hy]

private theorem norm_sub_add_sq_of_equal_inner {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a d : U) (b c : V) (h : inner ℂ a d = inner ℂ b c) :
    ‖a - d‖ ^ 2 + ‖b + c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), h]
  ring

private theorem compose_hilbertTensorMap_tmul
    {H K H' K' L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [NormedAddCommGroup L] [NormedSpace ℂ L]
    (f : H →L[ℂ] H') (g : K →L[ℂ] K') (e : HilbertTensorProduct H' K' →L[ℂ] L)
    {w : HilbertTensorProduct H K} {x : H} {y : K} {u : H'} {v : K'}
    (hw : w = ↑(x ⊗ₜ[ℂ] y)) (hf : f x = u) (hg : g y = v) :
    e (hilbertTensorMap f g w) = e (↑(u ⊗ₜ[ℂ] v)) := by
  rw [hw, hilbertTensorMap, ContinuousLinearMap.completion_apply_coe,
    TensorProduct.mapL_tmul, hf, hg]

private theorem sobolevOneToMetricL2_smooth
    {n r : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
    {E : M → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    (A : SmoothBundlePresentation (n := n) (r := r) E)
    (h : SmoothHermitianMetric (n := n) (r := r) E)
    (u : smoothSections (n := n) (r := r) E) :
    (h.sobolevZeroEquivL2 (μ := μ) A)
      (A.sobolevInclusion 1 0 (by norm_num) (A.smoothToSobolev 1 u)) = h.smoothToL2 μ u := by
  rw [A.sobolevInclusion_smoothToSobolev, h.sobolevZeroEquivL2_smooth]

private theorem exists_sobolevOneToMetricL2
    {n r q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
    {E F : M → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [IsSmoothComplexBundle (n := n) (r := r) E]
    [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
    [FiberBundle (EuclideanSpace ℂ (Fin q)) F] [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
    [IsSmoothComplexBundle (n := n) (r := q) F]
    (A : SmoothBundlePresentation (n := n) (r := r) E)
    (B : SmoothBundlePresentation (n := n) (r := q) F)
    (P : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 1)
    (h : SmoothHermitianMetric (n := n) (r := q) F) :
    ∃ T : A.SobolevSpace 1 →L[ℂ] h.L2SectionSpace μ,
      ∀ u, T (A.smoothToSobolev 1 u) = h.smoothToL2 μ (P.toLinearMap u) := by
  let e := h.sobolevZeroEquivL2 (μ := μ) B
  refine ⟨e.toContinuousLinearMap.comp (P.sobolevRealization A B 1 0 (by norm_num)), ?_⟩
  intro u
  exact (congrArg e (P.sobolevRealization_smoothToSobolev A B 1 0 (by norm_num) u)).trans
    (h.sobolevZeroEquivL2_smooth B (P.toLinearMap u))

variable {n m r₀ r₁ s₀ s₁ : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hN : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  [hTM : T2Space M] [hTN : T2Space N]
  [hSCM : SecondCountableTopology M] [hSCN : SecondCountableTopology N]
  [hCM : CompactSpace M] [hCN : CompactSpace N]
  [MeasurableSpace M] [hBM : BorelSpace M]
  [MeasurableSpace N] [hBN : BorelSpace N]
  {μ : Measure M} {ν : Measure N}
  [hμ : IsSmoothPositiveMeasure (n := n) μ]
  [hν : IsSmoothPositiveMeasure (n := m) ν]
  {E₀ : M → Type*}
  [∀ x, NormedAddCommGroup (E₀ x)] [∀ x, NormedSpace ℂ (E₀ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r₀)) E₀)]
  [FiberBundle (EuclideanSpace ℂ (Fin r₀)) E₀]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r₀)) E₀]
  [hE₀ : IsSmoothComplexBundle (n := n) (r := r₀) E₀]
  {E₁ : M → Type*}
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r₁)) E₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin r₁)) E₁]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r₁)) E₁]
  [hE₁ : IsSmoothComplexBundle (n := n) (r := r₁) E₁]
  {F₀ : N → Type*}
  [∀ x, NormedAddCommGroup (F₀ x)] [∀ x, NormedSpace ℂ (F₀ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s₀)) F₀)]
  [FiberBundle (EuclideanSpace ℂ (Fin s₀)) F₀]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s₀)) F₀]
  [hF₀ : IsSmoothComplexBundle (n := m) (r := s₀) F₀]
  {F₁ : N → Type*}
  [∀ x, NormedAddCommGroup (F₁ x)] [∀ x, NormedSpace ℂ (F₁ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s₁)) F₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin s₁)) F₁]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s₁)) F₁]
  [hF₁ : IsSmoothComplexBundle (n := m) (r := s₁) F₁]

include hM hN hTM hTN hSCM hSCN hCM hCN hBM hBN hμ hν hE₀ hE₁ hF₀ hF₁

variable (h₀ : SmoothHermitianMetric (n := n) (r := r₀) E₀)
  (h₁ : SmoothHermitianMetric (n := n) (r := r₁) E₁)
  (k₀ : SmoothHermitianMetric (n := m) (r := s₀) F₀)
  (k₁ : SmoothHermitianMetric (n := m) (r := s₁) F₁)
  (P : PseudodifferentialOperator (n := n) (r := r₀) (q := r₁) E₀ E₁ μ 1)
  (Q : PseudodifferentialOperator (n := m) (r := s₀) (q := s₁) F₀ F₁ ν 1)

/-- The original closed graded tensor matrix in the actual exterior-bundle L2 spaces. -/
def gradedProductL2Operator :
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let g₀₀ := externalTensorMetric h₀ k₀
    let g₁₁ := externalTensorMetric h₁ k₁
    let g₁₀ := externalTensorMetric h₁ k₀
    let g₀₁ := externalTensorMetric h₀ k₁
    WithLp 2 (g₀₀.L2SectionSpace (μ.prod ν) × g₁₁.L2SectionSpace (μ.prod ν)) →ₗ.[ℂ]
      WithLp 2 (g₁₀.L2SectionSpace (μ.prod ν) × g₀₁.L2SectionSpace (μ.prod ν)) := by
  letI := euclideanProductChartedSpace (n := n) (m := m) M N
  letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
  letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
  letI := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
  letI := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
  letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  let Ueven := (externalTensorL2Equiv μ ν h₀ k₀).withLpProdCongr 2
    (externalTensorL2Equiv μ ν h₁ k₁)
  let Uodd := (externalTensorL2Equiv μ ν h₁ k₀).withLpProdCongr 2
    (externalTensorL2Equiv μ ν h₀ k₁)
  let P₀ := P.metricL2ClosedRealization h₀ h₁
  let Q₀ := Q.metricL2ClosedRealization k₀ k₁
  let D := gradedTensorOperator P₀ Q₀
  exact transportPartialLinearMap D Ueven.toLinearEquiv Uodd.toLinearEquiv

private theorem exists_externalTensorH1_partialRealizations :
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let g₁₀ := externalTensorMetric h₁ k₀
    let g₀₁ := externalTensorMetric h₀ k₁
    ∀ A : SmoothBundlePresentation (n := n + m) (r := r₀ * s₀) (externalTensorFiber E₀ F₀),
      ∃ (U : A.SobolevSpace 1 →L[ℂ] g₁₀.L2SectionSpace (μ.prod ν))
        (V : A.SobolevSpace 1 →L[ℂ] g₀₁.L2SectionSpace (μ.prod ν)),
        (∀ (u : smoothSections (n := n) (r := r₀) E₀)
          (v : smoothSections (n := m) (r := s₀) F₀),
          U (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v)) =
            g₁₀.smoothToL2 (μ.prod ν) (externalTensorSection E₁ F₀ (P.toLinearMap u) v)) ∧
        ∀ (u : smoothSections (n := n) (r := r₀) E₀)
          (v : smoothSections (n := m) (r := s₀) F₀),
          V (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v)) =
            g₀₁.smoothToL2 (μ.prod ν) (externalTensorSection E₀ F₁ u (Q.toLinearMap v)) := by
  classical
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
  let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  intro g₁₀ g₀₁ A
  let A₀ := Classical.choice (nonempty_smoothBundlePresentation (n := n) (r := r₀) E₀)
  let A₁ := Classical.choice (nonempty_smoothBundlePresentation (n := n) (r := r₁) E₁)
  let B₀ := Classical.choice (nonempty_smoothBundlePresentation (n := m) (r := s₀) F₀)
  let B₁ := Classical.choice (nonempty_smoothBundlePresentation (n := m) (r := s₁) F₁)
  let C₀₀ := externalTensorPresentation A₀ B₀
  -- The exact mixed embeddings control the two partial directions independently.
  obtain ⟨L₀₀, R₀₀, _, _, hL₀₀, hR₀₀⟩ := exists_externalTensorH1_mixed_maps A₀ B₀
  let pp := exists_sobolevOneToMetricL2 A₀ A₁ P h₁
  let qq := exists_sobolevOneToMetricL2 B₀ B₁ Q k₁
  let p := pp.choose
  let q := qq.choose
  have hp := pp.choose_spec
  have hq := qq.choose_spec
  let e₀ := (h₀.sobolevZeroEquivL2 (μ := μ) A₀).toContinuousLinearMap
  let f₀ := (k₀.sobolevZeroEquivL2 (μ := ν) B₀).toContinuousLinearMap
  have he₀ (u : smoothSections (n := n) (r := r₀) E₀) :
      e₀ (A₀.smoothToSobolev 0 u) = h₀.smoothToL2 μ u :=
    h₀.sobolevZeroEquivL2_smooth A₀ u
  have hf₀ (u : smoothSections (n := m) (r := s₀) F₀) :
      f₀ (B₀.smoothToSobolev 0 u) = k₀.smoothToL2 ν u :=
    k₀.sobolevZeroEquivL2_smooth B₀ u
  let α := (A.sobolevEquiv C₀₀ 1).toContinuousLinearMap
  have hα (u : smoothSections (n := n + m) (r := r₀ * s₀) (externalTensorFiber E₀ F₀)) :
      α (A.smoothToSobolev 1 u) = C₀₀.smoothToSobolev 1 u :=
    A.sobolevEquiv_smoothToSobolev C₀₀ 1 u
  let e₁₀ : HilbertTensorProduct (h₁.L2SectionSpace μ) (k₀.L2SectionSpace ν) →L[ℂ]
      g₁₀.L2SectionSpace (μ.prod ν) :=
    (externalTensorL2Equiv μ ν h₁ k₀).toLinearIsometry.toContinuousLinearMap
  let e₀₁ : HilbertTensorProduct (h₀.L2SectionSpace μ) (k₁.L2SectionSpace ν) →L[ℂ]
      g₀₁.L2SectionSpace (μ.prod ν) :=
    (externalTensorL2Equiv μ ν h₀ k₁).toLinearIsometry.toContinuousLinearMap
  -- Assemble the two bounded partial actions in the original exterior-bundle L2 spaces.
  let U : A.SobolevSpace 1 →L[ℂ] g₁₀.L2SectionSpace (μ.prod ν) :=
    e₁₀.comp ((TensorProduct.mapL p f₀).completion.comp (L₀₀.comp α))
  let V : A.SobolevSpace 1 →L[ℂ] g₀₁.L2SectionSpace (μ.prod ν) :=
    e₀₁.comp ((TensorProduct.mapL e₀ q).completion.comp (R₀₀.comp α))
  have hU (u : smoothSections (n := n) (r := r₀) E₀)
      (v : smoothSections (n := m) (r := s₀) F₀) :
      U (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v)) =
        g₁₀.smoothToL2 (μ.prod ν) (externalTensorSection E₁ F₀ (P.toLinearMap u) (v)) := by
    have hinput := (congrArg L₀₀ (hα (externalTensorSection E₀ F₀ u v))).trans
      (hL₀₀ u v)
    exact (compose_hilbertTensorMap_tmul p f₀ e₁₀ hinput (hp u) (hf₀ v)).trans
      (externalTensorL2Equiv_smooth μ ν h₁ k₀ (P.toLinearMap u) v)
  have hV (u : smoothSections (n := n) (r := r₀) E₀)
      (v : smoothSections (n := m) (r := s₀) F₀) :
      V (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v)) =
        g₀₁.smoothToL2 (μ.prod ν) (externalTensorSection E₀ F₁ (u) (Q.toLinearMap v)) := by
    have hinput := (congrArg R₀₀ (hα (externalTensorSection E₀ F₀ u v))).trans
      (hR₀₀ u v)
    exact (compose_hilbertTensorMap_tmul e₀ q e₀₁ hinput (he₀ u) (hq v)).trans
      (externalTensorL2Equiv_smooth μ ν h₀ k₁ u (Q.toLinearMap v))
  exact ⟨U, V, hU, hV⟩

-- The extended limit accommodates the product Sobolev realization and closed graph comparisons.
/-- The graded matrix on pure smooth tensors extends uniquely from actual product H1. -/
theorem existsUnique_gradedProductH1Extension :
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let g₁₀ := externalTensorMetric h₁ k₀
    let g₀₁ := externalTensorMetric h₀ k₁
    ∀ (A : SmoothBundlePresentation (n := n + m) (r := r₀ * s₀)
        (externalTensorFiber E₀ F₀))
      (B : SmoothBundlePresentation (n := n + m) (r := r₁ * s₁)
        (externalTensorFiber E₁ F₁)),
    ∃! T : WithLp 2 (A.SobolevSpace 1 × B.SobolevSpace 1) →L[ℂ]
        WithLp 2 (g₁₀.L2SectionSpace (μ.prod ν) × g₀₁.L2SectionSpace (μ.prod ν)),
      (∀ (u : smoothSections (n := n) (r := r₀) E₀)
          (v : smoothSections (n := m) (r := s₀) F₀),
        T (WithLp.toLp 2 (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v), 0)) =
          WithLp.toLp 2
            (g₁₀.smoothToL2 (μ.prod ν) (externalTensorSection E₁ F₀ (P.toLinearMap u) v),
              g₀₁.smoothToL2 (μ.prod ν) (externalTensorSection E₀ F₁ u (Q.toLinearMap v)))) ∧
      (∀ (u : smoothSections (n := n) (r := r₁) E₁)
          (v : smoothSections (n := m) (r := s₁) F₁),
        T (WithLp.toLp 2 (0, B.smoothToSobolev 1 (externalTensorSection E₁ F₁ u v))) =
          WithLp.toLp 2
            (-g₁₀.smoothToL2 (μ.prod ν)
              (externalTensorSection E₁ F₀ u ((Q.metricFormalAdjoint k₀ k₁).toLinearMap v)),
              g₀₁.smoothToL2 (μ.prod ν)
                (externalTensorSection E₀ F₁
                  ((P.metricFormalAdjoint h₀ h₁).toLinearMap u) v))) := by
  classical
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
  let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  intro g₁₀ g₀₁ A B
  let forward := exists_externalTensorH1_partialRealizations h₀ h₁ k₀ k₁ P Q A
  let backward := exists_externalTensorH1_partialRealizations h₁ h₀ k₁ k₀
    (P.metricFormalAdjoint h₀ h₁) (Q.metricFormalAdjoint k₀ k₁) B
  let U := forward.choose
  let V := forward.choose_spec.choose
  let Z := backward.choose
  let W := backward.choose_spec.choose
  have hU := forward.choose_spec.choose_spec.1
  have hV := forward.choose_spec.choose_spec.2
  have hZ := backward.choose_spec.choose_spec.1
  have hW := backward.choose_spec.choose_spec.2
  let inEq := WithLp.prodContinuousLinearEquiv 2 ℂ (A.SobolevSpace 1) (B.SobolevSpace 1)
  let outEq := WithLp.prodContinuousLinearEquiv 2 ℂ
    (g₁₀.L2SectionSpace (μ.prod ν)) (g₀₁.L2SectionSpace (μ.prod ν))
  let T := outEq.symm.toContinuousLinearMap.comp
    (((U.coprod (-W)).prod (V.coprod Z)).comp inEq.toContinuousLinearMap)
  -- The two columns retain precisely the original graded matrix signs.
  have hfirst (u : smoothSections (n := n) (r := r₀) E₀)
      (v : smoothSections (n := m) (r := s₀) F₀) :
      T (WithLp.toLp 2 (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v), 0)) =
        WithLp.toLp 2
          (g₁₀.smoothToL2 (μ.prod ν) (externalTensorSection E₁ F₀ (P.toLinearMap u) v),
            g₀₁.smoothToL2 (μ.prod ν) (externalTensorSection E₀ F₁ u (Q.toLinearMap v))) := by
    change WithLp.toLp 2
      (U (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v)) + -(W 0),
        V (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v)) + Z 0) = _
    simp only [map_zero, neg_zero, add_zero]
    exact congrArg (WithLp.toLp 2) (Prod.ext (hU u v) (hV u v))
  have hsecond (u : smoothSections (n := n) (r := r₁) E₁)
      (v : smoothSections (n := m) (r := s₁) F₁) :
      T (WithLp.toLp 2 (0, B.smoothToSobolev 1 (externalTensorSection E₁ F₁ u v))) =
        WithLp.toLp 2
          (-g₁₀.smoothToL2 (μ.prod ν)
            (externalTensorSection E₁ F₀ u ((Q.metricFormalAdjoint k₀ k₁).toLinearMap v)),
            g₀₁.smoothToL2 (μ.prod ν)
              (externalTensorSection E₀ F₁
                ((P.metricFormalAdjoint h₀ h₁).toLinearMap u) v)) := by
    change WithLp.toLp 2
      (U 0 + -(W (B.smoothToSobolev 1 (externalTensorSection E₁ F₁ u v))),
        V 0 + Z (B.smoothToSobolev 1 (externalTensorSection E₁ F₁ u v))) = _
    simp only [map_zero, zero_add]
    exact congrArg (WithLp.toLp 2) (Prod.ext (congrArg Neg.neg (hW u v)) (hZ u v))
  refine ⟨T, ⟨hfirst, hsecond⟩, ?_⟩
  intro S hS
  refine ext_on_withLp_columns (dense_span_externalTensorH1 (E := E₀) (F := F₀) A)
    (dense_span_externalTensorH1 (E := E₁) (F := F₁) B) ?_ ?_
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    exact (hS.1 u v).trans (hfirst u v).symm
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    exact (hS.2 u v).trans (hsecond u v).symm

/-- The bounded product-H1 action selected by its two exact smooth tensor columns. -/
def gradedProductH1Extension :
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let g₁₀ := externalTensorMetric h₁ k₀
    let g₀₁ := externalTensorMetric h₀ k₁
    ∀ (A : SmoothBundlePresentation (n := n + m) (r := r₀ * s₀)
        (externalTensorFiber E₀ F₀))
      (B : SmoothBundlePresentation (n := n + m) (r := r₁ * s₁)
        (externalTensorFiber E₁ F₁)),
    WithLp 2 (A.SobolevSpace 1 × B.SobolevSpace 1) →L[ℂ]
      WithLp 2 (g₁₀.L2SectionSpace (μ.prod ν) × g₀₁.L2SectionSpace (μ.prod ν)) := by
  letI := euclideanProductChartedSpace (n := n) (m := m) M N
  letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
  letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
  letI := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
  letI := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
  letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  exact fun A B ↦ (existsUnique_gradedProductH1Extension h₀ h₁ k₀ k₁ P Q A B).exists.choose

-- The extended limit accommodates the product Sobolev realization and closed graph comparisons.
/-- Ellipticity bounds the geometric H1 norm by the actual L2 matrix graph norm. -/
theorem gradedProductH1Extension_graph_norm (hP : P.IsElliptic) (hQ : Q.IsElliptic) :
    let := euclideanProductChartedSpace (n := n) (m := m) M N
    let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let g₀₀ := externalTensorMetric h₀ k₀
    let g₁₁ := externalTensorMetric h₁ k₁
    let g₁₀ := externalTensorMetric h₁ k₀
    let g₀₁ := externalTensorMetric h₀ k₁
    ∀ (A : SmoothBundlePresentation (n := n + m) (r := r₀ * s₀)
        (externalTensorFiber E₀ F₀))
      (B : SmoothBundlePresentation (n := n + m) (r := r₁ * s₁)
        (externalTensorFiber E₁ F₁)),
    let J₀ := (g₀₀.sobolevZeroEquivL2 (μ := μ.prod ν) A).toContinuousLinearMap.comp
      (A.sobolevInclusion 1 0 (by norm_num))
    let J₁ := (g₁₁.sobolevZeroEquivL2 (μ := μ.prod ν) B).toContinuousLinearMap.comp
      (B.sobolevInclusion 1 0 (by norm_num))
    let J := (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
      ((J₀.prodMap J₁).comp
        (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)
    let T : WithLp 2 (A.SobolevSpace 1 × B.SobolevSpace 1) →L[ℂ]
        WithLp 2 (g₁₀.L2SectionSpace (μ.prod ν) × g₀₁.L2SectionSpace (μ.prod ν)) :=
      gradedProductH1Extension h₀ h₁ k₀ k₁ P Q A B
    ∃ C : ℝ, 0 < C ∧ ∀ w : WithLp 2 (A.SobolevSpace 1 × B.SobolevSpace 1),
      ‖w‖ ≤ C * (‖J w‖ + ‖T w‖) := by
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₀₀ g₁₁ g₁₀ g₀₁ A B J₀ J₁ J T
  let X := WithLp 2 (A.SobolevSpace 1 × B.SobolevSpace 1)
  let iA : A.SobolevSpace 1 →L[ℂ] X :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℂ _ _)
  let iB : B.SobolevSpace 1 →L[ℂ] X :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℂ _ _)
  let SE₀ := smoothSections (n := n) (r := r₀) E₀
  let SE₁ := smoothSections (n := n) (r := r₁) E₁
  let SF₀ := smoothSections (n := m) (r := s₀) F₀
  let SF₁ := smoothSections (n := m) (r := s₁) F₁
  let B₀ : SE₀ →ₗ[ℂ] SF₀ →ₗ[ℂ]
      smoothSections (n := n + m) (r := r₀ * s₀) (externalTensorFiber E₀ F₀) :=
    externalTensorSectionBilinear (E := E₀) (F := F₀)
  let U₀ : SE₀ ⊗[ℂ] SF₀ →ₗ[ℂ] A.SobolevSpace 1 :=
    (A.smoothToSobolev 1).comp (TensorProduct.lift B₀)
  have hU₀ (u : SE₀) (v : SF₀) :
      U₀ (u ⊗ₜ[ℂ] v) = A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v) := rfl
  let B₁ : SE₁ →ₗ[ℂ] SF₁ →ₗ[ℂ]
      smoothSections (n := n + m) (r := r₁ * s₁) (externalTensorFiber E₁ F₁) :=
    externalTensorSectionBilinear (E := E₁) (F := F₁)
  let U₁ : SE₁ ⊗[ℂ] SF₁ →ₗ[ℂ] B.SobolevSpace 1 :=
    (B.smoothToSobolev 1).comp (TensorProduct.lift B₁)
  have hU₁ (u : SE₁) (v : SF₁) :
      U₁ (u ⊗ₜ[ℂ] v) = B.smoothToSobolev 1 (externalTensorSection E₁ F₁ u v) := rfl
  -- Each parity component has its own actual two-factor elliptic estimate.
  let Pa := P.metricFormalAdjoint h₀ h₁
  let Qa := Q.metricFormalAdjoint k₀ k₁
  have hPa : Pa.IsElliptic := (P.isElliptic_metricFormalAdjoint_iff h₀ h₁).mpr hP
  have hQa : Qa.IsElliptic := (Q.isElliptic_metricFormalAdjoint_iff k₀ k₁).mpr hQ
  have hEstimate₀ := exists_externalTensorH1_elliptic_estimate h₀ h₁ k₀ k₁ P Q hP hQ A U₀ hU₀
  have hEstimate₁ := exists_externalTensorH1_elliptic_estimate h₁ h₀ k₁ k₀ Pa Qa hPa hQa B U₁ hU₁
  let C₀ := hEstimate₀.choose
  let C₁ := hEstimate₁.choose
  have hC₀ := hEstimate₀.choose_spec.1
  have hC₁ := hEstimate₁.choose_spec.1
  let j₀ := TensorProduct.map (h₀.smoothToL2 μ) (k₀.smoothToL2 ν)
  let j₁ := TensorProduct.map (h₁.smoothToL2 μ) (k₁.smoothToL2 ν)
  let a := TensorProduct.map ((h₁.smoothToL2 μ).comp P.toLinearMap) (k₀.smoothToL2 ν)
  let b := TensorProduct.map (h₀.smoothToL2 μ) ((k₁.smoothToL2 ν).comp Q.toLinearMap)
  let adjointP : SE₁ →ₗ[ℂ] h₀.L2SectionSpace μ := (h₀.smoothToL2 μ).comp Pa.toLinearMap
  let adjointQ : SF₁ →ₗ[ℂ] k₀.L2SectionSpace ν := (k₀.smoothToL2 ν).comp Qa.toLinearMap
  let c := TensorProduct.map adjointP (k₁.smoothToL2 ν)
  let d := TensorProduct.map (h₁.smoothToL2 μ) adjointQ
  let e₀₀ := externalTensorL2Equiv μ ν h₀ k₀
  let e₁₁ := externalTensorL2Equiv μ ν h₁ k₁
  let e₁₀ := externalTensorL2Equiv μ ν h₁ k₀
  let e₀₁ := externalTensorL2Equiv μ ν h₀ k₁
  have hspec := (existsUnique_gradedProductH1Extension h₀ h₁ k₀ k₁ P Q A B).exists.choose_spec
  -- The original selected extension and inclusion retain their exact smooth tensor columns.
  have hJ₀ := tensor_completion_apply_of_tmul U₀ J₀.toLinearMap j₀ e₀₀ fun u v ↦
    (congrArg J₀ (hU₀ u v)).trans ((sobolevOneToMetricL2_smooth A g₀₀ _).trans
      (externalTensorL2Equiv_smooth μ ν h₀ k₀ u v).symm)
  have hJ₁ := tensor_completion_apply_of_tmul U₁ J₁.toLinearMap j₁ e₁₁ fun u v ↦
    (congrArg J₁ (hU₁ u v)).trans ((sobolevOneToMetricL2_smooth B g₁₁ _).trans
      (externalTensorL2Equiv_smooth μ ν h₁ k₁ u v).symm)
  have hT₀ (x : SE₀ ⊗[ℂ] SF₀) :
      T (iA (U₀ x)) = WithLp.toLp 2 (e₁₀ (↑(a x)), e₀₁ (↑(b x))) := by
    refine withLp_tensor_apply_of_tmul
      ((T.comp iA).toLinearMap.comp U₀)
      (e₁₀.toLinearEquiv.toLinearMap.comp ((Completion.toComplL (S := ℂ)).toLinearMap.comp a))
      (e₀₁.toLinearEquiv.toLinearMap.comp ((Completion.toComplL (S := ℂ)).toLinearMap.comp b))
      ?_ x
    intro u v
    change T (iA (U₀ (u ⊗ₜ[ℂ] v))) =
      WithLp.toLp 2 (e₁₀ (↑(a (u ⊗ₜ[ℂ] v))), e₀₁ (↑(b (u ⊗ₜ[ℂ] v))))
    simp only [a, b, TensorProduct.map_tmul, LinearMap.comp_apply]
    have hl := (externalTensorL2Equiv_smooth μ ν h₁ k₀ (P.toLinearMap u) v).symm
    have hr := (externalTensorL2Equiv_smooth μ ν h₀ k₁ u (Q.toLinearMap v)).symm
    exact @withLp_column_transfer (A.SobolevSpace 1)
      (g₁₀.L2SectionSpace (μ.prod ν)) (g₀₁.L2SectionSpace (μ.prod ν))
      (fun z ↦ T (iA z)) _ _ _ _ _ _ (hU₀ u v) (hspec.1 u v) hl hr
  have hT₁ (y : SE₁ ⊗[ℂ] SF₁) :
      T (iB (U₁ y)) = WithLp.toLp 2 (-e₁₀ (↑(d y)), e₀₁ (↑(c y))) := by
    let left : SE₁ ⊗[ℂ] SF₁ →ₗ[ℂ] g₁₀.L2SectionSpace (μ.prod ν) :=
      -(e₁₀.toLinearEquiv.toLinearMap.comp
      ((Completion.toComplL (S := ℂ)).toLinearMap.comp d))
    let right : SE₁ ⊗[ℂ] SF₁ →ₗ[ℂ] g₀₁.L2SectionSpace (μ.prod ν) :=
      e₀₁.toLinearEquiv.toLinearMap.comp
      ((Completion.toComplL (S := ℂ)).toLinearMap.comp c)
    let column : SE₁ ⊗[ℂ] SF₁ →ₗ[ℂ]
        WithLp 2 (g₁₀.L2SectionSpace (μ.prod ν) × g₀₁.L2SectionSpace (μ.prod ν)) :=
      (T.comp iB).toLinearMap.comp U₁
    change column y = WithLp.toLp 2 (left y, right y)
    refine @withLp_tensor_apply_of_tmul SE₁ SF₁
      (g₁₀.L2SectionSpace (μ.prod ν)) (g₀₁.L2SectionSpace (μ.prod ν))
      _ _ _ _ _ _ _ _ column left right ?_ y
    intro u v
    have hd := TensorProduct.map_tmul (h₁.smoothToL2 μ) adjointQ u v
    have hc := TensorProduct.map_tmul adjointP (k₁.smoothToL2 ν) u v
    have hleft := congrArg (fun z ↦ -e₁₀ (Completion.toComplL (S := ℂ) z)) hd
    have hright := congrArg (fun z ↦ e₀₁ (Completion.toComplL (S := ℂ) z)) hc
    have hl := (externalTensorL2Equiv_smooth μ ν h₁ k₀ u (Qa.toLinearMap v)).symm
    have hr := (externalTensorL2Equiv_smooth μ ν h₀ k₁ (Pa.toLinearMap u) v).symm
    exact @withLp_column_transfer (B.SobolevSpace 1)
      (g₁₀.L2SectionSpace (μ.prod ν)) (g₀₁.L2SectionSpace (μ.prod ν))
      (fun z ↦ T (iB z)) _ _ _ (left (u ⊗ₜ[ℂ] v)) _ (right (u ⊗ₜ[ℂ] v))
      (hU₁ u v) (hspec.2 u v) ((congrArg Neg.neg hl).trans hleft.symm) (hr.trans hright.symm)
  -- Integral adjunction cancels the two cross terms with the original negative top-right sign.
  have hadjP (u : SE₀) (v : SE₁) :
      inner ℂ (h₁.smoothToL2 μ (P.toLinearMap u)) (h₁.smoothToL2 μ v) =
        inner ℂ (h₀.smoothToL2 μ u) (h₀.smoothToL2 μ (Pa.toLinearMap v)) := by
    rw [h₁.inner_smoothToL2, h₀.inner_smoothToL2]
    exact P.isMetricFormalAdjoint_metricFormalAdjoint h₀ h₁ u v
  have hadjQ (u : SF₀) (v : SF₁) :
      inner ℂ (k₁.smoothToL2 ν (Q.toLinearMap u)) (k₁.smoothToL2 ν v) =
        inner ℂ (k₀.smoothToL2 ν u) (k₀.smoothToL2 ν (Qa.toLinearMap v)) := by
    rw [k₁.inner_smoothToL2, k₀.inner_smoothToL2]
    exact Q.isMetricFormalAdjoint_metricFormalAdjoint k₀ k₁ u v
  have hcross (x : SE₀ ⊗[ℂ] SF₀) (y : SE₁ ⊗[ℂ] SF₁) :
      inner ℂ (a x) (d y) = inner ℂ (b x) (c y) :=
    tensor_cross_inner_of_adjoint (h₀.smoothToL2 μ) (h₁.smoothToL2 μ)
      (k₀.smoothToL2 ν) (k₁.smoothToL2 ν) ((h₁.smoothToL2 μ).comp P.toLinearMap) adjointP
      ((k₁.smoothToL2 ν).comp Q.toLinearMap) adjointQ hadjP hadjQ x y
  let V (x : SE₀ ⊗[ℂ] SF₀) (y : SE₁ ⊗[ℂ] SF₁) := iA (U₀ x) + iB (U₁ y)
  have hJnorm (x : SE₀ ⊗[ℂ] SF₀) (y : SE₁ ⊗[ℂ] SF₁) :
      ‖J (V x y)‖ ^ 2 = ‖j₀ x‖ ^ 2 + ‖j₁ y‖ ^ 2 := by
    have heq : J (V x y) = WithLp.toLp 2 (e₀₀ (↑(j₀ x)), e₁₁ (↑(j₁ y))) := by
      change WithLp.toLp 2 (J₀ (U₀ x + 0), J₁ (0 + U₁ y)) = _
      exact congrArg₂ (fun a b ↦ WithLp.toLp 2 (a, b))
        ((congrArg J₀ (add_zero (U₀ x))).trans (hJ₀ x))
        ((congrArg J₁ (zero_add (U₁ y))).trans (hJ₁ y))
    exact (congrArg (fun v ↦ ‖v‖ ^ 2) heq).trans
      (normSq_withLp_completionCoordinates e₀₀ e₁₁ (j₀ x) (j₁ y))
  have hTnorm (x : SE₀ ⊗[ℂ] SF₀) (y : SE₁ ⊗[ℂ] SF₁) :
      ‖T (V x y)‖ ^ 2 =
        ‖a x‖ ^ 2 + ‖b x‖ ^ 2 + ‖c y‖ ^ 2 + ‖d y‖ ^ 2 := by
    have heq : T (V x y) = WithLp.toLp 2
        (e₁₀ (↑(a x - d y)), e₀₁ (↑(b x + c y))) := by
      change T (iA (U₀ x) + iB (U₁ y)) = _
      simp only [map_add, hT₀, hT₁, ← WithLp.toLp_add, Prod.mk_add_mk,
        sub_eq_add_neg, Completion.coe_add, Completion.coe_neg, map_neg]
    exact (congrArg (fun v ↦ ‖v‖ ^ 2) heq).trans
      ((normSq_withLp_completionCoordinates e₁₀ e₀₁ (a x - d y) (b x + c y)).trans
        (norm_sub_add_sq_of_equal_inner (a x) (d y) (b x) (c y) (hcross x y)))
  let C := 2 * (C₀ + C₁)
  have hC : 0 < C := by dsimp [C]; positivity
  have hfinite (x : SE₀ ⊗[ℂ] SF₀) (y : SE₁ ⊗[ℂ] SF₁) :
      ‖V x y‖ ≤ C * (‖J (V x y)‖ + ‖T (V x y)‖) := by
    have hsum : ‖V x y‖ ≤ ‖U₀ x‖ + ‖U₁ y‖ := by
      exact (norm_add_le _ _).trans_eq (congrArg₂ (· + ·)
        (WithLp.norm_toLp_fst 2 _ _ (U₀ x)) (WithLp.norm_toLp_snd 2 _ _ (U₁ y)))
    have hbound := two_column_graph_norm_bound (C₀ := C₀) (C₁ := C₁)
      (J := ‖J (V x y)‖) (T := ‖T (V x y)‖)
      (j₀ := ‖j₀ x‖) (j₁ := ‖j₁ y‖) (a := ‖a x‖) (b := ‖b x‖) (c := ‖c y‖)
      (d := ‖d y‖) (u₀ := ‖U₀ x‖) (u₁ := ‖U₁ y‖) hC₀.le hC₁.le
      (norm_nonneg (J (V x y))) (norm_nonneg (T (V x y))) (hJnorm x y) (hTnorm x y)
      (hEstimate₀.choose_spec.2 x) (hEstimate₁.choose_spec.2 y)
    exact hsum.trans hbound
  -- Density in the original geometric H1 topology extends the estimate to every input.
  have hU₀dense : DenseRange U₀ := by
    apply (dense_span_externalTensorH1 (E := E₀) (F := F₀) A).mono
    change _ ≤ U₀.range
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact ⟨u ⊗ₜ[ℂ] v, hU₀ u v⟩
  have hU₁dense : DenseRange U₁ := by
    apply (dense_span_externalTensorH1 (E := E₁) (F := F₁) B).mono
    change _ ≤ U₁.range
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact ⟨u ⊗ₜ[ℂ] v, hU₁ u v⟩
  exact ⟨C, hC, graph_norm_bound_of_dense_withLp_columns U₀ U₁ hU₀dense hU₁dense J T C hfinite⟩



private theorem metricGradedTensor_graph_of_smooth_columns
    (hP : P.IsElliptic) (hQ : Q.IsElliptic) :
    let P₀ := P.metricL2ClosedRealization h₀ h₁
    let Q₀ := Q.metricL2ClosedRealization k₀ k₁
    let D := gradedTensorOperator P₀ Q₀
    let i₀ := h₀.smoothToL2 μ
    let i₁ := h₁.smoothToL2 μ
    let j₀ := k₀.smoothToL2 ν
    let j₁ := k₁.smoothToL2 ν
    let p := i₁.comp P.toLinearMap
    let pa := i₀.comp (P.metricFormalAdjoint h₀ h₁).toLinearMap
    let q := j₁.comp Q.toLinearMap
    let qa := j₀.comp (Q.metricFormalAdjoint k₀ k₁).toLinearMap
    let HE := WithLp 2 (HilbertTensorProduct (h₀.L2SectionSpace μ) (k₀.L2SectionSpace ν) ×
      HilbertTensorProduct (h₁.L2SectionSpace μ) (k₁.L2SectionSpace ν))
    let HO := WithLp 2 (HilbertTensorProduct (h₁.L2SectionSpace μ) (k₀.L2SectionSpace ν) ×
      HilbertTensorProduct (h₀.L2SectionSpace μ) (k₁.L2SectionSpace ν))
    let c₀ (z : smoothSections (n := n) (r := r₀) E₀ ×
        smoothSections (n := m) (r := s₀) F₀) : HE × HO :=
      (WithLp.toLp 2 (↑(i₀ z.1 ⊗ₜ[ℂ] j₀ z.2), 0),
        WithLp.toLp 2 (↑(p z.1 ⊗ₜ[ℂ] j₀ z.2), ↑(i₀ z.1 ⊗ₜ[ℂ] q z.2)))
    let c₁ (z : smoothSections (n := n) (r := r₁) E₁ ×
        smoothSections (n := m) (r := s₁) F₁) : HE × HO :=
      (WithLp.toLp 2 (0, ↑(i₁ z.1 ⊗ₜ[ℂ] j₁ z.2)),
        WithLp.toLp 2 (-(↑(i₁ z.1 ⊗ₜ[ℂ] qa z.2)), ↑(pa z.1 ⊗ₜ[ℂ] j₁ z.2)))
    let S := Submodule.span ℂ (Set.range c₀ ∪ Set.range c₁)
    D.graph = S.topologicalClosure := by
  intro P₀ Q₀ _ i₀ i₁ j₀ j₁ p pa q qa _ _ _ _ _
  have hPc := P.metricL2ClosedRealization_graph_eq h₀ h₁
  have hPac := (congrArg LinearPMap.graph
    (P.metricL2ClosedRealization_metricFormalAdjoint h₀ h₁ hP)).symm.trans
      ((P.metricFormalAdjoint h₀ h₁).metricL2ClosedRealization_graph_eq h₁ h₀)
  have hQc := Q.metricL2ClosedRealization_graph_eq k₀ k₁
  have hQac := (congrArg LinearPMap.graph
    (Q.metricL2ClosedRealization_metricFormalAdjoint k₀ k₁ hQ)).symm.trans
      ((Q.metricFormalAdjoint k₀ k₁).metricL2ClosedRealization_graph_eq k₁ k₀)
  exact gradedTensorOperator_graph_of_cores P₀ Q₀
    (P.metricL2ClosedRealization_realization h₀ h₁).2.2
    (Q.metricL2ClosedRealization_realization k₀ k₁).2.2
    i₀ p i₁ pa j₀ q j₁ qa hPc hPac hQc hQac

/-- The canonical inclusion from graded geometric H¹ into the actual even metric L² space. -/
def gradedProductH1Inclusion :
    let := euclideanProductChartedSpace (n := n) (m := m) M N
    let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let g₀₀ := externalTensorMetric h₀ k₀
    let g₁₁ := externalTensorMetric h₁ k₁
    ∀ (A : SmoothBundlePresentation (n := n + m) (r := r₀ * s₀)
        (externalTensorFiber E₀ F₀))
      (B : SmoothBundlePresentation (n := n + m) (r := r₁ * s₁)
        (externalTensorFiber E₁ F₁)),
      WithLp 2 (A.SobolevSpace 1 × B.SobolevSpace 1) →L[ℂ]
        WithLp 2 (g₀₀.L2SectionSpace (μ.prod ν) × g₁₁.L2SectionSpace (μ.prod ν)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₀₀ g₁₁ A B
  let J₀ := (g₀₀.sobolevZeroEquivL2 (μ := μ.prod ν) A).toContinuousLinearMap.comp
    (A.sobolevInclusion 1 0 (by norm_num))
  let J₁ := (g₁₁.sobolevZeroEquivL2 (μ := μ.prod ν) B).toContinuousLinearMap.comp
    (B.sobolevInclusion 1 0 (by norm_num))
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
      ((J₀.prodMap J₁).comp
        (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)

-- The extended limit accommodates the product Sobolev realization and closed graph comparisons.
/-- The exact closed product graph is the graph of its original geometric H1 realization. -/
theorem gradedProductL2Operator_graph_sobolev (hP : P.IsElliptic) (hQ : Q.IsElliptic) :
    let := euclideanProductChartedSpace (n := n) (m := m) M N
    let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    ∀ (A : SmoothBundlePresentation (n := n + m) (r := r₀ * s₀)
        (externalTensorFiber E₀ F₀))
      (B : SmoothBundlePresentation (n := n + m) (r := r₁ * s₁)
        (externalTensorFiber E₁ F₁)),
    let J := gradedProductH1Inclusion h₀ h₁ k₀ k₁ A B
    let T := gradedProductH1Extension h₀ h₁ k₀ k₁ P Q A B
    (gradedProductL2Operator h₀ h₁ k₀ k₁ P Q).graph =
      (J.toLinearMap.prod T.toLinearMap).range := by
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B J T
  let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  let g₀₀ := externalTensorMetric h₀ k₀
  let g₁₁ := externalTensorMetric h₁ k₁
  let J₀ := (g₀₀.sobolevZeroEquivL2 (μ := μ.prod ν) A).toContinuousLinearMap.comp
    (A.sobolevInclusion 1 0 (by norm_num))
  let J₁ := (g₁₁.sobolevZeroEquivL2 (μ := μ.prod ν) B).toContinuousLinearMap.comp
    (B.sobolevInclusion 1 0 (by norm_num))
  let inEq := WithLp.prodContinuousLinearEquiv 2 ℂ (A.SobolevSpace 1) (B.SobolevSpace 1)
  let L := J.prod T
  let Ueven := (externalTensorL2Equiv μ ν h₀ k₀).withLpProdCongr 2
    (externalTensorL2Equiv μ ν h₁ k₁)
  let Uodd := (externalTensorL2Equiv μ ν h₁ k₀).withLpProdCongr 2
    (externalTensorL2Equiv μ ν h₀ k₁)
  let P₀ := P.metricL2ClosedRealization h₀ h₁
  let Q₀ := Q.metricL2ClosedRealization k₀ k₁
  let D := gradedTensorOperator P₀ Q₀
  let Φ := Ueven.toContinuousLinearEquiv.prodCongr Uodd.toContinuousLinearEquiv
  -- The elliptic estimate makes the original H1 graph map bounded below and hence closed.
  let graphBound := gradedProductH1Extension_graph_norm h₀ h₁ k₀ k₁ P Q hP hQ A B
  have hLclosed := isClosed_range_of_prod_norm_bound J T graphBound.choose
    graphBound.choose_spec.1 graphBound.choose_spec.2
  -- Conjugation uses precisely the two unitaries in the original geometric operator.
  have hGgraph := graph_transportPartialLinearMap D Ueven.toLinearEquiv Uodd.toLinearEquiv
  -- The original smooth realization is exactly the range of its specified two graph maps.
  let i₀ := h₀.smoothToL2 μ
  let i₁ := h₁.smoothToL2 μ
  let j₀ := k₀.smoothToL2 ν
  let j₁ := k₁.smoothToL2 ν
  let p := i₁.comp P.toLinearMap
  let pa := i₀.comp (P.metricFormalAdjoint h₀ h₁).toLinearMap
  let q := j₁.comp Q.toLinearMap
  let qa := j₀.comp (Q.metricFormalAdjoint k₀ k₁).toLinearMap
  let HE := WithLp 2 (HilbertTensorProduct (h₀.L2SectionSpace μ) (k₀.L2SectionSpace ν) ×
    HilbertTensorProduct (h₁.L2SectionSpace μ) (k₁.L2SectionSpace ν))
  let HO := WithLp 2 (HilbertTensorProduct (h₁.L2SectionSpace μ) (k₀.L2SectionSpace ν) ×
    HilbertTensorProduct (h₀.L2SectionSpace μ) (k₁.L2SectionSpace ν))
  let c₀ (z : smoothSections (n := n) (r := r₀) E₀ ×
      smoothSections (n := m) (r := s₀) F₀) : HE × HO :=
    (WithLp.toLp 2 (↑(i₀ z.1 ⊗ₜ[ℂ] j₀ z.2), 0),
      WithLp.toLp 2 (↑(p z.1 ⊗ₜ[ℂ] j₀ z.2), ↑(i₀ z.1 ⊗ₜ[ℂ] q z.2)))
  let c₁ (z : smoothSections (n := n) (r := r₁) E₁ ×
      smoothSections (n := m) (r := s₁) F₁) : HE × HO :=
    (WithLp.toLp 2 (0, ↑(i₁ z.1 ⊗ₜ[ℂ] j₁ z.2)),
      WithLp.toLp 2 (-(↑(i₁ z.1 ⊗ₜ[ℂ] qa z.2)), ↑(pa z.1 ⊗ₜ[ℂ] j₁ z.2)))
  have hD := metricGradedTensor_graph_of_smooth_columns h₀ h₁ k₀ k₁ P Q hP hQ
  let iA := inEq.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ (A.SobolevSpace 1) (B.SobolevSpace 1))
  let iB := inEq.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ (A.SobolevSpace 1) (B.SobolevSpace 1))
  have hJ₀ (u : smoothSections (n := n + m) (r := r₀ * s₀) (externalTensorFiber E₀ F₀)) :
      J₀ (A.smoothToSobolev 1 u) = g₀₀.smoothToL2 (μ.prod ν) u :=
    sobolevOneToMetricL2_smooth A g₀₀ u
  have hJ₁ (u : smoothSections (n := n + m) (r := r₁ * s₁) (externalTensorFiber E₁ F₁)) :
      J₁ (B.smoothToSobolev 1 u) = g₁₁.smoothToL2 (μ.prod ν) u :=
    sobolevOneToMetricL2_smooth B g₁₁ u
  have hTspec := (existsUnique_gradedProductH1Extension h₀ h₁ k₀ k₁ P Q A B).exists.choose_spec
  have hc₀ (u : smoothSections (n := n) (r := r₀) E₀)
      (v : smoothSections (n := m) (r := s₀) F₀) :
      L (iA (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v))) = Φ (c₀ (u, v)) := by
    apply Prod.ext
    · change WithLp.toLp 2 (J₀ (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v)), J₁ 0) =
        WithLp.toLp 2 ((externalTensorL2Equiv μ ν h₀ k₀) (↑(i₀ u ⊗ₜ[ℂ] j₀ v)),
          (externalTensorL2Equiv μ ν h₁ k₁) 0)
      exact congrArg₂ (fun a b ↦ WithLp.toLp 2 (a, b))
        ((hJ₀ _).trans (externalTensorL2Equiv_smooth μ ν h₀ k₀ u v).symm)
        (J₁.map_zero.trans ((externalTensorL2Equiv μ ν h₁ k₁).map_zero).symm)
    · change T (WithLp.toLp 2 (A.smoothToSobolev 1 (externalTensorSection E₀ F₀ u v), 0)) =
        WithLp.toLp 2 ((externalTensorL2Equiv μ ν h₁ k₀) (↑(p u ⊗ₜ[ℂ] j₀ v)),
          (externalTensorL2Equiv μ ν h₀ k₁) (↑(i₀ u ⊗ₜ[ℂ] q v)))
      exact (hTspec.1 u v).trans (congrArg₂ (fun a b ↦ WithLp.toLp 2 (a, b))
        (externalTensorL2Equiv_smooth μ ν h₁ k₀ (P.toLinearMap u) v).symm
        (externalTensorL2Equiv_smooth μ ν h₀ k₁ u (Q.toLinearMap v)).symm)
  have hc₁ (u : smoothSections (n := n) (r := r₁) E₁)
      (v : smoothSections (n := m) (r := s₁) F₁) :
      L (iB (B.smoothToSobolev 1 (externalTensorSection E₁ F₁ u v))) = Φ (c₁ (u, v)) := by
    apply Prod.ext
    · change WithLp.toLp 2 (J₀ 0, J₁ (B.smoothToSobolev 1 (externalTensorSection E₁ F₁ u v))) =
        WithLp.toLp 2 ((externalTensorL2Equiv μ ν h₀ k₀) 0,
          (externalTensorL2Equiv μ ν h₁ k₁) (↑(i₁ u ⊗ₜ[ℂ] j₁ v)))
      exact congrArg₂ (fun a b ↦ WithLp.toLp 2 (a, b))
        (J₀.map_zero.trans ((externalTensorL2Equiv μ ν h₀ k₀).map_zero).symm)
        ((hJ₁ _).trans (externalTensorL2Equiv_smooth μ ν h₁ k₁ u v).symm)
    · change T (WithLp.toLp 2 (0, B.smoothToSobolev 1 (externalTensorSection E₁ F₁ u v))) =
        WithLp.toLp 2 ((externalTensorL2Equiv μ ν h₁ k₀) (-(↑(i₁ u ⊗ₜ[ℂ] qa v))),
          (externalTensorL2Equiv μ ν h₀ k₁) (↑(pa u ⊗ₜ[ℂ] j₁ v)))
      have hEven := externalTensorL2Equiv_smooth μ ν h₁ k₀ u
        ((Q.metricFormalAdjoint k₀ k₁).toLinearMap v)
      have hOdd := externalTensorL2Equiv_smooth μ ν h₀ k₁
        ((P.metricFormalAdjoint h₀ h₁).toLinearMap u) v
      exact (hTspec.2 u v).trans (congrArg₂ (fun a b ↦ WithLp.toLp 2 (a, b))
        ((congrArg Neg.neg hEven.symm).trans ((externalTensorL2Equiv μ ν h₁ k₀).map_neg _).symm)
        hOdd.symm)
  exact hGgraph.trans ((congrArg (fun W ↦ W.map Φ.toLinearMap) hD).trans
    (range_eq_transport_of_dense_columns L hLclosed Φ c₀ c₁
      (fun z ↦ A.smoothToSobolev 1 (externalTensorSection E₀ F₀ z.1 z.2))
      (fun z ↦ B.smoothToSobolev 1 (externalTensorSection E₁ F₁ z.1 z.2))
      (dense_span_externalTensorH1 (E := E₀) (F := F₀) A)
      (dense_span_externalTensorH1 (E := E₁) (F := F₁) B)
      (fun z ↦ hc₀ z.1 z.2) (fun z ↦ hc₁ z.1 z.2)))


private theorem gradedTensorMetricRealizations_kernel :
    let P₀ := P.metricL2ClosedRealization h₀ h₁
    let Q₀ := Q.metricL2ClosedRealization k₀ k₁
    Function.Injective (gradedTensorKernelInclusion P₀ Q₀) ∧
      (gradedTensorKernelInclusion P₀ Q₀).toLinearMap.range = (gradedTensorOperator P₀ Q₀).ker := by
  intro P₀ Q₀
  have hP₀ := P.metricL2ClosedRealization_realization h₀ h₁
  have hQ₀ := Q.metricL2ClosedRealization_realization k₀ k₁
  exact gradedTensorKernelInclusion_decomposition P₀ Q₀
    hP₀.2.2 hQ₀.2.2 hP₀.2.1 hQ₀.2.1

private theorem gradedTensorMetricRealizations_cokernel (hP : P.IsElliptic) (hQ : Q.IsElliptic) :
    let P₀ := P.metricL2ClosedRealization h₀ h₁
    let Q₀ := Q.metricL2ClosedRealization k₀ k₁
    IsClosed ((gradedTensorOperator P₀ Q₀).toFun.range : Set
      (WithLp 2 (HilbertTensorProduct (h₁.L2SectionSpace μ) (k₀.L2SectionSpace ν) ×
        HilbertTensorProduct (h₀.L2SectionSpace μ) (k₁.L2SectionSpace ν)))) ∧
      Function.Bijective (gradedTensorCokernelMap P₀ Q₀) := by
  intro P₀ Q₀
  have hP₀ := P.metricL2ClosedRealization_realization h₀ h₁
  have hQ₀ := Q.metricL2ClosedRealization_realization k₀ k₁
  exact gradedTensorCokernelMap_decomposition P₀ Q₀
    hP₀.2.2 hQ₀.2.2 hP₀.2.1 hQ₀.2.1
    (P.closed_range_finite_metricL2ClosedRealization h₀ h₁ hP).1
    (Q.closed_range_finite_metricL2ClosedRealization k₀ k₁ hQ).1

/-- The original tensor kernel inclusion identifies precisely the entire geometric kernel. -/
theorem gradedProductL2Operator_kernel_decomposition :
    let := euclideanProductChartedSpace (n := n) (m := m) M N
    let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let Ueven := (externalTensorL2Equiv μ ν h₀ k₀).withLpProdCongr 2
      (externalTensorL2Equiv μ ν h₁ k₁)
    let P₀ := P.metricL2ClosedRealization h₀ h₁
    let Q₀ := Q.metricL2ClosedRealization k₀ k₁
    let I := Ueven.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (gradedTensorKernelInclusion P₀ Q₀)
    Function.Injective I ∧
      I.toLinearMap.range = (gradedProductL2Operator h₀ h₁ k₀ k₁ P Q).ker := by
  /- Use dense closed factor realizations and the whole-domain tensor kernel
  identity. Transport that actual inclusion through the same even geometric
  unitary used in gradedProductL2Operator. Both injectivity and the exact range
  are preserved. No ellipticity is needed for this closed-operator identity.
  Under the ellipticity hypotheses of the H1 graph theorem, the existing
  formal-adjoint comparison additionally identifies these adjoint kernels
  with the original geometric formal-adjoint kernels. No unrelated vector-space
  isomorphism replaces the natural subspace inclusions. -/
  -- Apply the closed tensor kernel theorem to the same two metric realizations.
  have hkernel := gradedTensorMetricRealizations_kernel h₀ h₁ k₀ k₁ P Q
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ueven P₀ Q₀ _
  let Uodd := (externalTensorL2Equiv μ ν h₁ k₀).withLpProdCongr 2
    (externalTensorL2Equiv μ ν h₀ k₁)
  let D := gradedTensorOperator P₀ Q₀
  have hmap := congrArg (Submodule.map Ueven.toLinearEquiv.toLinearMap) hkernel.2
  have hcomposition := LinearMap.range_comp (gradedTensorKernelInclusion P₀ Q₀).toLinearMap
    Ueven.toLinearEquiv.toLinearMap
  exact ⟨Ueven.injective.comp hkernel.1, hcomposition.trans (hmap.trans
    (ker_transportPartialLinearMap D Ueven.toLinearEquiv Uodd.toLinearEquiv).symm)⟩


-- Compare both original graph coordinates under the specified tensor unitaries.
/-- The actual range quotient has the natural odd tensor-kernel decomposition. -/
theorem gradedProductL2Operator_cokernel_decomposition (hP : P.IsElliptic) (hQ : Q.IsElliptic) :
    let := euclideanProductChartedSpace (n := n) (m := m) M N
    let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let g₁₀ := externalTensorMetric h₁ k₀
    let g₀₁ := externalTensorMetric h₀ k₁
    let Uodd := (externalTensorL2Equiv μ ν h₁ k₀).withLpProdCongr 2
      (externalTensorL2Equiv μ ν h₀ k₁)
    let P₀ := P.metricL2ClosedRealization h₀ h₁
    let Q₀ := Q.metricL2ClosedRealization k₀ k₁
    let D := gradedTensorOperator P₀ Q₀
    let G := gradedProductL2Operator h₀ h₁ k₀ k₁ P Q
    IsClosed (G.toFun.range : Set
      (WithLp 2 (g₁₀.L2SectionSpace (μ.prod ν) × g₀₁.L2SectionSpace (μ.prod ν)))) ∧
      ∃ (q : (_ ⧸ D.toFun.range) ≃ₗ[ℂ] (_ ⧸ G.toFun.range))
        (φ : WithLp 2 (HilbertTensorProduct P₀.adjoint.ker Q₀.ker ×
          HilbertTensorProduct P₀.ker Q₀.adjoint.ker) ≃ₗ[ℂ] (_ ⧸ G.toFun.range)),
        (∀ z, q (D.toFun.range.mkQ z) = G.toFun.range.mkQ (Uodd z)) ∧
          ∀ w, φ w = q (gradedTensorCokernelMap P₀ Q₀ w) := by
  /- Stage 1: ellipticity on compact factors gives closed original factor
  ranges. The tensor cokernel theorem therefore gives closed range of the
  closed matrix and bijectivity of its specific odd inclusion followed by mkQ.
  Stage 2: the same odd geometric unitary transports that range onto the
  original geometric operator range. It induces the displayed quotient map q
  on every original representative, so the geometric range is also closed.
  Stage 3: compose q with the original gradedTensorCokernelMap to obtain φ.
  Its displayed formula fixes the natural kernel-pair decomposition and exact
  quotient maps. Never replace either actual range by its closure. -/
  -- Closed elliptic factor ranges supply the actual tensor quotient, with its specified map.
  have hcokernel := gradedTensorMetricRealizations_cokernel h₀ h₁ k₀ k₁ P Q hP hQ
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Uodd P₀ Q₀ D G
  let Ueven := (externalTensorL2Equiv μ ν h₀ k₀).withLpProdCongr 2
    (externalTensorL2Equiv μ ν h₁ k₁)
  have hrange : D.toFun.range.map Uodd.toLinearMap = G.toFun.range :=
    (range_transportPartialLinearMap D Ueven.toLinearEquiv Uodd.toLinearEquiv).symm
  exact closed_cokernel_equiv_of_transport D.toFun.range G.toFun.range
    Uodd.toContinuousLinearEquiv hrange hcokernel.1 (gradedTensorCokernelMap P₀ Q₀) hcokernel.2

end AtiyahSinger
