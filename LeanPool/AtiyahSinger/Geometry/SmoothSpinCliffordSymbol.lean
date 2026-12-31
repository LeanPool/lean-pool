/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasHomogeneousSymbol
public import LeanPool.AtiyahSinger.Analysis.CoordinateOperator
public import LeanPool.AtiyahSinger.Geometry.SpinCliffordSymbol
public import LeanPool.AtiyahSinger.Geometry.SpinSmoothLift
public import LeanPool.AtiyahSinger.Geometry.SpinorHermitianMetric
public import LeanPool.AtiyahSinger.Geometry.TangentDualMetric

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import LeanPool.AtiyahSinger.Geometry.AtlasFrameTransition

/-!
# The original smooth cotangent half-spin Clifford symbol

Public module ID: M1413.

The supplied tangent metric fixes the original spin frames and the actual
musical inverse. Clifford multiplication is the previously constructed map
on the original associated parity quotients. Smoothness is asserted in the
same half-spin atlases selected from this very lifted frame map. The
Fourier factor i is not inserted here: this is c(sharp xi), to be used in
the actual connection contraction whose principal symbol is i times it.

Sources: Spin Geometry II.3--5, pp.93--114, and III.13.10, p.256.
Positive even rank uses the existing TopologicalSpinStructure interface.
The separate native rank-zero extension is not inferred from a two-sheeted
cover. Real linearity, smoothness, the order-one estimates, ellipticity and
skewness are proved on the original cotangent and half-spin fibers.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle IsManifold
open scoped Manifold ContDiff

attribute [local instance] spinGroupTopology spinGroup_isTopologicalGroup
  orientedOrthogonalFrameTopology exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology


variable {m : ℕ} {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m))) ∞ M]
  [MulAction (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  [ContinuousSMul (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  {projection : P → M}
  {hP : IsPrincipalBundle (spinGroup (realSpinorQuadraticForm m)) projection}
  {hm : 0 < m}
  {o : ∀ x : M,
    Orientation ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m))) x) (Fin (2 * m))}
  (g : SmoothTangentMetric (n := 2 * m) (M := M))

local notation "I" => 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m)))
local notation "TM" => (TangentSpace I : M → Type _)
local notation "TModel" => EuclideanSpace ℝ (Fin (2 * m))

namespace TopologicalSpinStructure

-- Human-verified.
-- - The given half-spinor bundles and raising the index in Clifford multiplication. The review
--   covers the documented definition or construction.
/-- The positive cotangent Clifford map is the original geometric map after the same sharp. -/
def cotangentCliffordPlus :
  letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  TopologicalSpinStructure m TM o hm hP →
    AtlasSymbolFunction (n := 2 * m) (HalfSpinorBundle m hP 0) (HalfSpinorBundle m hP 1) := by
  letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  intro S x ξ
  exact Eq.mp
    (congrArg (fun i : ZMod 2 ↦
      HalfSpinorBundle m hP 0 x →ₗ[ℂ] HalfSpinorBundle m hP i x) (zero_add 1))
    (S.cliffordParity x (g.sharp x ξ) 0)

-- Human-verified.
-- - The given half-spinor bundles and raising the index in Clifford multiplication. The review
--   covers the documented definition or construction.
/-- The negative-to-positive symbol is the other original parity Clifford map. -/
def cotangentCliffordMinus :
  letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  TopologicalSpinStructure m TM o hm hP →
    AtlasSymbolFunction (n := 2 * m) (HalfSpinorBundle m hP 1) (HalfSpinorBundle m hP 0) := by
  letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  intro S x ξ
  exact Eq.mp
    (congrArg (fun i : ZMod 2 ↦
      HalfSpinorBundle m hP 1 x →ₗ[ℂ] HalfSpinorBundle m hP i x)
      (show (1 : ZMod 2) + 1 = 0 from rfl))
    (S.cliffordParity x (g.sharp x ξ) 1)

-- Human-verified.
-- - The given half-spinor bundles and raising the index in Clifford multiplication. The review
--   covers the theorem statement and its documented mathematical correspondence.
/-- The original half-spin Clifford symbol is real linear in the actual covector. -/
theorem isLinearMap_cotangentCliffordPlus :
  letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  ∀ (S : TopologicalSpinStructure m TM o hm hP) (x : M),
    letI : Module ℝ (HalfSpinorBundle m hP 0 x →ₗ[ℂ] HalfSpinorBundle m hP 1 x) :=
      Module.compHom _ Complex.ofRealHom
    IsLinearMap ℝ (S.cotangentCliffordPlus g x) := by
  /- Fix one original principal point over x. The representative formula
  conjugates the real-linear model Clifford action through the same two
  original fiber coordinate maps. The tangent frame and sharp are real
  linear, so their composite retains addition and real scalar multiplication.
  Independence of that principal point is the original Clifford descent. -/
  let : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  intro S x
  let : Module ℝ (HalfSpinorBundle m hP 0 x →ₗ[ℂ] HalfSpinorBundle m hP 1 x) :=
    Module.compHom _ Complex.ofRealHom
  -- Use exactly the principal point and fiber coordinates from the original action.
  let p : {p : P // projection p = x} :=
    ⟨Classical.choose (hP.projection_properties.2.2 x),
      Classical.choose_spec (hP.projection_properties.2.2 x)⟩
  let e := associatedVectorFiberMkLinearEquiv hP
    (complexSpinParityContRepresentation m 0) p.val p.property
  let f := associatedVectorFiberMkLinearEquiv hP
    (complexSpinParityContRepresentation m 1) p.val p.property
  let w : CotangentFiber (n := 2 * m) x →ₗ[ℝ] EuclideanSpace ℂ (Fin m) :=
    (realSpinorCoordinateIsometry m).toLinearEquiv.toLinearMap.comp
      ((S.frame p.val x p.property).symm.toLinearEquiv.toLinearMap.comp (g.sharp x))
  -- Wedge is linear and contraction is conjugate linear, hence both are real linear.
  have hadd (v z : EuclideanSpace ℂ (Fin m)) :
      cliffordSymbol (v + z) = cliffordSymbol v + cliffordSymbol z := by
    simp only [cliffordSymbol, exteriorMultiplication, contraction, map_add]
    abel
  have hsmul (a : ℝ) (v : EuclideanSpace ℂ (Fin m)) :
      cliffordSymbol (a • v) = (a : ℂ) • cliffordSymbol v := by
    have hscalar : a • v = (a : ℂ) • v := by simp
    rw [hscalar]
    simp only [cliffordSymbol, exteriorMultiplication, contraction, map_smul,
      map_smulₛₗ, Complex.conj_ofReal, smul_sub]
  refine IsLinearMap.mk ?_ ?_
  · intro ξ η
    apply LinearMap.ext
    intro u
    change f (cliffordSymbolParity (w (ξ + η)) 0 (e.symm u)) =
      f (cliffordSymbolParity (w ξ) 0 (e.symm u)) +
        f (cliffordSymbolParity (w η) 0 (e.symm u))
    rw [w.map_add]
    have hparity : cliffordSymbolParity (w ξ + w η) 0 (e.symm u) =
        cliffordSymbolParity (w ξ) 0 (e.symm u) +
          cliffordSymbolParity (w η) 0 (e.symm u) := by
      apply Subtype.ext
      exact LinearMap.congr_fun (hadd (w ξ) (w η)) (e.symm u).val
    rw [hparity]
    exact f.map_add _ _
  · intro a ξ
    apply LinearMap.ext
    intro u
    change f (cliffordSymbolParity (w (a • ξ)) 0 (e.symm u)) =
      (a : ℂ) • f (cliffordSymbolParity (w ξ) 0 (e.symm u))
    rw [w.map_smul]
    have hparity : cliffordSymbolParity (a • w ξ) 0 (e.symm u) =
        (a : ℂ) • cliffordSymbolParity (w ξ) 0 (e.symm u) := by
      apply Subtype.ext
      exact LinearMap.congr_fun (hsmul a (w ξ)) (e.symm u).val
    rw [hparity]
    exact f.map_smul (a : ℂ) _

private theorem contDiff_cliffordSymbolParity_model (m : ℕ) (i : ZMod 2) :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℂ (Fin m) ↦
      (cliffordSymbolParity v i).toContinuousLinearMap) := by
  let V := EuclideanSpace ℂ (Fin m)
  let W (i : ZMod 2) := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i
  let L : V →ₗ[ℝ] (W i →L[ℂ] W (i + 1)) := {
    toFun v := (cliffordSymbolParity v i).toContinuousLinearMap
    map_add' v w := by
      apply ContinuousLinearMap.ext
      intro u
      apply Subtype.ext
      change cliffordSymbol (v + w) u.val =
        cliffordSymbol v u.val + cliffordSymbol w u.val
      simp only [cliffordSymbol, exteriorMultiplication, contraction, map_add,
        LinearMap.add_apply, LinearMap.sub_apply]
      abel
    map_smul' t v := by
      apply ContinuousLinearMap.ext
      intro u
      apply Subtype.ext
      change cliffordSymbol (t • v) u.val = t • cliffordSymbol v u.val
      have hscalar : t • v = (t : ℂ) • v := by simp
      rw [hscalar]
      simp only [cliffordSymbol, exteriorMultiplication, contraction, map_smul,
        map_smulₛₗ, Complex.conj_ofReal, LinearMap.smul_apply, LinearMap.sub_apply]
      simp only [Complex.coe_smul]
      exact (smul_sub t _ _).symm }
  exact L.toContinuousLinearMap.contDiff

private theorem exists_smooth_spinFrame_frequency :
  letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : IsContMDiffRiemannianBundle I ∞ TModel TM :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  ∀ S : TopologicalSpinStructure m TM o hm hP,
    let A := S.smoothPrincipalAtlas I
    let p (b x : M) := (A.trivialization b).toPartialEquiv.symm (x, 1)
    let hp (b x : M) (hx : x ∈ (A.trivialization b).baseSet) : projection (p b x) = x :=
      (A.trivialization b).proj_symm_apply' hx
    ∃ w : M → OpenPartialHomeomorph M TModel → TModel × TModel → EuclideanSpace ℂ (Fin m),
      (∀ b c (z : TModel × TModel) (hb : c.symm z.1 ∈ (A.trivialization b).baseSet),
        w b c z = realSpinorCoordinateIsometry m
          ((S.frame (p b (c.symm z.1)) (c.symm z.1) (hp b (c.symm z.1) hb)).symm
            (g.sharp (c.symm z.1) (covectorFromChart c (c.symm z.1) z.2)))) ∧
      (∀ b c, c ∈ atlas TModel M → ∀ (z : TModel × TModel), z.1 ∈ c.target →
        c.symm z.1 ∈ (A.trivialization b).baseSet → ContDiffAt ℝ ∞ (w b c) z) := by
  classical
  let : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : IsContMDiffRiemannianBundle I ∞ TModel TM :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  intro S A p hp
  let V := EuclideanSpace ℂ (Fin m)
  let b₀ := EuclideanSpace.basisFun (Fin (2 * m)) ℝ
  -- The actual compatible unit-section frames are smooth in the original tangent bundle.
  let frame (b : M) (a : Fin (2 * m)) (x : M) : TangentSpace I x :=
    if hx : x ∈ (A.trivialization b).baseSet then S.frame (p b x) x (hp b x hx) (b₀ a)
    else 0
  have hframe₀ (q : P) (x : M) (hq : projection q = x) (v : TModel) :
      (⟨x, S.frame q x hq v⟩ : TangentBundle I M) =
        ⟨(S.frameMap q).val.1, (S.frameMap q).val.2 v⟩ :=
    S.frame_mk_apply q x hq v
  have hframe (b : M) (a : Fin (2 * m)) :
      ContMDiffOn I (I).tangent ∞ (fun x ↦ (⟨x, frame b a x⟩ : TangentBundle I M))
        (A.trivialization b).baseSet := by
    apply (S.smoothPrincipalAtlas_compatible I b a).congr
    intro x hx
    have hf : frame b a x = S.frame (p b x) x (hp b x hx) (b₀ a) := dite_eq_left hx
    exact (congrArg (fun v : TangentSpace I x ↦
      (⟨x, v⟩ : TangentBundle I M)) hf).trans (hframe₀ (p b x) x (hp b x hx) (b₀ a))
  -- Inverse-frame coordinates are the metric pairings with its orthonormal columns.
  let w (b : M) (c : OpenPartialHomeomorph M TModel) (z : TModel × TModel) : V :=
    realSpinorCoordinateIsometry m ((EuclideanSpace.equiv (Fin (2 * m)) ℝ).symm
      (fun a ↦ inner ℝ (frame b a (c.symm z.1))
        (g.sharp (c.symm z.1) (covectorFromChart c (c.symm z.1) z.2))))
  have hw (b : M) (c : OpenPartialHomeomorph M TModel) (z : TModel × TModel)
      (hb : c.symm z.1 ∈ (A.trivialization b).baseSet) :
      w b c z = realSpinorCoordinateIsometry m
        ((S.frame (p b (c.symm z.1)) (c.symm z.1) (hp b (c.symm z.1) hb)).symm
          (g.sharp (c.symm z.1) (covectorFromChart c (c.symm z.1) z.2))) := by
    apply congrArg (realSpinorCoordinateIsometry m)
    apply (EuclideanSpace.equiv (Fin (2 * m)) ℝ).injective
    funext a
    change inner ℝ (frame b a (c.symm z.1))
      (g.sharp (c.symm z.1) (covectorFromChart c (c.symm z.1) z.2)) = _
    have hf : frame b a (c.symm z.1) =
        S.frame (p b (c.symm z.1)) (c.symm z.1) (hp b (c.symm z.1) hb) (b₀ a) :=
      dite_eq_left hb
    let f := S.frame (p b (c.symm z.1)) (c.symm z.1) (hp b (c.symm z.1) hb)
    let v := g.sharp (c.symm z.1) (covectorFromChart c (c.symm z.1) z.2)
    change inner ℝ (frame b a (c.symm z.1)) v = (f.symm v) a
    calc
      inner ℝ (frame b a (c.symm z.1)) v = inner ℝ (f (b₀ a)) v :=
        congrArg (fun t ↦ inner ℝ t v) hf
      _ = inner ℝ (f (b₀ a)) (f (f.symm v)) :=
        (congrArg (fun t ↦ inner ℝ (f (b₀ a)) t) (f.apply_symm_apply v)).symm
      _ = inner ℝ (b₀ a) (f.symm v) := f.inner_map_map _ _
      _ = _ := EuclideanSpace.basisFun_inner (Fin (2 * m)) ℝ _ a
  have hwsmooth (b : M) (c : OpenPartialHomeomorph M TModel)
      (hc : c ∈ atlas TModel M) (z : TModel × TModel) (hz : z.1 ∈ c.target)
      (hb : c.symm z.1 ∈ (A.trivialization b).baseSet) : ContDiffAt ℝ ∞ (w b c) z := by
    have hcm : c ∈ maximalAtlas I ∞ M := subset_maximalAtlas («I» := I) hc
    have hbase := (contMDiffAt_symm_of_mem_maximalAtlas hcm hz).comp z
      contDiffAt_fst.contMDiffAt
    have hsharp := g.contMDiffAt_sharp_covectorFromChart c hc z hz
    have hcoords : ContMDiffAt 𝓘(ℝ, TModel × TModel)
        𝓘(ℝ, Fin (2 * m) → ℝ) ∞
        (fun z a ↦ inner ℝ (frame b a (c.symm z.1))
          (g.sharp (c.symm z.1) (covectorFromChart c (c.symm z.1) z.2))) z := by
      apply contMDiffAt_pi_module_iff.mpr
      intro a
      exact (((hframe b a).contMDiffAt
        ((A.trivialization b).open_baseSet.mem_nhds hb)).comp z hbase).inner_bundle hsharp
    exact ((realSpinorCoordinateIsometry m).contDiff.contDiffAt.comp z
      ((EuclideanSpace.equiv (Fin (2 * m)) ℝ).symm.contDiff.contDiffAt.comp z
        hcoords.contDiffAt))
  exact ⟨w, hw, hwsmooth⟩

omit [IsManifold I ∞ M] in
private theorem halfSpinFrame_unitSection (A : SmoothSpinPrincipalAtlas m I projection)
    (l : ZMod 2)
    (H : SmoothComplexBundleAtlas (n := 2 * m) (HalfSpinorBundle m hP l))
    (b : M) (k : H.Index)
    (e : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m))) l ≃ₗ[ℂ]
      (Fin (H.rank k) → ℂ))
    (he : (H.chart k).baseSet = (A.trivialization b).baseSet)
    (hr : ∀ (q : P) (x : M) (hq : projection q = x),
      x ∈ (A.trivialization b).baseSet → ∀ v,
        (H.chart k ⟨x, associatedVectorFiberMk hP
          (complexSpinParityContRepresentation m l) q hq v⟩).2 =
          e (complexSpinParityContRepresentation m l ((A.trivialization b) q).2 v))
    (x : M) (hx : x ∈ (A.trivialization b).baseSet)
    (v : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m))) l) :
    let q := (A.trivialization b).toPartialEquiv.symm (x, 1)
    let hq := (A.trivialization b).proj_symm_apply' hx
    H.frameLinearEquiv k x (he.symm ▸ hx)
      (associatedVectorFiberMk hP (complexSpinParityContRepresentation m l) q hq v) = e v := by
  intro q hq
  have hunit : ((A.trivialization b) q).2 = 1 :=
    congrArg Prod.snd ((A.trivialization b).toPartialEquiv.right_inv
      ((A.trivialization b).mem_target.mpr hx))
  have h := hr q x hq hx v
  let ρ := complexSpinParityContRepresentation m l
  have hv := (congrArg (fun a ↦ ρ a v) hunit).trans (congrArg (fun L ↦ L v) (map_one ρ))
  exact h.trans (congrArg e hv)

private theorem coordChangeL_apply_frame
    {n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := n) E)
    (i j : A.Index) (x : B) (hi : x ∈ (A.chart i).baseSet) (hj : x ∈ (A.chart j).baseSet)
    (v : EuclideanSpace ℂ (Fin (A.rank i))) :
    A.coordChangeL i j x v = (EuclideanSpace.equiv (Fin (A.rank j)) ℂ).symm
      (A.frameLinearEquiv j x hj
        ((A.frameLinearEquiv i x hi).symm (EuclideanSpace.equiv (Fin (A.rank i)) ℂ v))) := by
  let ei := EuclideanSpace.equiv (Fin (A.rank i)) ℂ
  let u := (A.frameLinearEquiv i x hi).symm (ei v)
  have hu : ei.symm ((A.chart i ⟨x, u⟩).2) = v :=
    (congrArg ei.symm ((A.frameLinearEquiv i x hi).apply_symm_apply (ei v))).trans
      (ei.symm_apply_apply v)
  exact (congrArg (A.coordChangeL i j x) hu.symm).trans
    (A.coordChangeL_apply i j x ⟨hi, hj⟩ u).symm

private theorem coordChangeL_apply_model_input
    {n : ℕ} {B W : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    [AddCommGroup W] [Module ℂ W]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := n) E)
    (i k : A.Index) (x : B) (hi : x ∈ (A.chart i).baseSet) (hk : x ∈ (A.chart k).baseSet)
    (e : W ≃ₗ[ℂ] (Fin (A.rank k) → ℂ)) (represent : W ≃ₗ[ℂ] E x)
    (hr : ∀ v, A.frameLinearEquiv k x hk (represent v) = e v)
    (u : EuclideanSpace ℂ (Fin (A.rank i))) :
    e.symm (EuclideanSpace.equiv (Fin (A.rank k)) ℂ (A.coordChangeL i k x u)) =
      represent.symm ((A.frameLinearEquiv i x hi).symm
        (EuclideanSpace.equiv (Fin (A.rank i)) ℂ u)) := by
  let c := EuclideanSpace.equiv (Fin (A.rank k)) ℂ
  let v := (A.frameLinearEquiv i x hi).symm (EuclideanSpace.equiv (Fin (A.rank i)) ℂ u)
  have h := (congrArg c (coordChangeL_apply_frame A i k x hi hk u)).trans
    (c.apply_symm_apply (A.frameLinearEquiv k x hk v))
  have hv := congrArg (A.frameLinearEquiv k x hk) (represent.apply_symm_apply v)
  exact (congrArg e.symm (h.trans (hv.symm.trans (hr _)))).trans (e.symm_apply_apply _)

private theorem coordChangeL_apply_model_output
    {n : ℕ} {B W : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    [AddCommGroup W] [Module ℂ W]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := n) E)
    (k j : A.Index) (x : B) (hk : x ∈ (A.chart k).baseSet) (hj : x ∈ (A.chart j).baseSet)
    (e : W ≃ₗ[ℂ] (Fin (A.rank k) → ℂ)) (represent : W → E x)
    (hr : ∀ v, A.frameLinearEquiv k x hk (represent v) = e v) (v : W) :
    A.coordChangeL k j x ((EuclideanSpace.equiv (Fin (A.rank k)) ℂ).symm (e v)) =
      (EuclideanSpace.equiv (Fin (A.rank j)) ℂ).symm
        (A.frameLinearEquiv j x hj (represent v)) := by
  let c := EuclideanSpace.equiv (Fin (A.rank k)) ℂ
  let frame := A.frameLinearEquiv k x hk
  have h : frame.symm (c (c.symm (e v))) = represent v :=
    (congrArg frame.symm ((c.apply_symm_apply (e v)).trans (hr v).symm)).trans
      (frame.symm_apply_apply _)
  exact (coordChangeL_apply_frame A k j x hk hj _).trans
    (congrArg (fun w ↦ (EuclideanSpace.equiv (Fin (A.rank j)) ℂ).symm
      (A.frameLinearEquiv j x hj w)) h)

private theorem atlasGlobalSymbolInChart_eq_of_model_frame
    {n : ℕ} {B W₀ W₁ : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [FiniteDimensional ℂ W₁]
    {E F : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := n) E) (D : SmoothComplexBundleAtlas (n := n) F)
    (a : AtlasSymbolFunction (n := n) E F)
    (c : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n))) (i k : A.Index) (l j : D.Index)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    let x := c.symm y.1
    ∀ (_hi : x ∈ (A.chart i).baseSet) (hk : x ∈ (A.chart k).baseSet)
      (hl : x ∈ (D.chart l).baseSet) (_hj : x ∈ (D.chart j).baseSet)
      (e₀ : W₀ ≃ₗ[ℂ] (Fin (A.rank k) → ℂ)) (e₁ : W₁ ≃ₗ[ℂ] (Fin (D.rank l) → ℂ))
      (r₀ : W₀ ≃ₗ[ℂ] E x) (r₁ : W₁ ≃ₗ[ℂ] F x)
      (_hr₀ : ∀ v, A.frameLinearEquiv k x hk (r₀ v) = e₀ v)
      (_hr₁ : ∀ v, D.frameLinearEquiv l x hl (r₁ v) = e₁ v)
      (P : W₀ →L[ℂ] W₁) (_hP : ∀ v, a x (covectorFromChart c x y.2) (r₀ v) = r₁ (P v)),
      let d₀ := (EuclideanSpace.equiv (Fin (A.rank k)) ℂ).trans e₀.symm.toContinuousLinearEquiv
      let d₁ := e₁.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin (D.rank l)) ℂ).symm
      atlasGlobalSymbolInChart A D a c i j y.1 y.2 =
        (D.coordChangeL l j x).comp (d₁.toContinuousLinearMap.comp
          (P.comp (d₀.toContinuousLinearMap.comp (A.coordChangeL i k x)))) := by
  intro x hi hk hl hj e₀ e₁ r₀ r₁ hr₀ hr₁ P hP d₀ d₁
  apply ContinuousLinearMap.ext
  intro u
  let s := (A.frameLinearEquiv i x hi).symm (EuclideanSpace.equiv (Fin (A.rank i)) ℂ u)
  let v := r₀.symm s
  have hin : d₀ (A.coordChangeL i k x u) = v :=
    coordChangeL_apply_model_input A i k x hi hk e₀ r₀ hr₀ u
  have hout : D.coordChangeL l j x (d₁ (P v)) =
      (EuclideanSpace.equiv (Fin (D.rank j)) ℂ).symm (D.frameLinearEquiv j x hj (r₁ (P v))) :=
    coordChangeL_apply_model_output D l j x hl hj e₁ r₁ hr₁ (P v)
  have ha : a x (covectorFromChart c x y.2) s = r₁ (P v) :=
    (congrArg (a x (covectorFromChart c x y.2)) (r₀.apply_symm_apply s)).symm.trans (hP v)
  simp only [atlasGlobalSymbolInChart, dite_eq_left (show
    c.symm y.1 ∈ (A.chart i).baseSet ∧ c.symm y.1 ∈ (D.chart j).baseSet from ⟨hi, hj⟩)]
  let out (s' : F x) :=
    (EuclideanSpace.equiv (Fin (D.rank j)) ℂ).symm (D.frameLinearEquiv j x hj s')
  exact (congrArg out ha).trans (hout.symm.trans
    (congrArg (fun v' ↦ D.coordChangeL l j x (d₁ (P v'))) hin.symm))

private theorem contDiffAt_atlasCoordChange
    {n : ℕ} {B X : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := n) E)
    (i j : A.Index) (x : X) (f : X → B)
    (hf : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f x)
    (hi : f x ∈ (A.chart i).baseSet) (hj : f x ∈ (A.chart j).baseSet) :
    ContDiffAt ℝ ∞ (fun y ↦ A.coordChangeL i j (f y)) x := by
  have hb := ((A.chart i).open_baseSet.inter (A.chart j).open_baseSet).mem_nhds ⟨hi, hj⟩
  exact (((A.contMDiffOn_coordChangeL i j).contMDiffAt hb).comp x hf).contDiffAt

private theorem contDiffAt_complexClm_comp {X A B C : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {x : X} {f : X → A →L[ℂ] B} {g : X → B →L[ℂ] C}
    (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y ↦ (g y).comp (f y)) x := by
  let comp := (ContinuousLinearMap.compL ℂ A B C).bilinearRestrictScalars ℝ ℝ
  exact (comp.contDiff.contDiffAt.comp x hg).clm_apply hf

private theorem contDiffAt_fixed_frame_transport {X A B C D : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (a : A →L[ℂ] B) (d : C →L[ℂ] D) (f : X → B →L[ℂ] C) (x : X)
    (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y ↦ d.comp ((f y).comp a)) x :=
  contDiffAt_complexClm_comp contDiffAt_const
    (contDiffAt_complexClm_comp hf contDiffAt_const)

private theorem contDiffAt_with_atlasCoordChanges
    {n : ℕ} {B X : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E F : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := n) E) (B' : SmoothComplexBundleAtlas (n := n) F)
    (i k : A.Index) (l j : B'.Index) (x : X) (f : X → B)
    (m : X → EuclideanSpace ℂ (Fin (A.rank k)) →L[ℂ] EuclideanSpace ℂ (Fin (B'.rank l)))
    (hf : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f x)
    (hi : f x ∈ (A.chart i).baseSet) (hk : f x ∈ (A.chart k).baseSet)
    (hl : f x ∈ (B'.chart l).baseSet) (hj : f x ∈ (B'.chart j).baseSet)
    (hm : ContDiffAt ℝ ∞ m x) :
    ContDiffAt ℝ ∞
      (fun y ↦ (B'.coordChangeL l j (f y)).comp ((m y).comp (A.coordChangeL i k (f y)))) x :=
  contDiffAt_complexClm_comp (contDiffAt_atlasCoordChange B' l j x f hf hl hj)
    (contDiffAt_complexClm_comp hm (contDiffAt_atlasCoordChange A i k x f hf hi hk))

private theorem contDiffAt_atlasGlobalSymbol_of_model_frame
    {n : ℕ} {B W₀ W₁ : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [FiniteDimensional ℂ W₁]
    {E F : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := n) E) (D : SmoothComplexBundleAtlas (n := n) F)
    (a : AtlasSymbolFunction (n := n) E F)
    (c : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n))) (i k : A.Index) (l j : D.Index)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (e₀ : W₀ ≃ₗ[ℂ] (Fin (A.rank k) → ℂ)) (e₁ : W₁ ≃ₗ[ℂ] (Fin (D.rank l) → ℂ))
    (P : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → W₀ →L[ℂ] W₁)
    (hP : ContDiffAt ℝ ∞ P z)
    (hbase : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun y ↦ c.symm y.1) z)
    (hi : c.symm z.1 ∈ (A.chart i).baseSet) (hk : c.symm z.1 ∈ (A.chart k).baseSet)
    (hl : c.symm z.1 ∈ (D.chart l).baseSet) (hj : c.symm z.1 ∈ (D.chart j).baseSet)
    (U : Set B) (hU : IsOpen U) (hz : c.symm z.1 ∈ U)
    (hframe : ∀ y, let x := c.symm y.1
      x ∈ U → x ∈ (A.chart i).baseSet → x ∈ (D.chart j).baseSet →
      ∃ (r₀ : W₀ ≃ₗ[ℂ] E x) (r₁ : W₁ ≃ₗ[ℂ] F x)
        (hk : x ∈ (A.chart k).baseSet) (hl : x ∈ (D.chart l).baseSet),
        (∀ v, A.frameLinearEquiv k x hk (r₀ v) = e₀ v) ∧
        (∀ v, D.frameLinearEquiv l x hl (r₁ v) = e₁ v) ∧
        (∀ v, a x (covectorFromChart c x y.2) (r₀ v) = r₁ (P y v))) :
    ContDiffAt ℝ ∞ (Function.uncurry (atlasGlobalSymbolInChart A D a c i j)) z := by
  let d₀ := (EuclideanSpace.equiv (Fin (A.rank k)) ℂ).trans e₀.symm.toContinuousLinearEquiv
  let d₁ := e₁.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin (D.rank l)) ℂ).symm
  let middle y := d₁.toContinuousLinearMap.comp ((P y).comp d₀.toContinuousLinearMap)
  have hmiddle : ContDiffAt ℝ ∞ middle z :=
    contDiffAt_fixed_frame_transport d₀.toContinuousLinearMap d₁.toContinuousLinearMap P z hP
  let R y := (D.coordChangeL l j (c.symm y.1)).comp
    ((middle y).comp (A.coordChangeL i k (c.symm y.1)))
  have hR : ContDiffAt ℝ ∞ R z :=
    contDiffAt_with_atlasCoordChanges A D i k l j z (fun y ↦ c.symm y.1) middle hbase
      hi hk hl hj hmiddle
  have hnear := hbase.continuousAt (hU.mem_nhds hz)
  have hnearI := hbase.continuousAt ((A.chart i).open_baseSet.mem_nhds hi)
  have hnearJ := hbase.continuousAt ((D.chart j).open_baseSet.mem_nhds hj)
  apply hR.congr_of_eventuallyEq
  filter_upwards [hnear, hnearI, hnearJ] with y hy hyi hyj
  obtain ⟨r₀, r₁, hyk, hyl, hr₀, hr₁, hs⟩ := hframe y hy hyi hyj
  exact atlasGlobalSymbolInChart_eq_of_model_frame A D a c i k l j y hyi hyk hyl hyj
    e₀ e₁ r₀ r₁ hr₀ hr₁ (P y) hs

private theorem cotangentCliffordPlus_at_frame :
  letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  ∀ (S : TopologicalSpinStructure m TM o hm hP) (p : P) (x : M) (hp : projection p = x)
    (ξ : CotangentFiber (n := 2 * m) x) (s : HalfSpinorBundle m hP 0 x)
    (w : EuclideanSpace ℂ (Fin m)),
    w = realSpinorCoordinateIsometry m ((S.frame p x hp).symm (g.sharp x ξ)) →
    let v := (associatedVectorFiberMkLinearEquiv hP
      (complexSpinParityContRepresentation m 0) p hp).symm s
    S.cotangentCliffordPlus g x ξ s =
      associatedVectorFiberMk hP (complexSpinParityContRepresentation m 1) p hp
        (cliffordSymbolParity w 0 v) := by
  let : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  intro S p x hp ξ s w hw
  let e := associatedVectorFiberMkLinearEquiv hP (complexSpinParityContRepresentation m 0) p hp
  let v := e.symm s
  have hframe := S.cliffordParity_apply_mk p x hp (g.sharp x ξ) 0 v
  change S.cotangentCliffordPlus g x ξ (e v) = _ at hframe
  rw [← hw] at hframe
  exact (congrArg (S.cotangentCliffordPlus g x ξ) (e.apply_symm_apply s)).symm.trans hframe

private theorem cotangentCliffordPlus_chart_smooth :
  let : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : IsContMDiffRiemannianBundle I ∞ TModel TM :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  ∀ S : TopologicalSpinStructure m TM o hm hP,
    let A := S.smoothPrincipalAtlas I
    let H := halfSpinorBundleSmoothAtlas m hP A
    ∀ (c : OpenPartialHomeomorph M TModel), c ∈ atlas TModel M →
      ∀ (i : (H 0).Index) (j : (H 1).Index),
      ContDiffOn ℝ ∞ (Function.uncurry
        (atlasGlobalSymbolInChart (H 0) (H 1) (S.cotangentCliffordPlus g) c i j))
          (atlasSymbolChartDomain (H 0) (H 1) c i j ×ˢ Set.univ) := by
  classical
  intro _ _ _ S A H
  let frequency := exists_smooth_spinFrame_frequency g S
  let w := frequency.choose
  have hw := frequency.choose_spec.1
  have hwsmooth := frequency.choose_spec.2
  have hassociated := halfSpinorBundleSmoothAtlas_isAssociated m hP A
  intro c hc i j z hz
  let b := c.symm z.1
  have hb : b ∈ (A.trivialization b).baseSet := A.mem_baseSet b
  let sourceChart := hassociated 0 b
  let targetChart := hassociated 1 b
  let k₀ := sourceChart.choose
  let k₁ := targetChart.choose
  let e₀ := sourceChart.choose_spec.choose
  let e₁ := targetChart.choose_spec.choose
  have he₀ := sourceChart.choose_spec.choose_spec.1
  have he₁ := targetChart.choose_spec.choose_spec.1
  have hr₀ := sourceChart.choose_spec.choose_spec.2
  have hr₁ := targetChart.choose_spec.choose_spec.2
  let V := EuclideanSpace ℂ (Fin m)
  let W (i : ZMod 2) := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i
  have hmodel := contDiff_cliffordSymbolParity_model m
  have hFrequency := (hmodel 0).contDiffAt.comp z (hwsmooth b c hc z hz.1.1.1 hb)
  let p (b x : M) := (A.trivialization b).toPartialEquiv.symm (x, 1)
  have hp (b x : M) (hx : x ∈ (A.trivialization b).baseSet) : projection (p b x) = x :=
    (A.trivialization b).proj_symm_apply' hx
  have hcm : c ∈ maximalAtlas I ∞ M := subset_maximalAtlas («I» := I) hc
  have hbase := (contMDiffAt_symm_of_mem_maximalAtlas hcm hz.1.1.1).comp z
    contDiffAt_fst.contMDiffAt
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_atlasGlobalSymbol_of_model_frame (H 0) (H 1) (S.cotangentCliffordPlus g)
    c i k₀ k₁ j z e₀ e₁ (fun y ↦ (cliffordSymbolParity (w b c y) 0).toContinuousLinearMap)
    hFrequency hbase hz.1.1.2 (he₀.symm ▸ hb) (he₁.symm ▸ hb) hz.1.2
    (A.trivialization b).baseSet (A.trivialization b).open_baseSet hb
  intro y _ hy _ _
  let x := c.symm y.1
  let q := p b x
  let hq := hp b x hy
  let ξ := covectorFromChart c x y.2
  have hk₀ : x ∈ ((H 0).chart k₀).baseSet := he₀.symm ▸ hy
  have hk₁ : x ∈ ((H 1).chart k₁).baseSet := he₁.symm ▸ hy
  have hrep₀ (v : W 0) := halfSpinFrame_unitSection A 0 (H 0) b k₀ e₀ he₀ hr₀ x hy v
  have hrep₁ (v : W 1) := halfSpinFrame_unitSection A 1 (H 1) b k₁ e₁ he₁ hr₁ x hy v
  let r₀ := associatedVectorFiberMkLinearEquiv hP (complexSpinParityContRepresentation m 0) q hq
  let r₁ := associatedVectorFiberMkLinearEquiv hP (complexSpinParityContRepresentation m 1) q hq
  have hcliff (v : W 0) : S.cotangentCliffordPlus g x ξ (r₀ v) =
      r₁ (cliffordSymbolParity (w b c y) 0 v) := by
    let cl := cliffordSymbolParity (w b c y) 0
    have h := cotangentCliffordPlus_at_frame g S q x hq ξ (r₀ v) (w b c y) (hw b c y hy)
    exact h.trans (congrArg (fun s ↦ r₁ (cl s)) (r₀.symm_apply_apply v))
  exact ⟨r₀, r₁, hk₀, hk₁, hrep₀, hrep₁, hcliff⟩

private theorem atlasGlobalSymbolInChart_isRealLinear
    {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {E F : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := n) E) (B : SmoothComplexBundleAtlas (n := n) F)
    (a : AtlasSymbolFunction (n := n) E F)
    (ha : ∀ x : X, letI : Module ℝ (E x →ₗ[ℂ] F x) := Module.compHom _ Complex.ofRealHom
      IsLinearMap ℝ (a x))
    (c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) (i : A.Index) (j : B.Index)
    (z : EuclideanSpace ℝ (Fin n)) : IsLinearMap ℝ (atlasGlobalSymbolInChart A B a c i j z) := by
  classical
  by_cases hz : c.symm z ∈ (A.chart i).baseSet ∧
      c.symm z ∈ (B.chart j).baseSet
  · let J := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    let x := c.symm z
    let input := (EuclideanSpace.equiv (Fin (A.rank i)) ℂ).toLinearEquiv.trans
      (A.frameLinearEquiv i x hz.1).symm
    let output := (B.frameLinearEquiv j x hz.2).trans
      (EuclideanSpace.equiv (Fin (B.rank j)) ℂ).symm.toLinearEquiv
    have hcovadd (ξ η : EuclideanSpace ℝ (Fin n)) : covectorFromChart c x (ξ + η) =
        covectorFromChart c x ξ + covectorFromChart c x η := by
      ext v
      change inner ℝ (ξ + η) (mfderiv J J c x v) =
        inner ℝ ξ (mfderiv J J c x v) + inner ℝ η (mfderiv J J c x v)
      exact inner_add_left ξ η _
    have hcovsmul (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : covectorFromChart c x (t • ξ) =
        t • covectorFromChart c x ξ := by
      ext v
      change inner ℝ (t • ξ) (mfderiv J J c x v) =
        t * inner ℝ ξ (mfderiv J J c x v)
      exact real_inner_smul_left ξ _ t
    let : Module ℝ (E x →ₗ[ℂ] F x) :=
      Module.compHom _ Complex.ofRealHom
    have hlin := ha x
    refine ⟨?_, ?_⟩
    · intro ξ η
      apply ContinuousLinearMap.ext
      intro u
      simp only [atlasGlobalSymbolInChart, dite_eq_left hz]
      change output (a x (covectorFromChart c x (ξ + η)) (input u)) =
        output (a x (covectorFromChart c x ξ) (input u)) +
          output (a x (covectorFromChart c x η) (input u))
      rw [hcovadd, hlin.map_add, LinearMap.add_apply]
      exact output.map_add _ _
    · intro t ξ
      apply ContinuousLinearMap.ext
      intro u
      simp only [atlasGlobalSymbolInChart, dite_eq_left hz]
      change output (a x (covectorFromChart c x (t • ξ)) (input u)) =
        (t : ℂ) • output (a x (covectorFromChart c x ξ) (input u))
      rw [hcovsmul, hlin.map_smul]
      change output ((t : ℂ) • a x (covectorFromChart c x ξ)
        (input u)) = _
      exact output.map_smul (t : ℂ) _
  · constructor <;> intros <;> simp only [atlasGlobalSymbolInChart, dite_eq_right hz,
      add_zero, smul_zero]

private theorem isSymbol_one_of_realLinear_frequency {n r q : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (symbol : SymbolFunction n r q)
    (hsmooth : ContDiffOn ℝ ∞ (Function.uncurry symbol) (U ×ˢ Set.univ))
    (hlinear : ∀ z, IsLinearMap ℝ (symbol z)) : IsSymbol U 1 symbol := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hcoeff (i : Fin n) : ContDiffOn ℝ ∞ (fun z ↦ symbol z (e i)) U :=
    hsmooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ hz ↦ ⟨hz, Set.mem_univ _⟩)
  let Q : CoordinateDifferentialOperator n r q 1 U := {
    coefficient := Fin.cases (fun _ _ ↦ 0)
      (fun k α z ↦ symbol z (e (α ⟨0, Nat.zero_lt_succ k.val⟩)))
    smooth_coefficient := by
      intro k
      refine Fin.cases (fun _ ↦ contDiffOn_const) (fun k α ↦ ?_) k
      exact hcoeff (α ⟨0, Nat.zero_lt_succ k.val⟩) }
  have hQ : Q.principalSymbol = symbol := by
    funext z ξ
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin q)) := {
      toFun := symbol z
      map_add' := (hlinear z).map_add
      map_smul' := (hlinear z).map_smul }
    have hsum : ∑ a, ξ a • e a = ξ := by
      simpa only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_repr, e] using e.toBasis.sum_repr ξ
    let reindex : (Fin 1 → Fin n) ≃ Fin n := {
      toFun α := α 0
      invFun a := fun _ ↦ a
      left_inv α := by
        funext t
        exact congrArg α (Subsingleton.elim (0 : Fin 1) t)
      right_inv _ := rfl }
    have hr : (∑ α : Fin 1 → Fin n, ξ (α 0) • symbol z (e (α 0))) =
        ∑ a : Fin n, ξ a • symbol z (e a) :=
      reindex.sum_comp (fun a ↦ ξ a • symbol z (e a))
    change (∑ α : Fin 1 → Fin n, (∏ t, ξ (α t)) •
      Q.coefficient ⟨1, by omega⟩ α z) = _
    simp only [Q, Fin.prod_univ_one, Fin.val_zero]
    apply hr.trans
    have h := congrArg L hsum
    simp only [map_sum, map_smul] at h
    exact h
  have h := Q.isSymbol_principalSymbol hU
  rw [hQ] at h
  simpa only [Nat.cast_one] using h

-- Verify smoothness and ellipticity of the same native parity Clifford symbol in all charts.
-- Human-verified.
-- - The given half-spinor bundles and raising the index in Clifford multiplication. The review
--   covers the theorem statement and its documented mathematical correspondence.
/-- The same symbol is smooth, first-order homogeneous and invertible away from zero. -/
theorem cotangentCliffordPlus_properties :
  letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : IsContMDiffRiemannianBundle I ∞ TModel TM :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  ∀ S : TopologicalSpinStructure m TM o hm hP,
    let A := S.smoothPrincipalAtlas I
    let H := halfSpinorBundleSmoothAtlas m hP A
    IsSmoothOffZeroAtlasSymbol (H 0) (H 1) (S.cotangentCliffordPlus g) ∧
      IsHomogeneousAtlasSymbol 1 (S.cotangentCliffordPlus g) ∧
      IsEllipticAtlasSymbol (S.cotangentCliffordPlus g) ∧
      IsAtlasGlobalSymbol (H 0) (H 1) 1 (S.cotangentCliffordPlus g) := by
  classical
  let : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : IsContMDiffRiemannianBundle I ∞ TModel TM :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  intro S
  let A := S.smoothPrincipalAtlas I
  let H := halfSpinorBundleSmoothAtlas m hP A
  have hsmooth := cotangentCliffordPlus_chart_smooth g S
  have hlinear := atlasGlobalSymbolInChart_isRealLinear (H 0) (H 1)
    (S.cotangentCliffordPlus g) (S.isLinearMap_cotangentCliffordPlus g)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i j
    exact (hsmooth c hc i j).mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _))
  · intro x ξ _ t _
    let : Module ℝ (HalfSpinorBundle m hP 0 x →ₗ[ℂ] HalfSpinorBundle m hP 1 x) :=
      Module.compHom _ Complex.ofRealHom
    have hlin : IsLinearMap ℝ (S.cotangentCliffordPlus g x) :=
      S.isLinearMap_cotangentCliffordPlus g x
    have h : S.cotangentCliffordPlus g x (t • ξ) =
        (t : ℂ) • S.cotangentCliffordPlus g x ξ := hlin.map_smul t ξ
    simpa only [Real.rpow_one] using h
  · intro x ξ hξ
    have hv : g.sharp x ξ ≠ 0 := by
      intro hzero
      apply hξ
      calc
        ξ = g.inner x (g.sharp x ξ) := (g.sharp_flat_inverse x 0 ξ).2.symm
        _ = g.inner x 0 := congrArg (g.inner x) hzero
        _ = 0 := map_zero _
    exact S.cliffordParity_bijective x (g.sharp x ξ) hv 0
  · intro c hc i j
    let U := atlasSymbolChartDomain (H 0) (H 1) c i j
    let symbol := atlasGlobalSymbolInChart (H 0) (H 1) (S.cotangentCliffordPlus g) c i j
    have hU : IsOpen U := by
      simpa only [U, atlasSymbolChartDomain, Set.preimage_inter, Set.inter_assoc] using
        c.continuousOn_symm.isOpen_inter_preimage c.open_target
          (((H 0).chart i).open_baseSet.inter ((H 1).chart j).open_baseSet)
    exact isSymbol_one_of_realLinear_frequency hU symbol (hsmooth c hc i j) (hlinear c i j)

private theorem pairing_skew_under_equiv {X Y U V : Type*}
    (e : X ≃ U) (f : Y ≃ V) (α : X → Y) (β : Y → X)
    (p : U → U → ℂ) (q : V → V → ℂ) (r : X → X → ℂ) (s : Y → Y → ℂ)
    (hp : ∀ a b, p (e a) (e b) = r a b) (hq : ∀ a b, q (f a) (f b) = s a b)
    (h : ∀ a b, s (α a) b = -r a (β b)) (u : U) (v : V) :
    q (f (α (e.symm u))) v = -p u (e (β (f.symm v))) := by
  calc
    _ = s (α (e.symm u)) (f.symm v) :=
      (congrArg (q (f (α (e.symm u)))) (f.apply_symm_apply v).symm).trans (hq _ _)
    _ = -r (e.symm u) (β (f.symm v)) := h _ _
    _ = _ := congrArg Neg.neg
      ((hp _ _).symm.trans (congrArg (fun a ↦ p a (e (β (f.symm v)))) (e.apply_symm_apply u)))

-- Human-verified.
-- - The order-zero difference between connections and the scope of the original index. The review
--   covers the theorem statement and its documented mathematical correspondence.
/-- The two original half-spin actions are mutually skew for the same Fock metrics. -/
theorem cotangentClifford_skew :
  letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : IsContMDiffRiemannianBundle I ∞ TModel TM :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  ∀ (S : TopologicalSpinStructure m TM o hm hP) (x : M)
    (ξ : CotangentFiber (n := 2 * m) x)
    (u : HalfSpinorBundle m hP 0 x) (v : HalfSpinorBundle m hP 1 x),
    let A := S.smoothPrincipalAtlas I
    let h := halfSpinorHermitianMetric m hP A
    ((h 1).toCore x).inner (S.cotangentCliffordPlus g x ξ u) v =
      -((h 0).toCore x).inner u (S.cotangentCliffordMinus g x ξ v) := by
  let : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : IsContMDiffRiemannianBundle I ∞ TModel TM :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  intro S x ξ u v
  let A := S.smoothPrincipalAtlas I
  let h := halfSpinorHermitianMetric m hP A
  -- Use the same principal point and coordinate identifications as the original Clifford maps.
  let p : {p : P // projection p = x} :=
    ⟨Classical.choose (hP.projection_properties.2.2 x),
      Classical.choose_spec (hP.projection_properties.2.2 x)⟩
  let e := associatedVectorFiberMkLinearEquiv hP
    (complexSpinParityContRepresentation m 0) p.val p.property
  let f := associatedVectorFiberMkLinearEquiv hP
    (complexSpinParityContRepresentation m 1) p.val p.property
  let w := realSpinorCoordinateIsometry m ((S.frame p.val x p.property).symm (g.sharp x ξ))
  change ((h 1).toCore x).inner (f (cliffordSymbolParity w 0 (e.symm u))) v =
    -((h 0).toCore x).inner u (e (cliffordSymbolParity w 1 (f.symm v)))
  -- Both quotient metrics restrict to the same original Fock form at this point.
  have hpair (i : ZMod 2)
      (a b : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m))) i) :
      ((h i).toCore x).inner
        (associatedVectorFiberMk hP (complexSpinParityContRepresentation m i) p.val p.property a)
        (associatedVectorFiberMk hP (complexSpinParityContRepresentation m i) p.val p.property b) =
          spinorFockPairing m a.val b.val :=
    (halfSpinorHermitianMetric_properties m hP A i).2 p.val x p.property a b
  exact pairing_skew_under_equiv e.toEquiv f.toEquiv
    (cliffordSymbolParity w 0) (cliffordSymbolParity w 1)
    ((h 0).toCore x).inner ((h 1).toCore x).inner
    (fun a b ↦ spinorFockPairing m a.val b.val)
    (fun a b ↦ spinorFockPairing m a.val b.val)
    (hpair 0) (hpair 1)
    (fun a b ↦ spinorFockPairing_cliffordSymbol m w a.val b.val) u v

end TopologicalSpinStructure

end AtiyahSinger
