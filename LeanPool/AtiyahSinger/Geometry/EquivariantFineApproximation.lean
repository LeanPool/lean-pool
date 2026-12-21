/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.EquivariantBundleMapAverage
public import LeanPool.AtiyahSinger.Geometry.HermitianMetric
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleMaps
public import Mathlib.Geometry.Manifold.SmoothApprox

import LeanPool.AtiyahSinger.Geometry.EquivariantBundleMapApproximation

import LeanPool.AtiyahSinger.Geometry.SmoothBundleMapContinuity
import Mathlib.Analysis.Convex.Integral

/-!
# Fine equivariant approximation on the original smooth bundles

Public module ID: M1190.

A continuous equivariant bundle map admits a smooth equivariant approximation
with any prescribed positive continuous pointwise tolerance, measured in given
smooth Hermitian metrics. The base need not be compact, and the tolerance and
metrics need not be invariant. The original bundles, norms, atlases and actions
are retained. This is the needed approximation theorem on the generally
noncompact exterior of a compact support control.

Sources: SG Appendix A, Remark A.1, supplies ordinary smoothing background;
SG III.9 supplies compact-group averaging. The fixed-target fine approximation
in mathlib is `Continuous.exists_contMDiff_approx`. Its vector-bundle and
compact-group extension here is a project supplement. The proof uses
local constant matrices with errors controlled before every group translate,
a locally finite smooth partition of unity, and normalized Haar averaging.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle MeasureTheory TopologicalSpace Topology
open scoped Manifold ContDiff unitInterval


variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E F : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M]
  [hE : IsSmoothComplexBundle (n := n) (r := r) E]
  [hF : IsSmoothComplexBundle (n := n) (r := q) F]
  {V HG G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [hG : IsManifold IG ∞ G] [hGC : CompactSpace G] [hGT : T2Space G]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

variable
  (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    EquivariantStructure G E)
  (σF : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    EquivariantStructure G F)
  (hσE : σE.IsSmooth (n := n) (r := r) IG)
  (hσF : σF.IsSmooth (n := n) (r := q) IG)

include hM hT hSC hE hF hG hGC hGT hAction hσE hσF

omit hGT in
/-- Equivariant bundle maps admit fine smooth equivariant approximations on noncompact bases. -/
theorem Hom.exists_equivariant_smooth_fine_approximation
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      Hom E F)
    (ha : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      a.IsEquivariant σE σF)
    (h : SmoothHermitianMetric (n := n) (r := r) E)
    (k : SmoothHermitianMetric (n := n) (r := q) F) (ε : C(M, ℝ))
    (hε : ∀ x : M, 0 < ε x) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    ∃ b : Hom E F, IsSmoothBundleMap (n := n) (r := r) (q := q) b.linearMap ∧
      b.IsEquivariant σE σF ∧ ∀ (x : M) (v : E x),
        (k.pairing x (b.linearMap x v - a.linearMap x v)
          (b.linearMap x v - a.linearMap x v)).re ≤
            (ε x) ^ 2 * (h.pairing x v v).re := by
  /- Stage 1: retain the original smooth frames and specified Hermitian
  metrics. At each point fix the original map's coordinate matrix there.
  Its error is zero at that point. Continuity of the metrics, actions
  and positive tolerance, together with compactness of G times the model
  unit sphere, gives one neighborhood controlling its error before
  every group translate. The bound uses ε(g • y). Rescaling gives
  the estimate for every nonzero vector; the zero vector is immediate.
  Neither metric invariance nor an invariant tolerance is required.
  Stage 2: use a subordinate locally finite smooth partition of unity
  on the Hausdorff, second-countable smooth base. Glue the local constant
  matrices in pointwise finite sums. Their supported columns are smooth
  in all original frames. Convexity of the metric error balls preserves
  the translated estimate. No finite global cover or uniform margin
  on the noncompact base is used.
  Stage 3: take the same map's normalized Haar average. Its existing
  smooth-preservation and equivariance theorems give a smooth equivariant
  map. For x=g • y, the original intertwining equation for a converts
  the conjugated error to the preceding translated estimate. Convexity
  of the closed metric ball bounds its integral by ε(x) at each x.
  Stage 4: square this nonnegative bound. The weak inequality includes
  zero vectors, rank-zero bundles and empty bases. The original fiber
  norms are retained and need not vary continuously with the base.
  Continuous group inversion suffices; no LieGroup premise is used. -/
  classical
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : ∀ x, FiniteDimensional ℂ (F x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  let : ∀ x, CompleteSpace (F x) := fun x ↦ FiniteDimensional.completeSpace ℂ (F x)
  let : ∀ x, NormedSpace ℝ (F x) := fun x ↦ NormedSpace.restrictScalars ℝ ℂ (F x)
  let : ∀ x, IsScalarTower ℝ ℂ (F x) := fun x ↦
    IsScalarTower.restrictScalars ℝ ℂ (F x)
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MulAction G (TotalSpace Unit E) := σE.toMulAction
  let : MulAction G (TotalSpace Unit F) := σF.toMulAction
  -- The original smooth Gram matrices give continuity without replacing any fiber norm.
  let H := smoothMetricSeminorm h
  let K := smoothMetricSeminorm k
  have hH (x : M) (v : E x) : H x v = Real.sqrt (h.pairing x v v).re := rfl
  have hK (x : M) (v : F x) : K x v = Real.sqrt (k.pairing x v v).re := rfl
  have hHc : Continuous (fun z : TotalSpace Unit E ↦ H z.proj z.snd) :=
    (continuous_real_diagonal_pairing h).sqrt
  have hKc : Continuous (fun z : TotalSpace Unit F ↦ K z.proj z.snd) :=
    (continuous_real_diagonal_pairing k).sqrt
  -- Local constant matrices are arbitrarily close before every original group translate.
  let e (x : M) := trivializationAt (EuclideanSpace ℂ (Fin r)) E x
  let f (x : M) := trivializationAt (EuclideanSpace ℂ (Fin q)) F x
  let A (x : M) : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin q) :=
    ((f x).linearMapAt ℂ x |>.comp
      ((a.linearMap x).comp ((e x).symmL ℂ x).toLinearMap)).toContinuousLinearMap
  let S (x y : M) : E y →ₗ[ℂ] F y :=
    ((f x).symmL ℂ y).toLinearMap.comp
      ((A x).toLinearMap.comp ((e x).linearMapAt ℂ y))
  have hSself (x : M) : S x x = a.linearMap x :=
    frame_matrix_reconstruction (e x) (f x) x
      (mem_baseSet_trivializationAt _ _ _) (mem_baseSet_trivializationAt _ _ _) (a.linearMap x)
  have hlocal (x : M) :=
    exists_locally_close_frame_matrix (σE := σE) (σF := σF) a H K hHc hKc
      (fun y v hv ↦ by rw [hH, Real.sqrt_pos]; exact h.pairing_self_pos y v hv)
      ε hε A S (fun _ _ _ ↦ rfl) hSself x
  choose U hUopen hxU hUframe hUerror using hlocal
  have hcover : Set.univ ⊆ ⋃ x, U x := fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) isClosed_univ
      U hUopen hcover
  -- Pointwise finite support supplies each actual fiber sum on this noncompact base.
  let C (x : M) : E x →ₗ[ℂ] F x := ∑ᶠ j : M, ((ρ j x : ℝ) : ℂ) • S j x
  have hCsum (x : M) : C x =
      ∑ j ∈ ρ.finsupport x, ((ρ j x : ℝ) : ℂ) • S j x := by
    dsimp only [C]
    apply finsum_eq_sum_of_support_subset
    intro j hj
    apply (ρ.mem_finsupport x).mpr
    intro hz
    exact hj (by simp [hz])
  -- In arbitrary original frames, the supported constant matrices have smooth transitions.
  have hCsmooth : IsSmoothBundleMap (n := n) (r := r) (q := q) C := by
    intro d hd t ht col x hx
    let := hd
    let := ht
    let Q (j : M) (y : M) :=
      (t ⟨y, S j y (d.symmL ℂ y (EuclideanSpace.single col 1))⟩).2
    have hsmooth : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℂ (Fin q)) ∞
        (fun y ↦ ∑ᶠ j : M, ρ j y • Q j y) x := by
      apply ρ.contMDiffAt_finsum
      intro j hj
      have hframes := hUframe j (hρ j hj)
      have hinput := (IsSmoothComplexBundle.contMDiffOn_coordChange
        (n := n) (E := E) d (e j)).contMDiffAt
          ((d.open_baseSet.inter (e j).open_baseSet).mem_nhds ⟨hx.1, hframes.1⟩)
      have houtput := (IsSmoothComplexBundle.contMDiffOn_coordChange
        (n := n) (E := F) (f j) t).contMDiffAt
          (((f j).open_baseSet.inter t.open_baseSet).mem_nhds ⟨hframes.2, hx.2⟩)
      have heval : ContDiff ℝ ∞
          (fun p : (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) ×
              (EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q)) ↦
            p.2 (A j (p.1 (EuclideanSpace.single col 1)))) :=
        (show ContDiff ℂ ∞ _ from contDiff_snd.clm_apply
          ((A j).contDiff.comp (contDiff_fst.clm_apply contDiff_const))).restrict_scalars ℝ
      have hc := heval.comp_contMDiffAt (hinput.prodMk_space houtput)
      apply hc.congr_of_eventuallyEq
      filter_upwards [d.open_baseSet.mem_nhds hx.1,
        t.open_baseSet.mem_nhds hx.2, (e j).open_baseSet.mem_nhds hframes.1,
        (f j).open_baseSet.mem_nhds hframes.2] with y hyd hyt hye hyf
      dsimp only [Q, S, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      dsimp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [d.coordChangeL_apply (R := ℂ) (e j) ⟨hyd, hye⟩,
        (f j).coordChangeL_apply (R := ℂ) t ⟨hyf, hyt⟩,
        d.symmL_apply hyd, (f j).symmL_apply hyf,
        (e j).coe_linearMapAt_of_mem hye]
    have heq (y : M) (hy : y ∈ d.baseSet ∩ t.baseSet) :
        (t ⟨y, C y (d.symmL ℂ y (EuclideanSpace.single col 1))⟩).2 =
          ∑ᶠ j : M, ρ j y • Q j y := by
      rw [hCsum y, ← ρ.sum_finsupport_smul_eq_finsum y Q,
        ← t.continuousLinearMapAt_apply_of_mem ℂ hy.2]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ),
        t.continuousLinearMapAt_apply_of_mem ℂ hy.2]
      rfl
    apply (hsmooth.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(d.open_baseSet.inter t.open_baseSet).mem_nhds hx] with y hy
    exact heq y hy
  let c : Hom E F := ⟨C, hCsmooth.continuous_total⟩
  have hCerror (x : M) (g : G) (v : E x) :
      K (g • x) (σF.linearMap g x ((C x - a.linearMap x) v)) ≤
        ε (g • x) * H (g • x) (σE.linearMap g x v) := by
    let B : Set (F (g • x)) :=
      (K (g • x)).closedBall 0 (ε (g • x) * H (g • x) (σE.linearMap g x v))
    have hmem : ∑ᶠ j : M, ρ j x •
        σF.linearMap g x ((S j x - a.linearMap x) v) ∈ B := by
      apply ((K (g • x)).convex_closedBall 0 _).finsum_mem
        (fun j ↦ ρ.nonneg j x) (ρ.sum_eq_one (Set.mem_univ x))
      intro j hj
      rw [Seminorm.mem_closedBall, sub_zero]
      exact hUerror j x (hρ j (subset_closure (Function.mem_support.mpr hj))) g v
    have heq : (∑ᶠ j : M, ρ j x •
        σF.linearMap g x ((S j x - a.linearMap x) v)) =
          σF.linearMap g x ((C x - a.linearMap x) v) := by
      rw [← ρ.sum_finsupport_smul_eq_finsum x
        (fun j _ ↦ σF.linearMap g x ((S j x - a.linearMap x) v)), hCsum x]
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),
        LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sub, map_smul, map_sum, smul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_smul]
      have hw : (∑ j ∈ ρ.finsupport x, (ρ j x : ℂ)) = (1 : ℂ) := by
        exact_mod_cast ρ.sum_finsupport x (Set.mem_univ x)
      exact (congrArg (fun z : ℂ ↦ z • σF.linearMap g x (a.linearMap x v)) hw).trans
        (one_smul ℂ _)
    rw [heq, Seminorm.mem_closedBall, sub_zero] at hmem
    exact hmem
  -- Average this same smooth map, using normalized Haar in each original target fiber.
  let μ := Measure.haarMeasure (⊤ : PositiveCompacts G)
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let b := c.equivariantAverage σE σF
  refine ⟨b, c.isSmoothBundleMap_equivariantAverage σE σF IG hσE hσF hCsmooth,
    c.isEquivariant_equivariantAverage σE σF, ?_⟩
  intro x v
  let Z (g : G) : F x := (smul_inv_smul g x) ▸
    (σF.linearMap g (g⁻¹ • x)
      (c.linearMap (g⁻¹ • x) (σE.linearMap g⁻¹ x v)))
  have hZtotal (g : G) : (⟨x, Z g⟩ : TotalSpace Unit F) =
      g • c.totalMap (g⁻¹ • (⟨x, v⟩ : TotalSpace Unit E)) := by
    change (⟨x, Z g⟩ : TotalSpace Unit F) =
      ⟨g • (g⁻¹ • x), σF.linearMap g (g⁻¹ • x)
        (c.linearMap (g⁻¹ • x) (σE.linearMap g⁻¹ x v))⟩
    simpa only [Z, eqRec_eq_cast] using
      (TotalSpace.mk_cast (F := Unit) (smul_inv_smul g x)
        (σF.linearMap g (g⁻¹ • x)
          (c.linearMap (g⁻¹ • x) (σE.linearMap g⁻¹ x v))))
  have hZcontinuous : Continuous Z := by
    apply (FiberBundle.totalSpaceMk_isEmbedding (EuclideanSpace ℂ (Fin q)) F x)
      |>.continuous_iff.mpr
    have ht : Continuous (fun g ↦ (⟨x, Z g⟩ : TotalSpace Unit F)) := by
      have hc : Continuous (fun g : G ↦
          g • c.totalMap (g⁻¹ • (⟨x, v⟩ : TotalSpace Unit E))) :=
        σF.continuous_action.comp (continuous_id.prodMk
        (c.continuous_total.comp (σE.continuous_action.comp
          (continuous_id.inv.prodMk continuous_const))))
      exact hc.congr (fun g ↦ (hZtotal g).symm)
    exact (continuous_unitTotalEquiv (EuclideanSpace ℂ (Fin q)) F).comp ht
  have hZintegrable : Integrable Z μ :=
    hZcontinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have herror (g : G) : K x (Z g - a.linearMap x v) ≤ ε x * H x v := by
    -- Cancel the same original group element on the base and in the source fiber.
    obtain ⟨y, hy⟩ := (MulAction.surjective g) x
    subst x
    obtain ⟨w, hw⟩ := (σE.linearMap_bijective g y).2 v
    subst v
    have hZ : Z g = σF.linearMap g y (C y w) := by
      apply TotalSpace.mk_injective (F := Unit) (g • y)
      rw [hZtotal]
      change g • c.totalMap (g⁻¹ • (g • (⟨y, w⟩ : TotalSpace Unit E))) = _
      rw [inv_smul_smul]
      rfl
    rw [hZ, ha g y w, ← map_sub]
    exact hCerror y g w
  let B : Set (F x) := (K x).closedBall 0 (ε x * H x v)
  have hBclosed : IsClosed B := by
    have hKfiber : Continuous (K x) :=
      (Complex.continuous_re.comp ((k.continuous_pairing x).comp
        (continuous_id.prodMk continuous_id))).sqrt
    change IsClosed {w : F x | K x (w - 0) ≤ ε x * H x v}
    simpa only [sub_zero] using isClosed_le hKfiber continuous_const
  have hBmem : (∫ g, Z g - a.linearMap x v ∂μ) ∈ B := by
    apply ((K x).convex_closedBall 0 _).integral_mem hBclosed
      (Filter.Eventually.of_forall ?_) (hZintegrable.sub (integrable_const _))
    intro g
    rw [Seminorm.mem_closedBall, sub_zero]
    exact herror g
  have havg : (∫ g, Z g - a.linearMap x v ∂μ) = b.linearMap x v - a.linearMap x v := by
    rw [integral_sub hZintegrable (integrable_const _), integral_const, probReal_univ, one_smul]
    exact congrArg (fun w : F x ↦ w - a.linearMap x v)
      (c.equivariantAverage_apply σE σF x v).symm
  rw [havg, Seminorm.mem_closedBall, sub_zero] at hBmem
  -- Squaring the nonnegative metric norm estimate includes every zero vector and zero rank.
  have hsquare := (sq_le_sq₀ (apply_nonneg (K x) _) (mul_nonneg (hε x).le
    (apply_nonneg (H x) v))).mpr hBmem
  have hkpos : 0 ≤ (k.pairing x (b.linearMap x v - a.linearMap x v)
      (b.linearMap x v - a.linearMap x v)).re := (k.toCore x).re_inner_nonneg _
  have hhpos : 0 ≤ (h.pairing x v v).re := (h.toCore x).re_inner_nonneg _
  simpa only [hK, hH, mul_pow, Real.sq_sqrt hkpos, Real.sq_sqrt hhpos] using hsquare

end AtiyahSinger.ComplexBundle
