/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.EquivariantFineApproximation
public import LeanPool.AtiyahSinger.Geometry.RelativeBundleSmoothing
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleMapContinuity
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleMaps
public import LeanPool.AtiyahSinger.Geometry.SmoothBundlePullback
public import LeanPool.AtiyahSinger.Topology.BundleIsoHomotopy
public import LeanPool.AtiyahSinger.Topology.ModelBundleTopology

/-!
# Equivariant relative smoothing of actual bundle isomorphisms

Public module ID: M1200.

Fine approximation and one prescribed invariant smooth cutoff give a smooth
intertwining isomorphism, connected to the original one by an equivariant
isomorphism homotopy fixed on the specified region. Neither compactness of the
base nor a uniform inverse bound is needed. The cutoff exposes the precise
buffer required in applications to invariant exterior regions.

This extends the relative argument in `RelativeBundleSmoothing` to the original
compact group actions, using `EquivariantFineApproximation`. The ordinary
smoothing source is SG Appendix A, Remark A.1; retaining the same equivariant
relative cylinder is a project supplement for analytic excision.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle TopologicalSpace Topology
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

variable {V HG G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [hG : IsManifold IG ∞ G] [hGC : CompactSpace G] [hGT : T2Space G]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    EquivariantStructure G E)
  (σF : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    EquivariantStructure G F)
  (hσE : σE.IsSmooth (n := n) (r := r) IG)
  (hσF : σF.IsSmooth (n := n) (r := q) IG)

include hM hT hSC hE hF hG hGC hGT hAction hσE hσF

-- Retain the original local inverse margins and the full equivariant affine cylinder.

omit hGT in
/-- Smooth a continuous equivariant bundle isomorphism through isomorphisms fixed
on a specified region. The given invariant smooth cutoff equals one there and
has closed support in an open set where the initial map is smooth. -/
theorem Iso.exists_equivariant_smooth_homotopy_relative
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      Iso E F)
    (haEq : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      a.IsEquivariant σE σF)
    (A : Set M) (U : Opens M)
    (χ : M → ℝ) (hχsmooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχU : tsupport χ ⊆ (U : Set M))
    (hχA : ∀ x ∈ A, χ x = 1)
    (hχbounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχinv : ∀ (g : G) (x : M), χ (g • x) = χ x)
    (ha : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      IsSmoothBundleMap (n := n) (r := r) (q := q) (M := U)
      (E := (ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ E)
      (F := (ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ F)
      (fun x ↦ (a.linearEquiv x.val).toLinearMap)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    ∃ b : Iso E F, IsSmoothBundleMap (n := n) (r := r) (q := q) b.toHom.linearMap ∧
      b.IsEquivariant σE σF ∧
      ∃ H : IsoHomotopy a b,
        (∀ (t : unitInterval) (g : G) (x : M) (v : E x),
          H.iso.linearEquiv (t, g • x) (σE.linearMap g x v) =
            σF.linearMap g x (H.iso.linearEquiv (t, x) v)) ∧
        (∀ (t : unitInterval) (x : M), x ∈ A →
          ∀ v : E x, H.iso.linearEquiv (t, x) v = a.linearEquiv x v) := by
  /- Choose a positive local invertibility margin and approximate equivariantly.
  The prescribed invariant cutoff keeps the original map wherever it is one;
  the complementary weight contracts the approximation error. Closed support
  inside the smooth-input region makes the new map smooth everywhere. The
  same affine cylinder is invertible, equivariant and fixed on A at every time. -/
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  have haIntertwines (g : G) (x : M) (v : E x) :
      a.linearEquiv (g • x) (σE.linearMap g x v) =
        σF.linearMap g x (a.linearEquiv x v) := haEq g x v
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let : ∀ x, FiniteDimensional ℂ (E x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r)) E x
  let : ∀ x, FiniteDimensional ℂ (F x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  let : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  obtain ⟨h⟩ := nonempty_smoothHermitianMetric (n := n) (r := r) E
  obtain ⟨k⟩ := nonempty_smoothHermitianMetric (n := n) (r := q) F
  -- The original smooth Gram matrices give continuity without replacing any fiber norm.
  have hHquad := continuous_pairing_self_real h
  have hKquad := continuous_pairing_self_real k
  let H (x : M) : Seminorm ℂ (E x) := by
    let : InnerProductSpace.Core ℂ (E x) := h.toCore x
    exact @normSeminorm ℂ (E x) _
      InnerProductSpace.Core.toNormedAddCommGroup.toSeminormedAddCommGroup
      InnerProductSpace.Core.toNormedSpace
  let K (x : M) : Seminorm ℂ (F x) := by
    let : InnerProductSpace.Core ℂ (F x) := k.toCore x
    exact @normSeminorm ℂ (F x) _
      InnerProductSpace.Core.toNormedAddCommGroup.toSeminormedAddCommGroup
      InnerProductSpace.Core.toNormedSpace
  have hH (x : M) (v : E x) : H x v = Real.sqrt (h.pairing x v v).re := rfl
  have hK (x : M) (v : F x) : K x v = Real.sqrt (k.pairing x v v).re := rfl
  have hHc : Continuous (fun z : TotalSpace Unit E ↦ H z.proj z.snd) :=
    hHquad.sqrt
  have hKc : Continuous (fun z : TotalSpace Unit F ↦ K z.proj z.snd) :=
    hKquad.sqrt
  obtain ⟨d, hd, hdc, hmargin⟩ := exists_continuous_isomorphism_margin (n := n) a H K hHc hKc
    (fun x v hv ↦ by rw [hH, Real.sqrt_pos]; exact h.pairing_self_pos x v hv)
    (fun x v hv ↦ by rw [hK, Real.sqrt_pos]; exact k.pairing_self_pos x v hv)
  -- Approximate the actual original intertwiner within its local inverse margin.
  let ε : C(M, ℝ) := ⟨fun x ↦ d x / 2, hdc.div_const 2⟩
  obtain ⟨c, hcsmooth, hcequiv, hcclose⟩ :=
    a.toHom.exists_equivariant_smooth_fine_approximation
      IG σE σF hσE hσF haEq h k ε (fun x ↦ half_pos (hd x))
  -- The prescribed invariant cutoff retains the original map on the fixed region.
  let Bmap (x : M) : E x →ₗ[ℂ] F x :=
    ((χ x : ℝ) : ℂ) • a.toHom.linearMap x +
      (((1 - χ x : ℝ) : ℂ) • c.linearMap x)
  -- Over U, the original native pullback smoothness gives the original smooth columns.
  have haLocal (e : Trivialization (EuclideanSpace ℂ (Fin r))
      (π (EuclideanSpace ℂ (Fin r)) E)) [MemTrivializationAtlas e]
      (f : Trivialization (EuclideanSpace ℂ (Fin q))
        (π (EuclideanSpace ℂ (Fin q)) F)) [MemTrivializationAtlas f]
      (j : Fin r) (x : M) (hx : x ∈ e.baseSet ∩ f.baseSet) (hxU : x ∈ U) :
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℂ (Fin q)) ∞
        (fun y ↦ (f ⟨y, a.linearEquiv y (e.symmL ℂ y (EuclideanSpace.single j 1))⟩).2) x := by
    let i : C(U, M) := ContinuousMap.subtypeVal (U : Set M)
    let x' : U := ⟨x, hxU⟩
    let : MemTrivializationAtlas (e.pullback i) := ⟨e, inferInstance, rfl⟩
    let : MemTrivializationAtlas (f.pullback i) := ⟨f, inferInstance, rfl⟩
    have hx' : x' ∈ (e.pullback i).baseSet ∩ (f.pullback i).baseSet := hx
    have hlocal := (ha (e.pullback i) (f.pullback i) j).contMDiffAt
      (((e.pullback i).open_baseSet.inter (f.pullback i).open_baseSet).mem_nhds hx')
    apply (contMDiffAt_subtype_iff (U := U) (x := x')).mp
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [((e.pullback i).open_baseSet.inter
      (f.pullback i).open_baseSet).mem_nhds hx'] with y hy
    have heq : (e.pullback i).symmL ℂ y (EuclideanSpace.single j 1) =
        e.symmL ℂ y.val (EuclideanSpace.single j 1) := by
      rw [(e.pullback i).symmL_apply (R := ℂ) hy.1]
      change (e.pullback i).symm y (EuclideanSpace.single j 1) =
        e.symmL ℂ (i y) (EuclideanSpace.single j 1)
      rw [e.symmL_apply (R := ℂ) hy.1, (e.pullback i).symm_apply hy.1]
      rfl
    change (f ⟨y.val, a.linearEquiv y.val
      (e.symmL ℂ y.val (EuclideanSpace.single j 1))⟩).2 =
        (f ⟨y.val, a.linearEquiv y.val
          ((e.pullback i).symmL ℂ y (EuclideanSpace.single j 1))⟩).2
    rw [heq]
  -- The closed support lies inside U, so the nonsmooth map is absent locally elsewhere.
  have hBsmooth : IsSmoothBundleMap (n := n) (r := r) (q := q) Bmap := by
    intro e he f hf j x hx
    let := he
    let := hf
    by_cases hxχ : x ∈ tsupport χ
    · have haCol := haLocal e f j x hx (hχU hxχ)
      have hcCol := (hcsmooth e f j).contMDiffAt
        ((e.open_baseSet.inter f.open_baseSet).mem_nhds hx)
      have hχC := Complex.ofRealCLM.contMDiff.comp hχsmooth
      have hχD := Complex.ofRealCLM.contMDiff.comp
        ((contMDiff_const (c := (1 : ℝ))).sub hχsmooth)
      have hsmul : ContDiff ℝ ∞
          (fun p : ℂ × EuclideanSpace ℂ (Fin q) ↦ p.1 • p.2) := contDiff_smul
      have hc := (hsmul.comp_contMDiffAt
        (hχC.contMDiffAt.prodMk_space haCol)).add
          (hsmul.comp_contMDiffAt (hχD.contMDiffAt.prodMk_space hcCol))
      apply (hc.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(e.open_baseSet.inter f.open_baseSet).mem_nhds hx] with y hy
      change (f ⟨y, Bmap y (e.symmL ℂ y (EuclideanSpace.single j 1))⟩).2 =
        (χ y : ℂ) • (f ⟨y, a.linearEquiv y
          (e.symmL ℂ y (EuclideanSpace.single j 1))⟩).2 +
        (((1 - χ y : ℝ) : ℂ) • (f ⟨y, c.linearMap y
          (e.symmL ℂ y (EuclideanSpace.single j 1))⟩).2)
      simp only [Bmap, LinearMap.add_apply, LinearMap.smul_apply,
        ← f.continuousLinearMapAt_apply_of_mem ℂ hy.2, map_add, map_smul]
      rfl
    · have hc := (hcsmooth e f j).contMDiffAt
        ((e.open_baseSet.inter f.open_baseSet).mem_nhds hx)
      apply (hc.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxχ]
        with y hy
      have hz : χ y = 0 := notMem_tsupport_iff_eventuallyEq.mp hy |>.self_of_nhds
      simp [Bmap, hz]
  let b : Hom E F := ⟨Bmap, hBsmooth.continuous_total⟩
  have hbEq : b.IsEquivariant σE σF := by
    intro g x v
    change (χ (g • x) : ℂ) • a.linearEquiv (g • x) (σE.linearMap g x v) +
        (((1 - χ (g • x) : ℝ) : ℂ) • c.linearMap (g • x) (σE.linearMap g x v)) =
      σF.linearMap g x ((χ x : ℂ) • a.linearEquiv x v +
        (((1 - χ x : ℝ) : ℂ) • c.linearMap x v))
    rw [hχinv, haIntertwines g x v, hcequiv g x v, map_add, map_smul, map_smul]
  -- The complementary weight 1 - χ contracts the original fine approximation error.
  have herror (x : M) (v : E x) :
      K x (b.linearMap x v - a.linearEquiv x v) ≤ d x / 2 * H x v := by
    have hcerror : K x (c.linearMap x v - a.linearEquiv x v) ≤ d x / 2 * H x v := by
      apply (sq_le_sq₀ (apply_nonneg (K x) _) (mul_nonneg (half_pos (hd x)).le
        (apply_nonneg (H x) v))).mp
      have hkpos : 0 ≤ (k.pairing x (c.linearMap x v - a.linearEquiv x v)
          (c.linearMap x v - a.linearEquiv x v)).re := (k.toCore x).re_inner_nonneg _
      have hhpos : 0 ≤ (h.pairing x v v).re := (h.toCore x).re_inner_nonneg _
      rw [hK, hH, mul_pow, Real.sq_sqrt hkpos, Real.sq_sqrt hhpos]
      exact hcclose x v
    have heq : b.linearMap x v - a.linearEquiv x v =
        (((1 - χ x : ℝ) : ℂ) • (c.linearMap x v - a.linearEquiv x v)) := by
      change (χ x : ℂ) • a.linearEquiv x v +
        (((1 - χ x : ℝ) : ℂ) • c.linearMap x v) - a.linearEquiv x v = _
      rw [Complex.ofReal_sub, Complex.ofReal_one, smul_sub, sub_smul,
        sub_smul, one_smul, one_smul]
      abel
    rw [heq, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hχbounds x).2)]
    exact (mul_le_of_le_one_left (apply_nonneg (K x) _)
      (by linarith [(hχbounds x).1])).trans hcerror
  let L (t : I) (x : M) : E x →ₗ[ℂ] F x :=
    a.toHom.linearMap x + (((t : ℝ) : ℂ) • (b.linearMap x - a.toHom.linearMap x))
  have hLzero (x : M) (v : E x) : L 0 x v = a.linearEquiv x v := by
    simp [L, Iso.toHom]
  have hLone (x : M) (v : E x) : L 1 x v = b.linearMap x v := by
    simp [L]
  have hLbij (t : I) (x : M) : Function.Bijective (L t x) :=
    affine_isomorphism_bijective (a.linearEquiv x) (b.linearMap x) (H x) (K x)
      (fun v hv ↦ by rw [hH, Real.sqrt_pos]; exact h.pairing_self_pos x v hv)
      (hd x) (hmargin x) (herror x) t
  -- Keep the actual affine cylinder, and test its joint continuity in original frames.
  let p : I × M → M := Prod.snd
  let : IsFiniteRank (p *ᵖ E) := isFiniteRank_pullback (E := E) ⟨p, continuous_snd⟩
  let : IsFiniteRank (p *ᵖ F) := isFiniteRank_pullback (E := F) ⟨p, continuous_snd⟩
  have hLcontinuous := continuous_affine_total a.toHom b
  let c : Hom (p *ᵖ E) (p *ᵖ F) :=
    { linearMap y := L y.1 y.2
      continuous_total := by
        rw [(inducing_pullbackTotalSpaceEmbedding Unit F p).continuous_iff]
        exact (Pullback.continuous_proj Unit E p).prodMk hLcontinuous }
  let B : Iso E F := b.toIso (fun x ↦ by
    have heq : L 1 x = b.linearMap x := LinearMap.ext (hLone x)
    have hi := hLbij 1 x
    rwa [heq] at hi)
  let Hpath : IsoHomotopy a B :=
    { iso := c.toIso (fun y ↦ hLbij y.1 y.2)
      map_zero := hLzero
      map_one := hLone }
  refine ⟨B, hBsmooth, hbEq, Hpath, ?_, ?_⟩
  · intro t g x v
    change a.linearEquiv (g • x) (σE.linearMap g x v) + ((t : ℝ) : ℂ) •
        (b.linearMap (g • x) (σE.linearMap g x v) -
          a.linearEquiv (g • x) (σE.linearMap g x v)) =
      σF.linearMap g x (a.linearEquiv x v + ((t : ℝ) : ℂ) •
        (b.linearMap x v - a.linearEquiv x v))
    rw [haIntertwines g x v, hbEq g x v, map_add, map_smul, map_sub]
  · intro t x hx v
    have hfixed : b.linearMap x v = a.linearEquiv x v := by
      simp [b, Bmap, hχA x hx, Iso.toHom]
    change L t x v = a.linearEquiv x v
    change a.linearEquiv x v + ((t : ℝ) : ℂ) •
      (b.linearMap x v - a.linearEquiv x v) = a.linearEquiv x v
    rw [hfixed, sub_self, smul_zero, add_zero]

end AtiyahSinger.ComplexBundle
