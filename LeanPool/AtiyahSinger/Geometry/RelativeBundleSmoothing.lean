/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.EquivariantFineApproximation
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleMapContinuity
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleMaps
public import LeanPool.AtiyahSinger.Geometry.SmoothBundlePullback
public import LeanPool.AtiyahSinger.Topology.BundleIsoHomotopy
public import LeanPool.AtiyahSinger.Topology.ModelBundleTopology

/-!
# Relative smoothing of an isomorphism between the original bundles

Public module ID: M1350.

K01: smooth an actual continuous isomorphism while fixing a closed region on
which it is already smooth in an open neighborhood. Both bundles, their
atlases and the entire fixed isomorphism are retained. The path consists of
continuous isomorphisms, not a smooth cylinder with a nonsmooth initial slice.

This is the relative fine-approximation refinement of the smooth classification
statement in SG Appendix A, Remark A.1, pp.372--373. The exterior application in
SG III.13.3, pp.245--246, must keep a neighborhood of the fixed region. This
precise general relative formulation is a project supplement. The base is
a second-countable Hausdorff smooth manifold.
Neither compactness nor a uniform global inverse bound is assumed.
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

include hM hT hSC hE hF

omit hM hT hSC hE hF in
/-- The real part of the smooth Hermitian pairing on the diagonal is continuous. -/
theorem continuous_pairing_self_real (h : SmoothHermitianMetric (n := n) (r := r) E) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    Continuous (fun z : TotalSpace Unit E ↦ (h.pairing z.proj z.snd z.snd).re) := by
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  have hb : Continuous (fun z : TotalSpace Unit E ↦ z.proj) :=
    continuous_model_proj (EuclideanSpace ℂ (Fin r)) E
  apply continuous_iff_continuousAt.mpr
  intro z
  let e := trivializationAt (EuclideanSpace ℂ (Fin r)) E z.proj
  let U : Set (TotalSpace Unit E) := {w | w.proj ∈ e.baseSet}
  have hU : IsOpen U := e.open_baseSet.preimage hb
  have hz : z ∈ U := mem_baseSet_trivializationAt _ _ _
  have hc : ContinuousOn
      (fun w : TotalSpace Unit E ↦ (e ⟨w.proj, w.snd⟩).2) U := by
    exact (e.continuousOn.comp
      (continuous_unitTotalEquiv (EuclideanSpace ℂ (Fin r)) E).continuousOn
      (fun w hw ↦ e.mem_source.mpr hw)).snd
  have hg (i j : Fin r) : ContinuousOn
      (fun w : TotalSpace Unit E ↦ h.gramMatrix e w.proj i j) U :=
    (h.contMDiffOn_gram e i j).continuousOn.comp hb.continuousOn (fun _ hw ↦ hw)
  have hsum : ContinuousOn (fun w : TotalSpace Unit E ↦
      (∑ i : Fin r, ∑ j : Fin r,
        starRingEnd ℂ ((e ⟨w.proj, w.snd⟩).2 i) * h.gramMatrix e w.proj i j *
          (e ⟨w.proj, w.snd⟩).2 j).re) U := by
    apply Complex.continuous_re.comp_continuousOn
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (((Complex.continuous_conj.comp_continuousOn
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin r ↦ ℂ) i).continuous.comp_continuousOn hc)).mul
        (hg i j)).mul
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin r ↦ ℂ) j).continuous.comp_continuousOn hc))
  apply (hsum.congr ?_).continuousAt (hU.mem_nhds hz)
  intro w hw
  exact congrArg Complex.re (h.pairing_eq_gramMatrix e w.proj hw w.snd w.snd)

omit hE hF in
omit [FiberBundle (EuclideanSpace ℂ (Fin q)) F] [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F] in
/-- A bundle isomorphism has a positive continuous lower bound between fiber seminorms. -/
theorem exists_continuous_isomorphism_margin
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      Iso E F)
    (H : ∀ x, Seminorm ℂ (E x)) (K : ∀ x, Seminorm ℂ (F x))
    (hHc : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      Continuous (fun z : TotalSpace Unit E ↦ H z.proj z.snd))
    (hKc : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      Continuous (fun z : TotalSpace Unit F ↦ K z.proj z.snd))
    (hHpos' : ∀ x (v : E x), v ≠ 0 → 0 < H x v)
    (hKpos' : ∀ x (v : F x), v ≠ 0 → 0 < K x v) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    ∃ d : M → ℝ, (∀ x, 0 < d x) ∧ Continuous d ∧
      ∀ x (v : E x), d x * H x v ≤ K x (a.linearEquiv x v) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  -- A compact model sphere gives a positive local lower bound, including empty spheres.
  let e (x : M) := trivializationAt (EuclideanSpace ℂ (Fin r)) E x
  have hlocal (x : M) : ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set M,
      IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ v : E y,
        δ * H y v ≤ K y (a.linearEquiv y v) := by
    let O : Set M := (e x).baseSet
    have hW : IsOpen O := (e x).open_baseSet
    have hx : x ∈ O := mem_baseSet_trivializationAt _ _ _
    let x₀ : O := ⟨x, hx⟩
    let T := O × EuclideanSpace ℂ (Fin r)
    let v (p : T) : E p.1.val := (e x).symmL ℂ p.1.val p.2
    have hv : Continuous (fun p : T ↦ (⟨p.1.val, v p⟩ : TotalSpace Unit E)) := by
      apply (continuous_modelTotal_iff (EuclideanSpace ℂ (Fin r)) E _).mpr
      have hc := (e x).continuousOn_symm.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun p : T ↦ ⟨p.1.property, Set.mem_univ _⟩)
      apply hc.congr
      intro p
      change (⟨p.1.val, (e x).symm p.1.val p.2⟩ :
        TotalSpace (EuclideanSpace ℂ (Fin r)) E) = ⟨p.1.val, v p⟩
      exact congrArg (fun w : E p.1.val ↦
        (⟨p.1.val, w⟩ : TotalSpace (EuclideanSpace ℂ (Fin r)) E))
        ((e x).symmL_apply p.1.property p.2).symm
    have hH₀ : Continuous (fun u : EuclideanSpace ℂ (Fin r) ↦ H x (v (x₀, u))) :=
      (hHc.comp hv).comp (continuous_const (y := x₀) |>.prodMk continuous_id)
    have hK₀ : Continuous (fun u : EuclideanSpace ℂ (Fin r) ↦
        K x (a.linearEquiv x (v (x₀, u)))) :=
      (hKc.comp (a.continuous_total.comp hv)).comp
        ((continuous_const (y := x₀)).prodMk continuous_id)
    have hvpos (u : EuclideanSpace ℂ (Fin r))
        (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin r)) 1) : v (x₀, u) ≠ 0 := by
      have hu₀ : u ≠ 0 := by
        intro hz
        simp [hz] at hu
      intro hz
      apply hu₀
      have he := (e x).continuousLinearMapAt_symmL (R := ℂ) hx u
      rw [show (e x).symmL ℂ x u = 0 from hz, map_zero] at he
      exact he.symm
    have hHpos (u : EuclideanSpace ℂ (Fin r))
        (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin r)) 1) :
        0 < H x (v (x₀, u)) := by
      exact hHpos' _ _ (hvpos u hu)
    have hKpos (u : EuclideanSpace ℂ (Fin r))
        (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin r)) 1) :
        0 < K x (a.linearEquiv x (v (x₀, u))) := by
      apply hKpos'
      simpa only [map_zero] using (a.linearEquiv x).injective.ne_iff.mpr (hvpos u hu)
    obtain ⟨c, hc, hcBound⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin r)) 1).exists_forall_le'
        (hK₀.continuousOn.div hH₀.continuousOn (fun u hu ↦ (hHpos u hu).ne'))
        (fun u hu ↦ div_pos (hKpos u hu) (hHpos u hu))
    let δ := c / 2
    have hδ : 0 < δ := half_pos hc
    let d (p : T) : ℝ := K p.1.val (a.linearEquiv p.1.val (v p)) - δ * H p.1.val (v p)
    have hd : Continuous d := (hKc.comp (a.continuous_total.comp hv)).sub
      (continuous_const.mul (hHc.comp hv))
    have hpos (u : EuclideanSpace ℂ (Fin r))
        (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin r)) 1) : 0 < d (x₀, u) := by
      have hb := (le_div_iff₀ (hHpos u hu)).mp (hcBound u hu)
      have hp := hHpos u hu
      change 0 < K x (a.linearEquiv x (v (x₀, u))) - δ * H x (v (x₀, u))
      dsimp only [δ]
      nlinarith
    have hevent : ∀ᶠ y : O in 𝓝 x₀,
        ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin r)) 1, 0 < d (y, u) :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin r)) 1).eventually_forall_of_forall_eventually
          (fun u hu ↦ (hd.continuousAt (x := (x₀, u))).eventually
            (Ioi_mem_nhds (hpos u hu)))
    obtain ⟨V, hsub, hV, hxV⟩ := mem_nhds_iff.mp hevent
    have hVo : IsOpen ((Subtype.val : O → M) '' V) := hW.isOpenMap_subtype_val _ hV
    refine ⟨δ, hδ, Subtype.val '' V, hVo, ⟨x₀, hxV, rfl⟩, ?_⟩
    rintro y ⟨y', hy', rfl⟩ w
    by_cases hw : w = 0
    · simp [hw]
    let u := (e x) ⟨y'.val, w⟩ |>.2
    have hu : u ≠ 0 := by
      intro hz
      apply hw
      have he := (e x).symmL_continuousLinearMapAt (R := ℂ) y'.property w
      rw [(e x).continuousLinearMapAt_apply_of_mem ℂ y'.property] at he
      change (e x).symmL ℂ y'.val u = w at he
      rw [hz, map_zero] at he
      exact he.symm
    let u₀ := (‖u‖⁻¹ : ℂ) • u
    have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin r)) 1 := by
      simpa [u₀, mem_sphere_zero_iff_norm] using norm_smul_inv_norm (𝕜 := ℂ) hu
    have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hrecover : (‖u‖ : ℂ) • v (y', u₀) = w := by
      dsimp only [v, u₀]
      rw [map_smul, smul_smul]
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu_norm.ne'), one_smul]
      dsimp only [u]
      rw [← (e x).continuousLinearMapAt_apply_of_mem ℂ y'.property]
      exact (e x).symmL_continuousLinearMapAt (R := ℂ) y'.property w
    have hbound := le_of_lt (sub_pos.mp (hsub hy' u₀ hu₀))
    conv_lhs => rw [← hrecover]
    conv_rhs => rw [← hrecover]
    simp only [map_smul, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hu_norm.le]
    nlinarith [mul_le_mul_of_nonneg_left hbound hu_norm.le]
  choose δ hδ O hOopen hxO hObound using hlocal
  have hcover : Set.univ ⊆ ⋃ x, O x := fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxO x⟩
  -- Locally finite convex averaging gives a positive continuous pointwise margin.
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) isClosed_univ O hOopen hcover
  let d (x : M) : ℝ := ∑ᶠ j : M, ρ j x * δ j
  have hdsum (x : M) : d x = ∑ j ∈ ρ.finsupport x, ρ j x * δ j := by
    exact (ρ.sum_finsupport_smul_eq_finsum x (fun j _ ↦ δ j)).symm
  have hdc : Continuous d := by
    exact (ρ.contMDiff_finsum_smul (n := (⊤ : ℕ∞)) (fun j _ _ ↦ contMDiffAt_const)).continuous
  have hd (x : M) : 0 < d x := by
    rw [hdsum]
    obtain ⟨j, hj⟩ := ρ.exists_pos_of_mem (Set.mem_univ x)
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (ρ.nonneg j x) (hδ j).le
    · exact ⟨j, (ρ.mem_finsupport x).mpr hj.ne', mul_pos hj (hδ j)⟩
  have hmargin (x : M) (v : E x) : d x * H x v ≤ K x (a.linearEquiv x v) := by
    rw [hdsum, Finset.sum_mul]
    calc
      (∑ j ∈ ρ.finsupport x, ρ j x * δ j * H x v) ≤
          ∑ j ∈ ρ.finsupport x, ρ j x * K x (a.linearEquiv x v) := by
        apply Finset.sum_le_sum
        intro j hj
        have hnz : ρ j x ≠ 0 := (ρ.mem_finsupport x).mp hj
        have hxU := hρ j (subset_tsupport (ρ j) hnz)
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (hObound j x hxU v) (ρ.nonneg j x)
      _ = K x (a.linearEquiv x v) := by
        rw [← Finset.sum_mul, ρ.sum_finsupport x (Set.mem_univ x), one_mul]
  exact ⟨d, hd, hdc, hmargin⟩

private theorem exists_smooth_fine_approximation
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      Iso E F)
    (h : SmoothHermitianMetric (n := n) (r := r) E)
    (k : SmoothHermitianMetric (n := n) (r := q) F) (ε : C(M, ℝ)) (hε : ∀ x, 0 < ε x) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    ∃ c : Hom E F, IsSmoothBundleMap (n := n) (r := r) (q := q) c.linearMap ∧
      ∀ (x : M) (v : E x),
        (k.pairing x (c.linearMap x v - a.toHom.linearMap x v)
          (c.linearMap x v - a.toHom.linearMap x v)).re ≤
            (ε x) ^ 2 * (h.pairing x v v).re := by
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : MulAction PUnit.{1} M :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  let : ContinuousSMul PUnit.{1} M := ⟨continuous_snd⟩
  let : ContMDiffSMul 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ PUnit.{1} M :=
    ⟨contMDiff_snd⟩
  let σE : EquivariantStructure PUnit.{1} E :=
    { linearMap _ x := LinearMap.id
      one_map _ _ := rfl
      mul_map _ _ _ _ := rfl
      continuous_action := continuous_snd }
  let σF : EquivariantStructure PUnit.{1} F :=
    { linearMap _ x := LinearMap.id
      one_map _ _ := rfl
      mul_map _ _ _ _ := rfl
      continuous_action := continuous_snd }
  have hσE : σE.IsSmooth (n := n) (r := r) 𝓘(ℝ, PUnit.{1}) := by
    intro e f he hf j
    let := he
    let := hf
    have hc := ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin r))
      (EuclideanSpace.single j (1 : ℂ))).restrictScalars ℝ).contMDiff.comp_contMDiffOn
        (IsSmoothComplexBundle.contMDiffOn_coordChange (n := n) (E := E) e f)
    apply (hc.comp contMDiff_snd.contMDiffOn (fun p hp ↦ hp)).congr
    intro p hp
    change (f ⟨p.2, e.symmL ℂ p.2 (EuclideanSpace.single j 1)⟩).2 =
      (e.coordChangeL ℂ f p.2) (EuclideanSpace.single j 1)
    rw [e.coordChangeL_apply (R := ℂ) f hp, e.symmL_apply hp.1]
  have hσF : σF.IsSmooth (n := n) (r := q) 𝓘(ℝ, PUnit.{1}) := by
    intro e f he hf j
    let := he
    let := hf
    have hc := ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin q))
      (EuclideanSpace.single j (1 : ℂ))).restrictScalars ℝ).contMDiff.comp_contMDiffOn
        (IsSmoothComplexBundle.contMDiffOn_coordChange (n := n) (E := F) e f)
    apply (hc.comp contMDiff_snd.contMDiffOn (fun p hp ↦ hp)).congr
    intro p hp
    change (f ⟨p.2, e.symmL ℂ p.2 (EuclideanSpace.single j 1)⟩).2 =
      (e.coordChangeL ℂ f p.2) (EuclideanSpace.single j 1)
    rw [e.coordChangeL_apply (R := ℂ) f hp, e.symmL_apply hp.1]
  obtain ⟨b, hb, _, herr⟩ := a.toHom.exists_equivariant_smooth_fine_approximation
    𝓘(ℝ, PUnit.{1}) σE σF hσE hσF (fun _ _ _ ↦ rfl) h k ε hε
  exact ⟨b, hb, herr⟩

omit hM hT hSC hE hF in
/-- A perturbation within half the lower bound keeps every affine slice invertible. -/
theorem affine_isomorphism_bijective {E₀ F₀ : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [FiniteDimensional ℂ E₀] [AddCommGroup F₀] [Module ℂ F₀]
    (a : E₀ ≃ₗ[ℂ] F₀) (b : E₀ →ₗ[ℂ] F₀) (H : Seminorm ℂ E₀) (K : Seminorm ℂ F₀)
    (hHpos : ∀ v, v ≠ 0 → 0 < H v) {d : ℝ} (hd : 0 < d)
    (hmargin : ∀ v, d * H v ≤ K (a v))
    (herror : ∀ v, K (b v - a v) ≤ d / 2 * H v) (t : I) :
    Function.Bijective (a.toLinearMap + (((t : ℝ) : ℂ) • (b - a.toLinearMap))) := by
  let L := a.toLinearMap + (((t : ℝ) : ℂ) • (b - a.toLinearMap))
  have hLinj : Function.Injective (L) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hv₀
    have hHpos : 0 < H v := by
      exact hHpos v hv₀
    have hav : a v = -(((t : ℝ) : ℂ) •
        (b v - a v)) := by
      change a v + (((t : ℝ) : ℂ) •
        (b v - a v)) = 0 at hv
      exact eq_neg_of_add_eq_zero_left hv
    have hupper : K (a v) ≤ d / 2 * H v := by
      calc
        K (a v) = (t : ℝ) *
            K (b v - a v) := by
          conv_lhs => rw [hav]
          rw [map_neg_eq_map, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg t.property.1]
        _ ≤ K (b v - a v) :=
          mul_le_of_le_one_left (apply_nonneg (K) _) t.property.2
        _ ≤ d / 2 * H v := herror v
    have hlower := hmargin v
    nlinarith
  refine ⟨hLinj, ?_⟩
  let A : E₀ →ₗ[ℂ] E₀ := (a).symm.toLinearMap.comp (L)
  have hAinj : Function.Injective A := (a).symm.injective.comp (hLinj)
  have hAsurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hAinj
  intro w
  obtain ⟨v, hv⟩ := hAsurj ((a).symm w)
  refine ⟨v, (a).symm.injective hv⟩

omit hM hT hSC hE hF in
omit [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E] in
/-- Affine interpolation of continuous bundle maps is jointly continuous. -/
theorem continuous_affine_total
    (a b : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      Hom E F) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    let p : I × M → M := Prod.snd
    Continuous (fun z : TotalSpace Unit (p *ᵖ E) ↦
      (⟨z.proj.2, a.linearMap z.proj.2 z.snd + ((z.proj.1 : ℝ) : ℂ) •
        (b.linearMap z.proj.2 z.snd - a.linearMap z.proj.2 z.snd)⟩ : TotalSpace Unit F)) := by
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let p : I × M → M := Prod.snd
  apply (continuous_modelTotal_iff (EuclideanSpace ℂ (Fin q)) F _).mpr
  apply continuous_iff_continuousAt.mpr
  intro z
  let f := trivializationAt (EuclideanSpace ℂ (Fin q)) F z.proj.2
  have hz : z.proj.2 ∈ f.baseSet := mem_baseSet_trivializationAt _ _ _
  have hbase : Continuous (fun w : TotalSpace Unit (p *ᵖ E) ↦ w.proj.2) :=
    (Pullback.continuous_proj Unit E p).snd
  apply f.continuousAt_of_comp_left hbase.continuousAt hz
  have hac := ((continuous_unitTotalEquiv (EuclideanSpace ℂ (Fin q)) F).comp
    (a.continuous_total.comp (Pullback.continuous_lift Unit E p))).continuousAt (x := z)
  have hbc := ((continuous_unitTotalEquiv (EuclideanSpace ℂ (Fin q)) F).comp
    (b.continuous_total.comp (Pullback.continuous_lift Unit E p))).continuousAt (x := z)
  have hca := ((f.continuousAt (f.mem_source.mpr hz)).comp hac).snd
  have hcb := ((f.continuousAt (f.mem_source.mpr hz)).comp hbc).snd
  have htime : Continuous (fun w : TotalSpace Unit (p *ᵖ E) ↦ ((w.proj.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp (Pullback.continuous_proj Unit E p).fst)
  have hcoord := hca.add (htime.continuousAt.smul (hcb.sub hca))
  apply (hbase.continuousAt.prodMk hcoord).congr_of_eventuallyEq
  filter_upwards [(f.open_baseSet.preimage hbase).mem_nhds hz] with w hw
  refine Prod.ext (f.proj_toFun _ (f.mem_source.mpr hw)) ?_
  change (f ⟨w.proj.2, a.linearMap w.proj.2 w.snd + ((w.proj.1 : ℝ) : ℂ) •
      (b.linearMap w.proj.2 w.snd - a.linearMap w.proj.2 w.snd)⟩).2 =
    (f ⟨w.proj.2, a.linearMap w.proj.2 w.snd⟩).2 + ((w.proj.1 : ℝ) : ℂ) •
      ((f ⟨w.proj.2, b.linearMap w.proj.2 w.snd⟩).2 -
        (f ⟨w.proj.2, a.linearMap w.proj.2 w.snd⟩).2)
  simp only [← f.continuousLinearMapAt_apply_of_mem ℂ hw]
  rw [map_add, map_smul, map_sub]

omit hM hT hSC hE hF in
private theorem seminorm_affine_distance_le {W : Type*} [AddCommGroup W] [Module ℂ W]
    (K : Seminorm ℂ W) (a c : W) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    K ((t : ℂ) • a + (((1 - t : ℝ) : ℂ) • c) - a) ≤ K (c - a) := by
  have heq : (t : ℂ) • a + (((1 - t : ℝ) : ℂ) • c) - a =
      (((1 - t : ℝ) : ℂ) • (c - a)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, smul_sub, sub_smul,
      sub_smul, one_smul, one_smul]
    abel
  rw [heq, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2)]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (sub_le_self 1 ht.1) (apply_nonneg K (c - a))

-- Human-verified.
-- - Bundle pullback over paracompact sources and relative smoothing. The review covers the theorem
--   statement and its documented mathematical correspondence.
/-- Smooth a continuous bundle isomorphism through isomorphisms fixed on a closed region.
Smoothness of the initial map is required on an open neighborhood of that region. -/
theorem Iso.exists_smooth_homotopy_relative
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      Iso E F)
    (A : Set M) (hA : IsClosed A) (U : Opens M) (hAU : A ⊆ (U : Set M))
    (ha : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      IsSmoothBundleMap (n := n) (r := r) (q := q) (M := U)
      (E := (ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ E)
      (F := (ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ F)
      (fun x ↦ (a.linearEquiv x.val).toLinearMap)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    ∃ b : Iso E F, IsSmoothBundleMap (n := n) (r := r) (q := q) b.toHom.linearMap ∧
      ∃ H : IsoHomotopy a b, ∀ (t : unitInterval) (x : M), x ∈ A →
        ∀ v : E x, H.iso.linearEquiv (t, x) v = a.linearEquiv x v := by
  /- Stage 1: choose auxiliary smooth Hermitian metrics and a positive
  continuous error tolerance smaller than the least singular value of a at
  each positive-rank fiber. Local finite matrix inverses and a locally finite
  partition give such a tolerance on this paracompact base. These metrics
  need not be the given fiber norms; no continuity of those norms in x is used.
  Zero-rank fibers and the empty base require no minimum over a unit sphere.
  Stage 2: approximate the continuous section a of the original smooth Hom
  bundle by a smooth section c within that fine tolerance. Choose a smooth
  cutoff equal to one on a neighborhood of A and with support contained in U.
  Blend a with c using this cutoff. On its support a is already smooth by ha;
  outside U the blend is c. The resulting smooth map b agrees with a near A
  and stays within the same pointwise tolerance everywhere.
  Stage 3: every affine interpolation (1-t)a+t b is invertible in the original
  fibers. The continuous finite-rank bundle-map inverse is supplied by
  Hom.toIso for the same affine cylinder and its time-one endpoint.
  Package these exact maps as b and IsoHomotopy a b. Since b=a on A, every time slice fixes
  the specified a there, rather than merely staying in its homotopy class.
  For exterior data smooth only on K-complement, first choose a compact L
  with K contained in its interior and apply this result to A=M\interior L.
  Keeping K itself requires the stated extra smooth neighborhood condition. -/
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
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
  let ε : C(M, ℝ) := ⟨fun x ↦ d x / 2, hdc.div_const 2⟩
  obtain ⟨c, hcsmooth, hcclose⟩ := exists_smooth_fine_approximation a h k ε
    (fun x ↦ half_pos (hd x))
  -- Separate A from the complement of U before choosing a smooth cutoff.
  obtain ⟨V, hVopen, hAV, hVU⟩ := normal_exists_closure_subset hA U.isOpen hAU
  obtain ⟨Oχ, hOχopen, hVOχ, hOχU⟩ :=
    normal_exists_closure_subset isClosed_closure U.isOpen hVU
  obtain ⟨χ, hχsmooth, hχrange, hχsupport, hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (n := (⊤ : ℕ∞)) hOχopen isClosed_closure hVOχ
  have hχU : tsupport χ ⊆ (U : Set M) := by
    simpa only [tsupport, hχsupport] using hOχU
  have hχA (x : M) (hx : x ∈ A) : χ x = 1 :=
    (hχone x).mp (subset_closure (hAV hx))
  have hχbounds (x : M) : 0 ≤ χ x ∧ χ x ≤ 1 := hχrange (Set.mem_range_self x)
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
  -- Multiplication by the cutoff contracts the original fine error tolerance.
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
    exact (seminorm_affine_distance_le (K x) (a.linearEquiv x v) (c.linearMap x v) (χ x)
      (hχbounds x)).trans hcerror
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
  refine ⟨B, hBsmooth, Hpath, ?_⟩
  intro t x hx v
  have hfixed : b.linearMap x v = a.linearEquiv x v := by
    simp [b, Bmap, hχA x hx, Iso.toHom]
  change L t x v = a.linearEquiv x v
  change a.linearEquiv x v + ((t : ℝ) : ℂ) •
    (b.linearMap x v - a.linearEquiv x v) = a.linearEquiv x v
  rw [hfixed, sub_self, smul_zero, add_zero]

end AtiyahSinger.ComplexBundle
