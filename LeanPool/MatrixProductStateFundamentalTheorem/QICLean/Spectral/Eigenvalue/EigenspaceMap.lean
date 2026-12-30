/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.TypeStar

/-!
# Images of eigenspaces

An endomorphism acts on its `μ`-eigenspace as multiplication by `μ`.  When
`μ ≠ 0` that action is invertible, so the eigenspace is mapped *onto* itself
and not merely into itself.

## Main results

* `Module.End.map_eigenspace_of_ne_zero`: `f (ker (f - μ)) = ker (f - μ)` for
  `μ ≠ 0`.
* `Module.End.pow_apply_of_mem_eigenspace`: every power of an endomorphism acts
  on a `μ`-eigenvector as multiplication by `μ` to the same power.
* `Module.End.exists_eigenvector_mem_ker_of_commute`: a nonzero invariant
  kernel of a commuting endomorphism contains an eigenvector.

Moved from TNLean, `TNLean/MPS/CanonicalForm/Periodic/Overlap/FixedLineLimitSimplicity.lean` at
commit `021ba0bd19` (Apache-2.0).
-/

@[expose] public section

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- On the `μ`-eigenspace, the `n`-th power of an endomorphism acts as
multiplication by `μ ^ n`. This statement includes the zero vector. -/
theorem pow_apply_of_mem_eigenspace {f : Module.End K V} {μ : K} {x : V}
    (hx : x ∈ f.eigenspace μ) (n : ℕ) : (f ^ n) x = μ ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']
      change f ((f ^ n) x) = _
      rw [ih, map_smul, Module.End.mem_eigenspace_iff.mp hx, smul_smul, pow_succ]

/-- An eigenspace for a **nonzero** eigenvalue is mapped *onto* itself: on the
`μ`-eigenspace the endomorphism acts as multiplication by `μ`, which is
invertible when `μ ≠ 0`. -/
theorem map_eigenspace_of_ne_zero (f : Module.End K V) {μ : K} (hμ : μ ≠ 0) :
    Submodule.map f (f.eigenspace μ) = f.eigenspace μ := by
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [Module.End.mem_eigenspace_iff.mp hx]
    exact (f.eigenspace μ).smul_mem μ hx
  · refine ⟨μ⁻¹ • y, (f.eigenspace μ).smul_mem _ hy, ?_⟩
    rw [map_smul, Module.End.mem_eigenspace_iff.mp hy, smul_smul, inv_mul_cancel₀ hμ,
      one_smul]

/-- Let `f` and `q` be commuting endomorphisms of a finite-dimensional vector
space over an algebraically closed field.  If `ker q` is nonzero, then it
contains a nonzero eigenvector of `f`.

This is the invariant-subspace form of eigenvalue existence: commutation makes
`ker q` invariant under `f`, and the restriction of `f` to this kernel has an
eigenvalue. -/
theorem exists_eigenvector_mem_ker_of_commute
    [IsAlgClosed K] [FiniteDimensional K V]
    (f q : Module.End K V) (hcomm : Commute f q)
    {x : V} (hx_ne : x ≠ 0) (hx_ker : q x = 0) :
    ∃ μ : K, ∃ y : V, y ≠ 0 ∧ q y = 0 ∧ f y = μ • y := by
  let W : Submodule K V := LinearMap.ker q
  have hW_ne : W ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨x, hx_ker, hx_ne⟩
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
  have hmaps : Set.MapsTo f W W := by
    intro y hy
    change q (f y) = 0
    calc
      q (f y) = f (q y) := by
        simpa only [Module.End.mul_eq_comp, LinearMap.comp_apply] using
          (DFunLike.congr_fun hcomm.eq y).symm
      _ = 0 := by rw [hy, map_zero]
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (f.restrict hmaps)
  obtain ⟨y, hy_eig, hy_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hy_eig
  refine ⟨μ, y, ?_, y.property, ?_⟩
  · intro hy_zero
    exact hy_ne (Subtype.ext hy_zero)
  · exact congrArg Subtype.val hy_eig

end Module.End

section

open Filter Topology Module

private theorem norm_prod_sub_ge
    (z : ℂ) (q : ℝ) (hq : q ≤ ‖z‖) (s : Multiset ℂ)
    (hs : ∀ w ∈ s, ‖w‖ ≤ q) :
    (‖z‖ - q) ^ s.card ≤ ‖(s.map (fun w => z - w)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons w s ih =>
    have hw : ‖z‖ - q ≤ ‖z - w‖ := by
      have h := norm_sub_norm_le z w
      have hw := hs w (Multiset.mem_cons_self w s)
      linarith
    have hrest : ∀ u ∈ s, ‖u‖ ≤ q := fun u hu =>
      hs u (Multiset.mem_cons_of_mem hu)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
    rw [pow_succ']
    exact mul_le_mul hw (ih hrest) (pow_nonneg (sub_nonneg.mpr hq) _) (norm_nonneg _)

/-- A spectral bound separates the determinant from zero outside the closed disc. -/
private theorem Matrix.norm_det_scalar_sub_ge_of_spectrum_norm_le
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (z : ℂ) (q : ℝ) (hq : q ≤ ‖z‖)
    (hspec : ∀ w ∈ spectrum ℂ M, ‖w‖ ≤ q) :
    (‖z‖ - q) ^ Fintype.card n ≤ ‖(Matrix.scalar n z - M).det‖ := by
  have hsplits := IsAlgClosed.splits M.charpoly
  have hprod := hsplits.eval_eq_prod_roots_of_monic M.charpoly_monic z
  have hcard : M.charpoly.roots.card = Fintype.card n := by
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  have hbound := norm_prod_sub_ge z q hq M.charpoly.roots (fun w hw =>
    hspec w (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hw)))
  rw [hcard, ← hprod, Matrix.eval_charpoly] at hbound
  exact hbound

/-- Coordinates of operators on a fixed invariant quotient commute with limits.
No continuously chosen quotient basis is needed: the basis is fixed. -/
theorem Submodule.tendsto_toMatrix_mapQ_of_tendsto
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (p : Submodule ℂ V) (b : Basis ι ℂ (V ⧸ p))
    (f : ℕ → V →L[ℂ] V) (f₀ : V →L[ℂ] V)
    (hf : Tendsto f atTop (𝓝 f₀))
    (hp : ∀ n, p ≤ p.comap (f n : V →ₗ[ℂ] V))
    (hp₀ : p ≤ p.comap (f₀ : V →ₗ[ℂ] V)) :
    Tendsto (fun n => LinearMap.toMatrix b b (p.mapQ p (f n : V →ₗ[ℂ] V) (hp n)))
      atTop (𝓝 (LinearMap.toMatrix b b (p.mapQ p (f₀ : V →ₗ[ℂ] V) hp₀))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨x, hx⟩ := p.mkQ_surjective (b j)
  have hEval : Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)) :=
    (ContinuousLinearMap.apply ℂ V x).continuous.continuousAt.tendsto.comp hf
  have hCoord : Continuous (fun y : V => b.repr (p.mkQ y) i) :=
    ((b.coord i).comp p.mkQ).continuous_of_finiteDimensional
  convert hCoord.continuousAt.tendsto.comp hEval using 1 <;>
    simp only [LinearMap.toMatrix_apply, ← hx, Submodule.mkQ_apply,
      Submodule.mapQ_apply, Function.comp_def, ContinuousLinearMap.coe_coe]

/-- If one is an algebraically simple eigenvalue of `f`, then the line spanned by a nonzero
fixed vector is the whole generalized eigenspace at one. -/
theorem LinearMap.span_singleton_eq_maxGenEigenspace_one_of_simple
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) (v : V) (hv : v ≠ 0) (hfv : f v = v)
    (hSimple : f.charpoly.rootMultiplicity 1 = 1) :
    Submodule.span ℂ {v} = Module.End.maxGenEigenspace f 1 := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact (Submodule.span_singleton_le_iff_mem ..).mpr
      (Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using hfv)))
  · rw [finrank_span_singleton hv,
      LinearMap.finrank_maxGenEigenspace_eq, hSimple]

/-- Quotienting by the line of a nonzero fixed vector removes an algebraically simple eigenvalue
one and creates no new eigenvalue. -/
theorem LinearMap.spectrum_mapQ_span_singleton_subset_of_simple
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) (v : V) (hv : v ≠ 0) (hfv : f v = v)
    (hSimple : f.charpoly.rootMultiplicity 1 = 1)
    (hp : Submodule.span ℂ {v} ≤ (Submodule.span ℂ {v}).comap f) :
    spectrum ℂ ((Submodule.span ℂ {v}).mapQ (Submodule.span ℂ {v}) f hp) ⊆
      spectrum ℂ f \ {1} := by
  let p : Submodule ℂ V := Submodule.span ℂ {v}
  intro z hz
  obtain ⟨u, hu⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  obtain ⟨x, rfl⟩ := p.mkQ_surjective u
  have hrel : p.mkQ (f x - z • x) = 0 := by
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr (by
      simpa only [Submodule.mkQ_apply, Submodule.mapQ_apply] using hu.apply_eq_smul)
  have hmem : f x - z • x ∈ p := by
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hrel
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hz1 : z ≠ 1 := by
    rintro rfl
    simp only [one_smul] at hc
    have hxGen : x ∈ Module.End.maxGenEigenspace f 1 :=
      (Module.End.mem_maxGenEigenspace f 1 x).mpr ⟨2, by
        simp only [pow_two, mul_apply_eq_comp, LinearMap.sub_apply,
          one_apply_eq_self, one_smul, ← hc,
          map_smul, hfv, sub_self, smul_zero]⟩
    exact hu.2 ((Submodule.Quotient.mk_eq_zero p).mpr
      ((LinearMap.span_singleton_eq_maxGenEigenspace_one_of_simple f v hv hfv hSimple).ge hxGen))
  have hcoef : c + c / (z - 1) = z * (c / (z - 1)) := by
    field_simp [sub_ne_zero.mpr hz1]
    ring
  have hfCorr : f (x + (c / (z - 1)) • v) = z • (x + (c / (z - 1)) • v) := by
    simp only [map_add, map_smul, hfv, smul_add, smul_smul]
    rw [sub_eq_iff_eq_add.mp hc.symm, add_comm (c • v) (z • x), add_assoc,
      ← add_smul, hcoef]
  have hvQ : p.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero p).mpr
    (Submodule.mem_span_singleton_self v)
  have hCorr : x + (c / (z - 1)) • v ≠ 0 := fun hzero => hu.2 (by
    simpa only [map_add, map_smul, hvQ, smul_zero, add_zero, map_zero] using
      congrArg p.mkQ hzero)
  exact ⟨Module.End.hasEigenvalue_iff_mem_spectrum.mp
    (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hfCorr, hCorr⟩),
    by simpa only [Set.mem_singleton_iff] using hz1⟩

/-- The line of a fixed vector is invariant. -/
theorem LinearMap.span_singleton_le_comap_of_apply_eq_self
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] V) (v : V) (hfv : f v = v) :
    Submodule.span ℂ {v} ≤ (Submodule.span ℂ {v}).comap f := by
  rw [Submodule.span_singleton_le_iff_mem]
  change f v ∈ Submodule.span ℂ {v}
  rw [hfv]
  exact Submodule.mem_span_singleton_self v

/-- A uniform closed-disc spectral bound survives matrix limits. -/
private theorem Matrix.spectrum_norm_le_of_tendsto_of_uniform_bound
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : ℕ → Matrix n n ℂ) (M₀ : Matrix n n ℂ)
    (hM : Tendsto M atTop (𝓝 M₀)) (q : ℝ)
    (hspec : ∀ j z, z ∈ spectrum ℂ (M j) → ‖z‖ ≤ q) :
    ∀ z ∈ spectrum ℂ M₀, ‖z‖ ≤ q := by
  intro z hz
  by_contra hbound
  have hq : q < ‖z‖ := lt_of_not_ge hbound
  have hdet : Tendsto (fun j => ‖(Matrix.scalar n z - M j).det‖)
      atTop (𝓝 ‖(Matrix.scalar n z - M₀).det‖) :=
    ((continuous_const.sub continuous_id).matrix_det.norm).continuousAt.tendsto.comp hM
  have hLower : (‖z‖ - q) ^ Fintype.card n ≤ ‖(Matrix.scalar n z - M₀).det‖ :=
    ge_of_tendsto hdet (Eventually.of_forall fun j =>
      Matrix.norm_det_scalar_sub_ge_of_spectrum_norm_le (M j) z q hq.le (hspec j))
  have hUnit : IsUnit (Matrix.scalar n z - M₀) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (norm_pos_iff.mp (lt_of_lt_of_le (pow_pos (sub_pos.mpr hq) _) hLower)))
  exact (spectrum.mem_iff.mp hz) (by
    simpa only [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def,
      Algebra.algebraMap_self_apply] using hUnit)

/-- A vector fixed along a convergent sequence of operators is fixed by the limit. -/
private theorem ContinuousLinearMap.apply_eq_self_of_tendsto
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : ℕ → V →L[ℂ] V) (f₀ : V →L[ℂ] V) (hf : Tendsto f atTop (𝓝 f₀)) (v : V)
    (hFix : ∀ n, f n v = v) : f₀ v = v := by
  have hEval : Tendsto (fun n => f n v) atTop (𝓝 (f₀ v)) :=
    (ContinuousLinearMap.apply ℂ V v).continuous.continuousAt.tendsto.comp hf
  exact tendsto_nhds_unique (by simpa only [hFix] using hEval) tendsto_const_nhds

/-- On the quotient by a common fixed line, a uniform bound on the nontrivial eigenvalues
of the sequence bounds the whole spectrum of the limiting quotient operator. -/
private theorem ContinuousLinearMap.spectrum_limit_mapQ_norm_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (f : ℕ → V →L[ℂ] V) (f₀ : V →L[ℂ] V)
    (hf : Tendsto f atTop (𝓝 f₀)) (v : V) (hv : v ≠ 0)
    (hFix : ∀ n, f n v = v) (hFix₀ : f₀ v = v)
    (hSimple : ∀ n, (f n : V →ₗ[ℂ] V).charpoly.rootMultiplicity 1 = 1)
    (q : ℝ)
    (hBound : ∀ n z, z ∈ spectrum ℂ (f n : V →ₗ[ℂ] V) → z ≠ 1 → ‖z‖ ≤ q) :
    ∀ z ∈ spectrum ℂ ((Submodule.span ℂ {v}).mapQ (Submodule.span ℂ {v})
      (f₀ : V →ₗ[ℂ] V) (LinearMap.span_singleton_le_comap_of_apply_eq_self _ v hFix₀)),
      ‖z‖ ≤ q := by
  classical
  let p := Submodule.span ℂ {v}
  have hp : ∀ n, p ≤ p.comap (f n : V →ₗ[ℂ] V) :=
    fun n => LinearMap.span_singleton_le_comap_of_apply_eq_self _ v (hFix n)
  have hp₀ := LinearMap.span_singleton_le_comap_of_apply_eq_self _ v hFix₀
  let b := Module.finBasis ℂ (V ⧸ p)
  intro z hz
  refine Matrix.spectrum_norm_le_of_tendsto_of_uniform_bound _ _
    (Submodule.tendsto_toMatrix_mapQ_of_tendsto p b f f₀ hf hp hp₀) q (fun n w hw => ?_) z
    (by simpa only [LinearMap.spectrum_toMatrix] using hz)
  have hwF := LinearMap.spectrum_mapQ_span_singleton_subset_of_simple
    (f n : V →ₗ[ℂ] V) v hv (hFix n) (hSimple n) (hp n)
    (by simpa only [LinearMap.spectrum_toMatrix] using hw)
  exact hBound n w hwF.1 (by simpa only [Set.mem_singleton_iff] using hwF.2)

/-- Uniform contraction away from an algebraically simple fixed eigenvalue
prevents additional fixed vectors from appearing in a finite-dimensional
operator limit. -/
theorem ContinuousLinearMap.eigenspace_one_limit_eq_span_of_uniform_spectrum_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (f : ℕ → V →L[ℂ] V) (f₀ : V →L[ℂ] V)
    (hf : Tendsto f atTop (𝓝 f₀)) (v : V) (hv : v ≠ 0)
    (hFix : ∀ n, f n v = v)
    (hSimple : ∀ n, (f n : V →ₗ[ℂ] V).charpoly.rootMultiplicity 1 = 1)
    (q : ℝ) (hq : q < 1)
    (hBound : ∀ n z, z ∈ spectrum ℂ (f n : V →ₗ[ℂ] V) → z ≠ 1 → ‖z‖ ≤ q) :
    Module.End.eigenspace (f₀ : V →ₗ[ℂ] V) 1 = Submodule.span ℂ {v} := by
  have hFix₀ := ContinuousLinearMap.apply_eq_self_of_tendsto f f₀ hf v hFix
  let p := Submodule.span ℂ {v}
  let fQ₀ : V ⧸ p →ₗ[ℂ] V ⧸ p := p.mapQ p (f₀ : V →ₗ[ℂ] V)
    (LinearMap.span_singleton_le_comap_of_apply_eq_self _ v hFix₀)
  have hNotSpec : (1 : ℂ) ∉ spectrum ℂ fQ₀ := fun hz => by
    have := ContinuousLinearMap.spectrum_limit_mapQ_norm_le f f₀ hf v hv hFix hFix₀ hSimple q
      hBound 1 hz
    rw [norm_one] at this
    linarith
  ext x
  rw [Module.End.mem_eigenspace_iff]
  simp only [one_smul, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx
    have hxQ : fQ₀ (p.mkQ x) = p.mkQ x := by
      simp only [fQ₀, Submodule.mkQ_apply, Submodule.mapQ_apply,
        ContinuousLinearMap.coe_coe, hx]
    have hZero : p.mkQ x = 0 := by
      by_contra hNonzero
      apply hNotSpec
      exact Module.End.hasEigenvalue_iff_mem_spectrum.mp
        (Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using hxQ), hNonzero⟩)
    exact (Submodule.Quotient.mk_eq_zero p).mp hZero
  · intro hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    rw [← hc, map_smul, hFix₀]

/-- The bound on nontrivial eigenvalues survives a limit with a common fixed line.
The eigenvalue one need not be algebraically simple for the limiting operator. -/
theorem ContinuousLinearMap.spectrum_limit_norm_le_of_uniform_nontrivial_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (f : ℕ → V →L[ℂ] V) (f₀ : V →L[ℂ] V)
    (hf : Tendsto f atTop (𝓝 f₀)) (v : V) (hv : v ≠ 0)
    (hFix : ∀ n, f n v = v)
    (hSimple : ∀ n, (f n : V →ₗ[ℂ] V).charpoly.rootMultiplicity 1 = 1)
    (q : ℝ)
    (hBound : ∀ n z, z ∈ spectrum ℂ (f n : V →ₗ[ℂ] V) → z ≠ 1 → ‖z‖ ≤ q) :
    ∀ z ∈ spectrum ℂ (f₀ : V →ₗ[ℂ] V), z ≠ 1 → ‖z‖ ≤ q := by
  have hFix₀ := ContinuousLinearMap.apply_eq_self_of_tendsto f f₀ hf v hFix
  let p := Submodule.span ℂ {v}
  intro z hz hz1
  obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  have hxQ : p.mkQ x ≠ 0 := by
    intro hzero
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero p).mp hzero)
    have hfx : f₀ x = x := by rw [← hc, map_smul, hFix₀]
    have hzsmul : (z - 1) • x = 0 := by
      rw [sub_smul, one_smul, ← hx.apply_eq_smul]
      change f₀ x - x = 0
      rw [hfx, sub_self]
    exact (smul_eq_zero.mp hzsmul).elim (fun h => hz1 (sub_eq_zero.mp h)) hx.2
  exact ContinuousLinearMap.spectrum_limit_mapQ_norm_le f f₀ hf v hv hFix hFix₀ hSimple q
    hBound z
    (Module.End.hasEigenvalue_iff_mem_spectrum.mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by
          simpa only [Submodule.mkQ_apply, Submodule.mapQ_apply,
            ContinuousLinearMap.coe_coe, map_smul] using congrArg p.mkQ hx.apply_eq_smul),
          hxQ⟩))

end
