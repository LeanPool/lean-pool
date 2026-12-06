/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113GenericCPContinuity
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Forward stability of actual GKSL exponentials, in the genuine full
Schatten-one norm. Separation of two comparison outputs is an explicit
hypothesis here; this module does not assert the spatial-placement bridge. -/

@[expose] public section

noncomputable section
open Matrix Set
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n k l : Type*} [Fintype n] [DecidableEq n] [Fintype k] [Fintype l]

/-- A private normed-space copy carrying the proved square-root trace norm. -/
def TraceMatrix (n : Type*) := Matrix n n ℂ
instance : AddCommGroup (TraceMatrix n) := inferInstanceAs (AddCommGroup (Matrix n n ℂ))
instance : Module ℂ (TraceMatrix n) := inferInstanceAs (Module ℂ (Matrix n n ℂ))
instance : Module ℝ (TraceMatrix n) := inferInstanceAs (Module ℝ (Matrix n n ℂ))
instance : IsScalarTower ℝ ℂ (TraceMatrix n) := inferInstanceAs (IsScalarTower ℝ ℂ (Matrix n n ℂ))

/-- The Schatten-one norm packaged as an additive group norm. -/
def traceAddGroupNorm : AddGroupNorm (TraceMatrix n) where
  toFun := norm
  map_zero' := norm_zero
  add_le' := norm_add_le_all_matrices
  neg' := norm_neg
  eq_zero_of_map_eq_zero' X h := (norm_eq_zero_iff X).mp h

instance : NormedAddCommGroup (TraceMatrix n) := traceAddGroupNorm.toNormedAddCommGroup
instance : NormedSpace ℂ (TraceMatrix n) where
  norm_smul_le z X := (norm_smul z X).le
instance : NormedSpace ℝ (TraceMatrix n) := NormedSpace.restrictScalars ℝ ℂ _

/-- The identity map into the genuine trace norm is continuous in finite dimension. -/
def toTraceMatrix : Matrix n n ℂ →L[ℂ] TraceMatrix n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp] lemma toTraceMatrix_apply (X : Matrix n n ℂ) : toTraceMatrix X = X := rfl
@[simp] lemma traceMatrix_norm (X : TraceMatrix n) : ‖X‖ = norm X := rfl

open scoped C113 Matrix.Norms.Elementwise

/-- Bounded complex-linear matrix endomorphisms with the entrywise operator norm. -/
abbrev NormedOp (n : Type*) := Matrix n n ℂ →L[ℂ] Matrix n n ℂ

/-- Restrict the complex operator algebra to real scalars. -/
local instance : NormedAlgebra ℝ (NormedOp n) := NormedAlgebra.restrictScalars ℝ ℂ _

/-- The GKSL exponential formed using real scalar multiplication. -/
def normedChannel (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) (s : ℝ) : NormedOp n :=
  NormedSpace.exp (s • (gkslOperator B L : NormedOp n))

omit [DecidableEq n] in
lemma normedChannel_eq (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) (s : ℝ) :
    normedChannel B L s = gkslChannel B L s := by
  have hsmul (r : ℝ) (F : NormedOp n) : r • F = (r : ℂ) • F := by
    exact (IsScalarTower.algebraMap_smul ℂ r F).symm
  unfold normedChannel gkslChannel
  erw [hsmul]

/-- View a normed matrix operator as its underlying continuous linear map. -/
def unwrapOp (F : NormedOp n) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := F

lemma gksl_interpolation_hasDerivAt (B C : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ)
    (X : Matrix n n ℂ) (t s : ℝ) :
    HasDerivAt
      (fun u => toTraceMatrix ((gkslChannel B L u * gkslChannel C K (t-u)) X))
      (toTraceMatrix (gkslChannel B L s
        ((gkslOperator B L - gkslOperator C K) (gkslChannel C K (t-s) X)))) s := by
  have h1 := hasDerivAt_exp_smul_const (𝔸 := NormedOp n) (gkslOperator B L : NormedOp n) s
  have h2 := (hasDerivAt_exp_smul_const' (𝔸 := NormedOp n)
    (gkslOperator C K : NormedOp n) (t - s)).scomp s
    ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have hp := h1.mul h2
  let ev : NormedOp n →L[ℂ] TraceMatrix n := LinearMap.toContinuousLinearMap
    { toFun := fun F => unwrapOp F X,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he := (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hp
  have hev (F : NormedOp n) : (ev.restrictScalars ℝ) F = toTraceMatrix (F X) := rfl
  convert he using 1
  · funext u
    change toTraceMatrix _ = (ev.restrictScalars ℝ) _
    erw [hev]; rfl
  · change toTraceMatrix _ = (ev.restrictScalars ℝ) _
    refine (congrArg (fun M : Matrix n n ℂ ↦ toTraceMatrix M) ?_).trans (hev _).symm
    let U : NormedOp n := normedChannel B L s
    let V : NormedOp n := normedChannel C K (t - s)
    change (gkslChannel B L s) ((gkslOperator B L - gkslOperator C K) (gkslChannel C K (t - s) X)) =
      (U * gkslOperator B L * V + U * ((0 - 1 : ℝ) • (gkslOperator C K * V))) X
    rw [show U = gkslChannel B L s from normedChannel_eq B L s,
      show V = gkslChannel C K (t - s) from normedChannel_eq C K (t - s)]
    erw [zero_sub, neg_smul, one_smul, mul_neg]
    let F := gkslChannel B L s
    let Z := gkslChannel C K (t - s) X
    change F (gkslOperator B L Z - gkslOperator C K Z) =
      F (gkslOperator B L Z) + -F (gkslOperator C K Z)
    rw [map_sub, sub_eq_add_neg]


/-- Normalize any input using the already proved full trace norm. -/
lemma linearMap_norm_le_of_unit_bound {p : Type*} [Fintype p] [DecidableEq p]
    (F : Matrix p p ℂ →ₗ[ℂ] Matrix p p ℂ) (c : ℝ)
    (h : ∀ Y, norm Y ≤ 1 → norm (F Y) ≤ c) (X : Matrix p p ℂ) :
    norm (F X) ≤ c * norm X := by
  by_cases hz : norm X = 0
  · have hX : X = 0 := (norm_eq_zero_iff X).mp hz
    simp [hX]
  have hpos : 0 < norm X := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hz)
  let Y := ((norm X)⁻¹ : ℂ) • X
  have hY : norm Y = 1 := by
    rw [norm_smul]
    simp [Complex.norm_real, abs_of_pos hpos, inv_mul_cancel₀ hz]
  have hXY : X = (norm X : ℂ) • Y := by
    simp [Y, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz)]
  calc
    norm (F X) = norm X * norm (F Y) := by
      conv_lhs => rw [hXY]
      rw [map_smul, norm_smul]
      simp [Complex.norm_real, abs_of_nonneg (norm_nonneg X)]
    _ ≤ norm X * c := mul_le_mul_of_nonneg_left (h Y hY.le) (norm_nonneg X)
    _ = c * norm X := mul_comm _ _

lemma generatorMap_eq_gkslOperator (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) :
    generatorMap B L = (gkslOperator B L).toLinearMap := by
  ext X
  simp

/-- The genuine generator diamond supremum controls every unamplified input. -/
lemma generator_difference_norm_le_diamond (B C : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) (X : Matrix n n ℂ) :
    norm ((gkslOperator B L - gkslOperator C K) X) ≤
      diamondNorm (generatorMap B L - generatorMap C K) * norm X := by
  have h := linearMap_norm_le_of_unit_bound
    (generatorMap B L - generatorMap C K)
    (diamondNorm (generatorMap B L - generatorMap C K))
    (fun Y hY => le_csSup (generatorDifference_diamondValues_bddAbove B C L K)
      (unamplified_norm_mem_diamondValues _ hY)) X
  simpa only [LinearMap.sub_apply, generatorMap_apply,
    sub_apply, gkslOperator_apply] using h

/-- Forward Duhamel estimate proved by differentiating the actual interpolation
and the Banach-space mean value inequality. The error hypothesis is on generators,
not exponentials. Both semigroup contractions are proved GKSL theorems. -/
theorem gksl_forward_perturbation_bound {B C : Matrix n n ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ)
    {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    (herror : ∀ Y, norm ((gkslOperator B L - gkslOperator C K) Y) ≤ g * norm Y)
    (X : Matrix n n ℂ) :
    norm (gkslChannel B L t X - gkslChannel C K t X) ≤ t * g * norm X := by
  let f (s : ℝ) : TraceMatrix n :=
    toTraceMatrix ((gkslChannel B L s * gkslChannel C K (t-s)) X)
  let f' (s : ℝ) : TraceMatrix n :=
    toTraceMatrix (gkslChannel B L s
      ((gkslOperator B L - gkslOperator C K) (gkslChannel C K (t-s) X)))
  have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (f' s) (Icc 0 t) s := by
    intro s hs
    exact (gksl_interpolation_hasDerivAt B C L K X t s).hasDerivWithinAt
  have hb : ∀ s ∈ Ico 0 t, ‖f' s‖ ≤ g * norm X := by
    intro s hs
    change norm (gkslChannel B L s
      ((gkslOperator B L - gkslOperator C K) (gkslChannel C K (t-s) X))) ≤ _
    exact (gksl_all_matrix_contraction hB L hs.1 _).trans
      ((herror _).trans (mul_le_mul_of_nonneg_left
        (gksl_all_matrix_contraction hC K (sub_nonneg.mpr hs.2.le) X) hg))
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t ⟨ht, le_rfl⟩
  have hz : gkslChannel B L 0 = 1 := by
    let A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    change NormedSpace.exp ((0 : ℂ) • gkslOperator B L) = 1
    have hzero : (0 : ℂ) • gkslOperator B L = 0 := by ext Y i j; simp
    rw [hzero]
    exact NormedSpace.exp_zero
  have hz' : gkslChannel C K 0 = 1 := by
    let A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    change NormedSpace.exp ((0 : ℂ) • gkslOperator C K) = 1
    have hzero : (0 : ℂ) • gkslOperator C K = 0 := by ext Y i j; simp
    rw [hzero]
    exact NormedSpace.exp_zero
  simpa only [f, sub_self, sub_zero, hz, hz', one_mul, mul_one,
    toTraceMatrix_apply, traceMatrix_norm, mul_comm, mul_left_comm, mul_assoc] using! hm

/-- In particular, the actual generator diamond error gives full-trace-norm
forward stability on every matrix. -/
theorem gksl_forward_perturbation_diamond_bound {B C : Matrix n n ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) (X : Matrix n n ℂ) :
    norm (gkslChannel B L t X - gkslChannel C K t X) ≤
      t * diamondNorm (generatorMap B L - generatorMap C K) * norm X :=
  gksl_forward_perturbation_bound hB hC L K
    (diamondNorm_nonneg _ (generatorDifference_diamondValues_bddAbove B C L K))
    ht (generator_difference_norm_le_diamond B C L K) X

lemma norm_sub_reverse (X Y : Matrix n n ℂ) : norm (X - Y) = norm (Y - X) := by
  rw [← norm_neg (Y-X)]
  congr 1
  abel

/-- DRE13 forward two-state obstruction. The comparison-output separation
is an explicit premise, to be discharged by an untouched-subsystem theorem.
The common state need not be stationary, Gibbs, positive, or normalized. -/
theorem gksl_common_state_obstruction {B C : Matrix n n ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ)
    {t g ε : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g)
    (herror : ∀ Y, norm ((gkslOperator B L - gkslOperator C K) Y) ≤ g * norm Y)
    (ρ τ σ : Matrix n n ℂ) (hρ : norm ρ = 1) (hτ : norm τ = 1)
    (hsep : norm (gkslChannel C K t ρ - gkslChannel C K t τ) = 2)
    (hmixρ : norm (gkslChannel B L t ρ - σ) ≤ ε)
    (hmixτ : norm (gkslChannel B L t τ - σ) ≤ ε) :
    1 - ε ≤ t * g := by
  have hpρ := gksl_forward_perturbation_bound hB hC L K hg ht herror ρ
  have hpτ := gksl_forward_perturbation_bound hB hC L K hg ht herror τ
  rw [hρ, mul_one] at hpρ
  rw [hτ, mul_one] at hpτ
  have he : gkslChannel C K t ρ - gkslChannel C K t τ =
      ((gkslChannel C K t ρ - gkslChannel B L t ρ) +
       (gkslChannel B L t ρ - σ)) +
      ((σ - gkslChannel B L t τ) +
       (gkslChannel B L t τ - gkslChannel C K t τ)) := by abel
  have hs := norm_add_le_all_matrices
    ((gkslChannel C K t ρ - gkslChannel B L t ρ) + (gkslChannel B L t ρ - σ))
    ((σ - gkslChannel B L t τ) + (gkslChannel B L t τ - gkslChannel C K t τ))
  have h1 := norm_add_le_all_matrices
    (gkslChannel C K t ρ - gkslChannel B L t ρ) (gkslChannel B L t ρ - σ)
  have h2 := norm_add_le_all_matrices
    (σ - gkslChannel B L t τ) (gkslChannel B L t τ - gkslChannel C K t τ)
  rw [← he, hsep] at hs
  rw [norm_sub_reverse (gkslChannel C K t ρ)] at h1
  rw [norm_sub_reverse σ] at h2
  linarith

/-- Density-matrix specialization, in full trace norm (no factor one-half). -/
theorem gksl_density_common_state_obstruction {B C : Matrix n n ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ)
    {t ε : ℝ} (ht : 0 ≤ t)
    (ρ τ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hτρ : Matrix.trace ρ = 1)
    (hτ : τ.PosSemidef) (hττ : Matrix.trace τ = 1)
    (hsep : norm (gkslChannel C K t ρ - gkslChannel C K t τ) = 2)
    (hmixρ : norm (gkslChannel B L t ρ - σ) ≤ ε)
    (hmixτ : norm (gkslChannel B L t τ - σ) ≤ ε) :
    1 - ε ≤ t * diamondNorm (generatorMap B L - generatorMap C K) := by
  apply gksl_common_state_obstruction hB hC L K ht
    (diamondNorm_nonneg _ (generatorDifference_diamondValues_bddAbove B C L K))
    (generator_difference_norm_le_diamond B C L K) ρ τ σ
  · rw [norm_of_posSemidef hρ, hτρ]; rfl
  · rw [norm_of_posSemidef hτ, hττ]; rfl
  · exact hsep
  · exact hmixρ
  · exact hmixτ

/-- Replacing the actual generator error by any proved upper bound yields
exactly the source's denominator-form lower bound. -/
theorem gksl_density_convergence_time_lower_bound {B C : Matrix n n ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ)
    {t ε D : ℝ} (ht : 0 ≤ t) (hD : 0 < D)
    (herror : diamondNorm (generatorMap B L - generatorMap C K) ≤ D)
    (ρ τ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hτρ : Matrix.trace ρ = 1)
    (hτ : τ.PosSemidef) (hττ : Matrix.trace τ = 1)
    (hsep : norm (gkslChannel C K t ρ - gkslChannel C K t τ) = 2)
    (hmixρ : norm (gkslChannel B L t ρ - σ) ≤ ε)
    (hmixτ : norm (gkslChannel B L t τ - σ) ≤ ε) :
    (1 - ε) / D ≤ t := by
  have h := gksl_density_common_state_obstruction hB hC L K ht ρ τ σ
    hρ hτρ hτ hττ hsep hmixρ hmixτ
  exact (div_le_iff₀ hD).mpr (h.trans (mul_le_mul_of_nonneg_left herror ht))

/-- A zero generator-error bound precludes epsilon<1 finite-time common convergence. -/
theorem gksl_zero_error_no_common_convergence {B C : Matrix n n ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : ε < 1)
    (hzero : diamondNorm (generatorMap B L - generatorMap C K) = 0)
    (ρ τ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hτρ : Matrix.trace ρ = 1)
    (hτ : τ.PosSemidef) (hττ : Matrix.trace τ = 1)
    (hsep : norm (gkslChannel C K t ρ - gkslChannel C K t τ) = 2)
    (hmixρ : norm (gkslChannel B L t ρ - σ) ≤ ε)
    (hmixτ : norm (gkslChannel B L t τ - σ) ≤ ε) : False := by
  have h := gksl_density_common_state_obstruction hB hC L K ht ρ τ σ
    hρ hτρ hτ hττ hsep hmixρ hmixτ
  rw [hzero, mul_zero] at h
  linarith

end C113.SchattenOne
