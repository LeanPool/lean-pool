/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.Commutation
public import LeanPool.AldousLyons.MIPRE.Foundations.CrossConsistency
public import LeanPool.AldousLyons.MIPRE.Foundations.Dilation
public import LeanPool.AldousLyons.MIPRE.Foundations.Expanded
public import LeanPool.AldousLyons.MIPRE.Foundations.Linearity

/-!
# The sandwich of two approximately commuting projective measurements

Two projective measurements `{X_a}` and `{Z_b}` on one party that *approximately commute* on a
state cannot in general be measured jointly. The **sandwich**

`R_{a,b} = Z_b X_a Z_b`

always can: it is a POVM --- exactly, by projectivity of `Z` alone --- so its Naimark dilation is
a genuine *projective* joint measurement, and the dilation's compression identity carries every
Born-rule estimate about `R` to the dilated measurement unchanged.

What has to be proved is that the sandwich is approximately self-consistent across the two
parties, and that is the content of `one_sub_sum_bornProb_sand_le`: a five-link chain from

`sum_{a,b} <psi| R_{a,b} (x) R'_{a,b} |psi>`  to  `1`,

whose links are, in order, the two parties' commutators (each paid for by one Cauchy--Schwarz
against a family of squared norms summing to at most one), the two parties' `X`-consistency
collapsed by `sum_a X'_a = Id`, and the `Z`-consistency. The one thing the chain must *not* do is
bound the `q^2` outcome pairs one at a time: that would cost a factor `q` and the conclusion has
to be `q`-independent. Every link here is therefore an estimate on a single operator product ---
either a sum that telescopes exactly, or one Cauchy--Schwarz over the whole outcome set.

The statement carries an index `iota` with weights, because that is how it is used: the two
measurements come from a question and the bound is an average over questions, and averaging a
square root would otherwise need a second Jensen step.

The chain is proved once, for a bipartite model (`BipartiteModel.one_sub_sum_bornProb_sand_le`),
and the matrix chain is its instance in the tensor-product model. The dilation that turns the
sandwich into a projective joint measurement is a construction on the concrete registers here
(`exists_projective_joint`).
-/

@[expose] public section

noncomputable section

namespace MIPRE

open Finset Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-! ## Weighted Cauchy--Schwarz -/

/-- **Cauchy--Schwarz against a weight.** The one inequality the chain's square roots come from,
and also the Jensen step that moves an average inside a square root (take `v = 1`). -/
theorem sum_weighted_mul_le_sqrt {ι : Type*} [Fintype ι] (w u v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * (u i * v i)
      ≤ Real.sqrt (∑ i, w i * u i ^ 2) * Real.sqrt (∑ i, w i * v i ^ 2) := by
  classical
  set f : ι → ℝ := fun i => Real.sqrt (w i) * u i with hf
  set g : ι → ℝ := fun i => Real.sqrt (w i) * v i with hg
  have hfg : ∀ i, f i * g i = w i * (u i * v i) := by
    intro i
    rw [hf, hg]
    change Real.sqrt (w i) * u i * (Real.sqrt (w i) * v i) = w i * (u i * v i)
    rw [show Real.sqrt (w i) * u i * (Real.sqrt (w i) * v i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (u i * v i) from by ring,
      Real.mul_self_sqrt (hw i)]
  have hf2 : ∀ i, f i ^ 2 = w i * u i ^ 2 := by
    intro i
    rw [hf]
    change (Real.sqrt (w i) * u i) ^ 2 = w i * u i ^ 2
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hg2 : ∀ i, g i ^ 2 = w i * v i ^ 2 := by
    intro i
    rw [hg]
    change (Real.sqrt (w i) * v i) ^ 2 = w i * v i ^ 2
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) f g
  rw [Finset.sum_congr rfl fun i (_ : i ∈ univ) => hf2 i,
    Finset.sum_congr rfl fun i (_ : i ∈ univ) => hg2 i] at hCS
  have hnn : 0 ≤ ∑ i, w i * u i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  calc ∑ i, w i * (u i * v i) = ∑ i, f i * g i :=
        (Finset.sum_congr rfl fun i _ => hfg i).symm
    _ ≤ |∑ i, f i * g i| := le_abs_self _
    _ = Real.sqrt ((∑ i, f i * g i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i, w i * u i ^ 2) * ∑ i, w i * v i ^ 2) := Real.sqrt_le_sqrt hCS
    _ = Real.sqrt (∑ i, w i * u i ^ 2) * Real.sqrt (∑ i, w i * v i ^ 2) := Real.sqrt_mul hnn _

/-- **Moving an average inside a square root.** Cauchy--Schwarz against the constant one. -/
theorem sum_weighted_sqrt_le {ι : Type*} [Fintype ι] (w f : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, w i * Real.sqrt (f i) ≤ Real.sqrt (∑ i, w i * f i) := by
  have h := sum_weighted_mul_le_sqrt w (fun i => Real.sqrt (f i)) (fun _ => (1 : ℝ)) hw0
  rw [Finset.sum_congr rfl fun i (_ : i ∈ univ) => show
      w i * (Real.sqrt (f i) * 1) = w i * Real.sqrt (f i) from by rw [mul_one],
    Finset.sum_congr rfl fun i (_ : i ∈ univ) => show
      w i * Real.sqrt (f i) ^ 2 = w i * f i from by rw [Real.sq_sqrt (hf i)],
    Finset.sum_congr rfl fun i (_ : i ∈ univ) => show w i * (1 : ℝ) ^ 2 = w i from by ring,
    hw1, Real.sqrt_one, mul_one] at h
  exact h

/-! ## Sums over a product of the outcome set -/

/-! ## In a model

The chain is proved once, for a bipartite model with the two parties' projective measurements in
their algebras (`BipartiteModel.one_sub_sum_bornProb_sand_le`); the matrix statements further down
are its instances in the tensor-product model. The sandwich itself is defined in any ring
(`sand`), and is a POVM in any star-ordered one (`POVMIn.sand`). -/

/-- **A sum of mutually orthogonal idempotents is idempotent.** -/
theorem isIdempotentElem_sum_of_orth {R ι : Type*} [Ring R] [Fintype ι]
    {P : ι → R} (hidem : ∀ i, P i * P i = P i) (horth : ∀ i j, i ≠ j → P i * P j = 0) :
    IsIdempotentElem (∑ i, P i) := by
  classical
  change (∑ i, P i) * (∑ i, P i) = ∑ i, P i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    fun j _ hj => horth i j (Ne.symm hj)]
  exact hidem i

/-- **A sum of mutually orthogonal star projections is a star projection.** -/
theorem isStarProjection_sum_of_orth {R ι : Type*} [Ring R] [StarRing R] [Fintype ι]
    {P : ι → R} (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) : IsStarProjection (∑ i, P i) where
  isIdempotentElem := isIdempotentElem_sum_of_orth (fun i => (hP i).isIdempotentElem.eq) horth
  isSelfAdjoint := by
    change star (∑ i, P i) = ∑ i, P i
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => (hP i).isSelfAdjoint.star_eq

/-- **The sandwich** `R_{a,b} = Z_b X_a Z_b` of two measurements. -/
def sand {A R : Type*} [Mul R] (X Z : A → R) (p : A × A) : R :=
  Z p.2 * X p.1 * Z p.2

namespace IsPVMIn

variable {A R : Type*} [Fintype A] [Ring R] [StarRing R] {X Z : A → R}

/-- The sandwich is the Gram operator of the ordered product, which is where its positivity and
its normalization both come from. -/
theorem sand_eq_gram (hX : IsPVMIn X) (hZ : IsPVMIn Z) (p : A × A) :
    sand X Z p = star (X p.1 * Z p.2) * (X p.1 * Z p.2) := by
  rw [star_mul, hX.star_eq, hZ.star_eq, sand]
  calc Z p.2 * X p.1 * Z p.2 = Z p.2 * (X p.1 * X p.1) * Z p.2 := by rw [hX.idem]
    _ = Z p.2 * X p.1 * (X p.1 * Z p.2) := by noncomm_ring

theorem star_sand (hX : IsPVMIn X) (hZ : IsPVMIn Z) (p : A × A) :
    star (sand X Z p) = sand X Z p := by
  rw [hX.sand_eq_gram hZ, star_mul, star_star]

/-- **The sandwich is a POVM**, exactly: only projectivity of `Z` and completeness of `X` are
used, and no approximate commutation whatsoever. -/
theorem sum_sand (hX : IsPVMIn X) (hZ : IsPVMIn Z) : ∑ p : A × A, sand X Z p = 1 := by
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) => show
      (∑ a : A, sand X Z (a, b)) = Z b from by
    rw [show (∑ a : A, sand X Z (a, b)) = Z b * (∑ a : A, X a) * Z b from by
        rw [Finset.mul_sum, Finset.sum_mul]
        rfl,
      hX.sum_eq_one, mul_one, hZ.idem]]
  exact hZ.sum_eq_one

end IsPVMIn

/-- **The sandwich, as a POVM** in a star-ordered ring. -/
def POVMIn.sand {A R : Type*} [Fintype A] [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] {X Z : A → R} (hX : IsPVMIn X) (hZ : IsPVMIn Z) : POVMIn (A × A) R where
  mats p := ⟨MIPRE.sand X Z p, selfAdjoint.mem_iff.mpr (hX.star_sand hZ p)⟩
  nonneg p := Subtype.coe_le_coe.mp (by
    change (0 : R) ≤ MIPRE.sand X Z p
    rw [hX.sand_eq_gram hZ]
    exact star_mul_self_nonneg _)
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hX.sum_sand hZ

namespace StateModel

open scoped InnerProductSpace

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (M : StateModel 𝒞)

/-- **Cauchy--Schwarz for the quadratic form**: the form of a product, split onto the two
vectors. -/
theorem abs_qform_star_mul_le (T T' : 𝒞) : |M.qform (star T * T')| ≤ M.snorm T * M.snorm T' := by
  have h : M.qform (star T * T') = (⟪M.π T M.ψ, M.π T' M.ψ⟫_ℂ).re := by
    change (⟪M.ψ, M.π (star T * T') M.ψ⟫_ℂ).re = _
    rw [map_mul, map_star]
    change (⟪M.ψ, star (M.π T) (M.π T' M.ψ)⟫_ℂ).re = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [h]
  exact le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm _ _)

/-- **A projection is a contraction on a unit vector.** -/
theorem snorm_le_one_of_isStarProjection (hψ : ‖M.ψ‖ = 1) {P : 𝒞} (hP : IsStarProjection P) :
    M.snorm P ≤ 1 := by
  have h := M.snorm_mul_le (M.bnd_one_of_isStarProjection hP) 1
  rwa [mul_one, one_mul, M.snorm_one hψ] at h

end StateModel

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)

/-- Products of the two players' operators multiply factorwise. -/
theorem πA_mul_πB_mul (U U' : 𝒜) (V V' : ℬ) :
    M.πA U * M.πB V * (M.πA U' * M.πB V') = M.πA (U * U') * M.πB (V * V') := by
  calc M.πA U * M.πB V * (M.πA U' * M.πB V') = M.πA U * (M.πB V * M.πA U') * M.πB V' := by
        noncomm_ring
    _ = M.πA U * (M.πA U' * M.πB V) * M.πB V' := by rw [← (M.commute U' V).eq]
    _ = M.πA (U * U') * M.πB (V * V') := by rw [map_mul, map_mul]; noncomm_ring

/-- The adjoint of a mixed product is the mixed product of the adjoints. -/
theorem star_πA_mul_πB (U : 𝒜) (V : ℬ) :
    star (M.πA U * M.πB V) = M.πA (star U) * M.πB (star V) := by
  rw [star_mul, ← map_star, ← map_star, (M.commute (star U) (star V)).eq]

/-- A product of commuting star projections of the two players is a star projection. -/
theorem isStarProjection_πA_mul_πB {U : 𝒜} {V : ℬ} (hU : IsStarProjection U)
    (hV : IsStarProjection V) : IsStarProjection (M.πA U * M.πB V) where
  isIdempotentElem := by
    change M.πA U * M.πB V * (M.πA U * M.πB V) = M.πA U * M.πB V
    rw [M.πA_mul_πB_mul, hU.isIdempotentElem.eq, hV.isIdempotentElem.eq]
  isSelfAdjoint := by
    change star (M.πA U * M.πB V) = M.πA U * M.πB V
    rw [M.star_πA_mul_πB, hU.isSelfAdjoint.star_eq, hV.isSelfAdjoint.star_eq]

/-- Cauchy--Schwarz for a mixed product, with the deviation on the first player's side. -/
theorem abs_qform_πA_mul_πB_le (U : 𝒜) (V : ℬ) :
    |M.qform (M.πA U * M.πB V)| ≤ M.swap.stateNorm (star V) * M.stateNorm U := by
  have h : M.πA U * M.πB V = star (M.πB (star V)) * M.πA U := by
    rw [map_star, star_star, (M.commute U V).eq]
  rw [h]
  exact M.abs_qform_star_mul_le _ _

/-- Cauchy--Schwarz for a mixed product, with the deviation on the second player's side. -/
theorem abs_qform_πA_mul_πB_le' (U : 𝒜) (V : ℬ) :
    |M.qform (M.πA U * M.πB V)| ≤ M.stateNorm (star U) * M.swap.stateNorm V := by
  have h : M.πA U * M.πB V = star (M.πA (star U)) * M.πB V := by
    rw [map_star, star_star]
  rw [h]
  exact M.abs_qform_star_mul_le _ _

/-- **A contraction in front costs nothing.** -/
theorem stateNorm_mul_le {P : 𝒜} (hP : M.Bnd (M.πA P) 1) (N : 𝒜) :
    M.stateNorm (P * N) ≤ M.stateNorm N := by
  have h := M.snorm_mul_le hP (M.πA N)
  rw [one_mul, ← map_mul] at h
  exact h

/-- The squared norms of a projective measurement's vectors sum to one. -/
theorem sum_stateSqNorm_of_isPVMIn (hψ : ‖M.ψ‖ = 1) {A : Type*} [Fintype A] {X : A → 𝒜}
    (hX : IsPVMIn X) : ∑ a, M.stateSqNorm (X a) = 1 := by
  simp only [M.stateSqNorm_eq, hX.star_eq, hX.idem]
  rw [← M.qform_sum, ← map_sum, hX.sum_eq_one, map_one, M.qform_one hψ]

/-- **The consistency of two projective measurements, as a defect from one.** -/
theorem one_sub_sum_bornProb_eq (hψ : ‖M.ψ‖ = 1) {A : Type*} [Fintype A] {X : A → 𝒜}
    {X' : A → ℬ} (hX : IsPVMIn X) (hX' : IsPVMIn X') :
    1 - ∑ a, M.bornProb (X a) (X' a) = (∑ a, M.xSqNorm (X a) (X' a)) / 2 := by
  rw [Finset.sum_congr rfl fun a _ => M.xSqNorm_eq (hX.star_eq a) (X' a),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, M.sum_stateSqNorm_of_isPVMIn hψ hX,
    M.swap.sum_stateSqNorm_of_isPVMIn hψ hX', ← Finset.mul_sum]
  ring

/-! ### The chain -/

section Chain

variable {A : Type*} [Fintype A] {X Z : A → 𝒜} {X' Z' : A → ℬ}

/-- The ordered products' squared norms sum to exactly one. -/
theorem sum_stateSqNorm_ord (hψ : ‖M.ψ‖ = 1) (hX : IsPVMIn X) (hZ : IsPVMIn Z) :
    ∑ p : A × A, M.stateSqNorm (X p.1 * Z p.2) = 1 := by
  have hterm : ∀ p : A × A, M.stateSqNorm (X p.1 * Z p.2) = M.qform (M.πA (sand X Z p)) := by
    intro p
    rw [M.stateSqNorm_eq, ← hX.sand_eq_gram hZ]
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← M.qform_sum, ← map_sum, hX.sum_sand hZ, map_one,
    M.qform_one hψ]

omit [Algebra ℂ 𝒜] in
private theorem sand_sub_ord (hZ : IsPVMIn Z) (p : A × A) :
    sand X Z p - Z p.2 * X p.1 = Z p.2 * (X p.1 * Z p.2 - Z p.2 * X p.1) := by
  calc sand X Z p - Z p.2 * X p.1 = Z p.2 * X p.1 * Z p.2 - Z p.2 * Z p.2 * X p.1 := by
        rw [hZ.idem]; rfl
    _ = Z p.2 * (X p.1 * Z p.2 - Z p.2 * X p.1) := by noncomm_ring

/-- **Link 1**: replacing each sandwich by the ordered product costs the first player's
commutator. -/
theorem abs_link1_le (hZ : IsPVMIn Z) {S' : A × A → ℬ} (hS' : ∀ p, star (S' p) = S' p) :
    |(∑ p : A × A, M.qform (M.πA (sand X Z p) * M.πB (S' p)))
        - ∑ p : A × A, M.qform (M.πA (Z p.2 * X p.1) * M.πB (S' p))|
      ≤ Real.sqrt (∑ p : A × A, M.stateSqNorm (X p.1 * Z p.2 - Z p.2 * X p.1))
        * Real.sqrt (∑ p : A × A, M.swap.stateSqNorm (S' p)) := by
  have hstep : (∑ p : A × A, M.qform (M.πA (sand X Z p) * M.πB (S' p)))
        - ∑ p : A × A, M.qform (M.πA (Z p.2 * X p.1) * M.πB (S' p))
      = ∑ p : A × A, M.qform (M.πA (Z p.2 * (X p.1 * Z p.2 - Z p.2 * X p.1)) * M.πB (S' p)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← sand_sub_ord hZ p, map_sub, sub_mul, M.qform_sub]
  rw [hstep]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => ?_)
    (Real.sum_mul_le_sqrt_mul_sqrt univ (fun p : A × A => M.stateNorm (X p.1 * Z p.2 - Z p.2
      * X p.1))
      (fun p : A × A => M.swap.stateNorm (S' p)))
  refine le_trans (M.abs_qform_πA_mul_πB_le _ _) (le_of_le_of_eq ?_ (mul_comm _ _))
  rw [hS' p]
  exact mul_le_mul_of_nonneg_left
    (M.stateNorm_mul_le (M.bnd_πA_of_isStarProjection (hZ.isStarProjection p.2)) _)
    (M.swap.stateNorm_nonneg _)

/-- **Link 2**: replacing the second player's sandwich by the ordered product costs the second
player's commutator. -/
theorem abs_link2_le (hX : IsPVMIn X) (hZ : IsPVMIn Z) (hZ' : IsPVMIn Z') :
    |(∑ p : A × A, M.qform (M.πA (Z p.2 * X p.1) * M.πB (sand X' Z' p)))
        - ∑ p : A × A, M.qform (M.πA (Z p.2 * X p.1) * M.πB (Z' p.2 * X' p.1))|
      ≤ Real.sqrt (∑ p : A × A, M.stateSqNorm (X p.1 * Z p.2))
        * Real.sqrt (∑ p : A × A, M.swap.stateSqNorm (X' p.1 * Z' p.2 - Z' p.2 * X' p.1)) := by
  have hstep : (∑ p : A × A, M.qform (M.πA (Z p.2 * X p.1) * M.πB (sand X' Z' p)))
        - ∑ p : A × A, M.qform (M.πA (Z p.2 * X p.1) * M.πB (Z' p.2 * X' p.1))
      = ∑ p : A × A, M.qform (M.πA (Z p.2 * X p.1)
          * M.πB (Z' p.2 * (X' p.1 * Z' p.2 - Z' p.2 * X' p.1))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← sand_sub_ord hZ' p, map_sub, mul_sub, M.qform_sub]
  rw [hstep]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => ?_)
    (Real.sum_mul_le_sqrt_mul_sqrt univ (fun p : A × A => M.stateNorm (X p.1 * Z p.2))
      (fun p : A × A => M.swap.stateNorm (X' p.1 * Z' p.2 - Z' p.2 * X' p.1)))
  refine le_trans (M.abs_qform_πA_mul_πB_le' _ _) ?_
  rw [star_mul, hX.star_eq, hZ.star_eq]
  exact mul_le_mul_of_nonneg_left
    (M.swap.stateNorm_mul_le (M.swap.bnd_πA_of_isStarProjection (hZ'.isStarProjection p.2)) _)
    (M.stateNorm_nonneg _)

/-- The diagonal agreement operator of two projective measurements is a star projection. -/
theorem isStarProjection_diag (hZ : IsPVMIn Z) (hZ' : IsPVMIn Z') :
    IsStarProjection (∑ b : A, M.πA (Z b) * M.πB (Z' b)) :=
  isStarProjection_sum_of_orth
    (fun b => M.isStarProjection_πA_mul_πB (hZ.isStarProjection b) (hZ'.isStarProjection b))
    fun b b' hb => by rw [M.πA_mul_πB_mul, hZ'.orthogonal hb, map_zero, mul_zero]

/-- The disagreement operator of two projective measurements is a star projection. -/
theorem isStarProjection_disag (hX : IsPVMIn X) (hX' : IsPVMIn X') :
    IsStarProjection (∑ a : A, M.πA (1 - X a) * M.πB (X' a)) :=
  isStarProjection_sum_of_orth
    (fun a => M.isStarProjection_πA_mul_πB (hX.isStarProjection a).one_sub
      (hX'.isStarProjection a))
    fun a a' ha => by rw [M.πA_mul_πB_mul, hX'.orthogonal ha, map_zero, mul_zero]

variable [DecidableEq A]

omit [DecidableEq A] in
/-- The disagreement operator's expectation is the consistency defect. -/
theorem qform_disag (hψ : ‖M.ψ‖ = 1) (hX : IsPVMIn X) (hX' : IsPVMIn X') :
    M.qform (∑ a : A, M.πA (1 - X a) * M.πB (X' a)) = (∑ a : A, M.xSqNorm (X a) (X' a)) / 2 := by
  classical
  have hterm : ∀ a : A, M.πA (1 - X a) * M.πB (X' a) = M.πB (X' a) - M.πA (X a) * M.πB (X' a) := by
    intro a
    rw [map_sub, map_one, sub_mul, one_mul]
  have hone : ∑ a : A, M.qform (M.πB (X' a)) = 1 := by
    rw [← M.qform_sum, ← map_sum, hX'.sum_eq_one, map_one, M.qform_one hψ]
  rw [M.qform_sum, Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => by
      rw [hterm a, M.qform_sub], Finset.sum_sub_distrib, hone,
    ← M.one_sub_sum_bornProb_eq hψ hX hX']
  rfl

omit [DecidableEq A] in
/-- **Link 3**: dropping the first player's `X`-outcome costs the `X`-consistency, and nothing that
depends on the number of outcomes: the whole outcome sum is one operator product. -/
theorem abs_link3_le (hψ : ‖M.ψ‖ = 1) (hX : IsPVMIn X) (hZ : IsPVMIn Z) (hX' : IsPVMIn X')
    (hZ' : IsPVMIn Z') :
    |(∑ p : A × A, M.qform (M.πA (Z p.2 * X p.1) * M.πB (Z' p.2 * X' p.1)))
        - ∑ p : A × A, M.qform (M.πA (Z p.2) * M.πB (Z' p.2 * X' p.1))|
      ≤ Real.sqrt ((∑ a : A, M.xSqNorm (X a) (X' a)) / 2) := by
  classical
  set Pd : 𝒞 := ∑ b : A, M.πA (Z b) * M.πB (Z' b) with hPd
  set Dd : 𝒞 := ∑ a : A, M.πA (1 - X a) * M.πB (X' a) with hDd
  have hprod : Pd * Dd = ∑ p : A × A, M.πA (Z p.2 * (1 - X p.1)) * M.πB (Z' p.2 * X' p.1) := by
    rw [Fintype.sum_prod_type_right, hPd, hDd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => M.πA_mul_πB_mul _ _ _ _
  rw [abs_sub_comm]
  have hstep : (∑ p : A × A, M.qform (M.πA (Z p.2) * M.πB (Z' p.2 * X' p.1)))
        - ∑ p : A × A, M.qform (M.πA (Z p.2 * X p.1) * M.πB (Z' p.2 * X' p.1))
      = M.qform (Pd * Dd) := by
    rw [hprod, M.qform_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← M.qform_sub]
    congr 1
    rw [mul_sub, mul_one, map_sub, sub_mul]
  rw [hstep]
  have hP := M.isStarProjection_diag hZ hZ'
  have hD := M.isStarProjection_disag hX hX'
  have hcs : |M.qform (Pd * Dd)| ≤ M.snorm Pd * M.snorm Dd := by
    have h := M.abs_qform_star_mul_le Pd Dd
    rwa [hP.isSelfAdjoint.star_eq] at h
  have hP1 : M.snorm Pd ≤ 1 := M.snorm_le_one_of_isStarProjection hψ hP
  have hDeq : M.snorm Dd = Real.sqrt ((∑ a : A, M.xSqNorm (X a) (X' a)) / 2) := by
    rw [← M.qform_disag hψ hX hX', ← hDd,
      show M.qform Dd = M.snorm Dd ^ 2 from by
        rw [M.snorm_sq_eq_qform, hD.isSelfAdjoint.star_eq, hD.isIdempotentElem.eq],
      Real.sqrt_sq (M.snorm_nonneg Dd)]
  rw [← hDeq]
  calc |M.qform (Pd * Dd)| ≤ M.snorm Pd * M.snorm Dd := hcs
    _ ≤ 1 * M.snorm Dd := mul_le_mul_of_nonneg_right hP1 (M.snorm_nonneg Dd)
    _ = M.snorm Dd := one_mul _

omit [DecidableEq A] in
/-- **Link 4**: the second player's `X`-outcome sums away, exactly. -/
theorem link4_eq (hX' : IsPVMIn X') :
    ∑ p : A × A, M.qform (M.πA (Z p.2) * M.πB (Z' p.2 * X' p.1))
      = ∑ b : A, M.qform (M.πA (Z b) * M.πB (Z' b)) := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← M.qform_sum]
  congr 1
  dsimp only
  rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, hX'.sum_eq_one, mul_one]

omit [DecidableEq A] in
/-- **Link 5**: the `Z`-agreement is one minus half the `Z`-consistency defect. -/
theorem link5_eq (hψ : ‖M.ψ‖ = 1) (hZ : IsPVMIn Z) (hZ' : IsPVMIn Z') :
    ∑ b : A, M.qform (M.πA (Z b) * M.πB (Z' b))
      = 1 - (∑ b : A, M.xSqNorm (Z b) (Z' b)) / 2 := by
  rw [← M.one_sub_sum_bornProb_eq hψ hZ hZ', sub_sub_cancel]
  rfl

end Chain

/-! ### The chain, assembled -/

section Assemble

variable [PartialOrder ℬ] [StarOrderedRing ℬ] {A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
/-- **The sandwich of two approximately commuting projective measurements is approximately
self-consistent across the two parties.** The five links of the chain, added up. Every error term
is `q`-independent: the two commutators enter under a square root through one Cauchy--Schwarz
each, the `X`-consistency through a third, and the `Z`-consistency linearly. -/
theorem one_sub_sum_bornProb_sand_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hψ : ‖M.ψ‖ = 1)
    {X Z : ι → A → 𝒜} {X' Z' : ι → A → ℬ}
    (hX : ∀ i, IsPVMIn (X i)) (hZ : ∀ i, IsPVMIn (Z i))
    (hX' : ∀ i, IsPVMIn (X' i)) (hZ' : ∀ i, IsPVMIn (Z' i))
    {cA cB α β : ℝ}
    (hcA : ∑ i, w i * ∑ p : A × A,
        M.stateSqNorm (X i p.1 * Z i p.2 - Z i p.2 * X i p.1) ≤ cA)
    (hcB : ∑ i, w i * ∑ p : A × A,
        M.swap.stateSqNorm (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1) ≤ cB)
    (hα : ∑ i, w i * ∑ a : A, M.xSqNorm (X i a) (X' i a) ≤ α)
    (hβ : ∑ i, w i * ∑ b : A, M.xSqNorm (Z i b) (Z' i b) ≤ β) :
    1 - ∑ i, w i * ∑ p : A × A, M.bornProb (sand (X i) (Z i) p) (sand (X' i) (Z' i) p)
      ≤ Real.sqrt cA + Real.sqrt cB + Real.sqrt (α / 2) + β / 2 := by
  set cAi : ι → ℝ := fun i => ∑ p : A × A,
    M.stateSqNorm (X i p.1 * Z i p.2 - Z i p.2 * X i p.1) with hcAi
  set cBi : ι → ℝ := fun i => ∑ p : A × A,
    M.swap.stateSqNorm (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1) with hcBi
  set αi : ι → ℝ := fun i => ∑ a : A, M.xSqNorm (X i a) (X' i a) with hαi
  set βi : ι → ℝ := fun i => ∑ b : A, M.xSqNorm (Z i b) (Z' i b) with hβi
  have hcAi0 : ∀ i, 0 ≤ cAi i := fun i =>
    Finset.sum_nonneg fun p _ => M.stateSqNorm_nonneg _
  have hcBi0 : ∀ i, 0 ≤ cBi i := fun i =>
    Finset.sum_nonneg fun p _ => M.swap.stateSqNorm_nonneg _
  have hαi0 : ∀ i, 0 ≤ αi i := fun i => Finset.sum_nonneg fun a _ => M.xSqNorm_nonneg _ _
  -- the pointwise chain
  have hpt : ∀ i, 1 - ∑ p : A × A, M.bornProb (sand (X i) (Z i) p) (sand (X' i) (Z' i) p)
      ≤ Real.sqrt (cAi i) + Real.sqrt (cBi i) + Real.sqrt (αi i / 2) + βi i / 2 := by
    intro i
    have h1 := M.abs_link1_le (X := X i) (hZ i) (S' := sand (X' i) (Z' i))
      fun p => (hX' i).star_sand (hZ' i) p
    have h2 := M.abs_link2_le (hX i) (hZ i) (hZ' i) (X' := X' i)
    have h3 := M.abs_link3_le hψ (hX i) (hZ i) (hX' i) (hZ' i)
    have h4 := M.link4_eq (Z := Z i) (Z' := Z' i) (hX' i)
    have h5 := M.link5_eq hψ (hZ i) (hZ' i)
    have hB1 : ∑ p : A × A, M.swap.stateSqNorm (sand (X' i) (Z' i) p) ≤ 1 :=
      M.swap.sum_stateSqNorm_le_one hψ (POVMIn.sand (hX' i) (hZ' i))
    have hA1 : ∑ p : A × A, M.stateSqNorm (X i p.1 * Z i p.2) = 1 :=
      M.sum_stateSqNorm_ord hψ (hX i) (hZ i)
    have hs1 : Real.sqrt (∑ p : A × A, M.swap.stateSqNorm (sand (X' i) (Z' i) p)) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
      exact Real.sqrt_le_sqrt hB1
    have hs2 : Real.sqrt (∑ p : A × A, M.stateSqNorm (X i p.1 * Z i p.2)) = 1 := by
      rw [hA1, Real.sqrt_one]
    have hsA0 : 0 ≤ Real.sqrt (cAi i) := Real.sqrt_nonneg _
    have h1' : |(∑ p : A × A, M.qform (M.πA (sand (X i) (Z i) p) * M.πB (sand (X' i) (Z' i) p)))
        - ∑ p : A × A, M.qform (M.πA (Z i p.2 * X i p.1) * M.πB (sand (X' i) (Z' i) p))|
        ≤ Real.sqrt (cAi i) := by
      refine le_trans h1 ?_
      calc Real.sqrt (cAi i)
            * Real.sqrt (∑ p : A × A, M.swap.stateSqNorm (sand (X' i) (Z' i) p))
          ≤ Real.sqrt (cAi i) * 1 := mul_le_mul_of_nonneg_left hs1 hsA0
        _ = Real.sqrt (cAi i) := mul_one _
    have h2' : |(∑ p : A × A, M.qform (M.πA (Z i p.2 * X i p.1) * M.πB (sand (X' i) (Z' i) p)))
        - ∑ p : A × A, M.qform (M.πA (Z i p.2 * X i p.1) * M.πB (Z' i p.2 * X' i p.1))|
        ≤ Real.sqrt (cBi i) := by
      refine le_trans h2 ?_
      rw [hs2, one_mul]
    have habs1 := abs_le.mp h1'
    have habs2 := abs_le.mp h2'
    have habs3 := abs_le.mp h3
    rw [h4, h5] at habs3
    have hborn : ∑ p : A × A, M.bornProb (sand (X i) (Z i) p) (sand (X' i) (Z' i) p)
        = ∑ p : A × A, M.qform (M.πA (sand (X i) (Z i) p) * M.πB (sand (X' i) (Z' i) p)) := rfl
    rw [hborn]
    linarith [habs1.1, habs1.2, habs2.1, habs2.2, habs3.1, habs3.2]
  -- average
  have hsum : 1 - ∑ i, w i * ∑ p : A × A, M.bornProb (sand (X i) (Z i) p) (sand (X' i) (Z' i) p)
      = ∑ i, w i * (1 - ∑ p : A × A,
          M.bornProb (sand (X i) (Z i) p) (sand (X' i) (Z' i) p)) := by
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => mul_sub (w i) 1 _,
      Finset.sum_sub_distrib, Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => mul_one (w i),
      hw1]
  rw [hsum]
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw0 i)) ?_
  have hsplit : ∑ i, w i * (Real.sqrt (cAi i) + Real.sqrt (cBi i)
        + Real.sqrt (αi i / 2) + βi i / 2)
      = (∑ i, w i * Real.sqrt (cAi i)) + (∑ i, w i * Real.sqrt (cBi i))
        + (∑ i, w i * Real.sqrt (αi i / 2)) + ∑ i, w i * (βi i / 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  have jA : ∑ i, w i * Real.sqrt (cAi i) ≤ Real.sqrt cA :=
    le_trans (sum_weighted_sqrt_le w cAi hw0 hw1 hcAi0) (Real.sqrt_le_sqrt hcA)
  have jB : ∑ i, w i * Real.sqrt (cBi i) ≤ Real.sqrt cB :=
    le_trans (sum_weighted_sqrt_le w cBi hw0 hw1 hcBi0) (Real.sqrt_le_sqrt hcB)
  have jα : ∑ i, w i * Real.sqrt (αi i / 2) ≤ Real.sqrt (α / 2) := by
    refine le_trans (sum_weighted_sqrt_le w (fun i => αi i / 2) hw0 hw1
      fun i => by linarith [hαi0 i]) (Real.sqrt_le_sqrt ?_)
    rw [show (∑ i, w i * (αi i / 2)) = (∑ i, w i * αi i) / 2 from by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring]
    linarith
  have jβ : ∑ i, w i * (βi i / 2) ≤ β / 2 := by
    rw [show (∑ i, w i * (βi i / 2)) = (∑ i, w i * βi i) / 2 from by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring]
    linarith
  linarith

end Assemble

/-- **Coarse-graining two projective measurements the same way costs nothing.** For projective
families the summed deviation and the agreement determine each other exactly
(`one_sub_sum_bornProb_eq`), and agreement can only increase under a common coarse-graining
(`sum_bornProb_le_map`). -/
theorem sum_xSqNorm_map_le [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ]
    [StarOrderedRing ℬ] (hψ : ‖M.ψ‖ = 1) {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq C] (Q : POVMIn A 𝒜) (Q' : POVMIn A ℬ) (hQ : IsPVMIn Q.op) (hQ' : IsPVMIn Q'.op)
    (f : A → C) :
    ∑ v : C, M.xSqNorm ((Q.map f).op v) ((Q'.map f).op v)
      ≤ ∑ a : A, M.xSqNorm (Q.op a) (Q'.op a) := by
  classical
  have hQf : IsPVMIn (Q.map f).op := by
    rw [show (Q.map f).op = _ from funext (POVMIn.map_op f Q)]
    exact hQ.coarse f
  have hQf' : IsPVMIn (Q'.map f).op := by
    rw [show (Q'.map f).op = _ from funext (POVMIn.map_op f Q')]
    exact hQ'.coarse f
  have e1 := M.one_sub_sum_bornProb_eq hψ hQf hQf'
  have e2 := M.one_sub_sum_bornProb_eq hψ hQ hQ'
  have e3 := M.sum_bornProb_le_map Q Q' f
  linarith

end BipartiteModel

/-! ## Quadratic forms: Cauchy--Schwarz and the order -/

section QForm

variable {N : Type*} [Fintype N]

theorem inner_evec (u w : N → ℂ) : (inner ℂ (evec u) (evec w) : ℂ) = star u ⬝ᵥ w := by
  rw [evec, evec, EuclideanSpace.inner_toLp_toLp, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Cauchy--Schwarz for a quadratic form.** The one estimate the chain uses, in the shape the
chain needs: the form of a product, split onto the two vectors. -/
theorem abs_qform_conjTranspose_mul_le (v : N → ℂ) (M P : Matrix N N ℂ) :
    |qform v (Mᴴ * P)| ≤ snorm v M * snorm v P := by
  classical
  rw [qform_eq_mat]
  exact (StateModel.mat v).abs_qform_star_mul_le M P

variable [DecidableEq N]

/-- **A projection is bounded by the identity.** -/
theorem proj_le_one {P : Matrix N N ℂ} (hsa : Pᴴ = P) (hidem : P * P = P) :
    P ≤ (1 : Matrix N N ℂ) := by
  refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
  have h : (1 : Matrix N N ℂ) - P = ((1 : Matrix N N ℂ) - P)ᴴ * ((1 : Matrix N N ℂ) - P) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hsa, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hidem]
    abel
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq N] in
/-- **A projection is a contraction on a unit vector.** -/
theorem snorm_le_one_of_proj {v : N → ℂ} (hv : ‖evec v‖ = 1) {P : Matrix N N ℂ}
    (hsa : Pᴴ = P) (hidem : P * P = P) : snorm v P ≤ 1 := by
  classical
  exact (StateModel.mat v).snorm_le_one_of_isStarProjection hv ⟨hidem, hsa⟩

end QForm

/-! ## The two factors -/

section Bipartite

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

theorem aOp_mul_bOp_eq (U : Matrix dA dA ℂ) (V : Matrix dB dB ℂ) :
    (aOp U : Matrix (dA × dB) _ ℂ) * bOp V = U ⊗ₖ V := by
  rw [aOp, bOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem bornProb_eq_qform (ψ : dA × dB → ℂ) (U : Matrix dA dA ℂ) (V : Matrix dB dB ℂ) :
    bornProb ψ U V = qform ψ ((aOp U : Matrix (dA × dB) _ ℂ) * bOp V) := by
  rw [aOp_mul_bOp_eq, bornProb, qform]

/-- Cauchy--Schwarz for a mixed product, with the deviation on **Alice's** side. -/
theorem abs_qform_aOp_mul_bOp_le (ψ : dA × dB → ℂ) (U : Matrix dA dA ℂ) (V : Matrix dB dB ℂ) :
    |qform ψ ((aOp U : Matrix (dA × dB) _ ℂ) * bOp V)|
      ≤ ‖stateVecB ψ (Vᴴ)‖ * stateNorm ψ U := by
  rw [← BipartiteModel.qform_tensor, norm_stateVecB_eq_tensor, stateNorm_eq_tensor]
  exact (BipartiteModel.tensor ψ).abs_qform_πA_mul_πB_le U V

/-- **A contraction in front costs nothing**, on Alice's side. -/
theorem stateNorm_mul_le (ψ : dA × dB → ℂ) {P : Matrix dA dA ℂ}
    (hP : Pᴴ * P ≤ (1 : Matrix dA dA ℂ)) (N : Matrix dA dA ℂ) :
    stateNorm ψ (P * N) ≤ stateNorm ψ N := by
  rw [stateNorm_eq_tensor, stateNorm_eq_tensor]
  exact (BipartiteModel.tensor ψ).stateNorm_mul_le
    ((BipartiteModel.tensor ψ).bnd_πA_of_star_mul_self_le hP) N

/-- **A contraction in front costs nothing**, on Bob's side. -/
theorem norm_stateVecB_mul_le (ψ : dA × dB → ℂ) {P : Matrix dB dB ℂ}
    (hP : Pᴴ * P ≤ (1 : Matrix dB dB ℂ)) (N : Matrix dB dB ℂ) :
    ‖stateVecB ψ (P * N)‖ ≤ ‖stateVecB ψ N‖ := by
  rw [norm_stateVecB_eq_tensor, norm_stateVecB_eq_tensor]
  exact (BipartiteModel.tensor ψ).swap.stateNorm_mul_le
    ((BipartiteModel.tensor ψ).swap.bnd_πA_of_star_mul_self_le hP) N

end Bipartite

/-! ## Sums of mutually orthogonal projections -/

section Proj

variable {N : Type*} [Fintype N] [DecidableEq N]

end Proj

/-! ## Products of the two factors -/

section Bipartite2

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

omit [DecidableEq dA] in
theorem stateSqNorm_eq_qform (ψ : dA × dB → ℂ) (M : Matrix dA dA ℂ) :
    stateSqNorm ψ M = qform ψ ((aOp (Mᴴ * M) : Matrix (dA × dB) _ ℂ)) := by
  classical
  rw [stateSqNorm_eq_tensor, (BipartiteModel.tensor ψ).stateSqNorm_eq, BipartiteModel.qform_tensor]
  rfl

omit [DecidableEq dB] in
theorem normSq_stateVecB_eq_qform (ψ : dA × dB → ℂ) (M : Matrix dB dB ℂ) :
    ‖stateVecB ψ M‖ ^ 2 = qform ψ ((bOp (Mᴴ * M) : Matrix (dA × dB) _ ℂ)) := by
  classical
  rw [normSq_stateVecB_eq_tensor, (BipartiteModel.tensor ψ).swap.stateSqNorm_eq,
    ← BipartiteModel.qform_tensor]
  rfl

/-- **Expanding a cross-party deviation.** -/
theorem xSqNorm_eq_expand (ψ : dA × dB → ℂ) {A : Matrix dA dA ℂ} (hA : Aᴴ = A)
    (B : Matrix dB dB ℂ) :
    xSqNorm ψ A B = stateSqNorm ψ A + ‖stateVecB ψ B‖ ^ 2 - 2 * bornProb ψ A B := by
  rw [xSqNorm_eq_tensor, stateSqNorm_eq_tensor, normSq_stateVecB_eq_tensor, bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).xSqNorm_eq hA B

/-- **The consistency of two projective measurements, as a defect from one.** With both families
projective the two diagonal sums are exactly one, so the agreement probability and the summed
cross-party deviation determine each other. -/
theorem one_sub_sum_bornProb_eq {A : Type*} [Fintype A] {ψ : dA × dB → ℂ}
    (hψ : ‖evec ψ‖ = 1) {X : A → Matrix dA dA ℂ} {X' : A → Matrix dB dB ℂ}
    (hX : IsPVM X) (hX' : IsPVM X') :
    1 - ∑ a, bornProb ψ (X a) (X' a) = (∑ a, xSqNorm ψ (X a) (X' a)) / 2 := by
  classical
  simp only [bornProb_eq_tensor, xSqNorm_eq_tensor]
  exact (BipartiteModel.tensor ψ).one_sub_sum_bornProb_eq hψ hX.toIn hX'.toIn

end Bipartite2

/-! ## The sandwich -/

section Sand

variable {A : Type*} [Fintype A] [DecidableEq A]
  {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

variable {d : Type*} [Fintype d] [DecidableEq d] {X Z : A → Matrix d d ℂ}

omit [DecidableEq A] in
/-- The sandwich is the Gram operator of the ordered product, which is where its positivity and
its normalization both come from. -/
theorem sand_eq_gram (hX : IsPVM X) (hZ : IsPVM Z) (p : A × A) :
    sand X Z p = (X p.1 * Z p.2)ᴴ * (X p.1 * Z p.2) :=
  hX.toIn.sand_eq_gram hZ.toIn p

omit [DecidableEq A] in
theorem sand_conjTranspose (hX : IsPVM X) (hZ : IsPVM Z) (p : A × A) :
    (sand X Z p)ᴴ = sand X Z p :=
  hX.toIn.star_sand hZ.toIn p

omit [DecidableEq A] in
theorem sand_posSemidef (hX : IsPVM X) (hZ : IsPVM Z) (p : A × A) : (sand X Z p).PosSemidef := by
  classical
  rw [sand_eq_gram hX hZ]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq A] in
/-- **The sandwich is a POVM**, exactly: only projectivity of `Z` and completeness of `X` are
used, and no approximate commutation whatsoever. -/
theorem sum_sand (hX : IsPVM X) (hZ : IsPVM Z) : ∑ p : A × A, sand X Z p = 1 :=
  hX.toIn.sum_sand hZ.toIn

/-- The sandwich, as a bundled POVM. -/
def sandPOVM (hX : IsPVM X) (hZ : IsPVM Z) : POVM (A × A) d where
  mats p := ⟨sand X Z p, selfAdjoint.mem_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose]
    exact sand_conjTranspose hX hZ p)⟩
  nonneg p := Subtype.coe_le_coe.mp (Matrix.nonneg_iff_posSemidef.mpr (sand_posSemidef hX hZ p))
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact sum_sand hX hZ

omit [DecidableEq A] in
@[simp] theorem sandPOVM_mats (hX : IsPVM X) (hZ : IsPVM Z) (p : A × A) :
    (((sandPOVM hX hZ).mats p).val) = sand X Z p := rfl

end Sand

/-! ## The chain

Five links from the agreement of the two parties' sandwiches to one. The two middle links are the
parties' commutators, each paid for by one Cauchy--Schwarz against a family of squared norms
summing to at most one; the third collapses the `X`-outcome sum by completeness; the last is the
`Z`-consistency. -/

section Chain

variable {A : Type*} [Fintype A] [DecidableEq A]
  {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  {ψ : dA × dB → ℂ} {X Z : A → Matrix dA dA ℂ} {X' Z' : A → Matrix dB dB ℂ}

omit [DecidableEq A] in
omit [DecidableEq A] in
/-- A projective measurement's elements are contractions. -/
theorem IsPVM.conjTranspose_mul_self_le_one {N : Type*} [Fintype N] [DecidableEq N]
    {P : A → Matrix N N ℂ} (h : IsPVM P) (a : A) : (P a)ᴴ * P a ≤ (1 : Matrix N N ℂ) := by
  classical
  rw [h.isSelfAdjoint a, h.idem a]
  exact proj_le_one (h.isSelfAdjoint a) (h.idem a)

omit [DecidableEq A] in
/-- The ordered products' squared norms sum to exactly one. -/
theorem sum_stateSqNorm_ord (hψ : ‖evec ψ‖ = 1) (hX : IsPVM X) (hZ : IsPVM Z) :
    ∑ p : A × A, stateSqNorm ψ (X p.1 * Z p.2) = (1 : ℝ) :=
  (BipartiteModel.tensor ψ).sum_stateSqNorm_ord hψ hX.toIn hZ.toIn

omit [DecidableEq A] in
omit [DecidableEq A] in
/-- **Link 1**: replacing each sandwich by the ordered product costs Alice's commutator. -/
theorem abs_link1_le (hZ : IsPVM Z) {S' : A × A → Matrix dB dB ℂ}
    (hS' : ∀ p, (S' p)ᴴ = S' p) :
    |(∑ p : A × A, qform ψ ((aOp (sand X Z p) : Matrix (dA × dB) _ ℂ) * bOp (S' p)))
        - ∑ p : A × A, qform ψ ((aOp (Z p.2 * X p.1) : Matrix (dA × dB) _ ℂ) * bOp (S' p))|
      ≤ Real.sqrt (∑ p : A × A, stateSqNorm ψ (X p.1 * Z p.2 - Z p.2 * X p.1))
        * Real.sqrt (∑ p : A × A, ‖stateVecB ψ (S' p)‖ ^ 2) := by
  classical
  simp only [← BipartiteModel.qform_tensor, stateSqNorm_eq_tensor, normSq_stateVecB_eq_tensor]
  exact (BipartiteModel.tensor ψ).abs_link1_le hZ.toIn hS'

omit [DecidableEq A] in
omit [DecidableEq A] in
/-- **Link 2**: replacing Bob's sandwich by his ordered product costs Bob's commutator. -/
theorem abs_link2_le (hX : IsPVM X) (hZ : IsPVM Z) (hZ' : IsPVM Z') :
    |(∑ p : A × A, qform ψ
          ((aOp (Z p.2 * X p.1) : Matrix (dA × dB) _ ℂ) * bOp (sand X' Z' p)))
        - ∑ p : A × A, qform ψ
          ((aOp (Z p.2 * X p.1) : Matrix (dA × dB) _ ℂ) * bOp (Z' p.2 * X' p.1))|
      ≤ Real.sqrt (∑ p : A × A, stateSqNorm ψ (X p.1 * Z p.2))
        * Real.sqrt (∑ p : A × A, ‖stateVecB ψ (X' p.1 * Z' p.2 - Z' p.2 * X' p.1)‖ ^ 2) := by
  classical
  simp only [← BipartiteModel.qform_tensor, stateSqNorm_eq_tensor, normSq_stateVecB_eq_tensor]
  exact (BipartiteModel.tensor ψ).abs_link2_le hX.toIn hZ.toIn hZ'.toIn

omit [DecidableEq A] in
/-- **Link 3**: dropping Alice's `X`-outcome costs her `X`-consistency with Bob, and nothing that
depends on the number of outcomes: the whole outcome sum is one operator product. -/
theorem abs_link3_le (hψ : ‖evec ψ‖ = 1) (hX : IsPVM X) (hZ : IsPVM Z)
    (hX' : IsPVM X') (hZ' : IsPVM Z') :
    |(∑ p : A × A, qform ψ
          ((aOp (Z p.2 * X p.1) : Matrix (dA × dB) _ ℂ) * bOp (Z' p.2 * X' p.1)))
        - ∑ p : A × A, qform ψ
          ((aOp (Z p.2) : Matrix (dA × dB) _ ℂ) * bOp (Z' p.2 * X' p.1))|
      ≤ Real.sqrt ((∑ a : A, xSqNorm ψ (X a) (X' a)) / 2) := by
  classical
  simp only [← BipartiteModel.qform_tensor, xSqNorm_eq_tensor]
  exact (BipartiteModel.tensor ψ).abs_link3_le hψ hX.toIn hZ.toIn hX'.toIn hZ'.toIn

omit [DecidableEq A] in
omit [DecidableEq A] in
/-- **Link 4**: Bob's `X`-outcome sums away, exactly. -/
theorem link4_eq (hX' : IsPVM X') :
    ∑ p : A × A, qform ψ ((aOp (Z p.2) : Matrix (dA × dB) _ ℂ) * bOp (Z' p.2 * X' p.1))
      = ∑ b : A, qform ψ ((aOp (Z b) : Matrix (dA × dB) _ ℂ) * bOp (Z' b)) := by
  classical
  simp only [← BipartiteModel.qform_tensor]
  exact (BipartiteModel.tensor ψ).link4_eq hX'.toIn

omit [DecidableEq A] in
omit [DecidableEq A] in
/-- **Link 5**: the `Z`-agreement is one minus half the `Z`-consistency defect. -/
theorem link5_eq (hψ : ‖evec ψ‖ = 1) (hZ : IsPVM Z) (hZ' : IsPVM Z') :
    ∑ b : A, qform ψ ((aOp (Z b) : Matrix (dA × dB) _ ℂ) * bOp (Z' b))
      = 1 - (∑ b : A, xSqNorm ψ (Z b) (Z' b)) / 2 := by
  classical
  simp only [← BipartiteModel.qform_tensor, xSqNorm_eq_tensor]
  exact (BipartiteModel.tensor ψ).link5_eq hψ hZ.toIn hZ'.toIn

end Chain

/-! ## The chain, assembled -/

section Assemble

variable {A : Type*} [Fintype A] [DecidableEq A]
  {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

omit [DecidableEq dA] [DecidableEq dB] in
theorem norm_evec_eq_one_of_unit {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : ‖evec ψ‖ = 1 :=
  norm_evec_eq_one hψ

omit [DecidableEq A] in
/-- **The sandwich of two approximately commuting projective measurements is approximately
self-consistent across the two parties.** The five links of the chain, added up. Every error term
is `q`-independent: the two commutators enter under a square root through one Cauchy--Schwarz
each, the `X`-consistency through a third, and the `Z`-consistency linearly. -/
theorem one_sub_sum_bornProb_sand_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {X Z : ι → A → Matrix dA dA ℂ} {X' Z' : ι → A → Matrix dB dB ℂ}
    (hX : ∀ i, IsPVM (X i)) (hZ : ∀ i, IsPVM (Z i))
    (hX' : ∀ i, IsPVM (X' i)) (hZ' : ∀ i, IsPVM (Z' i))
    {cA cB α β : ℝ}
    (hcA : ∑ i, w i * ∑ p : A × A,
        stateSqNorm ψ (X i p.1 * Z i p.2 - Z i p.2 * X i p.1) ≤ cA)
    (hcB : ∑ i, w i * ∑ p : A × A,
        ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ ^ 2 ≤ cB)
    (hα : ∑ i, w i * ∑ a : A, xSqNorm ψ (X i a) (X' i a) ≤ α)
    (hβ : ∑ i, w i * ∑ b : A, xSqNorm ψ (Z i b) (Z' i b) ≤ β) :
    1 - ∑ i, w i * ∑ p : A × A,
          bornProb ψ (sand (X i) (Z i) p) (sand (X' i) (Z' i) p)
      ≤ Real.sqrt cA + Real.sqrt cB + Real.sqrt (α / 2) + β / 2 := by
  simp only [stateSqNorm_eq_tensor] at hcA
  simp only [normSq_stateVecB_eq_tensor] at hcB
  simp only [xSqNorm_eq_tensor] at hα hβ
  simp only [bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).one_sub_sum_bornProb_sand_le hw0 hw1 (norm_evec_eq_one hψ)
    (fun i => (hX i).toIn) (fun i => (hZ i).toIn) (fun i => (hX' i).toIn) (fun i => (hZ' i).toIn)
    hcA hcB hα hβ

end Assemble

/-! ## The two-sided extension, and the dilated joint measurement -/

section Ext2

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

omit [DecidableEq dB] in
omit [DecidableEq dB] in
theorem stateVecB_add' (ψ : dA × dB → ℂ) (M N : Matrix dB dB ℂ) :
    stateVecB ψ (M + N) = stateVecB ψ M + stateVecB ψ N := by
  classical
  change WithLp.toLp 2 _ = WithLp.toLp 2 _ + WithLp.toLp 2 _
  rw [Matrix.kronecker_add, Matrix.add_mulVec]
  rfl

omit [DecidableEq dB] in
theorem stateVecB_sub' (ψ : dA × dB → ℂ) (M N : Matrix dB dB ℂ) :
    stateVecB ψ (M - N) = stateVecB ψ M - stateVecB ψ N := by
  classical
  have h : M - N = M + (-1 : ℂ) • N := by module
  rw [h, stateVecB_add', stateVecB_smul]
  module

/-- **Replacing Bob's operator inside a cross-party deviation.** -/
theorem xNorm_le_add_stateVecB (ψ : dA × dB → ℂ) (Aop : Matrix dA dA ℂ) (B₁ B₂ : Matrix dB dB ℂ) :
    xNorm ψ Aop B₂ ≤ xNorm ψ Aop B₁ + ‖stateVecB ψ (B₁ - B₂)‖ := by
  rw [xNorm, xNorm, stateVecB_sub',
    show stateVec ψ Aop - stateVecB ψ B₂
      = (stateVec ψ Aop - stateVecB ψ B₁) + (stateVecB ψ B₁ - stateVecB ψ B₂) from by abel]
  exact norm_add_le _ _

variable {Anc Bnc : Type*} [Fintype Anc] [DecidableEq Anc] [Fintype Bnc] [DecidableEq Bnc]

/-- **The two-sided extension of a state**: one ancilla register in the fixed state `|a0>`
adjoined to *each* party. This is `def:expanded-state`'s shape with an inert ancilla, and it is
what a *pair* of Naimark dilations --- one per party --- is compressed back by. -/
def extVec2 (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc) : (dA × Anc) × (dB × Bnc) → ℂ :=
  ((ancillaEmbed dA a₀) ⊗ₖ (ancillaEmbed dB b₀)) *ᵥ ψ

theorem ancillaEmbed_kron_isometry2 (a₀ : Anc) (b₀ : Bnc) :
    (((ancillaEmbed dA a₀) ⊗ₖ (ancillaEmbed dB b₀))ᴴ
        * ((ancillaEmbed dA a₀) ⊗ₖ (ancillaEmbed dB b₀)))
      = (1 : Matrix (dA × dB) (dA × dB) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ancillaEmbed_isometry,
    ancillaEmbed_isometry, Matrix.one_kronecker_one]

theorem extVec2_unit {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (a₀ : Anc) (b₀ : Bnc) :
    star (extVec2 ψ a₀ b₀) ⬝ᵥ extVec2 ψ a₀ b₀ = 1 := by
  rw [extVec2, star_mulVec_dotProduct, ancillaEmbed_kron_isometry2, Matrix.one_mulVec, hψ]

/-- **The Born rule on the twice-extended state is the Born rule of the two compressions.** -/
theorem bornProb_extVec2 (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc)
    (EA : Matrix (dA × Anc) (dA × Anc) ℂ) (EB : Matrix (dB × Bnc) (dB × Bnc) ℂ) :
    bornProb (extVec2 ψ a₀ b₀) EA EB
      = bornProb ψ ((ancillaEmbed dA a₀)ᴴ * (EA * ancillaEmbed dA a₀))
          ((ancillaEmbed dB b₀)ᴴ * (EB * ancillaEmbed dB b₀)) := by
  rw [bornProb, bornProb, extVec2, dotProduct_mulVec_conj]
  congr 2
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem qform_aOp_extVec2 (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc)
    (EA : Matrix (dA × Anc) (dA × Anc) ℂ) :
    qform (extVec2 ψ a₀ b₀) (aOp EA)
      = qform ψ ((aOp ((ancillaEmbed dA a₀)ᴴ * (EA * ancillaEmbed dA a₀))
          : Matrix (dA × dB) _ ℂ)) := by
  rw [show qform (extVec2 ψ a₀ b₀) (aOp EA)
      = bornProb (extVec2 ψ a₀ b₀) EA (1 : Matrix (dB × Bnc) (dB × Bnc) ℂ) from by
    rw [bornProb_eq_qform, bOp_one, Matrix.mul_one], bornProb_extVec2, Matrix.one_mul,
    ancillaEmbed_isometry, bornProb_eq_qform, bOp_one, Matrix.mul_one]

theorem qform_bOp_extVec2 (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc)
    (EB : Matrix (dB × Bnc) (dB × Bnc) ℂ) :
    qform (extVec2 ψ a₀ b₀) (bOp EB)
      = qform ψ ((bOp ((ancillaEmbed dB b₀)ᴴ * (EB * ancillaEmbed dB b₀))
          : Matrix (dA × dB) _ ℂ)) := by
  rw [show qform (extVec2 ψ a₀ b₀) (bOp EB)
      = bornProb (extVec2 ψ a₀ b₀) (1 : Matrix (dA × Anc) (dA × Anc) ℂ) EB from by
    rw [bornProb_eq_qform, aOp_one, Matrix.one_mul], bornProb_extVec2, Matrix.one_mul,
    ancillaEmbed_isometry, bornProb_eq_qform, aOp_one, Matrix.one_mul]

/-- An operator with an inert ancilla compresses to itself. -/
theorem compress_aOp (b₀ : Bnc) (N : Matrix dB dB ℂ) :
    (ancillaEmbed dB b₀)ᴴ * ((aOp N : Matrix (dB × Bnc) _ ℂ) * ancillaEmbed dB b₀) = N := by
  rw [aOp, kron_one_mul_ancillaEmbed,
    ← Matrix.mul_assoc ((ancillaEmbed dB b₀)ᴴ) (ancillaEmbed dB b₀) N, ancillaEmbed_isometry,
    Matrix.one_mul]

/-- Bob's inert-ancilla operator has the same state norm on the extended state. -/
theorem normSq_stateVecB_extVec2_aOp (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc)
    (N : Matrix dB dB ℂ) :
    ‖stateVecB (extVec2 ψ a₀ b₀) (aOp N : Matrix (dB × Bnc) _ ℂ)‖ ^ 2
      = ‖stateVecB ψ N‖ ^ 2 := by
  rw [normSq_stateVecB_eq_qform, aOp_conjTranspose, ← aOp_mul, qform_bOp_extVec2, compress_aOp,
    ← normSq_stateVecB_eq_qform]

end Ext2

/-! ## The dilated joint measurement -/

section Joint

variable {A : Type*} [Fintype A] [DecidableEq A]
  {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

theorem norm_stateVecB_extVec2_aOp {Anc Bnc : Type*} [Fintype Anc] [DecidableEq Anc]
    [Fintype Bnc] [DecidableEq Bnc] (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc)
    (N : Matrix dB dB ℂ) :
    ‖stateVecB (extVec2 ψ a₀ b₀) (aOp N : Matrix (dB × Bnc) _ ℂ)‖ = ‖stateVecB ψ N‖ := by
  have h := normSq_stateVecB_extVec2_aOp ψ a₀ b₀ N
  nlinarith [norm_nonneg (stateVecB (extVec2 ψ a₀ b₀) (aOp N : Matrix (dB × Bnc) _ ℂ)),
    norm_nonneg (stateVecB ψ N), h]

/-- **Replacing Bob's operator inside a squared cross-party deviation**, at the usual factor
two. -/
theorem xSqNorm_le_of_stateVecB (ψ : dA × dB → ℂ) (Aop : Matrix dA dA ℂ)
    (B₁ B₂ : Matrix dB dB ℂ) :
    xSqNorm ψ Aop B₂ ≤ 2 * xSqNorm ψ Aop B₁ + 2 * ‖stateVecB ψ (B₁ - B₂)‖ ^ 2 := by
  have h := xNorm_le_add_stateVecB ψ Aop B₁ B₂
  rw [xSqNorm_eq_sq, xSqNorm_eq_sq]
  nlinarith [xNorm_nonneg ψ Aop B₂, xNorm_nonneg ψ Aop B₁,
    norm_nonneg (stateVecB ψ (B₁ - B₂)),
    sq_nonneg (xNorm ψ Aop B₁ - ‖stateVecB ψ (B₁ - B₂)‖)]

variable {ψ : dA × dB → ℂ}
  {Q : (A × A) → Matrix (dA × (A × A)) (dA × (A × A)) ℂ}
  {Q' : (A × A) → Matrix (dB × (A × A)) (dB × (A × A)) ℂ}
  {R : (A × A) → Matrix dA dA ℂ} {R' : (A × A) → Matrix dB dB ℂ}

/-- **The dilated pair's self-consistency is the sandwiches' agreement defect**, exactly: the
compression identity transports the whole Born-rule expansion. -/
theorem sum_xSqNorm_dilated_eq (hψ : star ψ ⬝ᵥ ψ = 1) (a₀ : A × A)
    (hQ : IsPVM Q) (hQ' : IsPVM Q')
    (hkA : ∀ p, (ancillaEmbed dA a₀)ᴴ * (Q p * ancillaEmbed dA a₀) = R p)
    (hkB : ∀ p, (ancillaEmbed dB a₀)ᴴ * (Q' p * ancillaEmbed dB a₀) = R' p)
    (hR : ∑ p : A × A, R p = 1) (hR' : ∑ p : A × A, R' p = 1) :
    ∑ p : A × A, xSqNorm (extVec2 ψ a₀ a₀) (Q p) (Q' p)
      = 2 * (1 - ∑ p : A × A, bornProb ψ (R p) (R' p)) := by
  classical
  have hψ' : ‖evec ψ‖ = 1 := norm_evec_eq_one_of_unit hψ
  have hterm : ∀ p : A × A, xSqNorm (extVec2 ψ a₀ a₀) (Q p) (Q' p)
      = qform ψ ((aOp (R p) : Matrix (dA × dB) _ ℂ)) + qform ψ ((bOp (R' p) : Matrix (dA × dB) _ ℂ))
        - 2 * bornProb ψ (R p) (R' p) := by
    intro p
    have e1 : stateSqNorm (extVec2 ψ a₀ a₀) (Q p)
        = qform ψ ((aOp (R p) : Matrix (dA × dB) _ ℂ)) := by
      rw [stateSqNorm_eq_qform, hQ.isSelfAdjoint p, hQ.idem p, qform_aOp_extVec2, hkA]
    have e2 : ‖stateVecB (extVec2 ψ a₀ a₀) (Q' p)‖ ^ 2
        = qform ψ ((bOp (R' p) : Matrix (dA × dB) _ ℂ)) := by
      rw [normSq_stateVecB_eq_qform, hQ'.isSelfAdjoint p, hQ'.idem p, qform_bOp_extVec2, hkB]
    have e3 : bornProb (extVec2 ψ a₀ a₀) (Q p) (Q' p) = bornProb ψ (R p) (R' p) := by
      rw [bornProb_extVec2, hkA, hkB]
    rw [xSqNorm_eq_expand _ (hQ.isSelfAdjoint p), e1, e2, e3]
  rw [Finset.sum_congr rfl fun p (_ : p ∈ univ) => hterm p, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← qform_sum, ← qform_sum, ← aOp_sum, ← bOp_sum, hR, hR',
    aOp_one, bOp_one, qform_one _ hψ', ← Finset.mul_sum]
  ring

/-- The same bound against the **undilated** sandwich on Bob's side, extended by identity on his
ancilla. -/
theorem sum_xSqNorm_dilated_aOp_le (hψ : star ψ ⬝ᵥ ψ = 1) (a₀ : A × A)
    (hQ : IsPVM Q)
    (hkA : ∀ p, (ancillaEmbed dA a₀)ᴴ * (Q p * ancillaEmbed dA a₀) = R p)
    (hR : ∑ p : A × A, R p = 1) (hR'B : ∑ p : A × A, ‖stateVecB ψ (R' p)‖ ^ 2 ≤ 1) :
    ∑ p : A × A, xSqNorm (extVec2 ψ a₀ a₀) (Q p) (aOp (R' p))
      ≤ 2 * (1 - ∑ p : A × A, bornProb ψ (R p) (R' p)) := by
  classical
  have hψ' : ‖evec ψ‖ = 1 := norm_evec_eq_one_of_unit hψ
  have hterm : ∀ p : A × A, xSqNorm (extVec2 ψ a₀ a₀) (Q p) (aOp (R' p))
      = qform ψ ((aOp (R p) : Matrix (dA × dB) _ ℂ)) + ‖stateVecB ψ (R' p)‖ ^ 2
        - 2 * bornProb ψ (R p) (R' p) := by
    intro p
    have e1 : stateSqNorm (extVec2 ψ a₀ a₀) (Q p)
        = qform ψ ((aOp (R p) : Matrix (dA × dB) _ ℂ)) := by
      rw [stateSqNorm_eq_qform, hQ.isSelfAdjoint p, hQ.idem p, qform_aOp_extVec2, hkA]
    have e3 : bornProb (extVec2 ψ a₀ a₀) (Q p) (aOp (R' p)) = bornProb ψ (R p) (R' p) := by
      rw [bornProb_extVec2, hkA, compress_aOp]
    rw [xSqNorm_eq_expand _ (hQ.isSelfAdjoint p), e1, e3, normSq_stateVecB_extVec2_aOp]
  rw [Finset.sum_congr rfl fun p (_ : p ∈ univ) => hterm p, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← qform_sum, ← aOp_sum, hR, aOp_one, qform_one _ hψ',
    ← Finset.mul_sum]
  linarith

end Joint

/-! ## The theorem -/

section Main

variable {A : Type*} [Fintype A] [DecidableEq A]
  {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- **Two approximately commuting projective measurements on each party admit a joint projective
measurement**, on each party's space enlarged by one ancilla register, which is self-consistent
across the parties and consistent with *both* ordered products of the originals --- all at errors
independent of the number of outcomes.

The construction is the Naimark dilation of the sandwich `Z_b X_a Z_b`; `hkA` and `hkB` record
that the dilations compress back to it, which is what carries every estimate. -/
theorem exists_projective_joint {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (a₀ : A × A)
    {X Z : ι → A → Matrix dA dA ℂ} {X' Z' : ι → A → Matrix dB dB ℂ}
    (hX : ∀ i, IsPVM (X i)) (hZ : ∀ i, IsPVM (Z i))
    (hX' : ∀ i, IsPVM (X' i)) (hZ' : ∀ i, IsPVM (Z' i))
    {cA cB α β : ℝ}
    (hcA : ∑ i, w i * ∑ p : A × A,
        stateSqNorm ψ (X i p.1 * Z i p.2 - Z i p.2 * X i p.1) ≤ cA)
    (hcB : ∑ i, w i * ∑ p : A × A,
        ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ ^ 2 ≤ cB)
    (hα : ∑ i, w i * ∑ a : A, xSqNorm ψ (X i a) (X' i a) ≤ α)
    (hβ : ∑ i, w i * ∑ b : A, xSqNorm ψ (Z i b) (Z' i b) ≤ β) :
    ∃ (QA : ι → (A × A) → Matrix (dA × (A × A)) (dA × (A × A)) ℂ)
      (QB : ι → (A × A) → Matrix (dB × (A × A)) (dB × (A × A)) ℂ),
      (∀ i, IsPVM (QA i)) ∧ (∀ i, IsPVM (QB i))
      ∧ (∀ i p, (ancillaEmbed dA a₀)ᴴ * (QA i p * ancillaEmbed dA a₀) = sand (X i) (Z i) p)
      ∧ (∀ i p, (ancillaEmbed dB a₀)ᴴ * (QB i p * ancillaEmbed dB a₀) = sand (X' i) (Z' i) p)
      ∧ (∑ i, w i * ∑ p : A × A, xSqNorm (extVec2 ψ a₀ a₀) (QA i p) (QB i p)
          ≤ 2 * (Real.sqrt cA + Real.sqrt cB + Real.sqrt (α / 2) + β / 2))
      ∧ (∑ i, w i * ∑ p : A × A,
            xSqNorm (extVec2 ψ a₀ a₀) (QA i p) (aOp (Z' i p.2 * X' i p.1))
          ≤ 4 * (Real.sqrt cA + Real.sqrt cB + Real.sqrt (α / 2) + β / 2) + 2 * cB)
      ∧ (∑ i, w i * ∑ p : A × A,
            xSqNorm (extVec2 ψ a₀ a₀) (QA i p) (aOp (X' i p.1 * Z' i p.2))
          ≤ 4 * (Real.sqrt cA + Real.sqrt cB + Real.sqrt (α / 2) + β / 2) + 8 * cB) := by
  classical
  -- the two dilations
  obtain ⟨PA, hAsa, hAid, hAsum, hAk⟩ :=
    exists_projective_dilation (d := dA) (A := A × A) (X := ι) a₀
      (E := fun i p => sand (X i) (Z i) p)
      (fun i p => sand_posSemidef (hX i) (hZ i) p) fun i => sum_sand (hX i) (hZ i)
  obtain ⟨PB, hBsa, hBid, hBsum, hBk⟩ :=
    exists_projective_dilation (d := dB) (A := A × A) (X := ι) a₀
      (E := fun i p => sand (X' i) (Z' i) p)
      (fun i p => sand_posSemidef (hX' i) (hZ' i) p) fun i => sum_sand (hX' i) (hZ' i)
  have hPA : ∀ i, IsPVM (PA i) := fun i =>
    { isSelfAdjoint := fun p => by rw [← Matrix.star_eq_conjTranspose, hAsa i p]
      idem := hAid i
      sum_eq_one := hAsum i }
  have hPB : ∀ i, IsPVM (PB i) := fun i =>
    { isSelfAdjoint := fun p => by rw [← Matrix.star_eq_conjTranspose, hBsa i p]
      idem := hBid i
      sum_eq_one := hBsum i }
  -- the chain
  have hchain := one_sub_sum_bornProb_sand_le hw0 hw1 hψ hX hZ hX' hZ' hcA hcB hα hβ
  set Γ : ℝ := Real.sqrt cA + Real.sqrt cB + Real.sqrt (α / 2) + β / 2 with hΓ
  set γ : ι → ℝ := fun i => 1 - ∑ p : A × A,
    bornProb ψ (sand (X i) (Z i) p) (sand (X' i) (Z' i) p) with hγ
  have hγsum : ∑ i, w i * γ i ≤ Γ := by
    rw [hγ, hΓ]
    rw [show (∑ i, w i * (1 - ∑ p : A × A,
          bornProb ψ (sand (X i) (Z i) p) (sand (X' i) (Z' i) p)))
        = 1 - ∑ i, w i * ∑ p : A × A,
          bornProb ψ (sand (X i) (Z i) p) (sand (X' i) (Z' i) p) from by
      rw [Finset.sum_congr rfl fun i (_ : i ∈ univ) => mul_sub (w i) 1 _,
        Finset.sum_sub_distrib, Finset.sum_congr rfl fun i (_ : i ∈ univ) => mul_one (w i), hw1]]
    exact hchain
  have hB1 : ∀ i, ∑ p : A × A, ‖stateVecB ψ (sand (X' i) (Z' i) p)‖ ^ 2 ≤ 1 := fun i => by
    have h := sum_stateSqNormB_le_one (dA := dA) (B := A × A) hψ (sandPOVM (hX' i) (hZ' i))
    simpa using h
  -- item 1: self-consistency
  have hitem1 : ∀ i, ∑ p : A × A, xSqNorm (extVec2 ψ a₀ a₀) (PA i p) (PB i p) = 2 * γ i :=
    fun i => sum_xSqNorm_dilated_eq hψ a₀ (hPA i) (hPB i) (hAk i) (hBk i)
      (sum_sand (hX i) (hZ i)) (sum_sand (hX' i) (hZ' i))
  -- item 1': against the undilated sandwich
  have hitem1' : ∀ i, ∑ p : A × A,
      xSqNorm (extVec2 ψ a₀ a₀) (PA i p) (aOp (sand (X' i) (Z' i) p)) ≤ 2 * γ i := fun i =>
    sum_xSqNorm_dilated_aOp_le hψ a₀ (hPA i) (hAk i) (sum_sand (hX i) (hZ i)) (hB1 i)
  -- the sandwich is close to each ordered product, on Bob's side
  have hord1 : ∀ (i : ι) (p : A × A),
      ‖stateVecB ψ (sand (X' i) (Z' i) p - Z' i p.2 * X' i p.1)‖
        ≤ ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ := by
    intro i p
    rw [show sand (X' i) (Z' i) p - Z' i p.2 * X' i p.1
        = Z' i p.2 * (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1) from by
      calc sand (X' i) (Z' i) p - Z' i p.2 * X' i p.1
          = Z' i p.2 * X' i p.1 * Z' i p.2 - Z' i p.2 * Z' i p.2 * X' i p.1 := by
            rw [(hZ' i).idem]; rfl
        _ = Z' i p.2 * (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1) := by noncomm_ring]
    exact norm_stateVecB_mul_le (dA := dA) ψ ((hZ' i).conjTranspose_mul_self_le_one p.2) _
  have hord2 : ∀ (i : ι) (p : A × A),
      ‖stateVecB ψ (sand (X' i) (Z' i) p - X' i p.1 * Z' i p.2)‖
        ≤ 2 * ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ := by
    intro i p
    have hsplit : sand (X' i) (Z' i) p - X' i p.1 * Z' i p.2
        = (sand (X' i) (Z' i) p - Z' i p.2 * X' i p.1)
          - (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1) := by abel
    rw [hsplit, stateVecB_sub']
    refine le_trans (norm_sub_le _ _) ?_
    have h1 := hord1 i p
    linarith
  -- items 2 and 3
  have hitem2 : ∀ i, ∑ p : A × A,
        xSqNorm (extVec2 ψ a₀ a₀) (PA i p) (aOp (Z' i p.2 * X' i p.1))
      ≤ 4 * γ i + 2 * ∑ p : A × A,
        ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ ^ 2 := by
    intro i
    have hstep : ∀ p : A × A,
        xSqNorm (extVec2 ψ a₀ a₀) (PA i p) (aOp (Z' i p.2 * X' i p.1))
          ≤ 2 * xSqNorm (extVec2 ψ a₀ a₀) (PA i p) (aOp (sand (X' i) (Z' i) p))
            + 2 * ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ ^ 2 := by
      intro p
      refine le_trans (xSqNorm_le_of_stateVecB _ _ (aOp (sand (X' i) (Z' i) p)) _) ?_
      have hred : ‖stateVecB (extVec2 ψ a₀ a₀)
            ((aOp (sand (X' i) (Z' i) p) : Matrix (dB × (A × A)) _ ℂ)
              - aOp (Z' i p.2 * X' i p.1))‖
          ≤ ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ := by
        rw [← aOp_sub, norm_stateVecB_extVec2_aOp]
        exact hord1 i p
      have h0 := norm_nonneg (stateVecB (extVec2 ψ a₀ a₀)
        ((aOp (sand (X' i) (Z' i) p) : Matrix (dB × (A × A)) _ ℂ)
          - aOp (Z' i p.2 * X' i p.1)))
      nlinarith [norm_nonneg (stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1))]
    refine le_trans (Finset.sum_le_sum fun p _ => hstep p) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h := hitem1' i
    linarith
  have hitem3 : ∀ i, ∑ p : A × A,
        xSqNorm (extVec2 ψ a₀ a₀) (PA i p) (aOp (X' i p.1 * Z' i p.2))
      ≤ 4 * γ i + 8 * ∑ p : A × A,
        ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ ^ 2 := by
    intro i
    have hstep : ∀ p : A × A,
        xSqNorm (extVec2 ψ a₀ a₀) (PA i p) (aOp (X' i p.1 * Z' i p.2))
          ≤ 2 * xSqNorm (extVec2 ψ a₀ a₀) (PA i p) (aOp (sand (X' i) (Z' i) p))
            + 8 * ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ ^ 2 := by
      intro p
      refine le_trans (xSqNorm_le_of_stateVecB _ _ (aOp (sand (X' i) (Z' i) p)) _) ?_
      have hred : ‖stateVecB (extVec2 ψ a₀ a₀)
            ((aOp (sand (X' i) (Z' i) p) : Matrix (dB × (A × A)) _ ℂ)
              - aOp (X' i p.1 * Z' i p.2))‖
          ≤ 2 * ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ := by
        rw [← aOp_sub, norm_stateVecB_extVec2_aOp]
        exact hord2 i p
      have h0 := norm_nonneg (stateVecB (extVec2 ψ a₀ a₀)
        ((aOp (sand (X' i) (Z' i) p) : Matrix (dB × (A × A)) _ ℂ)
          - aOp (X' i p.1 * Z' i p.2)))
      nlinarith [norm_nonneg (stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1))]
    refine le_trans (Finset.sum_le_sum fun p _ => hstep p) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h := hitem1' i
    linarith
  refine ⟨PA, PB, hPA, hPB, hAk, hBk, ?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i (_ : i ∈ univ) => by rw [hitem1 i]]
    rw [show (∑ i, w i * (2 * γ i)) = 2 * ∑ i, w i * γ i from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    linarith
  · refine le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hitem2 i) (hw0 i)) ?_
    rw [Finset.sum_congr rfl fun i (_ : i ∈ univ) => mul_add (w i) (4 * γ i) _,
      Finset.sum_add_distrib,
      show (∑ i, w i * (4 * γ i)) = 4 * ∑ i, w i * γ i from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring,
      show (∑ i, w i * (2 * ∑ p : A × A,
            ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ ^ 2))
          = 2 * ∑ i, w i * ∑ p : A × A,
            ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ ^ 2 from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring]
    linarith
  · refine le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hitem3 i) (hw0 i)) ?_
    rw [Finset.sum_congr rfl fun i (_ : i ∈ univ) => mul_add (w i) (4 * γ i) _,
      Finset.sum_add_distrib,
      show (∑ i, w i * (4 * γ i)) = 4 * ∑ i, w i * γ i from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring,
      show (∑ i, w i * (8 * ∑ p : A × A,
            ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ ^ 2))
          = 8 * ∑ i, w i * ∑ p : A × A,
            ‖stateVecB ψ (X' i p.1 * Z' i p.2 - Z' i p.2 * X' i p.1)‖ ^ 2 from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring]
    linarith

end Main

/-! ## Coarse-graining -/

section Coarse

variable {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

omit [DecidableEq A] in
/-- **Coarse-graining two projective measurements the same way costs nothing.** The
state-dependent distance has no data-processing inequality, and a per-fibre triangle inequality
would cost the fibre size; what makes this free is that for *projective* families the summed
deviation and the agreement probability determine each other exactly
(`one_sub_sum_bornProb_eq`), and agreement can only increase under a coarse-graining. -/
theorem sum_xSqNorm_map_le {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (Q : POVM A dA) (Q' : POVM A dB)
    (hQ : IsPVM fun a => ((Q.mats a).val)) (hQ' : IsPVM fun a => ((Q'.mats a).val))
    (f : A → C) :
    ∑ v : C, xSqNorm ψ (((Q.map f).mats v).val) (((Q'.map f).mats v).val)
      ≤ ∑ a : A, xSqNorm ψ ((Q.mats a).val) ((Q'.mats a).val) := by
  classical
  simp only [xSqNorm_eq_tensor]
  exact (BipartiteModel.tensor ψ).sum_xSqNorm_map_le (norm_evec_eq_one hψ) Q.toIn Q'.toIn hQ.toIn
    hQ'.toIn f

end Coarse

/-! ## A deviation as the norm of one vector

`sum_avg_norm_fibre_sq` is a statement about *vectors*; this is the bridge to the cross-party
deviation, and the linearity that lets a fibre sum of vectors be read as the deviation of the
coarse-grained operators. -/

section Vector

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

theorem sum_mulVec' {ι N M : Type*} [Fintype N] (s : Finset ι) (A : ι → Matrix M N ℂ)
    (v : N → ℂ) : (∑ i ∈ s, A i) *ᵥ v = ∑ i ∈ s, (A i *ᵥ v) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Matrix.add_mulVec, ih]

theorem xSqNorm_eq_norm_evec_sq (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) :
    xSqNorm ψ A B = ‖evec (((aOp A : Matrix (dA × dB) _ ℂ) - bOp B) *ᵥ ψ)‖ ^ 2 := by
  rw [xSqNorm_eq_snorm_sq, snorm]

/-- The fibre sum of the deviation vectors is the deviation of the coarse-grained operators. -/
theorem sum_fibre_dev {ι : Type*} (ψ : dA × dB → ℂ) (s : Finset ι) (A : ι → Matrix dA dA ℂ)
    (B : ι → Matrix dB dB ℂ) :
    (∑ i ∈ s, (((aOp (A i) : Matrix (dA × dB) _ ℂ) - bOp (B i)) *ᵥ ψ))
      = ((aOp (∑ i ∈ s, A i) : Matrix (dA × dB) _ ℂ) - bOp (∑ i ∈ s, B i)) *ᵥ ψ := by
  rw [aOp_sum, bOp_sum, ← Finset.sum_sub_distrib, sum_mulVec']

end Vector

end MIPRE

end

end
