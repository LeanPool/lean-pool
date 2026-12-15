/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import LeanPool.AldousLyons.MIPRE.Tactics

/-!
# The state calculus on a Hilbert space

The estimates of the rigidity arguments are chains of bounds `‖T ψ‖ ≤ …` for operators `T` in
front of a fixed state `ψ`. This file is that calculus for bounded operators on any complex
inner product space:

* `Op.snorm ψ T = ‖T ψ‖`, with the triangle inequality, scalars, a bound in front and an
  isometry in front;
* `Op.Bnd T K`, the bound `‖T v‖ ≤ K ‖v‖` for every `v`, closed under sums, products and
  scalars;
* `Op.qform ψ T = Re ⟨ψ, T ψ⟩`, additive in `T`, with `‖T ψ‖² = qform ψ (T* T)`.

It is the first piece of the operator calculus of Phase 1(b) of `planning/mipco-track.md`,
which restates the matrix calculus over `H →L[ℂ] H` so that the stage analyses can be read in
any model with two commuting families of measurements. The matrix calculus of
`MIPRE/Foundations/OpBound.lean` is its instance on `EuclideanSpace ℂ N` through
`Matrix.toEuclideanCLM`, and its lemmas are proved from these.

As in the matrix calculus, the bound is a relation rather than the operator norm, and nothing
here uses the Loewner order on operators: the estimates need neither.
-/

@[expose] public section

namespace MIPRE

namespace Op

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## The bound -/

/-- `‖T v‖ ≤ K ‖v‖` for every `v`: the operator norm of `T` is at most `K`, as a relation. -/
def Bnd (T : H →L[ℂ] H) (K : ℝ) : Prop := ∀ v, ‖T v‖ ≤ K * ‖v‖

theorem Bnd.add {T T' : H →L[ℂ] H} {K L : ℝ} (h : Bnd T K) (h' : Bnd T' L) :
    Bnd (T + T') (K + L) := fun v => by
  change ‖T v + T' v‖ ≤ (K + L) * ‖v‖
  rw [add_mul]
  exact le_trans (norm_add_le _ _) (add_le_add (h v) (h' v))

theorem Bnd.sub {T T' : H →L[ℂ] H} {K L : ℝ} (h : Bnd T K) (h' : Bnd T' L) :
    Bnd (T - T') (K + L) := fun v => by
  change ‖T v - T' v‖ ≤ (K + L) * ‖v‖
  rw [add_mul]
  exact le_trans (norm_sub_le _ _) (add_le_add (h v) (h' v))

theorem Bnd.mul {T T' : H →L[ℂ] H} {K L : ℝ} (hK : 0 ≤ K) (h : Bnd T K) (h' : Bnd T' L) :
    Bnd (T * T') (K * L) := fun v => by
  change ‖T (T' v)‖ ≤ K * L * ‖v‖
  rw [mul_assoc]
  exact le_trans (h (T' v)) (mul_le_mul_of_nonneg_left (h' v) hK)

/-- An operator of norm at most `K` is bounded by `K`. -/
theorem bnd_of_norm_le {T : H →L[ℂ] H} {K : ℝ} (h : ‖T‖ ≤ K) : Bnd T K := fun v =>
  le_trans (T.le_opNorm v) (mul_le_mul_of_nonneg_right h (norm_nonneg v))

/-! ## The norm on a fixed state -/

section SNorm

variable (ψ : H)

/-- `‖T ψ‖`, for a fixed state `ψ`. -/
def snorm (T : H →L[ℂ] H) : ℝ := ‖T ψ‖

theorem snorm_nonneg (T : H →L[ℂ] H) : 0 ≤ snorm ψ T := norm_nonneg _

theorem snorm_add_le (T T' : H →L[ℂ] H) : snorm ψ (T + T') ≤ snorm ψ T + snorm ψ T' :=
  norm_add_le (T ψ) (T' ψ)

theorem snorm_sub_le (T T' : H →L[ℂ] H) : snorm ψ (T - T') ≤ snorm ψ T + snorm ψ T' :=
  norm_sub_le (T ψ) (T' ψ)

theorem snorm_sub_comm (T T' : H →L[ℂ] H) : snorm ψ (T - T') = snorm ψ (T' - T) :=
  norm_sub_rev (T ψ) (T' ψ)

theorem snorm_smul (c : ℂ) (T : H →L[ℂ] H) : snorm ψ (c • T) = ‖c‖ * snorm ψ T :=
  norm_smul c (T ψ)

theorem snorm_one (hψ : ‖ψ‖ = 1) : snorm ψ (1 : H →L[ℂ] H) = 1 := hψ

/-- A bound in front of anything. -/
theorem snorm_mul_le {T : H →L[ℂ] H} {K : ℝ} (h : Bnd T K) (T' : H →L[ℂ] H) :
    snorm ψ (T * T') ≤ K * snorm ψ T' :=
  h (T' ψ)

/-- The triangle inequality over a finite sum. -/
theorem snorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) :
    snorm ψ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, snorm ψ (f i) := by
  unfold snorm
  rw [_root_.sum_apply]
  exact norm_sum_le _ _

end SNorm

/-! ## The quadratic form -/

section QForm

variable (ψ : H)

/-- `Re ⟨ψ, T ψ⟩`. -/
def qform (T : H →L[ℂ] H) : ℝ := (⟪ψ, T ψ⟫_ℂ).re

theorem qform_add (T T' : H →L[ℂ] H) : qform ψ (T + T') = qform ψ T + qform ψ T' := by
  change (⟪ψ, T ψ + T' ψ⟫_ℂ).re = _
  rw [inner_add_right, Complex.add_re]
  rfl

theorem qform_sub (T T' : H →L[ℂ] H) : qform ψ (T - T') = qform ψ T - qform ψ T' := by
  change (⟪ψ, T ψ - T' ψ⟫_ℂ).re = _
  rw [inner_sub_right, Complex.sub_re]
  rfl

theorem qform_smul_real (r : ℝ) (T : H →L[ℂ] H) : qform ψ ((r : ℂ) • T) = r * qform ψ T := by
  change (⟪ψ, (r : ℂ) • T ψ⟫_ℂ).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul]
  rfl

theorem qform_zero : qform ψ (0 : H →L[ℂ] H) = 0 := by
  change (⟪ψ, (0 : H)⟫_ℂ).re = 0
  rw [inner_zero_right, Complex.zero_re]

theorem qform_sum {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) :
    qform ψ (∑ i ∈ s, f i) = ∑ i ∈ s, qform ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, qform_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, qform_add, ih, Finset.sum_insert hi]

theorem qform_one (hψ : ‖ψ‖ = 1) : qform ψ (1 : H →L[ℂ] H) = 1 := by
  change (⟪ψ, ψ⟫_ℂ).re = 1
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, hψ, one_pow]

/-- `Re ⟨ψ, ψ⟩ = ‖ψ‖²`. -/
theorem qform_one_eq : qform ψ (1 : H →L[ℂ] H) = ‖ψ‖ ^ 2 := by
  change (⟪ψ, ψ⟫_ℂ).re = _
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

/-- **The quadratic form of a positive operator is nonnegative.** -/
theorem qform_nonneg_of_nonneg {T : H →L[ℂ] H} (h : 0 ≤ T) :
    0 ≤ qform ψ T := by
  have := (ContinuousLinearMap.nonneg_iff_isPositive.1 h).re_inner_nonneg_right ψ
  unfold qform
  rwa [← RCLike.re_to_complex]

/-- **The quadratic form is monotone.** -/
theorem qform_mono {T T' : H →L[ℂ] H} (h : T ≤ T') :
    qform ψ T ≤ qform ψ T' := by
  have h0 := qform_nonneg_of_nonneg ψ (sub_nonneg.2 h)
  rw [qform_sub] at h0
  linarith

end QForm

/-! ## Isometries and adjoints -/

section Adjoint

variable [CompleteSpace H] (ψ : H)

/-- **An isometry preserves the norm.** -/
theorem norm_apply_of_isometry {T : H →L[ℂ] H} (h : star T * T = 1) (v : H) : ‖T v‖ = ‖v‖ :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).2
    (by rw [← ContinuousLinearMap.star_eq_adjoint]; exact h) v

theorem bnd_one_of_isometry {T : H →L[ℂ] H} (h : star T * T = 1) : Bnd T 1 := fun v => by
  rw [norm_apply_of_isometry h, one_mul]

/-- **An orthogonal projection is bounded by one.** -/
theorem bnd_one_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) : Bnd P 1 :=
  bnd_of_norm_le hP.norm_le

/-- **An operator with `T* T ≤ 1` is bounded by one**: `‖T v‖² = Re ⟨v, T* T v⟩ ≤ ‖v‖²`. -/
theorem bnd_one_of_star_mul_self_le {T : H →L[ℂ] H} (h : star T * T ≤ 1) : Bnd T 1 := by
  intro v
  have hpos : (1 - star T * T).IsPositive := ContinuousLinearMap.le_def.1 h
  have h1 := hpos.re_inner_nonneg_right v
  have hsq : ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have e : (⟪v, (1 - star T * T) v⟫_ℂ) = ⟪v, v⟫_ℂ - ⟪T v, T v⟫_ℂ := by
      change ⟪v, v - (star T) (T v)⟫_ℂ = _
      rw [inner_sub_right, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [e, map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h1
    linarith
  rw [one_mul]
  nlinarith [norm_nonneg (T v), norm_nonneg v]

/-- An isometry in front changes nothing. -/
theorem snorm_mul_of_isometry {T : H →L[ℂ] H} (h : star T * T = 1) (T' : H →L[ℂ] H) :
    snorm ψ (T * T') = snorm ψ T' :=
  norm_apply_of_isometry h (T' ψ)

/-- **Replacing an operator by an isometry it is close to, in front of anything.** If `W` and
the isometry `WD` agree on the state to within `δ`, and `WD` commutes with `Z`, then `Z W` is
within `K δ` of `Z`, where `K` bounds `Z`. -/
theorem snorm_mul_swap {W WD Z : H →L[ℂ] H} {δ K : ℝ} (hWD : star WD * WD = 1)
    (hcomm : WD * Z = Z * WD) (hZ : Bnd Z K) (hK : 0 ≤ K) (hd : snorm ψ (W - WD) ≤ δ) :
    snorm ψ (Z * W) ≤ snorm ψ Z + K * δ := by
  have hsplit : Z * W = Z * (W - WD) + WD * Z := by
    rw [hcomm]
    noncomm_ring
  calc snorm ψ (Z * W) ≤ snorm ψ (Z * (W - WD)) + snorm ψ (WD * Z) := by
        rw [hsplit]; exact snorm_add_le ψ _ _
    _ ≤ K * δ + snorm ψ Z := by
        refine add_le_add ?_ (le_of_eq (snorm_mul_of_isometry ψ hWD Z))
        exact le_trans (snorm_mul_le ψ hZ _) (mul_le_mul_of_nonneg_left hd hK)
    _ = snorm ψ Z + K * δ := by ring

/-- **The squared state norm is the quadratic form of `T* T`.** -/
theorem snorm_sq_eq_qform (T : H →L[ℂ] H) : snorm ψ T ^ 2 = qform ψ (star T * T) := by
  change ‖T ψ‖ ^ 2 = (⟪ψ, (star T) (T ψ)⟫_ℂ).re
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]

end Adjoint

end Op

end MIPRE

end
