/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Lifts to the line of the action of `GL(2, ℝ)` on the circle

An invertible real matrix permutes the half-lines of `ℝ² = ℂ`, hence acts on the unit circle. A map
`f : ℝ → ℝ` lifts this action along the covering `t ↦ exp(2πit)` when, for every `t`, the vector
`A(exp(2πit))` is a positive multiple of `exp(2πif(t))` (`IsCircleLift`).

## Main results

* `isCoveringMap_circleCover`: `t ↦ exp(2πit)` is a covering of the circle;
* `exists_homeomorph_isCircleLift`: the action of an invertible matrix lifts to a homeomorphism of
  `ℝ`, with a prescribed value at one point;
* `isCircleLift_unique`: such a lift is determined by its value at one point;
* `eq_one_of_isCircleLift_id`: a matrix of determinant `±1` whose action lifts to the identity
  is `1`.
-/

@[expose] public noncomputable section

namespace LeanPool.UniversalCoverSL2R

/-! ## The exponential covering of the circle -/

/-- The map `t ↦ exp(2πit)` with values in `ℂ`. -/
def unitExp (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

lemma unitExp_zero : unitExp 0 = 1 := by simp [unitExp]

lemma unitExp_add (s t : ℝ) : unitExp (s + t) = unitExp s * unitExp t := by
  rw [unitExp, unitExp, unitExp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_unitExp (t : ℝ) : ‖unitExp t‖ = 1 := by
  rw [unitExp, show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_unitExp : Continuous unitExp := by
  unfold unitExp
  fun_prop

lemma unitExp_ne_zero (t : ℝ) : unitExp t ≠ 0 := Complex.exp_ne_zero _

lemma unitExp_half : unitExp (1 / 2) = -1 := by
  rw [unitExp, show (2 * Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I : ℂ) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

lemma unitExp_add_half (t : ℝ) : unitExp (t + 1 / 2) = -unitExp t := by
  rw [unitExp_add, unitExp_half, mul_neg_one]

lemma unitExp_eq_iff (s t : ℝ) : unitExp s = unitExp t ↔ ∃ n : ℤ, s = t + n := by
  rw [unitExp, unitExp, Complex.exp_eq_exp_iff_exists_int]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h2 : (2 * Real.pi * Complex.I : ℂ) * s = 2 * Real.pi * Complex.I * (t + n) := by
      linear_combination h
    exact_mod_cast mul_left_cancel₀ hpi h2
  · rw [h]
    push_cast
    ring

/-- Two points of the unit circle on the same half-line are equal. -/
lemma unitExp_eq_of_eq_mul {c : ℝ} (hc : 0 < c) {s t : ℝ} (h : unitExp s = c * unitExp t) :
    unitExp s = unitExp t := by
  have h2 := congrArg norm h
  rw [norm_mul, norm_unitExp, norm_unitExp, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
    at h2
  rw [h, ← h2, Complex.ofReal_one, one_mul]

/-- The covering `t ↦ exp(2πit)` of the circle by the line. -/
def circleCover (t : ℝ) : Circle := ⟨unitExp t, mem_sphere_zero_iff_norm.2 (norm_unitExp t)⟩

lemma circleCover_eq_exp (t : ℝ) : circleCover t = Circle.exp (2 * Real.pi * t) := by
  apply Circle.ext
  rw [Circle.coe_exp]
  change unitExp t = _
  rw [unitExp]
  push_cast
  rfl

/-- `t ↦ exp(2πit)` is a covering of the circle. -/
theorem isCoveringMap_circleCover : IsCoveringMap circleCover := by
  have h : circleCover = Circle.exp ∘ Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne' := by
    ext t
    rw [circleCover_eq_exp]
    rfl
  rw [h]
  exact Circle.isCoveringMap_exp.comp_homeomorph _

lemma continuous_circleCover : Continuous circleCover := isCoveringMap_circleCover.continuous

lemma circleCover_surjective : Function.Surjective circleCover := fun z =>
  ⟨(z : ℂ).arg / (2 * Real.pi), by
    rw [circleCover_eq_exp, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩

lemma circleCover_intCast (n : ℤ) : circleCover n = 1 := by
  refine Circle.ext ?_
  change unitExp n = 1
  rw [← unitExp_zero]
  exact (unitExp_eq_iff _ _).2 ⟨n, by simp⟩

/-- The direction `z / ‖z‖` of a nonzero complex number. -/
def direction (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])⟩

lemma coe_direction (z : ℂ) (hz : z ≠ 0) : (direction z hz : ℂ) = z / ‖z‖ := rfl

lemma circleCover_eq_direction_iff {z : ℂ} (hz : z ≠ 0) (s : ℝ) :
    circleCover s = direction z hz ↔ ∃ c : ℝ, 0 < c ∧ z = c * unitExp s := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  constructor
  · intro h
    have h2 : unitExp s = z / ‖z‖ := congrArg (fun w : Circle => (w : ℂ)) h
    exact ⟨‖z‖, norm_pos_iff.2 hz, by rw [h2, mul_div_cancel₀ _ hn]⟩
  · rintro ⟨c, hc, h⟩
    apply Circle.ext
    have h2 : ‖z‖ = c := by
      rw [h, norm_mul, norm_unitExp, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [coe_direction, h2]
    change unitExp s = _
    rw [h, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc.ne')]

lemma continuous_direction {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => direction (f x) (h x) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun x => f x / (‖f x‖ : ℂ)
  exact hf.div (Complex.continuous_ofReal.comp hf.norm)
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h x))

/-! ## The action of a real matrix on the plane and on the circle -/

/-- The linear action of a real matrix on `ℂ ≃ ℝ²`. -/
def matrixAction (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : ℂ :=
  ⟨A 0 0 * z.re + A 0 1 * z.im, A 1 0 * z.re + A 1 1 * z.im⟩

lemma matrixAction_one (z : ℂ) : matrixAction 1 z = z := by simp [matrixAction]

lemma matrixAction_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    matrixAction (A * B) z = matrixAction A (matrixAction B z) := by
  apply Complex.ext <;> simp only [matrixAction, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matrixAction_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (z : ℂ) :
    matrixAction A (c * z) = c * matrixAction A z := by
  apply Complex.ext <;>
    simp only [matrixAction, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> ring

lemma matrixAction_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    matrixAction A (-z) = -matrixAction A z := by
  apply Complex.ext <;> simp only [matrixAction, Complex.neg_re, Complex.neg_im] <;> ring

lemma matrixAction_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    matrixAction A z ≠ 0 := by
  intro h
  have h2 : matrixAction (A.adjugate * A) z = 0 := by
    rw [matrixAction_mul, h]
    simp [matrixAction, Complex.ext_iff]
  rw [Matrix.adjugate_mul, Matrix.det_fin_two] at h2
  rw [Matrix.det_fin_two] at hA
  apply hz
  have hr := congrArg Complex.re h2
  have hi := congrArg Complex.im h2
  simp only [matrixAction, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.zero_re, Complex.zero_im, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    mul_zero, zero_mul, add_zero, one_ne_zero, zero_add] at hr hi
  exact Complex.ext ((mul_eq_zero.1 hr).resolve_left hA) ((mul_eq_zero.1 hi).resolve_left hA)

lemma continuous_matrixAction (A : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (matrixAction A) := by
  have h : matrixAction A = fun z : ℂ => ((A 0 0 * z.re + A 0 1 * z.im : ℝ) : ℂ) +
      (A 1 0 * z.re + A 1 1 * z.im : ℝ) * Complex.I := by
    ext z
    simp [matrixAction, Complex.ext_iff]
  rw [h]
  fun_prop

/-- `f` lifts to `ℝ` the action of the real matrix `A` on the circle of the half-lines: for every
`t`, `A(exp(2πit))` is a positive multiple of `exp(2πif(t))`. -/
def IsCircleLift (A : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t, ∃ c : ℝ, 0 < c ∧ matrixAction A (unitExp t) = c * unitExp (f t)

lemma IsCircleLift.comp {A B : Matrix (Fin 2) (Fin 2) ℝ} {f g : ℝ → ℝ} (hA : IsCircleLift A f)
    (hB : IsCircleLift B g) : IsCircleLift (A * B) (f ∘ g) := by
  intro t
  obtain ⟨c, hc, h⟩ := hB t
  obtain ⟨d, hd, h'⟩ := hA (g t)
  refine ⟨c * d, mul_pos hc hd, ?_⟩
  rw [matrixAction_mul, h, matrixAction_smul, h', Function.comp_apply]
  push_cast
  ring

lemma IsCircleLift.symm {A B : Matrix (Fin 2) (Fin 2) ℝ} (hBA : B * A = 1) {f : ℝ ≃ₜ ℝ}
    (h : IsCircleLift A f) : IsCircleLift B f.symm := by
  intro t
  obtain ⟨c, hc, h'⟩ := h (f.symm t)
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  rw [Homeomorph.apply_symm_apply] at h'
  have h2 : matrixAction B (matrixAction A (unitExp (f.symm t))) = unitExp (f.symm t) := by
    rw [← matrixAction_mul, hBA, matrixAction_one]
  rw [h', matrixAction_smul] at h2
  rw [← h2, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
    one_mul]

lemma isCircleLift_iff {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (f : ℝ → ℝ) :
    IsCircleLift A f ↔ ∀ t, circleCover (f t) =
      direction (matrixAction A (unitExp t)) (matrixAction_ne_zero hA (unitExp_ne_zero t)) :=
  forall_congr' fun _ => (circleCover_eq_direction_iff _ _).symm

lemma isCircleLift_one_iff (f : ℝ → ℝ) : IsCircleLift 1 f ↔ ∀ t, ∃ n : ℤ, f t = t + n := by
  refine forall_congr' fun t => ?_
  rw [matrixAction_one, ← unitExp_eq_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    exact (unitExp_eq_of_eq_mul hc h).symm
  · intro h
    exact ⟨1, one_pos, by rw [h, Complex.ofReal_one, one_mul]⟩

/-- A continuous lift of the identity is a translation by an integer. -/
lemma isCircleLift_one_translation {f : ℝ → ℝ} (hf : Continuous f) (h : IsCircleLift 1 f) :
    ∃ n : ℤ, ∀ t, f t = t + n := by
  choose n hn using (isCircleLift_one_iff f).1 h
  have hc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun k : ℤ => (k : ℝ)) ∘ n = fun t => f t - t := by
      ext t
      simp [hn t]
    rw [this]
    exact hf.sub continuous_id
  exact ⟨n 0, fun t => by rw [hn t, hc.isConst_of_preconnectedSpace t 0]⟩

/-- The action of an invertible matrix lifts to a continuous map taking `t₀` to `s` when
`A(exp(2πit₀))` is a positive multiple of `exp(2πis)`. -/
lemma exists_continuous_isCircleLift {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {t₀ s : ℝ}
    (hs : ∃ c : ℝ, 0 < c ∧ matrixAction A (unitExp t₀) = c * unitExp s) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f t₀ = s ∧ IsCircleLift A f := by
  obtain ⟨F, ⟨h0, h1⟩, -⟩ := isCoveringMap_circleCover.existsUnique_continuousMap_lifts
    ⟨fun t => direction (matrixAction A (unitExp t)) (matrixAction_ne_zero hA (unitExp_ne_zero t)),
      continuous_direction ((continuous_matrixAction A).comp continuous_unitExp) _⟩ t₀ s
    ((circleCover_eq_direction_iff (matrixAction_ne_zero hA (unitExp_ne_zero t₀)) s).2 hs)
  exact ⟨F, F.continuous, h0, (isCircleLift_iff hA F).2 (congrFun h1)⟩

/-- The action of an invertible matrix lifts to a homeomorphism of `ℝ` taking `t₀` to `s` when
`A(exp(2πit₀))` is a positive multiple of `exp(2πis)`. -/
lemma exists_homeomorph_isCircleLift {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {t₀ s : ℝ}
    (hs : ∃ c : ℝ, 0 < c ∧ matrixAction A (unitExp t₀) = c * unitExp s) :
    ∃ f : ℝ ≃ₜ ℝ, f t₀ = s ∧ IsCircleLift A f := by
  have hAB : A * A⁻¹ = 1 := A.mul_nonsing_inv (isUnit_iff_ne_zero.2 hA)
  have hBA : A⁻¹ * A = 1 := A.nonsing_inv_mul (isUnit_iff_ne_zero.2 hA)
  have hB : (A⁻¹).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hBA
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  obtain ⟨f, hf, hf0, hfl⟩ := exists_continuous_isCircleLift hA hs
  have hs' : ∃ c : ℝ, 0 < c ∧ matrixAction A⁻¹ (unitExp s) = c * unitExp t₀ := by
    obtain ⟨c, hc, h⟩ := hs
    refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    have h2 : matrixAction A⁻¹ (matrixAction A (unitExp t₀)) = unitExp t₀ := by
      rw [← matrixAction_mul, hBA, matrixAction_one]
    rw [h, matrixAction_smul] at h2
    rw [← h2, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
      one_mul]
  obtain ⟨g, hg, hg0, hgl⟩ := exists_continuous_isCircleLift hB hs'
  have key : ∀ {F G : ℝ → ℝ} {C D : Matrix (Fin 2) (Fin 2) ℝ} {a : ℝ}, Continuous F →
      Continuous G → C * D = 1 → IsCircleLift C F → IsCircleLift D G → F (G a) = a →
      ∀ t, F (G t) = t := by
    intro F G C D a hF hG hCD h1 h2 ha t
    have h3 := h1.comp h2
    rw [hCD] at h3
    obtain ⟨n, hn⟩ := isCircleLift_one_translation (hF.comp hG) h3
    simp only [Function.comp_apply] at hn
    have h4 := hn a
    rw [ha] at h4
    rw [hn t]
    linarith
  exact ⟨⟨⟨f, g, key hg hf hBA hgl hfl (by rw [hf0, hg0]), key hf hg hAB hfl hgl
    (by rw [hg0, hf0])⟩, hf, hg⟩, hf0, hfl⟩

/-- Two lifts of the same action with a common value are equal. -/
lemma isCircleLift_unique {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {f g : ℝ ≃ₜ ℝ}
    (hf : IsCircleLift A f) (hg : IsCircleLift A g) {t₀ : ℝ} (h : f t₀ = g t₀) : f = g := by
  have hBA : A⁻¹ * A = 1 := A.nonsing_inv_mul (isUnit_iff_ne_zero.2 hA)
  have h1 := (hg.symm hBA).comp hf
  rw [hBA] at h1
  obtain ⟨n, hn⟩ := isCircleLift_one_translation (g.symm.continuous.comp f.continuous) h1
  simp only [Function.comp_apply] at hn
  have h2 := hn t₀
  rw [h, g.symm_apply_apply] at h2
  ext t
  rw [← g.symm_apply_eq, hn t]
  linarith

/-- A matrix which acts trivially on the half-lines is a positive scalar. -/
lemma eq_smul_one_of_isCircleLift_id {A : Matrix (Fin 2) (Fin 2) ℝ} (h : IsCircleLift A id) :
    ∃ k : ℝ, 0 < k ∧ A = k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have key : ∀ z : ℂ, z ≠ 0 → ∃ k : ℝ, 0 < k ∧ matrixAction A z = k * z := by
    intro z hz
    obtain ⟨t, ht⟩ := circleCover_surjective (direction z hz)
    obtain ⟨c, hc, h1⟩ := (circleCover_eq_direction_iff hz t).1 ht
    obtain ⟨k, hk, h2⟩ := h t
    refine ⟨k, hk, ?_⟩
    rw [h1, matrixAction_smul, h2, id_eq]
    ring
  obtain ⟨k, hk, h1⟩ := key 1 one_ne_zero
  obtain ⟨l, -, h2⟩ := key Complex.I Complex.I_ne_zero
  obtain ⟨m, -, h3⟩ := key (1 + Complex.I) (by simp [Complex.ext_iff])
  simp only [matrixAction, Complex.ext_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
    mul_one, mul_zero, add_zero, zero_add, Complex.ofReal_re, Complex.ofReal_im] at h1 h2 h3
  refine ⟨k, hk, ?_⟩
  have h4 : A 1 1 = k := by linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1.1, h1.2, h2.1, h4]

/-- A matrix of determinant `±1` which acts trivially on the half-lines is the identity. -/
lemma eq_one_of_isCircleLift_id {A : Matrix (Fin 2) (Fin 2) ℝ} (h : IsCircleLift A id)
    (hA : A.det = 1 ∨ A.det = -1) : A = 1 := by
  obtain ⟨k, hk, rfl⟩ := eq_smul_one_of_isCircleLift_id h
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hA
  have h1 : k = 1 := by
    rcases hA with h | h
    · nlinarith
    · nlinarith
  rw [h1, one_smul]

end LeanPool.UniversalCoverSL2R
