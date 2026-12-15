/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.BinaryForm
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Ternary quartics: binary forms vanishing at a point

Binary forms, in `X 0` and `X 1`, for the proof of Hilbert's theorem on ternary quartics
(`SoS.isSumSq_ternary_quartic`). For `v ∈ ℝ²`, `perpForm v = v 1 * X 0 - v 0 * X 1` vanishes on
the line through `v`.

* `SoS.TernaryQuartic.exists_eq_perpForm_mul`: a form vanishing at `v ≠ 0` is `perpForm v` times a
  form (dehomogenize to `g(t, 1)`, swapping the variables if `v 1 = 0`, factor out the root
  `v 0 / v 1`, and homogenize back).
* `SoS.TernaryQuartic.exists_eq_perpForm_sq_mul`: a nonnegative form vanishing at `v ≠ 0` is
  `perpForm v ^ 2` times a nonnegative form (write it as `A ^ 2 + B ^ 2`, by
  `SoS.exists_sq_add_sq_of_isHomogeneous_of_nonneg`, where `A` and `B` vanish at `v`), and a
  nonnegative quadratic form vanishing at `v` is `α * perpForm v ^ 2` with `α ≥ 0`.
* `SoS.TernaryQuartic.nonneg_of_perpForm_sq_mul_nonneg`: if `perpForm v ^ 2 * g ≥ 0` on `ℝ²` for
  `v ≠ 0`, then `g ≥ 0` on `ℝ²`, as `perpForm v ≠ 0` on a dense set (a zero `w` of `perpForm v`
  is the limit of `w + ε • ![v 1, -v 0]` as `ε → 0⁺`).
-/

@[expose] public section

namespace SoS.TernaryQuartic

open MvPolynomial Filter Topology

/-- The linear form `v 1 * X 0 - v 0 * X 1`, which vanishes on the line through `v`. -/
noncomputable def perpForm (v : Fin 2 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (v 1) * X 0 - C (v 0) * X 1

theorem eval_perpForm (v w : Fin 2 → ℝ) : eval w (perpForm v) = v 1 * w 0 - v 0 * w 1 := by
  simp [perpForm]

theorem isHomogeneous_perpForm (v : Fin 2 → ℝ) : (perpForm v).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)

private theorem sq_add_sq_pos {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  by_contra h
  refine hv (funext fun i ↦ ?_)
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

theorem perpForm_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : perpForm v ≠ 0 := by
  intro h
  have := congrArg (eval ![v 1, -v 0]) h
  simp [eval_perpForm] at this
  nlinarith [sq_add_sq_pos hv]

/-- The factor theorem when `v 1 ≠ 0`: the dehomogenization `g(t, 1)` has the root
`t₀ = v 0 / v 1`, so it is `(t - t₀) H(t)`, and homogenizing back gives `g = perpForm v * n`. -/
private theorem exists_eq_perpForm_mul_of_ne {g : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hg : g.IsHomogeneous (d + 1)) {v : Fin 2 → ℝ} (hv : v 1 ≠ 0) (h : eval v g = 0) :
    ∃ n : MvPolynomial (Fin 2) ℝ, n.IsHomogeneous d ∧ g = perpForm v * n := by
  set p := aeval ![(Polynomial.X : Polynomial ℝ), 1] g
  have hp : p.natDegree ≤ d + 1 := natDegree_aeval_X_one_le hg
  have hgp : p.homogenize (d + 1) = g := Polynomial.homogenize_eq_of_isHomogeneous hg rfl
  set t := v 0 / v 1
  have hroot : p.IsRoot t := by
    rw [← hgp, Polynomial.eval_homogenize hp _ hv] at h
    exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero _ hv)
  set H := p /ₘ (Polynomial.X - Polynomial.C t)
  have hH : H.natDegree ≤ d := by
    rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C t),
      Polynomial.natDegree_X_sub_C]
    omega
  refine ⟨C (v 1)⁻¹ * H.homogenize d, (Polynomial.isHomogeneous_homogenize _).C_mul _, ?_⟩
  rw [← hgp, ← Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot, add_comm,
    Polynomial.homogenize_mul _ H (Polynomial.natDegree_X_sub_C_le _) hH, Polynomial.homogenize_sub,
    Polynomial.homogenize_X one_ne_zero, Polynomial.homogenize_C, perpForm, ← mul_assoc]
  have e : C (v 1) * C (v 1)⁻¹ = (1 : MvPolynomial (Fin 2) ℝ) := by
    rw [← C_mul, mul_inv_cancel₀ hv, C_1]
  simp only [t, div_eq_mul_inv, map_mul, Nat.sub_self, pow_zero, pow_one]
  linear_combination (-(X 0) * H.homogenize d) * e

/-- A binary form of degree `d + 1` vanishing at `v ≠ 0` is `perpForm v` times a form of degree
`d`. -/
theorem exists_eq_perpForm_mul {g : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hg : g.IsHomogeneous (d + 1)) {v : Fin 2 → ℝ} (hv : v ≠ 0) (h : eval v g = 0) :
    ∃ n : MvPolynomial (Fin 2) ℝ, n.IsHomogeneous d ∧ g = perpForm v * n := by
  by_cases hv1 : v 1 ≠ 0
  · exact exists_eq_perpForm_mul_of_ne hg hv1 h
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp_all)
  let σ := Equiv.swap (0 : Fin 2) 1
  have hσ : ∀ w : Fin 2 → ℝ, (w ∘ σ) ∘ σ = w := fun w ↦ funext fun i ↦ by simp [σ]
  obtain ⟨n, hn, hgn⟩ := exists_eq_perpForm_mul_of_ne (g := rename σ g) (v := v ∘ σ)
    hg.rename_isHomogeneous (by simpa [σ] using hv0) (by rw [eval_rename, hσ, h])
  refine ⟨-rename σ n, hn.rename_isHomogeneous.neg, ?_⟩
  have hid : (σ ∘ σ : Fin 2 → Fin 2) = id := funext fun i ↦ Equiv.swap_apply_self _ _ _
  have := congrArg (rename σ) hgn
  rw [rename_rename, hid, rename_id_apply, map_mul] at this
  rw [this, perpForm, perpForm]
  simp [σ]
  ring

/-- A binary form of degree `2d + 2`, nonnegative on `ℝ²` and vanishing at `v ≠ 0`, is
`perpForm v ^ 2` times a form of degree `2d` nonnegative on `ℝ²`. -/
theorem exists_eq_perpForm_sq_mul {g : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hg : g.IsHomogeneous (2 * d + 2)) (hnn : ∀ w, 0 ≤ eval w g) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h : eval v g = 0) :
    ∃ n : MvPolynomial (Fin 2) ℝ, n.IsHomogeneous (2 * d) ∧ (∀ w, 0 ≤ eval w n) ∧
      g = perpForm v ^ 2 * n := by
  obtain ⟨A, B, hA, hB, rfl⟩ := exists_sq_add_sq_of_isHomogeneous_of_nonneg (d := d + 1)
    (by rwa [mul_add, mul_one]) fun t ↦ hnn _
  obtain ⟨hA0, hB0⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 (by simpa using h)
  obtain ⟨a, ha, rfl⟩ := exists_eq_perpForm_mul hA hv (pow_eq_zero_iff two_ne_zero |>.1 hA0)
  obtain ⟨b, hb, rfl⟩ := exists_eq_perpForm_mul hB hv (pow_eq_zero_iff two_ne_zero |>.1 hB0)
  refine ⟨a ^ 2 + b ^ 2, mul_comm d 2 ▸ (ha.pow 2).add (hb.pow 2), fun w ↦ ?_, by ring⟩
  simp only [map_add, map_pow]
  positivity

/-- A binary quadratic form, nonnegative on `ℝ²` and vanishing at `v ≠ 0`, is
`α * perpForm v ^ 2` with `α ≥ 0`. -/
theorem exists_eq_C_mul_perpForm_sq {p : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous 2)
    (hnn : ∀ w, 0 ≤ eval w p) {v : Fin 2 → ℝ} (hv : v ≠ 0) (h : eval v p = 0) :
    ∃ α : ℝ, 0 ≤ α ∧ p = C α * perpForm v ^ 2 := by
  obtain ⟨n, hn, hnn', rfl⟩ := exists_eq_perpForm_sq_mul (d := 0) hp hnn hv h
  obtain ⟨α, rfl⟩ : ∃ α, n = C α :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hn)⟩
  exact ⟨α, by simpa using hnn' 0, mul_comm _ _⟩

/-- If `perpForm v ^ 2 * g ≥ 0` on `ℝ²` for `v ≠ 0`, then `g ≥ 0` on `ℝ²`. -/
theorem nonneg_of_perpForm_sq_mul_nonneg {g : MvPolynomial (Fin 2) ℝ} {v : Fin 2 → ℝ}
    (hv : v ≠ 0) (h : ∀ w, 0 ≤ eval w (perpForm v ^ 2 * g)) (w : Fin 2 → ℝ) : 0 ≤ eval w g := by
  have key : ∀ w, eval w (perpForm v) ≠ 0 → 0 ≤ eval w g := fun w hw ↦
    nonneg_of_mul_nonneg_right (by simpa using h w) (by positivity)
  obtain hw | hw := ne_or_eq (eval w (perpForm v)) 0
  · exact key w hw
  let u : Fin 2 → ℝ := ![v 1, -v 0]
  have hlim : Tendsto (fun ε : ℝ ↦ eval (w + ε • u) g) (𝓝[>] 0) (𝓝 (eval w g)) := by
    have : Continuous fun ε : ℝ ↦ eval (w + ε • u) g := (continuous_eval g).comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ key _ ?_)
  rw [eval_perpForm] at hw ⊢
  have e : v 1 * (w + ε • u) 0 - v 0 * (w + ε • u) 1 = ε * (v 0 ^ 2 + v 1 ^ 2) := by
    simp [u]
    linear_combination hw
  rw [e]
  exact (mul_pos hε (sq_add_sq_pos hv)).ne'

end SoS.TernaryQuartic
