/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Pencil

/-!
# A grid of simple intersections and exceptional parameters
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

/-! Deform from the grid (xⁿ−1, yⁿ−1). A bad projective zero of
the pencil is a common zero on Z = 0 or a point where the affine
Jacobian vanishes. The grid gives a degree 3n reduction by hand. -/

variable {n : ℕ} {f g : CForm} {S : Set ℂ} {z : S → Coord}

/-- The complex form cutting out a grid of roots of unity in one affine coordinate. -/
def grid (n : ℕ) (i : Fin 3) : CForm := X i ^ n - X 2 ^ n
/-- Join a grid form to the form `f` by adding the complex multiple `t f`. -/
def pencil (n : ℕ) (i : Fin 3) (f : CForm) (t : ℂ) := grid n i + C t * f
/-- Jacobian determinant with respect to the first two homogeneous coordinates. -/
def jac (f g : CForm) :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

theorem grid_deg (n : ℕ) (i : Fin 3) : (grid n i).IsHomogeneous n :=
  (isHomogeneous_X_pow _ _).sub (isHomogeneous_X_pow _ _)
theorem pencil_deg (hf : f.IsHomogeneous n) (i : Fin 3) (t : ℂ) :
    (pencil n i f t).IsHomogeneous n := (grid_deg _ _).add (hf.C_mul _)
theorem jac_deg (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) :
    (jac f g).IsHomogeneous (n - 1 + (n - 1)) :=
  (hf.pderiv.mul hg.pderiv).sub (hf.pderiv.mul hg.pderiv)

/-- A common zero of the pencil is at infinity or has zero affine Jacobian. -/
def Bad (n : ℕ) (f g : CForm) (t : ℂ) (v : Coord) : Prop :=
  eval v (pencil n 0 f t) = 0 ∧ eval v (pencil n 1 g t) = 0 ∧
  v 2 * eval v (jac (pencil n 0 f t) (pencil n 1 g t)) = 0

/-- Parameters for which a nonzero homogeneous vector witnesses a bad intersection. -/
def bad (n : ℕ) (f g : CForm) : Set ℂ := {t | ∃ v, v ≠ 0 ∧ Bad n f g t v}

theorem jac_pencil (t : ℂ) :
    jac (pencil n 0 f t) (pencil n 1 g t) = jac (grid n 0) (grid n 1) +
      C t * (jac f (grid n 1) + jac (grid n 0) g) + C t ^ 2 * jac f g := by
  simp only [jac, pencil, map_add, pderiv_C_mul]
  ring

theorem jac_grid (v : Coord) :
    eval v (jac (grid n 0) (grid n 1)) =
      (n : ℂ) ^ 2 * v 0 ^ (n - 1) * v 1 ^ (n - 1) := by
  simp [jac, grid, pderiv_X]
  ring

theorem grid_product (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (h : ∀ i : S, Bad n f g i.val (z i)) :
    Relation S z (3 * n) (X 0 ^ n * X 1 ^ n * X 2 ^ n) := by
  let d : CForm := C ((n : ℂ) ^ 2)⁻¹ * (X 0 * X 1 * X 2 ^ n)
  have hd : d.IsHomogeneous (1 + 1 + n) := (((isHomogeneous_X _ _).mul
    (isHomogeneous_X _ _)).mul (isHomogeneous_X_pow _ _)).C_mul _
  have eg : d * jac (grid n 0) (grid n 1) =
      X 0 ^ n * X 1 ^ n * X 2 ^ n := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul, jac_grid]
    simp only [d, map_mul, eval_C, eval_X, map_pow]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hh (i : Fin 3) : v i ^ (n - 1) * v i = v i ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    field_simp
    linear_combination (v 2 ^ n * v 1 ^ (n - 1) * v 1) * hh 0 + (v 2 ^ n * v 0 ^ n) * hh 1
  have em : 3 * n = 1 + 1 + n + (n - 1 + (n - 1)) := by omega
  rw [← eg, em]
  refine ⟨d * (jac f (grid n 1) + jac (grid n 0) g), d * jac f g,
    hd.mul ((jac_deg hf (grid_deg _ _)).add (jac_deg (grid_deg _ _) hg)),
      hd.mul (jac_deg hf hg), ?_⟩
  intro i
  have hz := (h i).2.2
  rw [jac_pencil] at hz
  have hd0 : eval (z i) d * eval (z i) (jac (grid n 0) (grid n 1) +
      C i.val * (jac f (grid n 1) + jac (grid n 0) g) + C i.val ^ 2 * jac f g) = 0 := by
    rcases mul_eq_zero.mp hz with he|he
    · simp [d, he, zero_pow hn.ne']
    · rw [he, mul_zero]
  simp only [map_add, map_mul, map_pow, eval_C] at hd0 ⊢
  linear_combination hd0

theorem finite_exceptional (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) :
    (bad n f g).Finite := by
  choose z hz hb using fun i : bad n f g => i.property
  have h0 : ∀ j : Fin 3, Relation _ z n (grid n j) := by
    intro j
    fin_cases j
    · refine ⟨f, 0, hf, isHomogeneous_zero _ _ _, fun i => ?_⟩
      simpa only [pencil, map_add, map_mul, eval_C, map_zero, mul_zero, add_zero] using! (hb i).1
    · refine ⟨g, 0, hg, isHomogeneous_zero _ _ _, fun i => ?_⟩
      simpa only [pencil, map_add, map_mul, eval_C, map_zero, mul_zero, add_zero] using! (hb i).2.1
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by simp [grid]⟩
  have diff (i j : Fin 3) : Relation _ z n (X i ^ n - X j ^ n) := by
    obtain ⟨a, b, ha, hb, h⟩ := h0 i
    obtain ⟨c, d, hc, hd, h'⟩ := h0 j
    refine ⟨a - c, b - d, ha.sub hc, hb.sub hd, fun x => ?_⟩
    specialize h x
    specialize h' x
    simp only [grid, map_sub] at h h' ⊢
    linear_combination h - h'
  apply finite_from_powers (m := 3 * n) hz
  intro j
  have hom (i : Fin 3) : (X i ^ n : CForm).IsHomogeneous n := isHomogeneous_X_pow _ _
  have H := ((diff j 0).mul ((hom j).mul (hom j))).add
    (((diff j 1).mul ((hom 0).mul (hom j))).add ((diff j 2).mul ((hom 0).mul (hom 1))))
  rw [show n + n + n = 3 * n by omega] at H
  convert H.add (grid_product hn hf hg hb) using 1
  rw [mul_comm 3, pow_mul]
  ring

theorem zero_good (hn : 0 < n) (f g : CForm) : 0 ∉ bad n f g := by
  rintro ⟨v, hv, h1, h2, h3⟩
  simp only [pencil, map_zero, zero_mul, add_zero, jac_grid] at h1 h2 h3
  simp only [grid, map_sub, map_pow, eval_X, sub_eq_zero] at h1 h2
  have hp : v 2 ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at h1 h2
    exact hv (funext fun i => by
      fin_cases i
      · exact eq_zero_of_pow_eq_zero h1
      · exact eq_zero_of_pow_eq_zero h2
      · exact he)
  have hq (i : Fin 3) (hi : v i ^ n = v 2 ^ n) : v i ≠ 0 :=
    fun e => (pow_ne_zero n hp) (hi.symm.trans (by rw [e, zero_pow hn.ne']))
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact mul_ne_zero hp (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn')
    (pow_ne_zero _ (hq 0 h1))) (pow_ne_zero _ (hq 1 h2))) h3

end ForgetDB.Harmonics.Signed.Gichev
