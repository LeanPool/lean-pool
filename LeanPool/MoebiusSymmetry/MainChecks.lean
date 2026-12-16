/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.MainDefs
public import LeanPool.MoebiusSymmetry.SharpStatements
public import LeanPool.MoebiusSymmetry.HorizStatements
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Sanity checks for the definitions of `MainDefs.lean`

* `mobius_coe`, `mobius_infty`, `antiMobius_coe`, `antiMobius_infty`: the maps on the sphere are the
  expected fractional linear ones, including at poles and at `∞`.
* `eval_pullback`: `pullback` is substitution with denominators cleared.
* `pullback_pullback` and its three anti-holomorphic versions: the action composes correctly, so
  `IsSymmetry` defines a group, `symmetryGroup`.
* `pullback_dilation`, `antiPullback_dilation`, `pullback_inversion`, `antiPullback_inversion`: on
  the normal forms the action is `rotate` and `antiSwap` (M1), `invAct` and `hAct` (M6).
* `IsSymmetry.mem_sphereCurve_iff`: a symmetry preserves the real points on the sphere,
  `∞` included.
* `sharpness`: `sharpPoly` with `sharpGroup` (M3) satisfies the sharpness half of the main theorem,
  so the hypotheses of the bound are not vacuous.
-/

@[expose] public section

namespace MoebiusSymmetry.Main

open MvPolynomial OnePoint
open CurveSymmetry (rotate exponent dilationMatrix inversionMatrix)

/-! ## The maps on the sphere -/

theorem mobius_coe (g : GL (Fin 2) ℂ) (z : ℂ) :
    mobius g (z : OnePoint ℂ) = if g 1 0 * z + g 1 1 = 0 then ∞
      else ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) :=
  OnePoint.smul_some_eq_ite

theorem mobius_infty (g : GL (Fin 2) ℂ) :
    mobius g ∞ = if g 1 0 = 0 then ∞ else (g 0 0 / g 1 0 : ℂ) :=
  OnePoint.smul_infty_eq_ite g

theorem conj_coe (z : ℂ) : conj (z : OnePoint ℂ) = (star z : ℂ) := rfl

theorem conj_infty : conj ∞ = ∞ := rfl

theorem antiMobius_coe (g : GL (Fin 2) ℂ) (z : ℂ) :
    antiMobius g (z : OnePoint ℂ) = if g 1 0 * star z + g 1 1 = 0 then ∞
      else ((g 0 0 * star z + g 0 1) / (g 1 0 * star z + g 1 1) : ℂ) :=
  mobius_coe g (star z)

theorem antiMobius_infty (g : GL (Fin 2) ℂ) :
    antiMobius g ∞ = if g 1 0 = 0 then ∞ else (g 0 0 / g 1 0 : ℂ) :=
  mobius_infty g

/-- The matrix with conjugate coefficients. -/
noncomputable def bar (g : GL (Fin 2) ℂ) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g

theorem bar_apply (g : GL (Fin 2) ℂ) (i j : Fin 2) : bar g i j = star (g i j) := rfl

theorem bar_mul (g h : GL (Fin 2) ℂ) : bar (g * h) = bar g * bar h := map_mul _ g h

theorem bar_bar (g : GL (Fin 2) ℂ) : bar (bar g) = g := by
  ext i j; simp [bar_apply]

theorem mobius_mul (g h : GL (Fin 2) ℂ) : mobius (g * h) = mobius g * mobius h :=
  map_mul _ g h

theorem mobius_one : mobius 1 = 1 := map_one _

theorem conj_mul_conj : conj * conj = 1 := by
  ext p; cases p using OnePoint.rec <;> simp [conj]

theorem conj_mul_mobius (g : GL (Fin 2) ℂ) : conj * mobius g = mobius (bar g) * conj := by
  ext p
  simp only [Equiv.Perm.mul_apply]
  cases p using OnePoint.rec with
  | infty =>
    rw [conj_infty, mobius_infty, mobius_infty]
    simp only [bar_apply, star_eq_zero]
    split_ifs with h
    · rfl
    · rw [conj_coe, star_div₀]
  | coe z =>
    rw [conj_coe, mobius_coe, mobius_coe]
    simp only [bar_apply, ← star_mul', ← star_add, star_eq_zero]
    split_ifs with h
    · rfl
    · rw [conj_coe, star_div₀]

/-! ## The action is substitution with denominators cleared -/

/-- Bidegree at most `(n, n)`. -/
def BiDeg (n : ℕ) (P : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ i : Fin 2, P.degreeOf i ≤ n

theorem BiDeg.le {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ P.support) (i : Fin 2) : s i ≤ n :=
  (monomial_le_degreeOf i hs).trans (hP i)

/-- Bidegree at most `(a, b)`. -/
def BiDeg₂ (a b : ℕ) (P : MvPolynomial (Fin 2) ℂ) : Prop :=
  P.degreeOf 0 ≤ a ∧ P.degreeOf 1 ≤ b

theorem BiDeg.toBiDeg₂ {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) :
    BiDeg₂ n n P :=
  ⟨hP 0, hP 1⟩

theorem BiDeg₂.toBiDeg {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg₂ n n P) :
    BiDeg n P := by
  intro i
  fin_cases i
  · exact hP.1
  · exact hP.2

/-- Evaluation of the bihomogeneous form of bidegree `(a, b)` attached to `P`. -/
noncomputable def homEval₂ (a b : ℕ) (P : MvPolynomial (Fin 2) ℂ) (u₀ u₁ v₀ v₁ : ℂ) : ℂ :=
  ∑ s ∈ P.support, P.coeff s * (u₀ ^ s 0 * u₁ ^ (a - s 0)) * (v₀ ^ s 1 * v₁ ^ (b - s 1))

/-- The bihomogeneous form of bidegree `(n, n)` attached to `P`. -/
noncomputable def homEval (n : ℕ) (P : MvPolynomial (Fin 2) ℂ) (u₀ u₁ v₀ v₁ : ℂ) : ℂ :=
  homEval₂ n n P u₀ u₁ v₀ v₁

theorem eval_substitute₂ (a b : ℕ) (g : GL (Fin 2) ℂ) (U V P : MvPolynomial (Fin 2) ℂ)
    (w : Fin 2 → ℂ) :
    eval w (substitute₂ a b g U V P) =
      homEval₂ a b P (g 0 0 * eval w U + g 0 1) (g 1 0 * eval w U + g 1 1)
        (star (g 0 0) * eval w V + star (g 0 1)) (star (g 1 0) * eval w V + star (g 1 1)) := by
  simp only [substitute₂, homEval₂, map_sum, map_mul, map_pow, map_add, eval_C]

theorem eval_substitute (n : ℕ) (g : GL (Fin 2) ℂ) (U V P : MvPolynomial (Fin 2) ℂ)
    (w : Fin 2 → ℂ) :
    eval w (substitute n g U V P) =
      homEval n P (g 0 0 * eval w U + g 0 1) (g 1 0 * eval w U + g 1 1)
        (star (g 0 0) * eval w V + star (g 0 1)) (star (g 1 0) * eval w V + star (g 1 1)) :=
  eval_substitute₂ n n g U V P w

theorem homEval₂_of_ne {a b : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg₂ a b P)
    {u₀ u₁ v₀ v₁ : ℂ}
    (hu : u₁ ≠ 0) (hv : v₁ ≠ 0) :
    homEval₂ a b P u₀ u₁ v₀ v₁ = u₁ ^ a * v₁ ^ b * eval ![u₀ / u₁, v₀ / v₁] P := by
  rw [eval_eq', homEval₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h0 : u₁ ^ a = u₁ ^ (a - s 0) * u₁ ^ s 0 := by
    rw [← pow_add, Nat.sub_add_cancel ((monomial_le_degreeOf 0 hs).trans hP.1)]
  have h1 : v₁ ^ b = v₁ ^ (b - s 1) * v₁ ^ s 1 := by
    rw [← pow_add, Nat.sub_add_cancel ((monomial_le_degreeOf 1 hs).trans hP.2)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
  rw [h0, h1]
  field_simp

theorem homEval_of_ne {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) {u₀ u₁ v₀ v₁ : ℂ}
    (hu : u₁ ≠ 0) (hv : v₁ ≠ 0) :
    homEval n P u₀ u₁ v₀ v₁ = (u₁ * v₁) ^ n * eval ![u₀ / u₁, v₀ / v₁] P := by
  rw [mul_pow]
  exact homEval₂_of_ne hP.toBiDeg₂ hu hv

theorem pullback₂_self (n : ℕ) (g : GL (Fin 2) ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    pullback₂ n n g P = pullback n g P := rfl

theorem eval_pullback₂ {a b : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg₂ a b P)
    (g : GL (Fin 2) ℂ) {x y : ℂ} (hx : g 1 0 * x + g 1 1 ≠ 0)
    (hy : star (g 1 0) * y + star (g 1 1) ≠ 0) :
    eval ![x, y] (pullback₂ a b g P) =
      (g 1 0 * x + g 1 1) ^ a * (star (g 1 0) * y + star (g 1 1)) ^ b *
        eval ![(g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1),
          (star (g 0 0) * y + star (g 0 1)) / (star (g 1 0) * y + star (g 1 1))] P := by
  rw [pullback₂, eval_substitute₂]
  simpa using homEval₂_of_ne hP (by simpa using hx) (by simpa using hy)

/-- `(g^* P)(x, y) = (c x + d)ⁿ ((conj c) y + (conj d))ⁿ P(g x, (conj g) y)` away from the poles. -/
theorem eval_pullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g : GL (Fin 2) ℂ) {x y : ℂ} (hx : g 1 0 * x + g 1 1 ≠ 0)
    (hy : star (g 1 0) * y + star (g 1 1) ≠ 0) :
    eval ![x, y] (pullback n g P) =
      ((g 1 0 * x + g 1 1) * (star (g 1 0) * y + star (g 1 1))) ^ n *
        eval ![(g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1),
          (star (g 0 0) * y + star (g 0 1)) / (star (g 1 0) * y + star (g 1 1))] P := by
  rw [mul_pow, ← pullback₂_self]
  exact eval_pullback₂ hP.toBiDeg₂ g hx hy

/-! ## Composition -/

/-- Two polynomials that agree where a nonzero polynomial does not vanish are equal. -/
theorem eq_of_eval_eq {D L R : MvPolynomial (Fin 2) ℂ} (hD : D ≠ 0)
    (h : ∀ x y : ℂ, eval ![x, y] D ≠ 0 → eval ![x, y] L = eval ![x, y] R) : L = R := by
  have hz : D * (L - R) = 0 := by
    refine MvPolynomial.funext fun w => ?_
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [map_mul, map_sub, map_zero]
    by_cases h0 : eval w D = 0
    · rw [h0, zero_mul]
    · rw [hw] at h0 ⊢
      rw [h _ _ h0, sub_self, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hD)

theorem linear_ne_zero {c d : ℂ} (h : c ≠ 0 ∨ d ≠ 0) (i : Fin 2) :
    (C c * X i + C d : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h0
  have e0 := congrArg (eval fun _ => (0 : ℂ)) h0
  have e1 := congrArg (eval fun _ => (1 : ℂ)) h0
  simp only [map_add, map_mul, eval_C, eval_X, mul_zero, zero_add, mul_one, map_zero] at e0 e1
  rw [e0, add_zero] at e1
  exact h.elim (fun hc => hc e1) (fun hd => hd e0)

theorem row_ne_zero (g : GL (Fin 2) ℂ) : g 1 0 ≠ 0 ∨ g 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  have hd := g.det_ne_zero
  rw [Matrix.det_fin_two, h.1, h.2] at hd
  simp at hd

/-- The product of the two denominators of `g`. -/
noncomputable def den (g : GL (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  (C (g 1 0) * X 0 + C (g 1 1)) * (C (star (g 1 0)) * X 1 + C (star (g 1 1)))

theorem den_ne_zero (g : GL (Fin 2) ℂ) : den g ≠ 0 :=
  mul_ne_zero (linear_ne_zero (row_ne_zero g) 0)
    (linear_ne_zero ((row_ne_zero g).imp star_ne_zero.mpr star_ne_zero.mpr) 1)

theorem eval_den (g : GL (Fin 2) ℂ) (x y : ℂ) :
    eval ![x, y] (den g) = (g 1 0 * x + g 1 1) * (star (g 1 0) * y + star (g 1 1)) := by
  simp [den]

theorem degreeOf_linear_le (c d : ℂ) (i j : Fin 2) :
    (C c * X i + C d : MvPolynomial (Fin 2) ℂ).degreeOf j ≤ if j = i then 1 else 0 := by
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans ?_) ?_)
  · rw [degreeOf_X]
  · rw [degreeOf_C]; exact Nat.zero_le _

theorem biDeg₂_pullback₂ {a b : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg₂ a b P)
    (g : GL (Fin 2) ℂ) : BiDeg₂ a b (pullback₂ a b g P) := by
  have hp : ∀ (c d : ℂ) (i j : Fin 2) (k : ℕ),
      ((C c * X i + C d : MvPolynomial (Fin 2) ℂ) ^ k).degreeOf j ≤ if j = i then k else 0 := by
    intro c d i j k
    refine (degreeOf_pow_le _ _ _).trans
      ((Nat.mul_le_mul_left k (degreeOf_linear_le c d i j)).trans ?_)
    split_ifs <;> simp
  have hterm : ∀ j : Fin 2, ∀ s ∈ P.support, (C (P.coeff s) *
      ((C (g 0 0) * X 0 + C (g 0 1)) ^ s 0 * (C (g 1 0) * X 0 + C (g 1 1)) ^ (a - s 0)) *
      ((C (star (g 0 0)) * X 1 + C (star (g 0 1))) ^ s 1 *
        (C (star (g 1 0)) * X 1 + C (star (g 1 1))) ^ (b - s 1)) :
          MvPolynomial (Fin 2) ℂ).degreeOf j ≤
      0 + ((if j = 0 then s 0 else 0) + (if j = 0 then a - s 0 else 0)) +
        ((if j = 1 then s 1 else 0) + (if j = 1 then b - s 1 else 0)) := fun j s _ =>
    (degreeOf_mul_le _ _ _).trans (add_le_add ((degreeOf_mul_le _ _ _).trans
      (add_le_add (degreeOf_C _ _).le ((degreeOf_mul_le _ _ _).trans
        (add_le_add (hp _ _ _ _ _) (hp _ _ _ _ _)))))
      ((degreeOf_mul_le _ _ _).trans (add_le_add (hp _ _ _ _ _) (hp _ _ _ _ _))))
  constructor
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s hs => (hterm 0 s hs).trans ?_)
    have := (monomial_le_degreeOf 0 hs).trans hP.1
    simp; omega
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s hs => (hterm 1 s hs).trans ?_)
    have := (monomial_le_degreeOf 1 hs).trans hP.2
    simp; omega

theorem biDeg_pullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g : GL (Fin 2) ℂ) : BiDeg n (pullback n g P) := by
  rw [← pullback₂_self]
  exact (biDeg₂_pullback₂ hP.toBiDeg₂ g).toBiDeg

/-- `g^* h^* = (h g)^*`. -/
theorem pullback_pullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g h : GL (Fin 2) ℂ) : pullback n g (pullback n h P) = pullback n (h * g) P := by
  refine eq_of_eval_eq (mul_ne_zero (den_ne_zero g) (den_ne_zero (h * g))) fun x y hxy => ?_
  rw [map_mul, eval_den, eval_den] at hxy
  obtain ⟨hg, hhg⟩ := mul_ne_zero_iff.mp hxy
  obtain ⟨hgx, hgy⟩ := mul_ne_zero_iff.mp hg
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hhg
  have e : ∀ i j, (h * g) i j = h i 0 * g 0 j + h i 1 * g 1 j := fun i j => by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have num : ∀ i, (h * g) i 0 * x + (h * g) i 1 =
      (h i 0 * ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)) + h i 1) * (g 1 0 * x + g 1 1) := by
    intro i; rw [e, e]; field_simp; ring
  have num' : ∀ i, star ((h * g) i 0) * y + star ((h * g) i 1) =
      (star (h i 0) * ((star (g 0 0) * y + star (g 0 1)) / (star (g 1 0) * y + star (g 1 1))) +
        star (h i 1)) * (star (g 1 0) * y + star (g 1 1)) := by
    intro i; rw [e, e]; simp only [star_add, star_mul']; field_simp; ring
  have hhx := hx; have hhy := hy
  rw [num 1] at hhx; rw [num' 1] at hhy
  rw [eval_pullback (biDeg_pullback hP h) g hgx hgy, eval_pullback hP (h * g) hx hy,
    eval_pullback hP h (left_ne_zero_of_mul hhx) (left_ne_zero_of_mul hhy),
    num 0, num 1, num' 0, num' 1, mul_div_mul_right _ _ hgx, mul_div_mul_right _ _ hgy]
  simp only [mul_pow]
  ring

/-- Exchange of `X` and `Y`. -/
noncomputable def flip (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  rename (Equiv.swap (0 : Fin 2) 1) P

theorem eval_flip (P : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    eval ![x, y] (flip P) = eval ![y, x] P := by
  rw [flip, eval_rename]
  congr 2
  ext i; fin_cases i <;> rfl

theorem flip_flip (P : MvPolynomial (Fin 2) ℂ) : flip (flip P) = P := by
  rw [flip, flip, rename_rename]
  convert rename_id_apply P
  ext i; fin_cases i <;> rfl

theorem flip_C_mul (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) : flip (C c * P) = C c * flip P := by
  rw [flip, map_mul, rename_C]; rfl

theorem biDeg_flip {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) : BiDeg n (flip P) := by
  intro j
  have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective
    (Equiv.swap (0 : Fin 2) 1 j)
  rw [Equiv.swap_apply_self] at h
  exact h.le.trans (hP _)

theorem antiPullback_eq_flip (n : ℕ) (g : GL (Fin 2) ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    antiPullback n g P = flip (pullback n g P) := by
  simp [antiPullback, pullback, flip, substitute, substitute₂]

theorem pullback_flip {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) (g : GL (Fin 2) ℂ) :
    pullback n g (flip P) = flip (pullback n (bar g) P) := by
  refine eq_of_eval_eq (den_ne_zero g) fun x y hxy => ?_
  rw [eval_den] at hxy
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  rw [eval_pullback (biDeg_flip hP) g hx hy, eval_flip, eval_flip,
    eval_pullback hP (bar g) (by simpa only [bar_apply] using hy)
      (by simpa only [bar_apply, star_star] using hx)]
  simp only [bar_apply, star_star, mul_comm]

theorem antiPullback_pullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g h : GL (Fin 2) ℂ) : antiPullback n g (pullback n h P) = antiPullback n (h * g) P := by
  rw [antiPullback_eq_flip, pullback_pullback hP, antiPullback_eq_flip]

theorem pullback_antiPullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g h : GL (Fin 2) ℂ) :
    pullback n g (antiPullback n h P) = antiPullback n (h * bar g) P := by
  rw [antiPullback_eq_flip, pullback_flip (biDeg_pullback hP h), pullback_pullback hP,
    antiPullback_eq_flip]

theorem antiPullback_antiPullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g h : GL (Fin 2) ℂ) :
    antiPullback n g (antiPullback n h P) = pullback n (h * bar g) P := by
  rw [antiPullback_eq_flip n g, pullback_antiPullback hP, antiPullback_eq_flip, flip_flip]

/-! ## The symmetries form a group -/

theorem biDeg_C_mul {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) (c : ℂ) :
    BiDeg n (C c * P) := fun i => (degreeOf_C_mul_le _ _ _).trans (hP i)

theorem pullback_one {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) :
    pullback n 1 P = P := by
  refine eq_of_eval_eq one_ne_zero fun x y _ => ?_
  rw [eval_pullback hP 1 (by simp) (by simp)]
  simp

theorem pullback_C_mul {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g : GL (Fin 2) ℂ) (c : ℂ) : pullback n g (C c * P) = C c * pullback n g P := by
  refine eq_of_eval_eq (den_ne_zero g) fun x y hxy => ?_
  rw [eval_den] at hxy
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  rw [eval_pullback (biDeg_C_mul hP c) g hx hy, map_mul, map_mul, eval_pullback hP g hx hy,
    eval_C, eval_C]
  ring

theorem antiPullback_C_mul {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g : GL (Fin 2) ℂ) (c : ℂ) : antiPullback n g (C c * P) = C c * antiPullback n g P := by
  rw [antiPullback_eq_flip, pullback_C_mul hP, flip_C_mul, antiPullback_eq_flip]

theorem mobius_mul_antiMobius (g h : GL (Fin 2) ℂ) :
    mobius g * antiMobius h = antiMobius (g * h) := by
  rw [antiMobius, antiMobius, mobius_mul, mul_assoc]

theorem antiMobius_mul_mobius (g h : GL (Fin 2) ℂ) :
    antiMobius g * mobius h = antiMobius (g * bar h) := by
  rw [antiMobius, antiMobius, mobius_mul, mul_assoc, conj_mul_mobius, mul_assoc]

theorem antiMobius_mul_antiMobius (g h : GL (Fin 2) ℂ) :
    antiMobius g * antiMobius h = mobius (g * bar h) := by
  rw [antiMobius, antiMobius, mobius_mul, mul_assoc, ← mul_assoc conj, conj_mul_mobius, mul_assoc,
    conj_mul_conj, mul_one]

theorem isSymmetry_mul {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    {f f' : Equiv.Perm (OnePoint ℂ)} (hf : IsSymmetry n P f) (hf' : IsSymmetry n P f') :
    IsSymmetry n P (f * f') := by
  rcases hf with ⟨g, rfl, μ, hμ, h⟩ | ⟨g, rfl, μ, hμ, h⟩ <;>
    rcases hf' with ⟨g', rfl, μ', hμ', h'⟩ | ⟨g', rfl, μ', hμ', h'⟩
  · refine Or.inl ⟨g * g', (mobius_mul _ _).symm, μ * μ', mul_ne_zero hμ hμ', ?_⟩
    rw [← pullback_pullback hP, h, pullback_C_mul hP, h', C_mul, mul_assoc]
  · refine Or.inr ⟨g * g', mobius_mul_antiMobius _ _, μ * μ', mul_ne_zero hμ hμ', ?_⟩
    rw [← antiPullback_pullback hP, h, antiPullback_C_mul hP, h', C_mul, mul_assoc]
  · refine Or.inr ⟨g * bar g', antiMobius_mul_mobius _ _, μ * μ', mul_ne_zero hμ hμ', ?_⟩
    rw [← pullback_antiPullback hP, h, pullback_C_mul hP, h', C_mul, mul_assoc]
  · refine Or.inl ⟨g * bar g', antiMobius_mul_antiMobius _ _, μ * μ', mul_ne_zero hμ hμ', ?_⟩
    rw [← antiPullback_antiPullback hP, h, antiPullback_C_mul hP, h', C_mul, mul_assoc]

theorem isSymmetry_one {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) :
    IsSymmetry n P 1 :=
  Or.inl ⟨1, mobius_one.symm, 1, one_ne_zero, by rw [pullback_one hP, C_1, one_mul]⟩

theorem eq_C_inv_mul {μ : ℂ} (hμ : μ ≠ 0) {P Q : MvPolynomial (Fin 2) ℂ} (h : C μ * Q = P) :
    Q = C μ⁻¹ * P := by
  rw [← h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hμ, C_1, one_mul]

theorem isSymmetry_inv {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    {f : Equiv.Perm (OnePoint ℂ)} (hf : IsSymmetry n P f) : IsSymmetry n P f⁻¹ := by
  rcases hf with ⟨g, rfl, μ, hμ, h⟩ | ⟨g, rfl, μ, hμ, h⟩
  · refine Or.inl ⟨g⁻¹, (map_inv _ g).symm, μ⁻¹, inv_ne_zero hμ, eq_C_inv_mul hμ ?_⟩
    rw [← pullback_C_mul hP, ← h, pullback_pullback hP, mul_inv_cancel, pullback_one hP]
  · refine Or.inr ⟨bar g⁻¹, ?_, μ⁻¹, inv_ne_zero hμ, eq_C_inv_mul hμ ?_⟩
    · rw [inv_eq_iff_mul_eq_one, antiMobius_mul_antiMobius, bar_bar, mul_inv_cancel, mobius_one]
    · rw [← antiPullback_C_mul hP, ← h, antiPullback_antiPullback hP, bar_bar, mul_inv_cancel,
        pullback_one hP]

/-- `G_C`, as a group. -/
def symmetryGroup (n : ℕ) (P : MvPolynomial (Fin 2) ℂ) (hP : BiDeg n P) :
    Subgroup (Equiv.Perm (OnePoint ℂ)) where
  carrier := {f | IsSymmetry n P f}
  mul_mem' := isSymmetry_mul hP
  one_mem' := isSymmetry_one hP
  inv_mem' := isSymmetry_inv hP

/-! ## Agreement with the actions used in M1 and M6 -/

theorem star_eq_inv {a : ℂ} (ha : ‖a‖ = 1) : star a = a⁻¹ := (Complex.inv_eq_conj ha).symm

theorem pullback_dilation (n : ℕ) {a : ℂ} (h0 : a ≠ 0) (ha : ‖a‖ = 1)
    (P : MvPolynomial (Fin 2) ℂ) : pullback n (dilationMatrix a h0) P = rotate a P := by
  rw [rotate, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  have e00 : dilationMatrix a h0 0 0 = a := rfl
  have e01 : dilationMatrix a h0 0 1 = 0 := rfl
  have e10 : dilationMatrix a h0 1 0 = 0 := rfl
  have e11 : dilationMatrix a h0 1 1 = 1 := rfl
  rw [e00, e01, e10, e11, star_eq_inv ha, Fin.prod_univ_two]
  simp [mul_assoc]

theorem antiPullback_dilation (n : ℕ) {a : ℂ} (h0 : a ≠ 0) (P : MvPolynomial (Fin 2) ℂ) :
    antiPullback n (dilationMatrix a h0) P = antiSwap a P := by
  rw [antiSwap, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  have e00 : dilationMatrix a h0 0 0 = a := rfl
  have e01 : dilationMatrix a h0 0 1 = 0 := rfl
  have e10 : dilationMatrix a h0 1 0 = 0 := rfl
  have e11 : dilationMatrix a h0 1 1 = 1 := rfl
  rw [e00, e01, e10, e11, Fin.prod_univ_two]
  simp [mul_assoc]

theorem monomial_exponent (a b : ℕ) (c : ℂ) :
    (monomial (exponent a b) c : MvPolynomial (Fin 2) ℂ) = C c * (X 0 ^ a * X 1 ^ b) := by
  rw [exponent, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial]
  simp

theorem pullback_inversion (n : ℕ) {a : ℂ} (h0 : a ≠ 0) (P : MvPolynomial (Fin 2) ℂ) :
    pullback n (inversionMatrix a h0) P = invAct a n P := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have e00 : inversionMatrix a h0 0 0 = 0 := rfl
  have e01 : inversionMatrix a h0 0 1 = a := rfl
  have e10 : inversionMatrix a h0 1 0 = 1 := rfl
  have e11 : inversionMatrix a h0 1 1 = 0 := rfl
  rw [e00, e01, e10, e11, monomial_exponent]
  simp only [star_zero, star_one, map_zero, map_one, zero_mul, zero_add, one_mul, add_zero, C_mul,
    C_pow]
  ring

theorem antiPullback_inversion {n : ℕ} {a : ℂ} (h0 : a ≠ 0) (ha : ‖a‖ = 1)
    {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) :
    antiPullback n (inversionMatrix a h0) P = hAct a n P := by
  refine Finset.sum_congr rfl fun s hs => ?_
  have e00 : inversionMatrix a h0 0 0 = 0 := rfl
  have e01 : inversionMatrix a h0 0 1 = a := rfl
  have e10 : inversionMatrix a h0 1 0 = 1 := rfl
  have e11 : inversionMatrix a h0 1 1 = 0 := rfl
  have hc : a ^ (n - s 1) * star a ^ (n - s 0) = a ^ s 0 * star a ^ s 1 := by
    have h1 := hP.le hs 0
    have h2 := hP.le hs 1
    rw [star_eq_inv ha, inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h0), ← pow_add, ← pow_add]
    congr 1; omega
  rw [e00, e01, e10, e11, monomial_exponent, hc]
  simp only [star_zero, star_one, map_zero, map_one, zero_mul, zero_add, one_mul, add_zero, C_mul,
    C_pow]
  ring

/-! ## The real points on the sphere, `∞` included -/

/-- The real points on the sphere of the curve of bidegree `(n, n)`: the finite ones, and `∞` when
the coefficient of `XⁿYⁿ` vanishes. -/
def sphereCurve (n : ℕ) (P : MvPolynomial (Fin 2) ℂ) : Set (OnePoint ℂ) :=
  {p | (∃ z ∈ realPoints P, p = (z : OnePoint ℂ)) ∨ (p = ∞ ∧ P.coeff (exponent n n) = 0)}

/-- `(u₀, u₁)` are homogeneous coordinates of `p`. -/
def Rep (u₀ u₁ : ℂ) (p : OnePoint ℂ) : Prop :=
  (u₁ = 0 ∧ u₀ ≠ 0 ∧ p = ∞) ∨ (u₁ ≠ 0 ∧ p = ((u₀ / u₁ : ℂ) : OnePoint ℂ))

theorem exists_rep (p : OnePoint ℂ) : ∃ u₀ u₁, Rep u₀ u₁ p := by
  cases p using OnePoint.rec with
  | infty => exact ⟨1, 0, Or.inl ⟨rfl, one_ne_zero, rfl⟩⟩
  | coe z => exact ⟨z, 1, Or.inr ⟨one_ne_zero, by rw [div_one]⟩⟩

theorem homEval_infty {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) (u v : ℂ) :
    homEval n P u 0 v 0 = (u * v) ^ n * P.coeff (exponent n n) := by
  rw [homEval, homEval₂, Finset.sum_eq_single (exponent n n)]
  · simp [mul_pow]; ring
  · intro s hs hne
    have h0 := hP.le hs 0
    have h1 := hP.le hs 1
    by_cases hs0 : s 0 = n
    · have hs1 : n - s 1 ≠ 0 := by
        intro h
        refine hne ?_
        ext i; fin_cases i
        · simpa using hs0
        · simpa using (by omega : s 1 = n)
      rw [zero_pow hs1]; ring
    · rw [zero_pow (by omega : n - s 0 ≠ 0)]; ring
  · intro h; rw [notMem_support_iff.mp h]; ring

theorem Rep.mem_sphereCurve_iff {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    {u₀ u₁ : ℂ} {p : OnePoint ℂ} (h : Rep u₀ u₁ p) :
    p ∈ sphereCurve n P ↔ homEval n P u₀ u₁ (star u₀) (star u₁) = 0 := by
  rcases h with ⟨rfl, h0, rfl⟩ | ⟨h1, rfl⟩
  · rw [star_zero, homEval_infty hP, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (mul_ne_zero h0 (star_ne_zero.mpr h0)))]
    constructor
    · rintro (⟨z, -, hz⟩ | ⟨-, h⟩)
      · exact absurd hz (OnePoint.infty_ne_coe z)
      · exact h
    · exact fun h => Or.inr ⟨rfl, h⟩
  · rw [homEval_of_ne hP h1 (star_ne_zero.mpr h1), mul_eq_zero,
      or_iff_right (pow_ne_zero _ (mul_ne_zero h1 (star_ne_zero.mpr h1))), ← star_div₀]
    constructor
    · rintro (⟨z, hz, he⟩ | ⟨he, -⟩)
      · rw [OnePoint.coe_injective he]; exact hz
      · exact absurd he (OnePoint.coe_ne_infty _)
    · exact fun h => Or.inl ⟨_, h, rfl⟩

theorem Rep.conj {u₀ u₁ : ℂ} {p : OnePoint ℂ} (h : Rep u₀ u₁ p) :
    Rep (star u₀) (star u₁) (Main.conj p) := by
  rcases h with ⟨rfl, h0, rfl⟩ | ⟨h1, rfl⟩
  · exact Or.inl ⟨star_zero _, star_ne_zero.mpr h0, rfl⟩
  · exact Or.inr ⟨star_ne_zero.mpr h1, by rw [conj_coe, star_div₀]⟩

theorem Rep.mobius {u₀ u₁ : ℂ} {p : OnePoint ℂ} (h : Rep u₀ u₁ p) (g : GL (Fin 2) ℂ) :
    Rep (g 0 0 * u₀ + g 0 1 * u₁) (g 1 0 * u₀ + g 1 1 * u₁) (Main.mobius g p) := by
  have hd := g.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  rcases h with ⟨rfl, h0, rfl⟩ | ⟨h1, rfl⟩
  · rw [mobius_infty]
    simp only [mul_zero, add_zero]
    split_ifs with hc
    · refine Or.inl ⟨by rw [hc, zero_mul], mul_ne_zero (fun ha => hd ?_) h0, rfl⟩
      rw [ha, hc]; ring
    · exact Or.inr ⟨mul_ne_zero hc h0, by rw [mul_div_mul_right _ _ h0]⟩
  · rw [mobius_coe]
    have e : ∀ i, g i 0 * u₀ + g i 1 * u₁ = (g i 0 * (u₀ / u₁) + g i 1) * u₁ := by
      intro i; field_simp
    rw [e 0, e 1]
    split_ifs with hc
    · refine Or.inl ⟨by rw [hc, zero_mul], mul_ne_zero (fun ha => hd ?_) h1, rfl⟩
      linear_combination g 0 0 * hc - g 1 0 * ha
    · exact Or.inr ⟨mul_ne_zero hc h1, by rw [mul_div_mul_right _ _ h1]⟩

/-- Two continuous functions of `(u₁, v₁)` that agree for `u₁ v₁ ≠ 0` are equal. -/
theorem eq_of_ne {F G : ℂ → ℂ → ℂ} (hF : Continuous fun p : ℂ × ℂ => F p.1 p.2)
    (hG : Continuous fun p : ℂ × ℂ => G p.1 p.2)
    (h : ∀ u v, u ≠ 0 → v ≠ 0 → F u v = G u v) (u v : ℂ) : F u v = G u v := by
  have hd : Dense ({-u, -v}ᶜ : Set ℂ) := (Set.toFinite _).countable.dense_compl ℂ
  have hp : Continuous fun t : ℂ => (u + t, v + t) := by fun_prop
  have := Continuous.ext_on hd (hF.comp hp) (hG.comp hp) (fun t ht => by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    exact h _ _ (fun h0 => ht.1 (by linear_combination h0))
      (fun h0 => ht.2 (by linear_combination h0)))
  simpa using congrFun this 0

theorem homEval_pullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g : GL (Fin 2) ℂ) (u₀ u₁ v₀ v₁ : ℂ) :
    homEval n (pullback n g P) u₀ u₁ v₀ v₁ =
      homEval n P (g 0 0 * u₀ + g 0 1 * u₁) (g 1 0 * u₀ + g 1 1 * u₁)
        (star (g 0 0) * v₀ + star (g 0 1) * v₁) (star (g 1 0) * v₀ + star (g 1 1) * v₁) := by
  refine eq_of_ne (F := fun u₁ v₁ => homEval n (pullback n g P) u₀ u₁ v₀ v₁)
    (G := fun u₁ v₁ => homEval n P (g 0 0 * u₀ + g 0 1 * u₁) (g 1 0 * u₀ + g 1 1 * u₁)
      (star (g 0 0) * v₀ + star (g 0 1) * v₁) (star (g 1 0) * v₀ + star (g 1 1) * v₁))
    (by unfold homEval homEval₂; fun_prop) (by unfold homEval homEval₂; fun_prop)
    (fun u v hu hv => ?_) u₁ v₁
  rw [homEval_of_ne (biDeg_pullback hP g) hu hv, pullback, eval_substitute,
    homEval, homEval₂, homEval, homEval₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∀ a b x w : ℂ, w ≠ 0 → a * x + b * w = (a * (x / w) + b) * w := by
    intro a b x w hw; field_simp
  simp only [eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e (g 0 0) _ _ _ hu, e (g 1 0) _ _ _ hu, e (star (g 0 0)) _ _ _ hv,
    e (star (g 1 0)) _ _ _ hv]
  have h0 : u ^ n = u ^ s 0 * u ^ (n - s 0) := by
    rw [← pow_add, Nat.add_sub_cancel' (hP.le hs 0)]
  have h1 : v ^ n = v ^ s 1 * v ^ (n - s 1) := by
    rw [← pow_add, Nat.add_sub_cancel' (hP.le hs 1)]
  simp only [mul_pow]
  rw [h0, h1]
  ring

theorem homEval_flip {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) (u₀ u₁ v₀ v₁ : ℂ) :
    homEval n (flip P) u₀ u₁ v₀ v₁ = homEval n P v₀ v₁ u₀ u₁ := by
  refine eq_of_ne (F := fun u₁ v₁ => homEval n (flip P) u₀ u₁ v₀ v₁)
    (G := fun u₁ v₁ => homEval n P v₀ v₁ u₀ u₁)
    (by unfold homEval homEval₂; fun_prop) (by unfold homEval homEval₂; fun_prop)
    (fun u v hu hv => ?_) u₁ v₁
  rw [homEval_of_ne (biDeg_flip hP) hu hv, homEval_of_ne hP hv hu, eval_flip, mul_comm u v]

theorem homEval_C_mul {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) (c u₀ u₁ v₀ v₁ : ℂ) :
    homEval n (C c * P) u₀ u₁ v₀ v₁ = c * homEval n P u₀ u₁ v₀ v₁ := by
  refine eq_of_ne (F := fun u₁ v₁ => homEval n (C c * P) u₀ u₁ v₀ v₁)
    (G := fun u₁ v₁ => c * homEval n P u₀ u₁ v₀ v₁)
    (by unfold homEval homEval₂; fun_prop) (by unfold homEval homEval₂; fun_prop)
    (fun u v hu hv => ?_) u₁ v₁
  rw [homEval_of_ne (biDeg_C_mul hP c) hu hv, homEval_of_ne hP hu hv, map_mul, eval_C]
  ring

/-- A symmetry preserves the real points of the curve on the whole sphere, `∞` included. -/
theorem IsSymmetry.mem_sphereCurve_iff {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    {f : Equiv.Perm (OnePoint ℂ)} (hf : IsSymmetry n P f) (p : OnePoint ℂ) :
    f p ∈ sphereCurve n P ↔ p ∈ sphereCurve n P := by
  obtain ⟨u₀, u₁, hu⟩ := exists_rep p
  rcases hf with ⟨g, rfl, μ, hμ, h⟩ | ⟨g, rfl, μ, hμ, h⟩
  · rw [(hu.mobius g).mem_sphereCurve_iff hP, hu.mem_sphereCurve_iff hP]
    simp only [star_add, star_mul']
    rw [← homEval_pullback hP, h, homEval_C_mul hP, mul_eq_zero, or_iff_right hμ]
  · rw [antiMobius, Equiv.Perm.mul_apply, (hu.conj.mobius g).mem_sphereCurve_iff hP,
      hu.mem_sphereCurve_iff hP]
    simp only [star_add, star_mul', star_star]
    rw [← homEval_pullback hP, ← homEval_flip (biDeg_pullback hP g), ← antiPullback_eq_flip, h,
      homEval_C_mul hP, mul_eq_zero, or_iff_right hμ]

/-! ## The sharpness half holds -/

theorem dagger_eq (P : MvPolynomial (Fin 2) ℂ) : dagger P = CurveSymmetry.conjugateSwap P := by
  rw [dagger, ← map_rename]; rfl

theorem realPoints_eq (P : MvPolynomial (Fin 2) ℂ) :
    realPoints P = CurveSymmetry.realLocus P := by
  ext z
  have : (![z, star z] : Fin 2 → ℂ) = fun i => if i = 0 then z else star z := by
    ext i; fin_cases i <;> rfl
  simp only [realPoints, CurveSymmetry.realLocus, Set.mem_ofPred_eq, this]

theorem IsRealCurve.biDeg {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (h : IsRealCurve n P) :
    BiDeg n P := by
  intro i; fin_cases i
  · exact h.degreeOf_X.le
  · exact h.degreeOf_Y.le

/-- `IsRealCurve` implies the hypotheses `Standing` used in M1. -/
theorem IsRealCurve.standing {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (h : IsRealCurve n P) :
    Standing n P := by
  obtain ⟨lam, -, hl⟩ := h.real
  exact ⟨h.two_le, h.degreeOf_X, h.degreeOf_Y, h.irreducible,
    support_symm_of_dagger (by rw [← dagger_eq]; exact hl)⟩

theorem isRealCurve_sharpPoly {n : ℕ} (hn : 2 ≤ n) : IsRealCurve n (sharpPoly n) := by
  have h := sharp_standing hn
  exact ⟨hn, h.degreeOf_X, h.degreeOf_Y, h.irreducible, 1, one_ne_zero, by
    rw [dagger_eq, sharp_dagger, C_1, one_mul]⟩

theorem pullback_inversion_sharpPoly {n : ℕ} (hP : BiDeg n (sharpPoly n)) {a : ℂ} (h0 : a ≠ 0)
    (ha : a ^ n = 1) : pullback n (inversionMatrix a h0) (sharpPoly n) = sharpPoly n := by
  refine eq_of_eval_eq (den_ne_zero (inversionMatrix a h0)) fun x y hxy => ?_
  rw [eval_den] at hxy
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  rw [eval_pullback hP _ hx hy]
  have e00 : inversionMatrix a h0 0 0 = 0 := rfl
  have e01 : inversionMatrix a h0 0 1 = a := rfl
  have e10 : inversionMatrix a h0 1 0 = 1 := rfl
  have e11 : inversionMatrix a h0 1 1 = 0 := rfl
  have hs : star a ^ n = 1 := by rw [← star_pow, ha, star_one]
  simp only [e10, e11, star_one, star_zero, one_mul, add_zero] at hx hy
  simp only [e00, e01, e10, e11, star_one, star_zero, one_mul, zero_mul, zero_add, add_zero,
    sharpPoly, map_add, map_sub, map_mul, map_pow, map_one, eval_X, eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_pow, mul_pow, ha, hs]
  field_simp
  ring

theorem isSymmetry_sharpGroup {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∀ f ∈ sharpGroup n, IsSymmetry n (sharpPoly n) f := by
  have hP := (isRealCurve_sharpPoly hn).biDeg
  suffices h : sharpGroup n ≤ symmetryGroup n (sharpPoly n) hP from fun f hf => h hf
  rw [sharpGroup, Subgroup.closure_le]
  have hn0 : n ≠ 0 := by omega
  rintro f (⟨i | i, rfl⟩ | rfl)
  · have hr := CurveSymmetry.rootCharacter_pow n i
    refine Or.inl ⟨dilationMatrix _ (CurveSymmetry.rootCharacter_ne_zero n i), rfl, 1,
      one_ne_zero, ?_⟩
    rw [pullback_dilation _ _ (Complex.norm_eq_one_of_pow_eq_one hr hn0), sharp_rotate hr, C_1,
      one_mul]
  · have hr : (1 / CurveSymmetry.rootCharacter n i) ^ n = 1 := by
      rw [div_pow, CurveSymmetry.rootCharacter_pow, one_pow, div_one]
    have h0 := div_ne_zero one_ne_zero (CurveSymmetry.rootCharacter_ne_zero n i)
    refine Or.inl ⟨inversionMatrix _ h0, rfl, 1, one_ne_zero, ?_⟩
    rw [C_1, one_mul]
    exact pullback_inversion_sharpPoly hP h0 hr
  · refine Or.inr ⟨dilationMatrix 1 one_ne_zero, ?_, 1, one_ne_zero, ?_⟩
    · have h1 : dilationMatrix 1 one_ne_zero = 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> rfl
      rw [antiMobius, h1, mobius_one, one_mul]; rfl
    · rw [antiPullback_dilation, sharp_antiSwap (one_pow n), C_1, one_mul]

theorem sharpness (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : MvPolynomial (Fin 2) ℂ, IsRealCurve n P ∧ (realPoints P).Infinite ∧
      ∃ F : Subgroup (Equiv.Perm (OnePoint ℂ)), Finite F ∧ (∀ f ∈ F, IsSymmetry n P f) ∧
        Nonempty (holomorphicPart F ≃* DihedralGroup n) ∧ Nat.card F = 4 * n := by
  have : NeZero n := ⟨by omega⟩
  have hc := sharp_group_card (n := n)
  refine ⟨sharpPoly n, isRealCurve_sharpPoly hn, ?_, sharpGroup n,
    Nat.finite_of_card_ne_zero (by rw [hc]; omega), isSymmetry_sharpGroup hn, ?_, hc⟩
  · rw [realPoints_eq]; exact sharp_realLocus_infinite (by omega)
  · exact (sharp_group_holomorphic (n := n)).map MulEquiv.symm

end MoebiusSymmetry.Main
