/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with Claude Opus 5.6 and OpenAI Codex
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Harmonic quintics with a common spherical conic

Gichev asked whether the infinite common zero set of two independent real spherical harmonics
of the same degree must be a union of circles up to finitely many points. Two quintics give a
counterexample. See arXiv:0705.2547 after Proposition 4 and Mat. Tr. 24:2 (2021), §4.
-/

@[expose] public section

open MvPolynomial
noncomputable section
namespace Conic

/-- A real polynomial in the three ambient coordinates of the sphere. -/
abbrev Form := MvPolynomial (Fin 3) ℝ
/-- Euclidean Laplacian on ternary forms. -/
def lap (p : Form) : Form := pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p)

/-- variable `X i`, times the cone `α x² + β y² + z²`, times a diagonal quadratic form. -/
def F (i : Fin 3) (α β a b c : ℝ) : Form :=
  X i * (C α * X 0 ^ 2 + C β * X 1 ^ 2 + X 2 ^ 2) * (C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2)

theorem h01 : (pderiv (0 : Fin 3)) (X 1 : Form) = 0 := pderiv_X_of_ne (by decide)
theorem h02 : (pderiv (0 : Fin 3)) (X 2 : Form) = 0 := pderiv_X_of_ne (by decide)
theorem h10 : (pderiv (1 : Fin 3)) (X 0 : Form) = 0 := pderiv_X_of_ne (by decide)
theorem h12 : (pderiv (1 : Fin 3)) (X 2 : Form) = 0 := pderiv_X_of_ne (by decide)
theorem h20 : (pderiv (2 : Fin 3)) (X 0 : Form) = 0 := pderiv_X_of_ne (by decide)
theorem h21 : (pderiv (2 : Fin 3)) (X 1 : Form) = 0 := pderiv_X_of_ne (by decide)
theorem e2 : (C (2 : ℝ) : Form) = 2 := map_ofNat C 2
theorem e6 : (C (6 : ℝ) : Form) = 6 := map_ofNat C 6
theorem e12 : (C (12 : ℝ) : Form) = 12 := map_ofNat C 12
theorem e20 : (C (20 : ℝ) : Form) = 20 := map_ofNat C 20

theorem lap_x (α β a b c : ℝ) : lap (F 0 α β a b c) =
      X 0 * (C (a * (20 * α + 2 * β + 2) + 2 * α * b + 2 * α * c) * X 0 ^ 2 +
        C (6 * β * a + b * (6 * α + 12 * β + 2) + 2 * β * c) * X 1 ^ 2
        + C (6 * a + 2 * b + c * (6 * α + 2 * β + 12)) * X 2 ^ 2) := by
  unfold lap F
  simp only [pow_two, map_add, map_mul, Derivation.leibniz, pderiv_C, pderiv_X_self,
    h01, h02, h10, h12, h20, h21,
    smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, e2, e6, e12, e20]
  ring

theorem lap_y (α β a b c : ℝ) : lap (F 1 α β a b c) =
      X 1 * (C (a * (12 * α + 6 * β + 2) + 6 * α * b + 2 * α * c) * X 0 ^ 2 +
        C (2 * β * a + b * (2 * α + 20 * β + 2) + 2 * β * c) * X 1 ^ 2
        + C (2 * a + 6 * b + c * (2 * α + 6 * β + 12)) * X 2 ^ 2) := by
  unfold lap F
  simp only [pow_two, map_add, map_mul, Derivation.leibniz, pderiv_C, pderiv_X_self,
    h01, h02, h10, h12, h20, h21,
    smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, e2, e6, e12, e20]
  ring

theorem F_homogeneous (i : Fin 3) (α β a b c : ℝ) : (F i α β a b c).IsHomogeneous 5 := by
  have h (r : ℝ) (j : Fin 3) : (C r * X j ^ 2 : Form).IsHomogeneous 2 := by
    simpa using (isHomogeneous_C (Fin 3) r).mul ((isHomogeneous_X ℝ j).pow 2)
  have h' : (X 2 ^ 2 : Form).IsHomogeneous 2 := by simpa using (isHomogeneous_X ℝ (2 : Fin 3)).pow 2
  exact ((isHomogeneous_X ℝ i).mul (((h α 0).add (h β 1)).add h')).mul
    (((h a 0).add (h b 1)).add (h c 2))

theorem F_eval (i : Fin 3) (α β a b c : ℝ) (z : Fin 3 → ℝ) : eval z (F i α β a b c) =
    z i * (α * z 0 ^ 2 + β * z 1 ^ 2 + z 2 ^ 2) * (a * z 0 ^ 2 + b * z 1 ^ 2 + c * z 2 ^ 2) := by
  simp [F]

/-- the two parameters: α+β = 1+2√2, αβ = -(20+14√2). -/
theorem params : ∃ α β : ℝ, 1 < α ∧ β < 0 ∧ (α + β) ^ 2 = 2 * (α + β) + 7 ∧
    α * β = -7 * (α + β) - 13 ∧
    0 < α + β ∧ 2 * β + (α + β) + 5 ≠ 0 := by
  have hr : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hr1 : 1 < √2 := by nlinarith
  have hd : (√(89 + 60*√2)) ^ 2 = 89 + 60*√2 := Real.sq_sqrt (by positivity)
  have hd0 : 0 < √(89 + 60*√2) := Real.sqrt_pos.mpr (by positivity)
  generalize √(89 + 60*√2) = d at hd hd0
  generalize √2 = r at hr hr0 hr1 hd
  have hd7 : 7 + 4 * r < d := by nlinarith
  refine ⟨(1 + 2 * r + d) / 2, (1 + 2 * r - d) / 2, by linarith, by linarith,
    ?_, ?_, by linarith, ?_⟩
  · linear_combination 4 * hr
  · linear_combination hr - hd / 4
  · intro h; linarith

theorem harmonic_pair {α β : ℝ} (h1 : (α + β) ^ 2 = 2 * (α + β) + 7)
    (h2 : α * β = -7 * (α + β) - 13) :
    lap (F 0 α β (α * (3 * α + β + 5))
      (-3 * (α * (3 * α + β + 5)) - (3 * α + β + 6) * (7 * α + β + 1)) (7 * α + β + 1)) = 0 ∧
    lap (F 1 α β (-3 * (β * (3 * β + α + 5)) - (3 * β + α + 6) * (7 * β + α + 1))
      (β * (3 * β + α + 5)) (7 * β + α + 1)) = 0 := by
  constructor
  · rw [lap_x]
    have c1 : (α * (3 * α + β + 5)) * (20 * α + 2 * β + 2) +
        2 * α * (-3 * (α * (3 * α + β + 5)) - (3 * α + β + 6) * (7 * α + β + 1)) +
        2 * α * (7 * α + β + 1) = 0 := by ring
    have c2 : 6 * β * (α * (3 * α + β + 5)) +
        (-3 * (α * (3 * α + β + 5)) - (3 * α + β + 6) * (7 * α + β + 1)) *
        (6 * α + 12 * β + 2) + 2 * β * (7 * α + β + 1) = 0 := by
      linear_combination (-180 * α - 12 * β - 444) * h1 + (-48 * α + 48 * β - 240) * h2
    have c3 : 6 * (α * (3 * α + β + 5)) +
        2 * (-3 * (α * (3 * α + β + 5)) - (3 * α + β + 6) * (7 * α + β + 1)) +
        (7 * α + β + 1) * (6 * α + 2 * β + 12) = 0 := by ring
    rw [c1, c2, c3]; simp
  · rw [lap_y]
    have c1 : (-3 * (β * (3 * β + α + 5)) - (3 * β + α + 6) * (7 * β + α + 1)) *
        (12 * α + 6 * β + 2) + 6 * α * (β * (3 * β + α + 5)) +
        2 * α * (7 * β + α + 1) = 0 := by
      linear_combination (-12 * α - 180 * β - 444) * h1 + (48 * α - 48 * β - 240) * h2
    have c2 : 2 * β * (-3 * (β * (3 * β + α + 5)) - (3 * β + α + 6) * (7 * β + α + 1)) +
        (β * (3 * β + α + 5)) * (2 * α + 20 * β + 2) +
        2 * β * (7 * β + α + 1) = 0 := by ring
    have c3 : 2 * (-3 * (β * (3 * β + α + 5)) - (3 * β + α + 6) * (7 * β + α + 1)) +
        6 * (β * (3 * β + α + 5)) +
        (7 * β + α + 1) * (2 * α + 6 * β + 12) = 0 := by ring
    rw [c1, c2, c3]; simp

/-- a point of the spherical conic, rationally parametrized -/
theorem conic_point {α β A B : ℝ} (hα : 1 < α) (hβ : β < 0)
    (hA : (α - β) * A ^ 2 = -β) (hB : (1 - β) * B ^ 2 = -β) (u : ℝ) :
    ∃ y : ℝ, (A * (1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + y ^ 2 + (2 * B * u / (1 + u ^ 2)) ^ 2 = 1 ∧
      α * (A * (1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + β * y ^ 2 + (2 * B * u / (1 + u ^ 2)) ^ 2 = 0 := by
  have hD : 0 < 1 + u ^ 2 := by positivity
  have hA1 : A ^ 2 < 1 := by nlinarith
  have hB1 : B ^ 2 < 1 := by nlinarith
  have hcs : ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + (2 * u / (1 + u ^ 2)) ^ 2 = 1 := by field_simp; ring
  set c := (1 - u ^ 2) / (1 + u ^ 2) with hc
  set s := 2 * u / (1 + u ^ 2) with hs
  have e1 : A * (1 - u ^ 2) / (1 + u ^ 2) = A * c := by rw [hc]; ring
  have e2 : 2 * B * u / (1 + u ^ 2) = B * s := by rw [hs]; ring
  have hpos : 0 ≤ 1 - (A * c) ^ 2 - (B * s) ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg s]
  refine ⟨√(1 - (A * c) ^ 2 - (B * s) ^ 2), ?_, ?_⟩
  · rw [e1, e2, Real.sq_sqrt hpos]; ring
  · rw [e1, e2, Real.sq_sqrt hpos]
    linear_combination c ^ 2 * hA + s ^ 2 * hB - β * hcs

/-- a plane meets the conic for only finitely many parameters -/
theorem finite_params {α β A B : ℝ} (hα : 1 < α) (hβ : β < 0)
    (hA : (α - β) * A ^ 2 = -β) (hB : (1 - β) * B ^ 2 = -β)
    (p : Fin 3 → ℝ) (c : ℝ) (hp : p ≠ 0) :
    {u : ℝ | ∃ y : ℝ, (A * (1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + y ^ 2 +
      (2 * B * u / (1 + u ^ 2)) ^ 2 = 1 ∧
      p 0 * (A * (1 - u ^ 2) / (1 + u ^ 2)) + p 1 * y +
        p 2 * (2 * B * u / (1 + u ^ 2)) = c}.Finite := by
  have hA0 : A ≠ 0 := by rintro rfl; nlinarith
  have hB0 : B ≠ 0 := by rintro rfl; nlinarith
  have hA1 : A ^ 2 < 1 := by nlinarith
  have hB1 : B ^ 2 < 1 := by nlinarith
  have hAB : A ^ 2 ≠ B ^ 2 := by intro h; rw [← h] at hB; nlinarith [sq_pos_of_ne_zero hA0]
  let q0 := (p 0 * A - c) ^ 2 - p 1 ^ 2 * (1 - A ^ 2)
  let q1 := 4 * (p 2 * B) * (p 0 * A - c)
  let q2 := 4 * (p 2 * B) ^ 2 - 2 * ((p 0 * A) ^ 2 - c ^ 2) - p 1 ^ 2 * (2 + 2 * A ^ 2 - 4 * B ^ 2)
  let q3 := -4 * (p 2 * B) * (p 0 * A + c)
  let q4 := (p 0 * A + c) ^ 2 - p 1 ^ 2 * (1 - A ^ 2)
  let Q : Polynomial ℝ := Polynomial.C q0 + Polynomial.C q1 * Polynomial.X +
    Polynomial.C q2 * Polynomial.X ^ 2
    + Polynomial.C q3 * Polynomial.X ^ 3 + Polynomial.C q4 * Polynomial.X ^ 4
  have hQ : Q ≠ 0 := by
    intro h
    have ev (t : ℝ) : q0 + q1 * t + q2 * t ^ 2 + q3 * t ^ 3 + q4 * t ^ 4 = 0 := by
      have := congrArg (Polynomial.eval t) h
      simpa [Q] using this
    have v0 := ev 0; have v1 := ev 1; have v2 := ev (-1); have v3 := ev 2; have v4 := ev (-2)
    have k0 : q0 = 0 := by linarith
    have k1 : q1 = 0 := by linarith
    have k2 : q2 = 0 := by linarith
    have k3 : q3 = 0 := by linarith
    have k4 : q4 = 0 := by linarith
    simp only [q0, q1, q2, q3, q4] at k0 k1 k2 k3 k4
    have m1 : (p 0 * A) * c = 0 := by linarith
    have m2 : (p 2 * B) * (p 0 * A) = 0 := by linarith
    have m3 : (p 2 * B) * c = 0 := by linarith
    have hp1 : p 1 = 0 := by
      by_contra hne
      have hpp : 0 < p 1 ^ 2 := sq_pos_of_ne_zero hne
      rcases mul_eq_zero.mp m2 with h2 | h0
      · rw [h2] at k2
        rcases mul_eq_zero.mp m1 with h0 | hc
        · rw [h0] at k0 k2
          have : p 1 ^ 2 * (A ^ 2 - B ^ 2) = 0 := by linarith
          exact (mul_ne_zero hpp.ne' (sub_ne_zero.mpr hAB)) this
        · rw [hc] at k0 k2
          have : p 1 ^ 2 * (1 - B ^ 2) = 0 := by linarith
          nlinarith
      · rw [h0] at k0 k2
        have hz : c = 0 ∨ p 2 * B = 0 := (mul_eq_zero.mp m3).symm
        rcases hz with hc | h2
        · rw [hc] at k0; nlinarith
        · rw [h2] at k2
          have : p 1 ^ 2 * (A ^ 2 - B ^ 2) = 0 := by linarith
          exact (mul_ne_zero hpp.ne' (sub_ne_zero.mpr hAB)) this
    rw [hp1] at k0 k2 k4
    have n0 : (p 0 * A - c) ^ 2 = 0 := by linarith
    have n4 : (p 0 * A + c) ^ 2 = 0 := by linarith
    have n0' := pow_eq_zero_iff (two_ne_zero) |>.mp n0
    have n4' := pow_eq_zero_iff (two_ne_zero) |>.mp n4
    have a0 : p 0 * A = 0 := by linarith
    have c0 : c = 0 := by linarith
    have b0 : (p 2 * B) ^ 2 = 0 := by rw [a0, c0] at k2; linarith
    have b0' := pow_eq_zero_iff (two_ne_zero) |>.mp b0
    apply hp
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp a0).resolve_right hA0
    · exact hp1
    · exact (mul_eq_zero.mp b0').resolve_right hB0
  apply (Polynomial.finite_setOfPred_isRoot hQ).subset
  rintro u ⟨y, h1, h2⟩
  have hD : (1 + u ^ 2) ≠ 0 := by positivity
  change Polynomial.eval u Q = 0
  have hx : (A * (1 - u ^ 2) / (1 + u ^ 2)) * (1 + u ^ 2) = A * (1 - u ^ 2) := by field_simp
  have hz : (2 * B * u / (1 + u ^ 2)) * (1 + u ^ 2) = 2 * B * u := by field_simp
  generalize A * (1 - u ^ 2) / (1 + u ^ 2) = x at h1 h2 hx
  generalize 2 * B * u / (1 + u ^ 2) = z at h1 h2 hz
  have e : p 1 * y = c - p 0 * x - p 2 * z := by linarith
  have hs : (c - p 0 * x - p 2 * z) ^ 2 = p 1 ^ 2 * (1 - x ^ 2 - z ^ 2) := by
    rw [← e]; linear_combination p 1 ^ 2 * h1
  have goal' : (c * (1 + u ^ 2) - p 0 * (A * (1 - u ^ 2)) - p 2 * (2 * B * u)) ^ 2 =
      p 1 ^ 2 * ((1 + u ^ 2) ^ 2 - (A * (1 - u ^ 2)) ^ 2 - (2 * B * u) ^ 2) := by
    rw [← hx, ← hz]; linear_combination (1 + u ^ 2) ^ 2 * hs
  simp only [Q, q0, q1, q2, q3, q4, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  linear_combination goal'

/-- **Counterexample in degree 5.** Two linearly independent real harmonic forms of degree 5 whose
common zeros on the unit sphere are not contained in any finite union of planes.
Hence the common zero
set is not a finite union of circles together with a finite set. -/
theorem not_circles : ∃ f g : Form, f.IsHomogeneous 5 ∧ g.IsHomogeneous 5 ∧ lap f = 0 ∧ lap g = 0 ∧
    LinearIndependent ℝ ![f, g] ∧
    ∀ P : Finset ((Fin 3 → ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
      ∃ z : Fin 3 → ℝ, z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 ∧ eval z f = 0 ∧ eval z g = 0 ∧
        ∀ p ∈ P, p.1 0 * z 0 + p.1 1 * z 1 + p.1 2 * z 2 ≠ p.2 := by
  obtain ⟨α, β, hα, hβ, h1, h2, h3, h4⟩ := params
  obtain ⟨hU, hV⟩ := harmonic_pair h1 h2
  refine ⟨_, _, F_homogeneous _ _ _ _ _ _, F_homogeneous _ _ _ _ _ _, hU, hV, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have ev (z : Fin 3 → ℝ) := congrArg (eval z) hst
    simp only [map_add, smul_eval, F_eval, map_zero] at ev
    have x1 : s * (α * (α * (3 * α + β + 5))) = 0 := by
      have h := ev ![1, 0, 0]
      rw [show (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 from rfl,
        show (![1, 0, 0] : Fin 3 → ℝ) 1 = 0 from rfl,
        show (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 from rfl] at h
      linear_combination h
    have y1 : t * (β * (β * (3 * β + α + 5))) = 0 := by
      have h := ev ![0, 1, 0]
      rw [show (![0, 1, 0] : Fin 3 → ℝ) 0 = 0 from rfl,
        show (![0, 1, 0] : Fin 3 → ℝ) 1 = 1 from rfl,
        show (![0, 1, 0] : Fin 3 → ℝ) 2 = 0 from rfl] at h
      linear_combination h
    have n1 : 3 * α + β + 5 ≠ 0 := by intro h; linarith
    have n2 : 3 * β + α + 5 ≠ 0 := by intro h; apply h4; linarith
    have hα0 : α ≠ 0 := by linarith
    have hβ0 : β ≠ 0 := hβ.ne
    exact ⟨(mul_eq_zero.mp x1).resolve_right (mul_ne_zero hα0 (mul_ne_zero hα0 n1)),
      (mul_eq_zero.mp y1).resolve_right (mul_ne_zero hβ0 (mul_ne_zero hβ0 n2))⟩
  · intro P hP
    have hA0 : 0 ≤ -β / (α - β) := div_nonneg (by linarith) (by linarith)
    have hB0 : 0 ≤ -β / (1 - β) := div_nonneg (by linarith) (by linarith)
    have hA : (α - β) * (√(-β / (α - β))) ^ 2 = -β := by
      rw [Real.sq_sqrt hA0]; field_simp [show α - β ≠ 0 by linarith]
    have hB : (1 - β) * (√(-β / (1 - β))) ^ 2 = -β := by
      rw [Real.sq_sqrt hB0]; field_simp [show 1 - β ≠ 0 by linarith]
    generalize √(-β / (α - β)) = A at hA
    generalize √(-β / (1 - β)) = B at hB
    have hfin := P.finite_toSet.biUnion (fun p hp => finite_params hα hβ hA hB p.1 p.2 (hP p hp))
    obtain ⟨u, hu⟩ := hfin.infinite_compl.nonempty
    obtain ⟨y, hy1, hy2⟩ := conic_point hα hβ hA hB u
    refine ⟨![A * (1 - u ^ 2) / (1 + u ^ 2), y, 2 * B * u / (1 + u ^ 2)],
      by simpa using hy1, ?_, ?_, ?_⟩
    · rw [F_eval]
      have : α * (![A * (1 - u ^ 2) / (1 + u ^ 2), y, 2 * B * u / (1 + u ^ 2)] 0) ^ 2 +
        β * (![A * (1 - u ^ 2) / (1 + u ^ 2), y, 2 * B * u / (1 + u ^ 2)] 1) ^ 2
        + (![A * (1 - u ^ 2) / (1 + u ^ 2), y, 2 * B * u / (1 + u ^ 2)] 2) ^ 2 = 0 :=
          by simpa using hy2
      rw [this]; ring
    · rw [F_eval]
      have : α * (![A * (1 - u ^ 2) / (1 + u ^ 2), y, 2 * B * u / (1 + u ^ 2)] 0) ^ 2 +
        β * (![A * (1 - u ^ 2) / (1 + u ^ 2), y, 2 * B * u / (1 + u ^ 2)] 1) ^ 2
        + (![A * (1 - u ^ 2) / (1 + u ^ 2), y, 2 * B * u / (1 + u ^ 2)] 2) ^ 2 = 0 :=
          by simpa using hy2
      rw [this]; ring
    · intro p hp he
      apply hu
      simp only [Set.mem_iUnion]
      exact ⟨p, hp, y, hy1, by simpa using he⟩

end Conic
end
