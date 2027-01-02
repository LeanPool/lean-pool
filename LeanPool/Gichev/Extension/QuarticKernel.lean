/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Diagonalize
public import LeanPool.Gichev.Extension.QuarticRank

/-!
# The Laplacian kernel for a quadratic factor in degree four
-/

@[expose] public section

noncomputable section
namespace Conic
open Niven (Q)
open MvPolynomial
/-- A ternary quadratic form with three square and three mixed coefficients. -/
def six (a b c d e f : ℝ) : Form := Q a b c + (C d * X 0 * X 1 + C e * X 0 * X 2 + C f * X 1 * X 2)

theorem lap_six (a b c x y z d e f : ℝ) :
    lap (Q a b c * six x y z d e f) =
    2 * six ((5 * a + b + c) * x + a * (x + y + z)) ((a + 5 * b + c) * y + b * (x + y + z))
    ((a + b + 5 * c) * z + c * (x + y + z)) ((3 * a + 3 * b + c) * d)
      ((3 * a + b + 3 * c) * e) ((a + 3 * b + 3 * c) * f) := by
  simp only [lap, six, Q, pow_two, map_add, map_mul, map_ofNat, Derivation.leibniz,
    pderiv_C, pderiv_X_self, h01, h02, h10, h12, h20, h21, smul_eq_mul, mul_zero,
    add_zero, zero_add, mul_one]
  ring

theorem six_zero {x y z d e f : ℝ} (h : six x y z d e f = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have x0 := congrArg (eval ![1, 0, 0]) h
  have y0 := congrArg (eval ![0, 1, 0]) h
  have z0 := congrArg (eval ![0, 0, 1]) h
  have d0 := congrArg (eval ![1, 1, 0]) h
  have e0 := congrArg (eval ![1, 0, 1]) h
  have f0 := congrArg (eval ![0, 1, 1]) h
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, six, Q, Fin.isValue, map_add, map_mul, eval_C,
    map_pow, eval_X, Matrix.cons_val_zero, one_pow, mul_one, Matrix.cons_val_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Matrix.cons_val,
    map_zero, zero_add] at x0 y0 z0 d0 e0 f0
  exact ⟨x0, y0, z0, by linarith, by linarith, by linarith⟩

theorem kernel_zero {a b c : ℝ} (h : Simple a b c) {p : Form} (hp : p.IsHomogeneous 2)
    (harm : lap (Q a b c * p) = 0) (he : eval ![1, 1, 1] p = 0) : p = 0 := by
  obtain ⟨x, y, z, d, e, f, eq⟩ := quadratic_expansion hp
  change p = six x y z d e f at eq
  subst p
  rw [lap_six] at harm
  simp [six, Q] at he
  obtain ⟨hx, hy, hz, hd, he', hf⟩ := six_zero ((mul_eq_zero.mp harm).resolve_left (by norm_num))
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := kernel_injective h hx hy hz hd he' hf (by linarith)
  simp [six, Q]

theorem lap_combo (p q : Form) (u v : ℝ) :
    lap (u • p + v • q) = u • lap p + v • lap q := by
  simp only [lap, smul_eq_C_mul, pderiv_C_mul, map_add]
  ring

theorem exclude_simple {a b c : ℝ} {p q : Form}
    (hp : p.IsHomogeneous 2) (hq : q.IsHomogeneous 2)
    (ph : lap (Q a b c * p) = 0) (qh : lap (Q a b c * q) = 0) (h : LinearIndependent ℝ ![p, q]) :
    ¬ Simple a b c := by
  intro s
  rw [LinearIndependent.pair_iff] at h
  let u := eval ![1, 1, 1] q
  let v := -eval ![1, 1, 1] p
  have eq : u • p + v • q = 0 := by
    apply kernel_zero s
    · simp only [smul_eq_C_mul]
      exact (hp.C_mul _).add (hq.C_mul _)
    · rw [mul_add, mul_smul_comm, mul_smul_comm, lap_combo, ph, qh, smul_zero, smul_zero, add_zero]
    · rw [map_add, smul_eval, smul_eval]
      unfold u v; ring
  have qz := kernel_zero s hq qh (h u v eq).1
  exact one_ne_zero (h 0 1 (by simp [qz])).2
end Conic
end
