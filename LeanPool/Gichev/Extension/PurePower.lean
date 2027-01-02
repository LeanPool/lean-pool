/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Axis

/-!
# Homogeneous forms with two vanishing directional derivatives
-/

@[expose] public section

noncomputable section
namespace Conic
open Finset MvPolynomial
variable {u v : Vec} {p : Form} {n : ℕ}

theorem axis_power (h : LinearIndependent ℝ ![lin u, lin v])
    (hp : p.IsHomogeneous n) (hu : dir u p = 0) (hv : dir v p = 0) :
    ∃ c : ℝ, p = C c * lin (normal u v) ^ n := by
  obtain ⟨i, hi⟩ := normal_ne h
  induction n generalizing p with
  | zero =>
    obtain ⟨c, rfl⟩ := degree_zero_is_constant hp
    exact ⟨c, by simp⟩
  | succ n ih =>
    have dh : (pderiv i p).IsHomogeneous n := hp.pderiv
    obtain ⟨c, hc⟩ := ih dh (by rw [←dir_comm, hu, map_zero]) (by rw [←dir_comm, hv, map_zero])
    let z := normal u v
    have e (j) : C (z i) * pderiv j p = C (z j) * pderiv i p := normal_deriv hu hv i j
    have he := hp.sum_X_mul_pderiv
    rw [Fin.sum_univ_three, nsmul_eq_mul] at he
    have hc' : C (z i * (n + 1 : ℝ)) * p = lin z * pderiv i p := by
      rw [map_mul, map_add, map_natCast, map_one, lin]
      rw [Nat.cast_succ] at he
      linear_combination -(C (z i)) * he + X 0 * (e 0) + X 1 * (e 1) + X 2 * (e 2)
    have nz : z i * (n + 1 : ℝ) ≠ 0 := mul_ne_zero hi (by positivity)
    refine ⟨c / (z i * (n + 1 : ℝ)), ?_⟩
    apply mul_left_cancel₀ (show (C (z i * (n + 1 : ℝ)) : Form) ≠ 0 from C_ne_zero.mpr nz)
    rw [hc', hc, ←mul_assoc (C (z i * (n + 1 : ℝ))) (C _),
      ← map_mul, mul_div_cancel₀ _ nz, pow_succ]
    dsimp [z]
    ring
end Conic
end
