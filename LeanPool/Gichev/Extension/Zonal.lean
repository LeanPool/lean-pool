/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Axis

/-!
# Directional derivatives and zonal harmonic factors
-/

@[expose] public section

noncomputable section
namespace Conic
open Finset MvPolynomial
variable {u : Vec} {p : Form} {n : ℕ}

/-- The sum of the three coordinate squares as a ternary form. -/
def rad : Form := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

theorem lap_hom (h : p.IsHomogeneous n) : (lap p).IsHomogeneous (n - 2) :=
  (h.pderiv.pderiv.add h.pderiv.pderiv).add h.pderiv.pderiv

theorem lap_lin (u : Vec) (p : Form) :
    lap (p * lin u) = (lap p) * lin u + 2 * dir u p := by
  rw [Niven.lap_mul]
  have hl : lap (lin u) = 0 := by
    simp only [lap, lin, map_add, pderiv_C_mul, pderiv_X_self, h01, h02, h10, h12, h20, h21]
    simp
  rw [hl, mul_zero, add_zero]
  simp only [Niven.cross, dir, lin, map_add, pderiv_C_mul, pderiv_X_self,
    h01, h02, h10, h12, h20, h21]
  ring

theorem lap_dir (u : Vec) (p : Form) : lap (dir u p) = dir u (lap p) := by
  simp only [lap, dir_comm]
  unfold dir
  simp only [map_add]
  ring

theorem lap_linear_combination (p q : Form) :
    lap (p + 2 * q) = lap p + 2 * lap q := by
  simp only [two_mul, lap, map_add]
  ring

theorem lap_twice (h : p.IsHomogeneous n) (hn : n ≤ 3) : lap (lap p) = 0 := by
  have hh (i : Fin 3) : (pderiv i (lap p)).IsHomogeneous 0 := by
    have hu : (pderiv i (lap p)).IsHomogeneous (n - 2 - 1) := (lap_hom h).pderiv
    rwa [show n - 2 - 1 = 0 by omega] at hu
  choose c hc using fun i => degree_zero_is_constant (hh i)
  change pderiv 0 (pderiv 0 (lap p)) + pderiv 1 (pderiv 1 (lap p)) + pderiv 2 (pderiv 2 (lap p)) = 0
  rw [hc, hc, hc, pderiv_C, pderiv_C, pderiv_C, add_zero, add_zero]

theorem dir_lap_zero (h : p.IsHomogeneous n) (hn : n ≤ 3) (hu : lap (p * lin u) = 0) :
    dir u (lap p) = 0 := by
  rw [lap_lin] at hu
  have hh := congrArg lap hu
  have h0 : lap 0 = 0 := by simp [lap]
  rw [lap_linear_combination, lap_lin, lap_dir, lap_twice h hn, h0, zero_mul, zero_add] at hh
  have hz : (4 : Form) * dir u (lap p) = 0 := by linear_combination hh
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem dir_modify (u : Vec) (p q : Form) :
    dir u (4 * p + rad * q) = 4 * dir u p + 2 * lin u * q + rad * dir u q := by
  have h4 : (4 : Form) = C 4 := (map_ofNat C 4).symm
  rw [h4]
  simp only [dir, lin, rad, pow_two, pderiv_C, map_add, Derivation.leibniz, smul_eq_mul,
    pderiv_X_self, h01, h02, h10, h12, h20, h21]
  ring

theorem modified_zero (h : p.IsHomogeneous n) (hn : n ≤ 3) (hu : lap (p * lin u) = 0) :
    dir u (4 * p + rad * lap p) = 0 := by
  rw [dir_modify, dir_lap_zero h hn hu, mul_zero, add_zero]
  rw [lap_lin] at hu
  linear_combination 2 * hu
end Conic
end
