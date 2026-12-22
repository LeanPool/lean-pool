/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Corners
public import LeanPool.C19Pauli.Moments

/-! The positive and negative spin weights reconstruct every directional mean. -/

@[expose] public section

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg
open Complex (I)
open scoped ComplexConjugate

theorem projection_density (u : Direction) (hu : u.dot u = 1)
    (r : ℝ) (hr : r ^ 2 = 1) (z : CubicalCell4) :
    cubicalCell4Density (projectSpin u r z) = cubicalCell4Density z / 2 + r * entry u z := by
  have h (w : CubicalCell4) :
      cubicalCell4Inner (projectSpin u r z) w = cubicalCell4Inner z (projectSpin u r w) := by
    unfold projectSpin
    rw [inner_flip w, inner_comb, inner_comb, inner_flip z w, inner_flip (along u z) w,
      along_adjoint]
    simp [map_ofNat]
  have he := h (projectSpin u r z)
  rw [inner_self, project_twice u hu r hr] at he
  unfold projectSpin at he
  rw [inner_comb, inner_self] at he
  have hh := congrArg Complex.re he
  simp [Complex.mul_re] at hh
  unfold entry projectSpin
  linarith

variable {ι : Type} (s : Finset ι) (F : ι → CubicalCell4)

/-- Ratio of projected intensity to the total intensity of the same finite family. -/
def fraction (u : Direction) (r : ℝ) : ℝ :=
  power s (fun k => projectSpin u r (F k)) / power s F

theorem spin_fraction (hn : 0 < power s F) (u : Direction) (hu : u.dot u = 1)
    (r : ℝ) (hr : r ^ 2 = 1) : fraction s F u r = 1/2 + r * mean s F u := by
  unfold fraction
  have h : power s (fun k => projectSpin u r (F k)) =
      power s F / 2 + r * moment s F u := by
    simp only [power, projection_density u hu r hr, Finset.sum_add_distrib,
      Finset.sum_div, Finset.mul_sum, moment]
  rw [h]
  unfold mean
  field_simp

theorem fraction_nonneg (hn : 0 < power s F) (u : Direction) (r : ℝ) :
    0 ≤ fraction s F u r := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) hn.le

theorem spin_weights (hn : 0 < power s F) (u : Direction) (hu : u.dot u = 1) :
    fraction s F u 1 + fraction s F u (-1) = 1 ∧
    (fraction s F u 1 - fraction s F u (-1))/2 = mean s F u ∧
    fraction s F u 1 * fraction s F u (-1) = varSpin s F u := by
  rw [spin_fraction _ _ hn u hu 1 (by norm_num),
    spin_fraction _ _ hn u hu (-1) (by norm_num), varSpin, cov_formula _ _ hn, hu]
  constructor
  · ring
  constructor <;> ring

theorem corner_fractions (p : Packet) (G : SpinField) (hn : 0 < intensity p.s G)
    (b : Bool) (u : Direction) (hu : u.dot u = 1) (r : ℝ) (hr : r ^ 2 = 1) :
    mass8 p (fun x => project8 u r (embed b (G x))) / mass8 p (fun x => embed b (G x)) =
      1/2 + r * mean8 p (fun x => embed b (G x)) u := by
  rw [weight8_embed, mean8_embed]
  have e := spin_fraction p.s G (by rwa [power_window]) u hu r hr
  simpa only [fraction, power_window, mean, moment, entry, pairing, Complex.re_sum] using e

end C19Pauli
