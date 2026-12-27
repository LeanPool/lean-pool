/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.MeasuredCurrent
public import LeanPool.C19Tunneling.VariableStrip

/-! # Join the two exterior modes to every row of a finite strip -/

@[expose] public section
namespace Tunneling

noncomputable section

open scoped ComplexConjugate

/-- The column immediately to the right of the outgoing boundary has depth
zero, and increasing depth steps back towards the incident side. -/
def depthValue (b : ℝ) (z : ℂ) : ℕ → ℂ
  | 0 => z
  | n + 1 => (through b z n).2

theorem depth_pair (b : ℝ) (z : ℂ) (n : ℕ) :
    (depthValue b z n, depthValue b z (n + 1)) = through b z n := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem interior_row (b : ℝ) (z : ℂ) (n : ℕ) :
    depthValue b z n + depthValue b z (n + 2) = (b : ℂ) * depthValue b z (n + 1) := by
  have h := congrArg Prod.snd (depth_pair b z (n + 1))
  change depthValue b z (n + 2) = (through b z (n + 1)).2 at h
  rw [h, through, ← depth_pair]
  simp only [back]
  ring

theorem left_boundary {z : ℂ} (hz : 0 < z.im) (b : ℝ) (width : ℕ) :
    let q := through b z width
    let A := incoming z q
    let B := reflected z q
    A * conj z + B * z + depthValue b z width =
      (2 * (z.re : ℂ)) * depthValue b z (width + 1) := by
  have d := mode_decomposition hz (through b z width)
  nth_rw 1 [← depth_pair b z width] at d
  have h₁ := congrArg Prod.fst d
  have h₂ := congrArg Prod.snd d
  have tr : z + conj z = 2 * (z.re : ℂ) := by
    apply Complex.ext
    · simp [two_mul]
    · simp [Complex.mul_im]
  dsimp only at h₁ h₂ ⊢
  change depthValue b z width = incoming z (through b z width) * z +
    reflected z (through b z width) * conj z at h₁
  rw [h₁, h₂, ← tr]
  ring

theorem right_boundary {z : ℂ} (hz : Complex.normSq z = 1) (b : ℝ) :
    depthValue b z 1 + z * z = (2 * (z.re : ℂ)) * depthValue b z 0 := by
  rw [show depthValue b z 1 = 1 by rfl, show depthValue b z 0 = z by rfl, add_comm]
  exact trace_of_unit hz

theorem traveling_row {z : ℂ} (hz : Complex.normSq z = 1) (n : ℕ) :
    z ^ n + z ^ (n + 2) = (2 * (z.re : ℂ)) * z ^ (n + 1) := by
  simp only [pow_succ]
  linear_combination z ^ n * trace_of_unit hz

/-- The incident, reflected and outgoing waves obey their common lead
recurrence. Index `n` increases away from the strip on this side. -/
theorem incoming_lead_row {z : ℂ} (hz : Complex.normSq z = 1) (A B : ℂ) (n : ℕ) :
    (A * (conj z) ^ n + B * z ^ n) + (A * (conj z) ^ (n + 2) + B * z ^ (n + 2)) =
      (2 * (z.re : ℂ)) * (A * (conj z) ^ (n + 1) + B * z ^ (n + 1)) := by
  have hc : Complex.normSq (conj z) = 1 := by simpa using hz
  have hA := traveling_row hc n
  simp only [Complex.conj_re] at hA
  linear_combination A * hA + B * traveling_row hz n

/-- A nondegenerate exact comparison point for the transfer theorem. -/
theorem one_plane_witness : transmission (5 / 2) Complex.I 1 = 16 / 41 := by
  rw [transmission_formula (show 0 < Complex.I.im by norm_num)
    (by simp : Complex.normSq Complex.I = 1)]
  norm_num [stripPoly]

end

end Tunneling
