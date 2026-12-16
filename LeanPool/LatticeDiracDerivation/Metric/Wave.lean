/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.Metric.Branches
public import LeanPool.LatticeDiracDerivation.Metric.History

/-! # Harmonic equations after removal of the carrier phases -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
variable {S : Type}

theorem undo (c a w x : ℂ) (hc : unit c) (h : star c * x = a * w) :
    x = c * a * w := by
  unfold unit at hc
  linear_combination c*h - x*hc

/-- One exact time step on a nonzero spectral mode, in laboratory coordinates.
U,V are measured at the middle layer after removing its two carrier phases. -/
theorem wave_step (G : C19Lattice S) (f : S → ℂ) (L : ℝ) (hf : Eigen G f L)
    (a b U V : ℂ) (r p x h : ℝ) (n : ℕ) (i : S) (ua : unit a) (ub : unit b)
    (ea : a * (circle x * U) = 2 * U - star a * (star (circle x) * U) +
      (h : ℂ) ^ 2 * (-(massA r p : ℂ) * U - L * ((m11 p : ℂ) * U - mix r p * V)))
    (eb : b * (circle x * V) = 2 * V - star b * (star (circle x) * V) +
      (h : ℂ) ^ 2 * (-(massB r p : ℂ) * V - L * ((m22 r : ℂ) * V - mix r p * U))) :
    let out := step h G (fun _ => a ^ (n + 1) * r) (fun _ => b ^ (n + 1) * p)
      (fun j => a ^ n * (star (circle x) * U * f j)) (fun j => b ^ n * (star (circle x) * V * f j))
      (fun j => a ^ (n + 1) * (U * f j)) (fun j => b ^ (n + 1) * (V * f j))
    out.chi i 0 = a ^ (n + 2) * (circle x * U * f i) ∧
    out.psi i 0 = b ^ (n + 2) * (circle x * V * f i) := by
  intro out
  obtain ⟨c,d⟩ := rotating_step h G (fun _ => a) (fun _ => b) (fun _ => r) (fun _ => p)
    (fun j => star (circle x)*U*f j) (fun j => star (circle x)*V*f j)
    (fun j => U*f j) (fun j => V*f j) n i ua ub
  obtain ⟨q,s⟩ := uniform_symbol G f L hf (a^(n+1)) (b^(n+1)) U V r p
    (unit_pow ua _) (unit_pow ub _) i
  unfold phaseLayer at c d
  rw [q] at c
  rw [s] at d
  change star (a^(n+1))*out.chi i 0 = _ at c
  change star (b^(n+1))*out.psi i 0 = _ at d
  constructor
  · rw [pow_succ a (n+1)]
    apply undo _ _ _ _ (unit_pow ua _)
    linear_combination c - f i*ea
  · rw [pow_succ b (n+1)]
    apply undo _ _ _ _ (unit_pow ub _)
    linear_combination d - f i*eb

end
end LeanMetric
