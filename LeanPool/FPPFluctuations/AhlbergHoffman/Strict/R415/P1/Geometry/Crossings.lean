/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Strip
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.Linarith

/-! # Finite planar adapters for proper tracked paths

The proof uses only finite lattice crossings. Neither simplicity nor an
absence of repeated vertices is required.
-/

public section

open Filter AhlbergHoffman.Planar

namespace AhlbergHoffman.Strict.R415.P1

/-- Two proper two-sided lattice walks in distinct finite-width slope strips meet.
The properness assumptions concern the displayed lattice coordinate. -/
theorem twoSided_meet_of_slope_bounds (p q : ℤ → ℤ × ℤ)
    (hp : ∀ i, squareLattice.Adj (p i) (p (i + 1)))
    (hq : ∀ i, squareLattice.Adj (q i) (q (i + 1)))
    (hpb : Tendsto (fun i => (p i).1) atBot atBot)
    (hpt : Tendsto (fun i => (p i).1) atTop atTop)
    (hqb : Tendsto (fun i => (q i).1) atBot atBot)
    (hqt : Tendsto (fun i => (q i).1) atTop atTop)
    (α β C : ℝ) (hab : α < β)
    (hpC : ∀ i, |(p i).2 - α * (p i).1| ≤ C)
    (hqC : ∀ i, |(q i).2 - β * (q i).1| ≤ C) :
    ∃ i j, p i = q j := by
  by_contra hdisj
  have hne : ∀ i j, p i ≠ q j := by
    intro i j hij
    exact hdisj ⟨i, j, hij⟩
  have hd : 0 < β - α := sub_pos.mpr hab
  obtain ⟨N : ℤ, hN⟩ := exists_int_lt ((-2 * C) / (β - α))
  have hN' : (N : ℝ) * (β - α) < -2 * C := (lt_div_iff₀ hd).mp hN
  obtain ⟨i₀, hi₀⟩ := (hpb.eventually (eventually_le_atBot N)).exists
  obtain ⟨j₀, hj₀⟩ := (hqb.eventually (eventually_le_atBot N)).exists
  let f : ℕ → ℤ × ℤ := fun n => p (i₀ + n)
  let g : ℕ → ℤ × ℤ := fun n => q (j₀ + n)
  have hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)) := by
    intro n
    simpa only [f, Nat.cast_add, Nat.cast_one, add_assoc] using hp (i₀ + n)
  have hg : ∀ n, squareLattice.Adj (g n) (g (n + 1)) := by
    intro n
    simpa only [g, Nat.cast_add, Nat.cast_one, add_assoc] using hq (j₀ + n)
  have hfi : Tendsto (fun n : ℕ => i₀ + (n : ℤ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop i₀ tendsto_natCast_atTop_atTop
  have hgi : Tendsto (fun n : ℕ => j₀ + (n : ℤ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop j₀ tendsto_natCast_atTop_atTop
  have hfs : Tendsto (fun n => (f n).1) atTop atTop := hpt.comp hfi
  have hgs : Tendsto (fun n => (g n).1) atTop atTop := hqt.comp hgi
  obtain ⟨lf, _, hlf, hlf'⟩ := exists_lastVisit hf hfs (N := N) (i := 0)
    (by simpa only [f, Nat.cast_zero, add_zero] using hi₀)
  obtain ⟨lg, _, hlg, hlg'⟩ := exists_lastVisit hg hgs (N := N) (i := 0)
    (by simpa only [g, Nat.cast_zero, add_zero] using hj₀)
  have hleft : (g lg).2 < (f lf).2 := by
    have ha := (abs_le.mp (hpC (i₀ + lf))).1
    have hb := (abs_le.mp (hqC (j₀ + lg))).2
    change -C ≤ (f lf).2 - α * (f lf).1 at ha
    change (g lg).2 - β * (g lg).1 ≤ C at hb
    rw [hlf] at ha
    rw [hlg] at hb
    have hreal : ((g lg).2 : ℝ) < (f lf).2 := by nlinarith only [ha, hb, hN']
    exact_mod_cast hreal
  have hback : EventuallyBelow g f := eventuallyBelow_of_lastVisit hg hf hgs hfs
    hlg hlf hlg' hlf' (fun i j _ _ => (hne _ _).symm) hleft
  have hforward : EventuallyBelow f g := by
    obtain ⟨M : ℤ, hM⟩ := exists_int_gt ((2 * C) / (β - α))
    have hM' : 2 * C < (M : ℝ) * (β - α) := (div_lt_iff₀ hd).mp hM
    filter_upwards [eventually_ge_atTop (max M (max (f 0).1 (g 0).1))] with L hL
    obtain ⟨a, hea, hax, _⟩ := firstHit_spec hf hfs (M := L) (by omega)
    obtain ⟨b, heb, hbx, _⟩ := firstHit_spec hg hgs (M := L) (by omega)
    rw [hea, heb]
    have ha := (abs_le.mp (hpC (i₀ + a))).2
    have hb := (abs_le.mp (hqC (j₀ + b))).1
    change (f a).2 - α * (f a).1 ≤ C at ha
    change -C ≤ (g b).2 - β * (g b).1 at hb
    rw [hax] at ha
    rw [hbx] at hb
    have hML : (M : ℝ) ≤ L := by exact_mod_cast (show M ≤ L by omega)
    have hmul := mul_le_mul_of_nonneg_right hML hd.le
    have hreal : ((f a).2 : ℝ) < (g b).2 := by nlinarith only [ha, hb, hM', hmul]
    exact_mod_cast hreal
  exact not_eventuallyBelow_and f g ⟨hforward, hback⟩

end AhlbergHoffman.Strict.R415.P1
