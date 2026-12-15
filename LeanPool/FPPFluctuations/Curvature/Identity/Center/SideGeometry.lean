/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry

/-! Locating the one-sided dyadic portions and the final enclosing portion. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The cut index of any visit lies between the starting and ending cuts. -/
theorem center_visit_cut_bounds {L : ℕ} (hL : 1 ≤ L) {a b y w c : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hπ : IsLayeredWalk L a b π) {m : ℕ} (hcol : (π.getVert m).1 = c * L) :
    a ≤ c ∧ c ≤ b := by
  have hLZ : 0 < (L : ℤ) := by omega
  by_cases hn : π.Nil
  · have hlen := SimpleGraph.Walk.length_eq_zero_iff.mpr hn
    have hu := π.getVert_of_length_le (show π.length ≤ 0 by omega)
    rw [SimpleGraph.Walk.getVert_zero] at hu
    have he : a * (L : ℤ) = b * (L : ℤ) := congrArg Prod.fst hu
    have h := π.getVert_of_length_le (show π.length ≤ m by omega)
    rw [h] at hcol
    have hb : b * (L : ℤ) = c * (L : ℤ) := hcol
    exact ⟨le_of_mul_le_mul_right (he.trans hb).le hLZ, le_of_mul_le_mul_right hb.ge hLZ⟩
  · obtain ⟨ha, hb⟩ := compact_walk_columns hL π hπ hn _ (π.getVert_mem_support m)
    rw [hcol] at ha hb
    exact ⟨le_of_mul_le_mul_right ha hLZ, le_of_mul_le_mul_right hb hLZ⟩

/-- A visit within radius `r` of the shell center is at most `d` cuts from it
whenever the spacing `dL` is at least `r`. -/
theorem center_visit_cut_near {L : ℕ} (hL : 0 < L) {r : ℝ} (hr : 0 < r)
    {i₀ i' y₀ : ℤ} {d : ℕ} (hrd : r ≤ (d : ℝ) * L) {x : Vertex 1}
    (hx : x.1 = i' * L) (hu : |scaledU (cutSite L i₀ y₀) r x| ≤ 1) :
    i₀ - d ≤ i' ∧ i' ≤ i₀ + d := by
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hU : |((i' : ℝ) - i₀) * L| ≤ r := by
    change |((x.1 - i₀ * (L : ℤ) : ℤ) : ℝ) / r| ≤ 1 at hu
    rw [hx, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← sub_mul, abs_div,
      abs_of_pos hr, div_le_iff₀ hr, one_mul] at hu
    exact hu
  have hd : |(i' : ℝ) - i₀| ≤ d := by
    rw [abs_mul, abs_of_pos hLr] at hU
    exact le_of_mul_le_mul_right (hU.trans hrd) hLr
  obtain ⟨hl, hh⟩ := abs_le.mp hd
  constructor
  · exact_mod_cast (show (i₀ : ℝ) - d ≤ i' by linarith only [hl])
  · exact_mod_cast (show (i' : ℝ) ≤ i₀ + d by linarith only [hh])

/-- The time window at radius three times the current lag contains the pair of halves
and the padding layer at the initial visit. -/
theorem center_dyadic_window {L d : ℕ} (hL : 0 < L) (hd : 0 < d)
    {i₀ i' : ℤ} (hnear : i₀ - d ≤ i' ∧ i' ≤ i₀ + d) (reverse : Bool) :
    let l := (d : ℝ) * L
    let a := i₀ - (⌊3 * l / (L : ℝ)⌋₊ : ℤ)
    let b := i₀ + (⌊3 * l / (L : ℝ)⌋₊ : ℤ)
    let i := if reverse then i' - 2 * d else i'
    let j := if reverse then i' - d else i' + d
    let k := if reverse then i' else i' + 2 * d
    (a ≤ if reverse then i else i - 1) ∧ (if reverse then k + 1 else k) ≤ b ∧
      i < j ∧ j < k ∧ ((j : ℝ) - i) * L = l ∧ ((k : ℝ) - j) * L = l := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  dsimp only
  have hF : ⌊3 * ((d : ℝ) * L) / (L : ℝ)⌋₊ = 3 * d := by
    rw [← mul_assoc, mul_div_cancel_right₀ _ hL₀.ne']
    norm_cast
    exact Nat.floor_natCast _
  rw [hF, Nat.cast_mul]
  cases reverse <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.cast_ofNat] <;>
    constructor
  all_goals first | omega | (refine ⟨by omega, by omega, by omega, ?_, ?_⟩ <;> push_cast <;> ring)

end FPPCurvature
