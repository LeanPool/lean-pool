/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Geometry.Rectangle
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Group

/-! # Crossing a proper vertical walk in a bounded strip

Finite pieces suffice even for walks with arbitrarily many repeated visits.
-/

public section

open Filter AhlbergHoffman.Planar SimpleGraph

namespace AhlbergHoffman.Strict.R415.P1

theorem twoSided_meet_of_vertical_strip (p q : ℤ → ℤ × ℤ)
    (hp : ∀ i, squareLattice.Adj (p i) (p (i + 1)))
    (hq : ∀ i, squareLattice.Adj (q i) (q (i + 1)))
    (hpb : Tendsto (fun i => (p i).2) atBot atBot)
    (hpt : Tendsto (fun i => (p i).2) atTop atTop)
    (hqb : Tendsto (fun i => (q i).1) atBot atBot)
    (hqt : Tendsto (fun i => (q i).1) atTop atTop)
    (N M : ℤ) (hNM : N < M) (hpX : ∀ i, N ≤ (p i).1 ∧ (p i).1 ≤ M) :
    ∃ i j, p i = q j := by
  obtain ⟨j₀, hj₀⟩ := (hqb.eventually (eventually_le_atBot N)).exists
  let f : ℕ → ℤ × ℤ := fun n => q (j₀ + n)
  have hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)) := by
    intro n
    simpa only [f, Nat.cast_add, Nat.cast_one, add_assoc] using hq (j₀ + n)
  have hfs : Tendsto (fun n => (f n).1) atTop atTop := hqt.comp
    (tendsto_atTop_add_const_left atTop j₀ tendsto_natCast_atTop_atTop)
  obtain ⟨lv, _, hlv, hlv'⟩ := exists_lastVisit hf hfs (N := N) (i := 0)
    (by simpa only [f, Nat.cast_zero, add_zero] using hj₀)
  let g : ℕ → ℤ × ℤ := fun n => f (lv + n)
  have hg : ∀ n, squareLattice.Adj (g n) (g (n + 1)) := by
    intro n
    simpa only [g, add_assoc] using hf (lv + n)
  have hgs : Tendsto (fun n => (g n).1) atTop atTop :=
    hfs.comp (by
      apply tendsto_atTop.mpr
      intro a
      exact (eventually_ge_atTop a).mono fun n hn => by omega)
  obtain ⟨m, _, hmx, hm'⟩ := firstHit_spec hg hgs (M := M)
    (by simpa only [g, add_zero, hlv] using hNM.le)
  let Q := seqWalk g hg 0 m
  have hQ : ∀ x ∈ Q.support, N ≤ x.1 ∧ x.1 ≤ M := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := (mem_support_seqWalk_iff g hg 0 m).mp hx
    simp only [zero_add]
    constructor
    · cases a with
      | zero => simp only [g, add_zero, hlv, le_refl]
      | succ a => exact (hlv' (lv + (a + 1)) (by omega)).le
    · rcases lt_or_eq_of_le ha with ha | rfl
      · exact (hm' a ha).le
      · exact hmx.le
  obtain ⟨B, hB⟩ := exists_bound_list Q.support (fun x => |x.2|)
  obtain ⟨i₀, hi₀⟩ := (hpb.eventually (eventually_lt_atBot (-B - 1))).exists
  let v : ℕ → ℤ × ℤ := fun n => p (i₀ + n)
  have hv : ∀ n, squareLattice.Adj (v n) (v (n + 1)) := by
    intro n
    simpa only [v, Nat.cast_add, Nat.cast_one, add_assoc] using hp (i₀ + n)
  have hvs : Tendsto (fun n => (v n).2) atTop atTop := hpt.comp
    (tendsto_atTop_add_const_left atTop i₀ tendsto_natCast_atTop_atTop)
  obtain ⟨k, hk⟩ := (hvs.eventually (eventually_gt_atTop (B + 1))).exists
  let P := seqWalk v hv 0 k
  have hP : ∀ x ∈ P.support, N ≤ x.1 ∧ x.1 ≤ M := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := (mem_support_seqWalk_iff v hv 0 k).mp hx
    exact hpX _
  have hheight : ∀ x ∈ Q.support, (v 0).2 < x.2 ∧ x.2 < (v k).2 := by
    intro x hx
    have hab := hB x hx
    have hab' := abs_lt.mp hab
    change (v k).2 > B + 1 at hk
    have hi : (v 0).2 < -B - 1 := by
      simpa only [v, Nat.cast_zero, add_zero] using hi₀
    omega
  obtain ⟨x, hxP, hxQ⟩ := exists_mem_support_of_rectangle P Q N M hP hQ
    (by simpa only [g, zero_add, add_zero] using hlv)
    (by simpa only [zero_add] using hmx) (by simpa only [zero_add] using hheight)
  obtain ⟨a, _, ha⟩ := (mem_support_seqWalk_iff v hv 0 k).mp hxP
  obtain ⟨b, _, hb⟩ := (mem_support_seqWalk_iff g hg 0 m).mp hxQ
  refine ⟨i₀ + a, j₀ + (lv + b), ?_⟩
  simpa only [v, g, f, zero_add, Nat.cast_add] using ha.trans hb.symm

end AhlbergHoffman.Strict.R415.P1
