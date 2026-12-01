/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface
public import LeanPool.BurnsideX.ART.Semicanonical.CertificationScan
public import LeanPool.BurnsideX.ART.Semicanonical.CertificationHistory
public import Mathlib.Order.SuccPred.Nat

/-! # Terminating scans on actual rational measure rows of an ordered tail -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reindex an actual tail of the finite ordered measure table by naturals.
The last actual row has no right neighbour, so its right bit is irrelevant.
The arbitrary rows beyond the finite table are assigned zero. -/
theorem exists_tail_rank_certification_measure_rows {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (a : ℕ) (ha : a + 1 < N) :
    ∃ c : ℕ → Bool → Bool → Bool → ℚ,
      (∀ q (hq : a + q < N) l own right, c q l own right = cost ⟨a + q, hq⟩ l own right) ∧
      (∀ q, a + q < N → ∀ own, c q false own false + c q true own true =
        c q true own false + c q false own true) ∧
      ∀ l own, c (N - 1 - a) l own false = c (N - 1 - a) l own true := by
  let c := fun q l own right =>
    if h : a + q < N then cost ⟨a + q, h⟩ l own right else 0
  have hc (q : ℕ) (hq : a + q < N) (l own right : Bool) :
      c q l own right = cost ⟨a + q, hq⟩ l own right := by
    simp only [c, dite_eq_left hq]
  have hlast : a + (N - 1 - a) < N := by omega
  have hnone : ∀ i : Fin N, ¬(⟨a + (N - 1 - a), hlast⟩ : Fin N) ⋖ i := by
    intro i hi
    have hsucc := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hi)
    have hiBound := i.isLt
    dsimp only at hsucc
    omega
  refine ⟨c, hc, ?_, ?_⟩
  · intro q hq own
    rw [hc q hq false own false, hc q hq true own true,
      hc q hq true own false, hc q hq false own true]
    exact hTables.rectangle ⟨a + q, hq⟩ own
  · intro l own
    rw [hc _ hlast l own false, hc _ hlast l own true]
    exact hTables.right_boundary ⟨a + (N - 1 - a), hlast⟩ hnone l own

/-- Actual measure rows give a unique terminal threshold-scan endpoint
and a complete selected prefix from any offset with at least two remaining
indices. The initial left orientation is independent of the right bit.
All local threshold decisions and the original row identities are retained;
interpretation as a certification word is a separate step. -/
theorem exists_rank_certification_measure_scan {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (a : ℕ) (ha : a + 1 < N) (b₁ : Bool) (threshold : ℕ → ℚ) :
    ∃ c : ℕ → Bool → Bool → Bool → ℚ, ∃ last : ℕ,
      last = N - 1 - a ∧ 1 ≤ last ∧
      (∀ q (hq : a + q < N) l own right, c q l own right = cost ⟨a + q, hq⟩ l own right) ∧
      ∃ b₀ : Bool,
        (∀ right, c 1 b₀ b₁ right ≤ c 1 (!b₀) b₁ right ∧
          (c 1 b₀ b₁ right = c 1 (!b₀) b₁ right → b₀ = false)) ∧
        (∀ other, (∀ right, c 1 other b₁ right ≤ c 1 (!other) b₁ right ∧
          (c 1 other b₁ right = c 1 (!other) b₁ right → other = false)) → other = b₀) ∧
        ∃! finish : ℕ × Bool × Bool,
          finish.1 ≤ last ∧ a + finish.1 < N ∧
          (c finish.1 finish.2.1 finish.2.2 false ≤ threshold finish.1 ↔
            c finish.1 finish.2.1 finish.2.2 true ≤ threshold finish.1) ∧
          Relation.ReflTransGen
            (fun s t : ℕ × Bool × Bool => s.1 < last ∧ t.1 = s.1 + 1 ∧ t.2.1 = s.2.2 ∧
              c s.1 s.2.1 s.2.2 t.2.2 ≤ threshold s.1 ∧
              threshold s.1 < c s.1 s.2.1 s.2.2 (!t.2.2)) (1, b₀, b₁) finish ∧
          ∃ choice : ℕ → Bool,
            choice 0 = b₀ ∧ choice 1 = b₁ ∧ 1 ≤ finish.1 ∧
            choice (finish.1 - 1) = finish.2.1 ∧ choice finish.1 = finish.2.2 ∧
            (∀ q, 1 ≤ q → q < finish.1 →
              c q (choice (q - 1)) (choice q) (choice (q + 1)) ≤ threshold q ∧
              threshold q < c q (choice (q - 1)) (choice q) (!(choice (q + 1)))) ∧
            ∀ q, finish.1 < q → choice q = false := by
  obtain ⟨c, hrows, hrectangle, hboundary⟩ :=
    exists_tail_rank_certification_measure_rows hTables a ha
  let last := N - 1 - a
  have hlast : 1 ≤ last := by dsimp only [last]; omega
  obtain ⟨b₀, horientation, horientationUnique⟩ :=
    exists_unique_orientation_of_rational_rectangle (fun l right => c 1 l b₁ right)
      (hrectangle 1 ha b₁)
  let step := fun s t : ℕ × Bool × Bool =>
    s.1 < last ∧ t.1 = s.1 + 1 ∧ t.2.1 = s.2.2 ∧
      c s.1 s.2.1 s.2.2 t.2.2 ≤ threshold s.1 ∧
      threshold s.1 < c s.1 s.2.1 s.2.2 (!t.2.2)
  have hstep : ∀ s t, step s t ↔ s.1 < last ∧ t.1 = s.1 + 1 ∧ t.2.1 = s.2.2 ∧
      c s.1 s.2.1 s.2.2 t.2.2 ≤ threshold s.1 ∧
      threshold s.1 < c s.1 s.2.1 s.2.2 (!t.2.2) := fun _ _ => Iff.rfl
  obtain ⟨finish, hfinish, hfinishUnique⟩ := exists_unique_terminal_threshold_scan
    c threshold last hboundary step hstep (1, b₀, b₁) hlast
  have hhistory := exists_threshold_scan_history c threshold step
    (fun s t h => ⟨((hstep s t).mp h).2.1, ((hstep s t).mp h).2.2.1,
      ((hstep s t).mp h).2.2.2.1, ((hstep s t).mp h).2.2.2.2⟩)
    b₀ b₁ finish hfinish.2.2
  refine ⟨c, last, rfl, hlast, hrows, b₀, horientation, horientationUnique,
    finish, ?_, ?_⟩
  · refine ⟨hfinish.1, ?_, hfinish.2.1, hfinish.2.2, hhistory⟩
    have hbound := hfinish.1
    dsimp only [last] at hbound
    omega
  · intro other hother
    exact hfinishUnique other ⟨hother.1, hother.2.2.1, hother.2.2.2.1⟩

end BurnsideX.Proof
