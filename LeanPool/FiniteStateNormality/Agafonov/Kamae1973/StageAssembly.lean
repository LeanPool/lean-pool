/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.StagePaint
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Assembly of disjoint finite stages

A strictly increasing sequence of endpoints partitions every position at or
after the initial endpoint into one unique half-open stage interval.  Choosing
that interval by its least right endpoint assembles the finite stage words into
one infinite sequence.  This is the disjoint-stage assembly in Section 3.5 of
the proof of Kamae (1973), Lemma 3.1, pp. 136–139.
-/

@[expose] public section



namespace Agafonov.Kamae1973

noncomputable section

/-- A strictly increasing natural-valued sequence dominates the identity.  This
is the elementary cofinality fact used in the stage assembly from Section 3.5
of the proof of Kamae (1973), Lemma 3.1, pp. 136–139. -/
private theorem strictMono_nat_le_value
    (N : ℕ → ℕ) (hN : StrictMono N) (n : ℕ) :
    n ≤ N n := by
  induction n with
  | zero =>
      exact Nat.zero_le (N 0)
  | succ n ih =>
      have hstep : N n < N (n + 1) :=
        hN (Nat.lt_succ_self n)
      omega

/-- Every natural position lies below the right endpoint of some stage.  This
is the coverage fact used in the stage assembly from Section 3.5 of the proof
of Kamae (1973), Lemma 3.1, pp. 136–139. -/
private theorem exists_stage_above
    (N : ℕ → ℕ) (hN : StrictMono N) (n : ℕ) :
    ∃ k, n < N (k + 1) := by
  refine ⟨n, ?_⟩
  have hbound := strictMono_nat_le_value N hN (n + 1)
  omega

/-- The least stage whose right endpoint is strictly beyond a given position.
This is the canonical interval index in the disjoint-stage assembly from
Section 3.5 of the proof of Kamae (1973), Lemma 3.1, pp. 136–139. -/
private noncomputable def stageIndex
    (N : ℕ → ℕ) (hN : StrictMono N) (n : ℕ) : ℕ :=
  Nat.find (exists_stage_above N hN n)

/-- The canonical stage index has a right endpoint strictly beyond the given
position.  This is the upper-endpoint property in Section 3.5 of the proof of
Kamae (1973), Lemma 3.1, pp. 136–139. -/
private theorem stageIndex_lt_next
    (N : ℕ → ℕ) (hN : StrictMono N) (n : ℕ) :
    n < N (stageIndex N hN n + 1) := by
  simpa [stageIndex] using
    (Nat.find_spec (exists_stage_above N hN n))

/-- At or beyond the initial endpoint, the canonical stage index starts no
later than the position.  This is the lower-endpoint property in Section 3.5
of the proof of Kamae (1973), Lemma 3.1, pp. 136–139. -/
private theorem stageIndex_lower
    (N : ℕ → ℕ) (hN : StrictMono N) {n : ℕ}
    (hn : N 0 ≤ n) :
    N (stageIndex N hN n) ≤ n := by
  by_contra hnot
  have hlt : n < N (stageIndex N hN n) := by
    omega
  cases hidx : stageIndex N hN n with
  | zero =>
      rw [hidx] at hlt
      omega
  | succ k =>
      have hp : n < N (k + 1) := by
        simpa [hidx] using hlt
      have hminimal : stageIndex N hN n ≤ k := by
        simpa [stageIndex] using
          (Nat.find_min' (exists_stage_above N hN n) hp)
      omega

/-- Subtracting the left endpoint from a position in its canonical stage gives
a valid finite-stage coordinate.  This is the offset bound in Section 3.5 of
the proof of Kamae (1973), Lemma 3.1, pp. 136–139. -/
private theorem stageIndex_offset_lt
    (N : ℕ → ℕ) (hN : StrictMono N) {n : ℕ}
    (hn : N 0 ≤ n) :
    n - N (stageIndex N hN n) <
      N (stageIndex N hN n + 1) - N (stageIndex N hN n) := by
  have hlower := stageIndex_lower N hN hn
  have hupper := stageIndex_lt_next N hN n
  omega

/-- A position between two consecutive endpoints has exactly the corresponding
canonical stage index.  This is uniqueness of the interval index in Section
3.5 of the proof of Kamae (1973), Lemma 3.1, pp. 136–139. -/
private theorem stageIndex_eq_of_bounds
    (N : ℕ → ℕ) (hN : StrictMono N) {k n : ℕ}
    (hlower : N k ≤ n) (hupper : n < N (k + 1)) :
    stageIndex N hN n = k := by
  apply Nat.le_antisymm
  · simpa [stageIndex] using
      (Nat.find_min' (exists_stage_above N hN n) hupper)
  · by_contra hnot
    have hidxlt : stageIndex N hN n < k := by
      omega
    have hsuccle : stageIndex N hN n + 1 ≤ k := by
      omega
    have hendpoint :
        N (stageIndex N hN n + 1) ≤ N k :=
      hN.monotone hsuccle
    have hcanonical := stageIndex_lt_next N hN n
    omega

/-- Finite words prescribed on consecutive strictly increasing stage intervals
extend simultaneously to one infinite sequence, with a fixed filler before the
first endpoint.  This is the disjoint-stage assembly in Section 3.5 of the
proof of Kamae (1973), Lemma 3.1, pp. 136–139. -/
theorem exists_sequence_extending_stages
    {A : Type*}
    (N : ℕ → ℕ) (hN : StrictMono N) (filler : A)
    (stage : ∀ k, Fin (N (k + 1) - N k) → A) :
    ∃ x : ℕ → A,
      (∀ n, n < N 0 → x n = filler) ∧
      ∀ k, ExtendsInterval (N k) (stage k) x := by
  classical
  let x : ℕ → A := fun n =>
    if hn : n < N 0 then
      filler
    else
      stage (stageIndex N hN n)
        ⟨n - N (stageIndex N hN n),
          stageIndex_offset_lt N hN (n := n)
            (Nat.le_of_not_gt hn)⟩
  refine ⟨x, ?_, ?_⟩
  · intro n hn
    simp [x, hn]
  · intro k i
    have hstart : N k ≤ N k + (i : ℕ) := by
      omega
    have hend : N k + (i : ℕ) < N (k + 1) := by
      have hstep : N k < N (k + 1) :=
        hN (Nat.lt_succ_self k)
      have hi : (i : ℕ) < N (k + 1) - N k := i.isLt
      omega
    have hbefore : ¬N k + (i : ℕ) < N 0 := by
      have hbase : N 0 ≤ N k :=
        hN.monotone (Nat.zero_le k)
      omega
    have hindex :
        stageIndex N hN (N k + (i : ℕ)) = k :=
      stageIndex_eq_of_bounds N hN
        (k := k) (n := N k + (i : ℕ)) hstart hend
    have htransport :
        ∀ (j : ℕ), j = k → ∀ (p : (i : ℕ) < N (j + 1) - N j),
          stage j ⟨(i : ℕ), p⟩ = stage k i := by
      rintro j rfl p
      rfl
    simp only [x, dite_eq_right hbefore, hindex, Nat.add_sub_cancel_left]
    exact htransport _ hindex _

end

end Agafonov.Kamae1973
