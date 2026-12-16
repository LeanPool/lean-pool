/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Standard.Angle

/-!
# The greedy arc never fails without alternation

`suffixArc` grows the arc of the contact directions met last to first, on the
side it can. It fails only when two directions met before some point
alternate around the circle with two met after it.
-/

@[expose] public section


namespace BellmanForest

/-- Four angles met in this counterclockwise order, all distinct. -/
def Alternates (first second third fourth : ℝ) : Prop :=
  0 < ccwTurn first second ∧ ccwTurn first second < ccwTurn first third ∧
    ccwTurn first third < ccwTurn first fourth

/-- No two directions before a split alternate with two after it. -/
def NoAlternation (directions : List (ℤ × ℤ)) : Prop :=
  ∀ front back, directions = front ++ back → ∀ first ∈ front, ∀ third ∈ front,
    ∀ second ∈ back, ∀ fourth ∈ back,
      ¬ Alternates (angle first) (angle second) (angle third) (angle fourth)

theorem turnsBefore_eq_false_iff {base left right : ℤ × ℤ} (base_ne : base ≠ 0)
    (left_ne : left ≠ 0) (right_ne : right ≠ 0) :
    turnsBefore base left right = false ↔
      ccwTurn (angle base) (angle right) ≤ ccwTurn (angle base) (angle left) := by
  rw [← not_lt, ← turnsBefore_iff base_ne left_ne right_ne, Bool.not_eq_true]

/-- Widening an arc covering `rest` by `direction` covers `direction :: rest`. -/
theorem widenArc_spec {directions front rest : List (ℤ × ℤ)} {direction low high : ℤ × ℤ}
    (nonzero : ∀ vector ∈ directions, vector ≠ 0) (separated : NoAlternation directions)
    (split : directions = front ++ direction :: rest) (low_mem : low ∈ rest)
    (high_mem : high ∈ rest) (within : ∀ other ∈ rest, turnsBefore low high other = false) :
    ∃ low' high', widenArc directions low high direction = some (low', high') ∧
      low' ∈ direction :: rest ∧ high' ∈ direction :: rest ∧
        ∀ other ∈ direction :: rest, turnsBefore low' high' other = false := by
  have member : ∀ vector ∈ direction :: rest, vector ∈ directions := fun vector mem => by
    rw [split]; exact List.mem_append_right _ mem
  have ne : ∀ vector ∈ direction :: rest, vector ≠ 0 := fun vector mem =>
    nonzero vector (member vector mem)
  have direction_ne := ne direction (by simp)
  have low_ne := ne low (by simp [low_mem])
  have high_ne := ne high (by simp [high_mem])
  have rest_le : ∀ other ∈ rest, ccwTurn (angle low) (angle other) ≤
      ccwTurn (angle low) (angle high) := fun other mem =>
    (turnsBefore_eq_false_iff low_ne high_ne (ne other (by simp [mem]))).mp (within other mem)
  have shift := fun (second target : ℤ × ℤ) =>
    ccwTurn_from (first := angle low) (second := angle second) (target := angle target)
  have low_zero := ccwTurn_self (angle low)
  have nonneg := fun (target : ℤ × ℤ) => ccwTurn_nonneg (angle low) (angle target)
  have below := fun (target : ℤ × ℤ) => ccwTurn_lt (angle low) (angle target)
  have direction_ge : ccwTurn (angle direction) (angle direction) = 0 := ccwTurn_self _
  unfold widenArc
  by_cases outside : turnsBefore low high direction = true
  · have outside' := (turnsBefore_iff low_ne high_ne direction_ne).mp outside
    simp only [outside, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases extend_high : (directions.all fun other =>
        !(turnsBefore low high other && turnsBefore low other direction)) = true
    · simp only [extend_high, ↓reduceIte]
      refine ⟨low, direction, rfl, by simp [low_mem], by simp, fun other mem => ?_⟩
      rw [turnsBefore_eq_false_iff low_ne direction_ne (ne other mem)]
      rcases List.mem_cons.mp mem with rfl | in_rest
      · exact le_rfl
      · exact (rest_le other in_rest).trans outside'.le
    simp only [extend_high, Bool.false_eq_true, ↓reduceIte]
    by_cases extend_low : (directions.all fun other =>
        !(turnsBefore direction direction other && turnsBefore direction other low)) = true
    · simp only [extend_low, ↓reduceIte]
      refine ⟨direction, high, rfl, by simp, by simp [high_mem], fun other mem => ?_⟩
      rw [turnsBefore_eq_false_iff direction_ne high_ne (ne other mem)]
      rcases List.mem_cons.mp mem with rfl | in_rest
      · rw [direction_ge]; exact ccwTurn_nonneg _ _
      · have := rest_le other in_rest
        rw [shift direction other, shift direction high]
        split_ifs <;> linarith
    simp only [extend_low, Bool.false_eq_true, ↓reduceIte]
    exfalso
    simp only [List.all_eq_true, not_forall, exists_prop, Bool.not_eq_true, Bool.not_eq_false',
      Bool.and_eq_true] at extend_high extend_low
    obtain ⟨other, other_mem, after_high, before_direction⟩ := extend_high
    obtain ⟨other', other'_mem, after_direction, before_low⟩ := extend_low
    have other_ne := nonzero other other_mem
    have other'_ne := nonzero other' other'_mem
    rw [turnsBefore_iff low_ne high_ne other_ne] at after_high
    rw [turnsBefore_iff low_ne other_ne direction_ne] at before_direction
    rw [turnsBefore_iff direction_ne direction_ne other'_ne, direction_ge,
      shift direction other'] at after_direction
    rw [turnsBefore_iff direction_ne other'_ne low_ne, shift direction other',
      shift direction low, low_zero] at before_low
    have high_nonneg := nonneg high
    have other'_after : ccwTurn (angle low) (angle direction) <
        ccwTurn (angle low) (angle other') := by
      split_ifs at after_direction before_low <;> linarith [below other', nonneg other']
    have in_front : ∀ vector ∈ directions, (vector = direction → False) →
        (vector ∈ rest → False) → vector ∈ front := by
      intro vector mem not_direction not_rest
      rw [split] at mem
      rcases List.mem_append.mp mem with in_front | in_back
      · exact in_front
      · rcases List.mem_cons.mp in_back with rfl | in_rest
        · exact absurd rfl not_direction
        · exact absurd in_rest not_rest
    have other_front := in_front other other_mem (by rintro rfl; linarith)
      (fun in_rest => by linarith [rest_le other in_rest])
    have other'_front := in_front other' other'_mem (by rintro rfl; linarith)
      (fun in_rest => by linarith [rest_le other' in_rest])
    refine separated front (direction :: rest) split other other_front other' other'_front
      direction (by simp) low (by simp [low_mem]) ⟨?_, ?_, ?_⟩ <;>
    simp only [shift other direction, shift other other', shift other low, low_zero] <;>
    split_ifs <;> linarith [below other', nonneg other']
  · simp only [Bool.not_eq_true] at outside
    simp only [outside, Bool.not_false, ↓reduceIte]
    refine ⟨low, high, rfl, by simp [low_mem], by simp [high_mem], fun other mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | in_rest
    · exact outside
    · exact within other in_rest

theorem suffixArc_spec {directions : List (ℤ × ℤ)} (nonzero : ∀ vector ∈ directions, vector ≠ 0)
    (separated : NoAlternation directions) :
    ∀ (suffix front : List (ℤ × ℤ)), directions = front ++ suffix →
      ∃ arc, suffixArc directions suffix = some arc ∧ (arc = none → suffix = []) ∧
        ∀ low high, arc = some (low, high) → low ∈ suffix ∧ high ∈ suffix ∧
          ∀ other ∈ suffix, turnsBefore low high other = false
  | [], _, _ => ⟨none, rfl, fun _ => rfl, fun _ _ contra => by cases contra⟩
  | direction :: rest, front, split => by
    obtain ⟨arc, rest_arc, empty, spec⟩ :=
      suffixArc_spec nonzero separated rest (front ++ [direction]) (by simp [split])
    rcases arc with _ | ⟨low, high⟩
    · obtain rfl := empty rfl
      have direction_ne := nonzero direction (by simp [split])
      refine ⟨some (direction, direction), by simp [suffixArc], by simp, ?_⟩
      intro low high same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      refine ⟨by simp, by simp, fun other mem => ?_⟩
      rw [List.mem_singleton.mp mem, turnsBefore_eq_false_iff direction_ne direction_ne
        direction_ne]
    · obtain ⟨low_mem, high_mem, within⟩ := spec low high rfl
      obtain ⟨low', high', widened, low'_mem, high'_mem, within'⟩ :=
        widenArc_spec nonzero separated split low_mem high_mem within
      refine ⟨some (low', high'), by simp [suffixArc, rest_arc, widened], by simp, ?_⟩
      intro low'' high'' same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨low'_mem, high'_mem, within'⟩

namespace RotationTree

variable {tree : RotationTree}

/-- Visits whose directions never alternate across a split are a deque order. -/
theorem dequeOrdered_of_noAlternation {visits : List (ℕ × ℕ)}
    (nonzero : ∀ item ∈ visits, tree.contactOf item ≠ 0)
    (separated : NoAlternation (visits.map tree.contactOf)) :
    tree.dequeOrdered visits = true := by
  obtain ⟨arc, found, -, -⟩ := suffixArc_spec (fun vector mem => by
      obtain ⟨item, item_mem, rfl⟩ := List.mem_map.mp mem
      exact nonzero item item_mem) separated _ [] rfl
  simp [dequeOrdered, found]

end RotationTree

end BellmanForest
