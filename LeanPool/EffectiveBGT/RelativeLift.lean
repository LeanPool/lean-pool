/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeKernel

/-! The lifting step with a relative volume bound, starting from
an arbitrary short-generated finite-by-nilpotent subgroup. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T X Y B : Finset G}
variable {u L r n : ℕ} {H : Subgroup G}


open Classical in
theorem Relative.adjoin (v : Relative S u L) (h : Scale u L) (s : Alphabet S)
    (ys : Y ⊆ S ^ L) (ts : T ⊆ S ^ L) (inc : gen T ≤ H) (sub : gen Y ≤ H)
    (der : ⁅H, H⁆ ≤ gen Y) (room : r + T.card ≤ u ^ adaptedRankExponent)
    (rk : PowerRank (gen Y) r) (vn : Virtual (gen Y)) :
    PowerRank (gen (T ∪ Y)) (r + T.card) ∧ Virtual (gen (T ∪ Y)) := by
  induction T using Finset.induction_on with
  | empty => simpa using And.intro rk vn
  | @insert g T ng ih =>
    obtain ⟨gs, t⟩ := insert_subset_iff.mp ts
    have le := (gen_mono (subset_insert g T)).trans inc
    have mg := inc (letter (mem_insert_self _ _))
    rw [card_insert_of_notMem ng, ← Nat.add_assoc] at room
    have bound : r + T.card ≤ u ^ adaptedRankExponent := by omega
    obtain ⟨a, b⟩ := ih t le bound
    have gen_le_H : gen (T ∪ Y) ≤ H := gen_le.mpr fun _ e =>
      (mem_union.mp e).elim (fun z => le (letter z)) (fun z => sub (letter z))
    have norm := normalizes_of_comm gen_le_H (der.trans (gen_mono subset_union_right)) mg
    rw [insert_union, gen_insert, card_insert_of_notMem ng, ← Nat.add_assoc]
    exact ⟨a.cyclic norm, v.cyclic_lift h s bound (union_subset t ys) gs norm a b⟩

open Classical in
theorem Relative.lift_abelian (v : Relative S u L) (h : Scale u L) (s : Alphabet S)
    (xs : X ⊆ S ^ L) (ys : Y ⊆ S ^ L) (sub : gen Y ≤ gen X)
    (der : ⁅gen X, gen X⁆ ≤ gen Y) (room : r + u ≤ u ^ adaptedRankExponent)
    (rk : PowerRank (gen Y) r) (vn : Virtual (gen Y)) :
    PowerRank (gen X) (r + u) ∧ Virtual (gen X) := by
  have := gen_fg X
  obtain ⟨F, fs, inc, sz, e⟩ := v.detect h s xs
  have high := Nat.add_le_add_left sz r
  obtain ⟨a, b⟩ := v.adjoin h s ys fs inc sub der (high.trans room) rk vn
  have le : gen (F ∪ Y) ≤ gen X := gen_le.mpr fun _ z =>
    (mem_union.mp z).elim (fun t => inc (letter t)) (fun t => sub (letter t))
  have fi := (e.mono (gen_mono subset_union_left)).covers le
    (der.trans (gen_mono subset_union_right))
  exact ⟨(a.mono high).extend le fi, b.extend le fi⟩

open Classical in
/-- Only the abelian layers have a cost. Each has short generators
for both subgroups. The bottom may already be finite-by-nilpotent. -/
inductive ShortSeries (B : Finset G) : ℕ → Subgroup G → Prop
  | start {T : Finset G} (ts : T ⊆ B) (d : FiniteDown (gen T)) : ShortSeries B 0 (gen T)
  | extend {n : ℕ} {H K : Subgroup G} (prev : ShortSeries B n H) (sub : H ≤ K)
      (fi : Covers H K) : ShortSeries B n K
  | abelian {n : ℕ} {X Y : Finset G} (prev : ShortSeries B n (gen Y))
      (xs : X ⊆ B) (ys : Y ⊆ B) (sub : gen Y ≤ gen X) (der : ⁅gen X, gen X⁆ ≤ gen Y) :
      ShortSeries B (n + 1) (gen X)

open Classical in
theorem ShortSeries.lift (v : Relative S u L) (h : Scale u L) (s : Alphabet S)
    (a : ShortSeries (S ^ L) n H) (room : (n + 1) * u ≤ u ^ adaptedRankExponent) :
    PowerRank H ((n + 1) * u) ∧ Virtual H := by
  induction a with
  | start ts d =>
    rw [zero_add, one_mul]
    exact ⟨v.rank h s ts d, d.virtual⟩
  | extend _ sub fi ih =>
    obtain ⟨rk, w⟩ := ih room
    exact ⟨rk.extend sub fi, w.extend sub fi⟩
  | abelian _ xs ys sub der ih =>
    rw [Nat.succ_mul] at room ⊢
    obtain ⟨rk, w⟩ := ih (by omega)
    exact v.lift_abelian h s xs ys sub der room rk w

end BGT.Gap
