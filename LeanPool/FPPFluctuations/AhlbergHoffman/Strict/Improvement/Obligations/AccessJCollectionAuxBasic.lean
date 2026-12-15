/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinThirdLargestAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparsePathAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessJIidAuxBasic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Translating increasing chains to bounded-travel lists -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.AccessJCollectionAux

/-- Chains used in the collection estimate. -/
def Chain (S : ℕ) (c : ℤ × ℤ) (a : ℝ × ℝ) (L : ℝ) (l : List (ℤ × ℤ)) : Prop :=
  l.Pairwise (fun u v => 2 * (S : ℤ) ≤ v.1 - u.1 ∧ 2 * (S : ℤ) ≤ v.2 - u.2) ∧
    ∀ z ∈ l, (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2 ∧
      a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L

/-- Round the chain anchor down to an integer point in each coordinate. -/
noncomputable def origin (a : ℝ × ℝ) : ℤ × ℤ := (⌊a.1⌋, ⌊a.2⌋)
/-- The integer box radius covering height `L` after rounding the chain anchor. -/
noncomputable def radius (L : ℝ) : ℕ := ⌈L + 1⌉₊

/-- Translating a chain into a fixed box preserves its order and distinctness. -/
theorem translated_chain {S : ℕ} (hS : 0 < S) {c : ℤ × ℤ} {a : ℝ × ℝ} {L : ℝ}
    {l : List (ℤ × ℤ)} (hl : Chain S c a L l) :
    let ch := l.map (fun z => z - origin a)
    ch.Nodup ∧ ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
      (∀ z ∈ ch, |z.1| ≤ (radius L : ℤ) ∧ |z.2| ≤ (radius L : ℤ)) := by
  dsimp only
  have hp : (l.map (fun z => z - origin a)).Pairwise
      (fun u v => u.1 < v.1 ∧ u.2 < v.2) := by
    rw [List.pairwise_map]
    exact hl.1.imp fun {u v} h => by
      simp only [Prod.fst_sub, Prod.snd_sub]
      have : (0 : ℤ) < S := by exact_mod_cast hS
      omega
  refine ⟨List.nodup_iff_pairwise_ne.mpr (hp.imp (fun {u v} h he => by
    have hh := congrArg Prod.fst he
    exact (ne_of_lt h.1) hh)),
    hp.imp (fun h => ⟨h.1.le, h.2.le⟩), ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
  have hb := hl.2 w hw
  have hR := Nat.le_ceil (L + 1)
  have bound (v : ℤ) (b : ℝ) (hlo : b ≤ (v : ℝ)) (hhi : (v : ℝ) ≤ b + L) :
      |v - ⌊b⌋| ≤ (radius L : ℤ) := by
    have hf := Int.floor_le b
    have hf' := Int.lt_floor_add_one b
    have hn : (0 : ℝ) ≤ (v : ℝ) - (⌊b⌋ : ℝ) := by linarith only [hf, hlo]
    have hu : (v : ℝ) - (⌊b⌋ : ℝ) ≤ (radius L : ℝ) := by
      change L + 1 ≤ (radius L : ℝ) at hR
      linarith only [hf', hhi, hR]
    have hn' : 0 ≤ v - ⌊b⌋ := by exact_mod_cast hn
    rw [abs_of_nonneg hn']
    exact_mod_cast hu
  exact ⟨bound w.1 a.1 hb.2.2.1 hb.2.2.2.1, bound w.2 a.2 hb.2.2.2.2.1 hb.2.2.2.2.2⟩

/-- The origin-to-chain travel and number of sites are both linear in the side length. -/
theorem chain_budget {S : ℕ} (hS : 0 < S) {c : ℤ × ℤ} {a : ℝ × ℝ} {L : ℝ}
    {l : List (ℤ × ℤ)} (hl : Chain S c a L l) :
    SparsePathAux.travel (0, 0) (l.map (fun z => z - origin a)) ≤ (6 * radius L : ℕ) ∧
      l.length ≤ 6 * radius L + 1 := by
  obtain ⟨hnd, hp, hb⟩ := translated_chain hS hl
  have ht := ThinThirdLargestAux.travel_chain_le (radius L) (radius L)
    (l.map (fun z => z - origin a)) hp hb
  have he : 3 * (radius L + radius L) = 6 * radius L := by omega
  rw [he] at ht
  refine ⟨ht, ?_⟩
  have hh := SparsePathAux.length_le_travel_add_one _ hnd (0, 0)
  rw [List.length_map] at hh
  change SparsePathAux.travel (0, 0) _ ≤ _ at ht
  omega

/-- The integer travel budget is bounded by a fixed multiple of `L+1`. -/
theorem budget_real {L : ℝ} (hL : 0 ≤ L) :
    ((6 * radius L + 1 : ℕ) : ℝ) ≤ 13 * (L + 1) := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ L + 1 by linarith only [hL])
  change (radius L : ℝ) < L + 1 + 1 at h
  push_cast
  linarith only [h, hL]

/-- The bounded-travel tail functional. -/
noncomputable def tails {Ω : Type*} (U : ℤ × ℤ → Ω → ℝ≥0) (R : ℕ) (x : Ω) : ℝ≥0∞ :=
  ⨆ (l : List (ℤ × ℤ)) (_ : SparsePathAux.travel (0, 0) l ≤ (R : ℤ)),
    ∑ z ∈ l.toFinset, if 1 < (U z x : ℝ) then (U z x : ℝ≥0∞) else 0

/-- A chain sum is bounded by its length plus the bounded-travel tail functional. -/
theorem sum_chain_le {Ω : Type*} (U : ℤ × ℤ → Ω → ℝ≥0) (x : Ω)
    {S : ℕ} (hS : 0 < S) {c : ℤ × ℤ} {a : ℝ × ℝ} {L : ℝ}
    {l : List (ℤ × ℤ)} (hl : Chain S c a L l) :
    (l.map (fun z => (U (z - origin a) x : ℝ≥0∞))).sum ≤
      (6 * radius L + 1 : ℕ) + tails U (6 * radius L) x := by
  classical
  let ch := l.map (fun z => z - origin a)
  have hnd : ch.Nodup := (translated_chain hS hl).1
  have ht := (chain_budget hS hl).1
  have hlen := (chain_budget hS hl).2
  have htail : (ch.map (fun z => if 1 < (U z x : ℝ) then (U z x : ℝ≥0∞) else 0)).sum ≤
      tails U (6 * radius L) x := by
    rw [← List.sum_toFinset _ hnd]
    exact le_iSup₂ (f := fun (l : List (ℤ × ℤ)) (_ : SparsePathAux.travel (0, 0) l ≤ (6 * radius L
      : ℕ)) =>
      ∑ z ∈ l.toFinset, if 1 < (U z x : ℝ) then (U z x : ℝ≥0∞) else 0) ch ht
  calc
    _ = (ch.map (fun z => (U z x : ℝ≥0∞))).sum := by
      rw [show ch = l.map (fun z => z - origin a) from rfl, List.map_map]
      rfl
    _ ≤ (ch.map (fun z => (1 : ℝ≥0∞) +
        (if 1 < (U z x : ℝ) then (U z x : ℝ≥0∞) else 0))).sum := by
      apply List.sum_le_sum
      intro z _
      split_ifs with h
      · exact le_add_left le_rfl
      · have hh : (U z x : ℝ≥0) ≤ 1 := by exact_mod_cast (le_of_not_gt h)
        simpa only [add_zero, ENNReal.coe_one] using ENNReal.coe_le_coe.mpr hh
    _ = (ch.length : ℝ≥0∞) +
        (ch.map (fun z => if 1 < (U z x : ℝ) then (U z x : ℝ≥0∞) else 0)).sum := by
      rw [List.sum_map_add]
      simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]
    _ ≤ _ := add_le_add (by exact_mod_cast (show ch.length ≤ 6 * radius L + 1 by simpa only [ch,
      List.length_map] using hlen)) htail

end AhlbergHoffman.Strict.Improvement.AccessJCollectionAux
