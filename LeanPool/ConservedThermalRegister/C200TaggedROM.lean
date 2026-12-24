/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DPAddress

/-! # True wire-addressed reads of a bank of bounded, nonuniform words -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Resource Finset

/-- Address two parallel Boolean ROMs at a given wire position: one stores
its valid bit, one its value. Presence is selected as well as data, so short
zero registers are preserved literally instead of merely changing their value. -/
def tagRead (a : ℕ) (t : Fin (2 ^ a) → List Bool) (bs : List Bool) (j : ℕ) :
    Option Bool × ℕ :=
  let gate := wireRead a (fun i => (t i)[j]?.isSome) bs
  let bit := wireRead a (fun i => (t i)[j]?.getD false) bs
  (if gate.1 then some bit.1 else none, gate.2 + bit.2 + 2)

theorem tagRead_exact (a : ℕ) (t : Fin (2 ^ a) → List Bool) (bs : List Bool)
    (fit : value bs < 2 ^ a) (j : ℕ) :
    (tagRead a t bs j).1 = (t ⟨value bs, fit⟩)[j]? ∧ (tagRead a t bs j).2 ≤ 8 * 2 ^ a + 2 :=
  by
  have g := wireRead_spec a (fun i => (t i)[j]?.isSome) bs fit
  have v := wireRead_spec a (fun i => (t i)[j]?.getD false) bs fit
  constructor
  · unfold tagRead; dsimp only; rw [g.1, v.1]; cases (t ⟨value bs, fit⟩)[j]? <;> rfl
  · have gc := g.2; have bc := v.2; unfold tagRead; dsimp only; omega

/-- A prefix of optional wire taps reconstructs exactly the corresponding
prefix of the input word, without introducing or dropping any false bits. -/
theorem collectWires (H : ℕ) (x : List Bool) :
    (List.range H).filterMap (fun j => x[j]?) = x.take H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [List.range_succ, List.filterMap_append, ih]
    by_cases fit : H < x.length
    · rw [List.take_succ_eq_append_getElem fit]; congr 1
      simp only [List.filterMap_cons, List.getElem?_eq_getElem fit, List.filterMap_nil]
    · have le : x.length ≤ H := by omega
      simp [List.getElem?_eq_none (by omega : x.length ≤ H), List.take_of_length_le le,
        List.take_of_length_le (le.trans (Nat.le_succ H))]

/-- Read an entire bounded variable-length bank word against a dynamic
packed address by observed-data gates, for the exact joint DP. -/
def exactROM (a H : ℕ) (t : Fin (2 ^ a) → List Bool) (bs : List Bool) : List Bool × ℕ :=
  let tape := (List.range H).map fun j => tagRead a t bs j
  (tape.filterMap Prod.fst, (tape.map Prod.snd).sum + 3 * H + 1)

theorem exactROM_spec (a H : ℕ) (t : Fin (2 ^ a) → List Bool) (width : ∀ i, (t i).length ≤ H)
    (bs : List Bool) (fit : value bs < 2 ^ a) :
    (exactROM a H t bs).1 = t ⟨value bs, fit⟩ ∧
      (exactROM a H t bs).2 ≤ H * (8 * 2 ^ a + 2) + 3 * H + 1 :=
  by
  have r := tagRead_exact a t bs fit
  constructor
  · simp [exactROM, List.filterMap_map, Function.comp_def, (r _).1, collectWires,
      List.take_of_length_le (width _)]
  · have b :=
      listPrice (List.range H) (fun j => (tagRead a t bs j).2) (8 * 2 ^ a + 2)
        (fun j => (r j).2)
    simpa [exactROM, List.map_map, Function.comp_def] using
      Nat.add_le_add_right (Nat.add_le_add_right b (3 * H)) 1

end C200.Coding.InnerBits
