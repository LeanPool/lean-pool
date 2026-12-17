/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200KeptNative
public import LeanPool.ConservedThermalRegister.C200WireCodec

/-! # Typed native IO at the symbol/field boundary
The stored center reads are genuine full-width ROM reads; charge-to-field maps and
native field output assembly are coordinate rewiring, not abstract finite-set inverses. -/

@[expose] public section

namespace C200.Coding.InnerBits.Maps
open U3 C200.Coding C200.Coding.InnerScan C200.Coding.Resource C200.Coding.Resource.Binary
  Finset
/-- Decode exactly w independent field coefficient wires; high omitted bits are zero. -/
def fromBits (w : ℕ) (x : List Bool) : Word w :=
  Vector.ofFn fun i : Fin w => if x[i.val]?.getD false then 1 else 0
theorem fromBits_left {w : ℕ} (a : Word w) : fromBits w (fieldBits a) = a :=
  by
  apply Vector.ext; intro i hi
  have h : a[i] = 0 ∨ a[i] = 1 := by
    generalize a[i] = v
    fin_cases v <;>
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
  rcases h with h | h <;> simp [fromBits, fieldBits, h]
/-- Real typed node recovered by gated enumeration. -/
def nodeOut {n : ℕ} (w : ℕ) (i : Fin n) : Word w × ℕ :=
  let a := nodeMap w i;
  (fromBits w a.bits, a.pay + w)
theorem nodeOut_spec {w n : ℕ} (space : n ≤ 2 ^ w) (i : Fin n) :
    (nodeOut w i).1 = nodes space i ∧ (nodeOut w i).2 ≤ nodeFee w + w :=
  by
  obtain ⟨a, c⟩ := nodeMap_ok space i
  exact ⟨(congrArg (fromBits w) a).trans (fromBits_left _), Nat.add_le_add_right c _⟩
/-- Row index used to expose all L center bits through a real 2q-row ROM. -/
def centerRead {k L w : ℕ} (tab : Tables L k (2 ^ w)) (keep : Vector Bool (2 * 2 ^ w))
    (a : Word w) : G L × ℕ :=
  let q := writeMap keep a
  let g := fun i : Fin (2 ^ (w + 1)) =>
    inWord
      (tab.centers[(⟨i.val, by simpa [pow_succ, Nat.mul_comm] using i.isLt⟩ :
          Fin (2 * 2 ^ w))])
  let s := wideROM (w + 1) L g q.bits
  (residue L s.1, q.pay + s.2 + L)
theorem centerRead_ok {k L w : ℕ} (tab : Tables L k (2 ^ w)) (room : 2 ^ w ≤ tab.kept.card)
    (keep : Vector Bool (2 * 2 ^ w))
    (flags : ∀ i : Fin (2 * 2 ^ w), keep[i] = decide (i ∈ tab.kept)) (a : Word w) :
    (centerRead tab keep a).1 = tab.centers[keptMap tab.kept room a] ∧
      (centerRead tab keep a).2 ≤ writeFee w + L * (4 * 2 ^ (w + 1)) + L :=
  by
  let j := keptMap tab.kept room a
  let q := writeMap keep a
  have eq : q.bits = idBits j := (writeMap_ok _ room keep flags a).1
  have jf : j.val < 2 ^ (w + 2) :=
    by
    have n : 2 * (2 : ℕ) ^ w ≤ 2 ^ (w + 2) := by rw [pow_add]; norm_num; omega
    exact j.isLt.trans_le n
  have vv : value q.bits = j.val := eq ▸ (word_spec _ _ jf).1
  have sh : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ, Nat.mul_comm]
  let cb := fun i : Fin (2 ^ (w + 1)) =>
    inWord tab.centers[(⟨i.val, sh ▸ i.isLt⟩ : Fin (2 * 2 ^ w))]
  have wt (i) : (cb i).length = L := (inWord_spec _).2
  have fit : value q.bits < 2 ^ (w + 1) := by rw [vv, sh]; exact j.isLt
  obtain ⟨g, c⟩ := wideROM_spec (w + 1) L cb wt q.bits fit
  have same : cb ⟨value q.bits, fit⟩ = inWord tab.centers[j] := by
    apply congrArg (fun v : Fin (2 * 2 ^ w) => inWord tab.centers[v]); exact Fin.ext vv
  exact
    ⟨(congrArg (residue L) (g.trans same)).trans (inWord_spec _).1,
      Nat.add_le_add_right (Nat.add_le_add (writeMap_ok _ room keep flags a).2 c) _⟩
/-- Typed inverse map on a valid hard-decision key, including non-image outputs. -/
def decOut {w : ℕ} (keep : Vector Bool (2 * 2 ^ w)) (i : Fin (2 * 2 ^ w)) : Word w × ℕ :=
  let y := readMap keep i;
  (fromBits w y.bits, y.pay + w)
theorem decOut_ok {w : ℕ} (S : Finset (Fin (2 * 2 ^ w))) (keep : Vector Bool (2 * 2 ^ w))
    (flags : ∀ i : Fin (2 * 2 ^ w), keep[i] = decide (i ∈ S)) (i : Fin (2 * 2 ^ w)) :
    (decOut keep i).1 = backMap S i ∧ (decOut keep i).2 ≤ readFee w + w :=
  by
  obtain ⟨a, c⟩ := readMap_ok _ keep flags i
  exact ⟨(congrArg (fromBits w) a).trans (fromBits_left _), Nat.add_le_add_right c _⟩
end C200.Coding.InnerBits.Maps
