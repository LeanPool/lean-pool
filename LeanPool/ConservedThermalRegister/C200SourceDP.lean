/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200MappedPhysical

/-! # Direct bitwire connection from the genuine normalized Gaussian rows into the native DP
No conversion of a symbolic Gaussian rational or probability table occurs in this implementation. -/

@[expose] public section

namespace C200.Coding.InnerBits.Parameter
open U3 C200.Coding C200.Coding.Resource C200.Coding.InnerScan
/-- Even truncating an overwide computed word is only physical wire selection and zero fill.
-/
theorem rewire_any (h : ℕ) (a : List Bool) : word h (value a) = pad h a := by
  induction h generalizing a with
  | zero => simp [word, pad]
  | succ h ih =>
    cases a with
    |
      nil =>
      simp only [value, word, Nat.zero_mod, Nat.zero_div, pad, List.take_nil, List.length_nil,
        Nat.sub_zero, List.nil_append, List.replicate_succ]
      congr 1;
      simpa only [value, pad, List.take_nil, List.length_nil, Nat.sub_zero,
        List.nil_append] using ih []
    | cons x
      xs =>
      have m : (x.toNat + 2 * value xs) % 2 = x.toNat := by cases x <;> simp
      have d : (x.toNat + 2 * value xs) / 2 = value xs := by cases x <;> simp; omega
      simp only [word, value, m, d, ih, pad, List.take_succ_cons, List.length_cons,
        Nat.add_sub_add_right, List.cons_append]
      cases x <;> rfl
/-- The actual dataflow: raw rational parameter words are compiled into the 2b+1 signed
outputs at each physical site type, then bounded pad/truncate wires connect to the native joint DP.
-/
def sourceDP {R k : ℕ} (L b H : ℕ) (boxes : Fin R → Box) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) :=
  let rows := Vector.ofFn fun j : Fin R => rowCircuit (boxCells (boxes j) b H)
  let w := jointWidth b L R
  let array :=
    Vector.ofFn fun j : Fin R => SiteArray.build (fun i => pad w (rows[j].rows.get i))
  bitDP (nativeAlphabet L k) w (digitList b) R (fun j => array[j].get)
    (scalarShift blank read site) L
/-- The entire actual output array and transition-gate counters are *identical* to those
in the native physical code. No theorem about equality of rates alone is used at this join. -/
theorem sourceDP_eq {R k : ℕ} (L b H : ℕ) (name : Fin R → ℕ → Box)
    (fit : ∀ j, (name j b).Fits H) (lo : ∀ j, 0 < (name j b).cold)
    (hi : ∀ j, 0 < (name j b).hot) (blank : Fin R) (read : Fin (k + 1) → Fin R) :
    sourceDP L b H (fun j => name j b) blank read = nativeBitDP L b name blank read :=
  by
  let row := fun j : Fin R => rowCircuit (boxCells (name j b) b H)
  have ep (j : Fin R) (i : Sites b) : value ((row j).rows.get i) = memoTicks name b j i :=
    by
    have v := (box_row (b := b) (fit j) (lo j) (hi j)).1 i
    simpa [row, memoTicks, buildColdRow_eq (lo j) (hi j)] using v
  dsimp only [sourceDP, nativeBitDP]
  apply
    congrArg
      (fun g : Fin R → Sites b → List Bool =>
        bitDP (nativeAlphabet L k) (jointWidth b L R) (digitList b) R g
          (scalarShift blank read site) L)
  funext j i
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, SiteArray.get_build]
  change
    pad (jointWidth b L R) ((row j).rows.get i) =
      word (jointWidth b L R) (memoTicks name b j i)
  rw [← ep, rewire_any]
end C200.Coding.InnerBits.Parameter
