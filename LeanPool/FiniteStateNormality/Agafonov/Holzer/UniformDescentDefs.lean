/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformCWStream
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformBarringtonDescent

/-!
# Descent states for random access to the padded Barrington word

Holzer (2002), Theorem 8. The instruction at a given index of the padded
word of a formula family is found by walking from the root of the formula
tree to one node per level. The walk keeps the heap address, the current
target permutation, the polarity, the residual index, the block size, an
inversion flag and a flag recording that the walk has reached an explicit
target constant.
-/

@[expose] public section



namespace Agafonov.Holzer

noncomputable section

/-- Number below `5^5` coding a permutation of five slots as a total map. -/
def uniformPermCode (p : BarringtonPerm) : ℕ :=
  (cwMapEncode (b := 5) (fun i => p i)).val

theorem uniformPermCode_lt (p : BarringtonPerm) : uniformPermCode p < 5 ^ 5 :=
  (cwMapEncode (b := 5) (fun i => p i)).isLt

theorem cwMapDecodeNat_encode {b : ℕ} (f : Fin b → Fin b) :
    cwMapDecodeNat b (cwMapEncode f).val = f := by
  unfold cwMapDecodeNat
  rw [dite_eq_left (cwMapEncode f).isLt]
  exact cwMapDecode_encode f

theorem cwMapDecodeNat_permCode (p : BarringtonPerm) :
    cwMapDecodeNat 5 (uniformPermCode p) = fun i => p i :=
  cwMapDecodeNat_encode (b := 5) (fun i => p i)

theorem uniformPermCode_injective : Function.Injective uniformPermCode := by
  intro p q h
  have h1 := cwMapDecodeNat_permCode p
  have h2 := cwMapDecodeNat_permCode q
  rw [h] at h1
  apply Equiv.ext
  intro i
  exact congrFun (h1.symm.trans h2) i

/-- The numerical descriptor (tag, address, zero-map code, one-map code)
of a Barrington instruction. -/
def uniformInstrDescriptor {n : ℕ} : BarringtonInstruction n → CWStreamDescriptor
  | .fixedPermutation p => (0, 0, uniformPermCode p, uniformPermCode p)
  | .query i z o => (1, i.val, uniformPermCode z, uniformPermCode o)

/-- The descriptor of the instruction at index `j` of the padded word at
input length `n`. -/
def uniformFamilyDescriptor (F : (n : ℕ) → HolzerFormula n) (C n j : ℕ) :
    CWStreamDescriptor :=
  uniformInstrDescriptor (uniformBarringtonFamilyInstrAt F C n j)

/-- A descent state. The field `big` is `8 ^ (remaining fuel)`; `kst` records
that the walk has ended in an explicit target constant. An address zero is
the absent node and means an identity instruction. -/
structure DescState where
  /-- Heap address of the current formula node, with zero for an absent node. -/
  p : ℕ
  /-- Accumulated target conjugating permutation. -/
  a : BarringtonPerm
  /-- Polarity used to interpret the current formula node. -/
  e : Bool
  /-- Residual instruction index within the current subword. -/
  j : ℕ
  /-- Power of eight tracking the remaining descent fuel. -/
  big : ℕ
  /-- Whether to invert the effective instruction. -/
  s : Bool
  /-- Whether descent has reached an explicit target constant. -/
  kst : Bool

/-- Initial state at the root with the given fuel power and index. -/
def descInit (big j : ℕ) : DescState :=
  ⟨1, 1, false, j, big, false, false⟩

/-- Replace the child choice: heap address, target twist, polarity, residual
index and inversion flag. -/
def descMove (σ : DescState) (p : ℕ) (a : BarringtonPerm) (e : Bool) (j : ℕ)
    (flip : Bool) : DescState :=
  ⟨p, a, e, j, σ.big / 8, if flip then !σ.s else σ.s, σ.kst⟩

/-- The block selection of a conjunction in the effective And form. -/
def descAnd (σ : DescState) (L b r : ℕ) (e : Bool) : DescState :=
  match b with
  | 0 => descMove σ (2 * σ.p) (σ.a * uniformBarringtonConjugatorS) e r false
  | 1 => descMove σ (2 * σ.p + 1) (σ.a * uniformBarringtonConjugatorT) e r false
  | 2 => descMove σ (2 * σ.p) (σ.a * uniformBarringtonConjugatorS) e (L - 1 - r) true
  | 3 => descMove σ (2 * σ.p + 1) (σ.a * uniformBarringtonConjugatorT) e (L - 1 - r) true
  | _ => { σ with p := 0, big := σ.big / 8 }

/-- The block selection of a disjunction in the effective Or form; `e` is the
polarity passed to the children. -/
def descOr (σ : DescState) (L b r : ℕ) (e : Bool) : DescState :=
  match b with
  | 0 => if r = 0 then { σ with kst := true, big := σ.big / 8 }
         else { σ with p := 0, big := σ.big / 8 }
  | 1 => descMove σ (2 * σ.p + 1) (σ.a * uniformBarringtonConjugatorT) e r false
  | 2 => descMove σ (2 * σ.p) (σ.a * uniformBarringtonConjugatorS) e r false
  | 3 => descMove σ (2 * σ.p + 1) (σ.a * uniformBarringtonConjugatorT) e (L - 1 - r) true
  | 4 => descMove σ (2 * σ.p) (σ.a * uniformBarringtonConjugatorS) e (L - 1 - r) true
  | _ => { σ with p := 0, big := σ.big / 8 }

/-- One descent step, given the label function of the formula tree. Leaves
and absent nodes are absorbing, and so is the explicit-target flag and
every state whose block size is exhausted. -/
def descStep (lab : ℕ → ℕ) (σ : DescState) : DescState :=
  if σ.kst ∨ σ.big < 8 then { σ with big := σ.big / 8 } else
  let L := σ.big / 8
  let b := σ.j / L
  let r := σ.j % L
  match lab σ.p with
  | 3 => if b = 0 then descMove σ (2 * σ.p) σ.a (!σ.e) r false
         else { σ with p := 0, big := σ.big / 8 }
  | 4 => if σ.e then descOr σ L b r false else descAnd σ L b r false
  | 5 => if σ.e then descAnd σ L b r true else descOr σ L b r true
  | _ => { σ with big := σ.big / 8 }

/-- The descriptor of the instruction at `j`, with the identity beyond the
length of the padded word (the word has length `8 ^ uniformBarringtonHeight C n`). -/
def uniformStreamDescriptor (F : (n : ℕ) → HolzerFormula n) (C n j : ℕ) :
    CWStreamDescriptor :=
  if j < 8 ^ uniformBarringtonHeight C n then uniformFamilyDescriptor F C n j
  else (0, 0, uniformPermCode 1, uniformPermCode 1)

/-- The state after `h` steps. -/
def descRun (lab : ℕ → ℕ) : ℕ → DescState → DescState
  | 0, σ => σ
  | h + 1, σ => descRun lab h (descStep lab σ)

/-- Inversion of a permutation when the flag is set. -/
def descTwist (s : Bool) (q : BarringtonPerm) : BarringtonPerm :=
  if s then q⁻¹ else q

/-- The instruction descriptor read off from a final state. -/
def descOut (lab : ℕ → ℕ) (σ : DescState) : CWStreamDescriptor :=
  if σ.kst then
    (0, 0, uniformPermCode (descTwist σ.s (barringtonTarget σ.a)),
      uniformPermCode (descTwist σ.s (barringtonTarget σ.a)))
  else if σ.j ≠ 0 then (0, 0, uniformPermCode 1, uniformPermCode 1)
  else
    let l := lab σ.p
    if l = 1 ∨ l = 2 then
      let q := descTwist σ.s (if uniformBarringtonXor (decide (l = 2)) σ.e
        then barringtonTarget σ.a else 1)
      (0, 0, uniformPermCode q, uniformPermCode q)
    else if 6 ≤ l then
      (1, l - 6,
        uniformPermCode (descTwist σ.s (if uniformBarringtonXor false σ.e
          then barringtonTarget σ.a else 1)),
        uniformPermCode (descTwist σ.s (if uniformBarringtonXor true σ.e
          then barringtonTarget σ.a else 1)))
    else (0, 0, uniformPermCode 1, uniformPermCode 1)

end

end Agafonov.Holzer
