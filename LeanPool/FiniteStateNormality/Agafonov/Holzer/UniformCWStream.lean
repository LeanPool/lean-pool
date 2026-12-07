/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformIndexEncoding
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.BranchingProgram
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform fixed-width instruction streams
Holzer (2002), Theorem 8, §6 V1. A stream instruction is either a
constant state map or one input query followed by two state maps.
All descriptor data are numerical functions of the input length and
the instruction number; the input word is consulted only by a query.
-/

@[expose] public section



namespace Agafonov.Holzer

noncomputable section

/-- The fixed finite set of maps on a width-b state space has b^b
elements. -/
theorem cwMapCard (b : ℕ) :
    Fintype.card (Fin b → Fin b) = b^b := by
  rw [Fintype.card_pi_const,Fintype.card_fin]

/-- A fixed enumeration of every map on Fin b by the numbers below b^b. -/
def cwMapEncode {b : ℕ} (f : Fin b → Fin b) : Fin (b^b) :=
  Fin.cast (cwMapCard b) (Fintype.equivFin (Fin b → Fin b) f)

/-- The total decoder for the fixed finite map enumeration. -/
def cwMapDecode {b : ℕ} (c : Fin (b ^ b)) : Fin b → Fin b :=
  (Fintype.equivFin (Fin b → Fin b)).symm
    (Fin.cast (cwMapCard b).symm c)

/-- Encoding followed by decoding recovers the original state map. -/
theorem cwMapDecode_encode {b : ℕ} (f : Fin b → Fin b) :
    cwMapDecode (cwMapEncode f) = f := by
  simp [cwMapDecode, cwMapEncode]

/-- Decoding followed by encoding recovers the original map identifier. -/
theorem cwMapEncode_decode {b : ℕ} (c : Fin (b ^ b)) :
    cwMapEncode (cwMapDecode c) = c := by
  apply Fin.ext
  simp [cwMapDecode, cwMapEncode]

/-- The map enumeration is a bijection. -/
theorem cwMapEncode_bijective (b : ℕ) :
    Function.Bijective (@cwMapEncode b) := by
  constructor
  · intro f g h
    have he := congrArg (cwMapDecode (b := b)) h
    simp only [cwMapDecode_encode] at he
    exact he
  · intro c
    exact ⟨cwMapDecode c, cwMapEncode_decode c⟩

/-- An invalid natural map code has the identity as its total fallback. -/
def cwMapDecodeNat (b c : ℕ) : Fin b → Fin b :=
  if h : c < b^b then cwMapDecode ⟨c,h⟩ else id

/-- The fixed instruction alphabet. -/
inductive CWStreamInstruction (b n : ℕ) where
  | constMap (f : Fin b → Fin b)
  | queryMap (j : Fin n) (f₀ f₁ : Fin b → Fin b)

/-- Apply one stream instruction to a state on the given input. -/
def cwStreamApply {b n : ℕ} (x : Fin n → Bool) :
    CWStreamInstruction b n → Fin b → Fin b
  | .constMap f, s => f s
  | .queryMap j f₀ f₁, s => if x j then f₁ s else f₀ s

/-- The fixed four-natural descriptor tuple:
type tag, address, zero-map code, one-map code. -/
abbrev CWStreamDescriptor := ℕ × ℕ × ℕ × ℕ

/-- A stream has fixed width, start and accepting set. Its descriptor
at (n,t) is a fixed tuple of natural numbers. The validity condition
distinguishes constant and query instructions and makes every query
address a genuine input coordinate. -/
structure CWStreamSpec where
  /-- Number of control states in the constant-width program. -/
  b : ℕ
  b_pos : 0 < b
  /-- Active state before reading any instructions. -/
  start : Fin b
  /-- Set of accepting control states. -/
  accepting : Finset (Fin b)
  /-- Program length for each input length. -/
  depth : ℕ → ℕ
  /-- Descriptor of the instruction at a given input length and index. -/
  descriptor : ℕ → ℕ → CWStreamDescriptor
  descriptor_valid : ∀ n t, t < depth n →
    let tag := (descriptor n t).1
    let address := (descriptor n t).2.1
    let zeroCode := (descriptor n t).2.2.1
    let oneCode := (descriptor n t).2.2.2
    (tag = 0 ∧ address = 0 ∧ zeroCode = oneCode ∧ zeroCode < b^b) ∨
    (tag = 1 ∧ address < n ∧ zeroCode < b^b ∧ oneCode < b^b)

/-- Decode a descriptor tuple. Invalid tags or query addresses give
the identity instruction; an invalid map code gives the identity map
in its own component. Valid stream positions never use these fallbacks. -/
def cwStreamDecodeDescriptor (S : CWStreamSpec) (n t : ℕ) :
    CWStreamInstruction S.b n :=
  let d := S.descriptor n t
  if _htag : d.1 = 0 then
    .constMap (cwMapDecodeNat S.b d.2.2.1)
  else if _htag : d.1 = 1 then
    if haddr : d.2.1 < n then
      .queryMap ⟨d.2.1,haddr⟩
        (cwMapDecodeNat S.b d.2.2.1)
        (cwMapDecodeNat S.b d.2.2.2)
    else
      .constMap id
  else
    .constMap id

/-- At and beyond the advertised depth, the stream is padded by
identity instructions. -/
def cwStreamInstruction (S : CWStreamSpec) (n t : ℕ) :
    CWStreamInstruction S.b n :=
  if t < S.depth n then cwStreamDecodeDescriptor S n t else .constMap id

/-- Every stream descriptor is a valid constant or query instruction. -/
theorem cwStreamInstruction_valid (S : CWStreamSpec) (n t : ℕ)
    (ht : t < S.depth n) :
    (∃ f, cwStreamInstruction S n t = .constMap f) ∨
    (∃ j f₀ f₁, cwStreamInstruction S n t = .queryMap j f₀ f₁) := by
  unfold cwStreamInstruction
  rw [ite_eq_left ht]
  unfold cwStreamDecodeDescriptor
  obtain h | h := S.descriptor_valid n t ht
  · rcases h with ⟨htag,_haddr,_hmaps,_hcode⟩
    simp [htag]
  · rcases h with ⟨htag,haddr,_hzero,_hone⟩
    simp [htag,haddr]

/-- The numerical indexability obligations for a stream. The unary
depth and all four binary descriptor components use the frozen
LIndexed graph-language convention (Holzer, Lemma 7). -/
def CWStreamIndexable (S : CWStreamSpec) : Prop :=
  HolzerIndexedUnary S.depth ∧
  HolzerIndexedBinary (fun n t => (S.descriptor n t).1) ∧
  HolzerIndexedBinary (fun n t => (S.descriptor n t).2.1) ∧
  HolzerIndexedBinary (fun n t => (S.descriptor n t).2.2.1) ∧
  HolzerIndexedBinary (fun n t => (S.descriptor n t).2.2.2)

/-- The interval fold of a stream, starting at instruction a and
applying exactly len instructions in increasing order. -/
def cwStreamFoldInterval (S : CWStreamSpec) {n : ℕ}
    (x : Fin n → Bool) (a : ℕ) : ℕ → Fin S.b → Fin S.b
  | 0, s => s
  | len+1, s =>
      cwStreamApply x (cwStreamInstruction S n (a+len))
        (cwStreamFoldInterval S x a len s)

/-- Concatenating two adjacent instruction intervals is composition
of their folds (Holzer, Theorem 8, §6 V1). -/
theorem cwStreamFoldInterval_append (S : CWStreamSpec) {n : ℕ}
    (x : Fin n → Bool) (a m j : ℕ) (s : Fin S.b) :
    cwStreamFoldInterval S x a (m+j) s =
      cwStreamFoldInterval S x (a+m) j
        (cwStreamFoldInterval S x a m s) := by
  induction j with
  | zero =>
      simp [cwStreamFoldInterval]
  | succ j ih =>
      rw [Nat.add_succ, cwStreamFoldInterval, cwStreamFoldInterval, ih]
      congr 2
      omega

/-- Exhaustion acceptance: after exactly d(n) instructions the
current state must belong to the fixed accepting set. -/
def cwStreamAccepts (S : CWStreamSpec) (w : List Bool) : Prop :=
  cwStreamFoldInterval S (HolzerBPInput w) 0 (S.depth w.length) S.start
    ∈ S.accepting

/-- The actual adjacent-layer program induced by a stream. A constant
map is a relay node; a query map is one query node. -/
def cwStreamLayeredProgram (S : CWStreamSpec) (n : ℕ) :
    HolzerLayeredProgram n where
  width := S.b
  depth := S.depth n
  start := S.start
  final := S.accepting
  nodes := fun t s =>
    match cwStreamInstruction S n t.val with
    | .constMap f => .relay (f s)
    | .queryMap j f₀ f₁ => .query j (f₀ s) (f₁ s)

/-- One stream instruction and its layered-program node have exactly
the same deterministic successor relation. -/
theorem cwStreamLayeredProgram_branch (S : CWStreamSpec) {n : ℕ}
    (x : Fin n → Bool) (t : Fin (S.depth n)) (s r : Fin S.b) :
    HolzerBranchStep x ((cwStreamLayeredProgram S n).nodes t s) r ↔
      r = cwStreamApply x (cwStreamInstruction S n t.val) s := by
  cases h : cwStreamInstruction S n t.val with
  | constMap f =>
      simp [cwStreamLayeredProgram, h, HolzerBranchStep, cwStreamApply]
  | queryMap j f₀ f₁ =>
      simp [cwStreamLayeredProgram, h, HolzerBranchStep, cwStreamApply]

/-- The induced layered program has no split nodes. -/
theorem cwStreamLayeredProgram_deterministic (S : CWStreamSpec) (n : ℕ) :
    HolzerBPDeterministic (cwStreamLayeredProgram S n) := by
  intro t s
  cases h : cwStreamInstruction S n t.val <;> simp [cwStreamLayeredProgram, h]

/-- Reachability at layer t is the singleton state produced by the
first t instructions of the stream. -/
theorem cwStreamLayeredProgram_reach (S : CWStreamSpec) {n : ℕ}
    (x : Fin n → Bool) (t : ℕ) (ht : t ≤ S.depth n)
    (r : Fin S.b) :
    HolzerBPReach (cwStreamLayeredProgram S n) x t r ↔
      r = cwStreamFoldInterval S x 0 t S.start := by
  induction t generalizing r with
  | zero =>
      simp [HolzerBPReach, cwStreamFoldInterval, cwStreamLayeredProgram]
  | succ t ih =>
      have hlt : t < S.depth n := by omega
      constructor
      · rintro ⟨h,u,hu,hs⟩
        have hu' := (ih (by omega) u).mp hu
        have hs' := (cwStreamLayeredProgram_branch S x ⟨t,h⟩ u r).mp hs
        rw [hu'] at hs'
        rw [cwStreamFoldInterval,Nat.zero_add]
        exact hs'
      · intro hr
        refine ⟨hlt, cwStreamFoldInterval S x 0 t S.start, ?_, ?_⟩
        · exact (ih (by omega) (cwStreamFoldInterval S x 0 t S.start)).mpr rfl
        · apply (cwStreamLayeredProgram_branch S x ⟨t,hlt⟩ _ r).mpr
          rw [cwStreamFoldInterval, Nat.zero_add] at hr
          exact hr

/-- Exhaustion of the layered program and exhaustion of the stream
have exactly the same acceptance condition. -/
theorem cwStreamLayeredProgram_accepts (S : CWStreamSpec) (w : List Bool) :
    HolzerBPAccepts (cwStreamLayeredProgram S w.length) (HolzerBPInput w) ↔
      cwStreamAccepts S w := by
  constructor
  · rintro ⟨r,hr,ha⟩
    have hr' := (cwStreamLayeredProgram_reach S (HolzerBPInput w)
      (S.depth w.length) le_rfl r).mp hr
    subst r
    exact ha
  · intro ha
    exact ⟨cwStreamFoldInterval S (HolzerBPInput w) 0
      (S.depth w.length) S.start,
      (cwStreamLayeredProgram_reach S (HolzerBPInput w)
        (S.depth w.length) le_rfl _).mpr rfl, ha⟩

/-- Uniform fixed-width one-query streams, with fixed start and
accepting states and length-indexed LIndexed descriptors. -/
def UniformCWStream : Set (Set (List Bool)) :=
  {A | ∃ S : CWStreamSpec, CWStreamIndexable S ∧
    ∀ w, w ∈ A ↔ cwStreamAccepts S w}


end

end Agafonov.Holzer
