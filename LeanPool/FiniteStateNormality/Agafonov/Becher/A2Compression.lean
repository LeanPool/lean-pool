/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.ENNReal.Inv

/-!
# Finite information-lossless compression

Becher and Heiber, *Normal numbers and finite automata*,
Theoret. Comput. Sci. 477 (2013), 109–116, Section 2.2
(items D2–D5, U1–U2, and the cross-paper compatibility D8).

The one-input finite-word interface extends the alphabet and output-arity
parameters of the existing normalized transducer syntax. It does not
change the accepted-stream semantics or the definition of Becher.rho.
-/

@[expose] public section



namespace Agafonov.Becher.A2

open Filter
open scoped ENNReal BigOperators

noncomputable section

/-- D2 and D7: a total letter-to-words transition table. The initial
state ensures a nonempty finite state space. One input letter is consumed
on each transition; every component of the emitted vector may be empty.
No final output, endmarker, or input-epsilon transition is present.
The paper uses output arity one or two. -/
structure SequentialTable (a b d q : ℕ) where
  /-- Initial control state of the sequential transducer. -/
  start : Fin q
  /-- Read one letter and produce a new state and one output word per tape. -/
  step : Fin q → Fin a → Fin q × (Fin d → List (Fin b))

namespace SequentialTable

variable {a b d q : ℕ}

/-- Finite record from an arbitrary state, including the empty input.
There is no productivity condition on any output component. -/
def runFrom (C : SequentialTable a b d q) (p : Fin q) :
    List (Fin a) → Fin q × (Fin d → List (Fin b))
  | [] => (p, fun _ => [])
  | x :: u =>
      let z := C.step p x
      let r := C.runFrom z.1 u
      (r.1, fun i => z.2 i ++ r.2 i)

/-- The initial-state record includes the final state and ALL output histories. -/
def record (C : SequentialTable a b d q) (u : List (Fin a)) :
    Fin q × (Fin d → List (Fin b)) := C.runFrom C.start u

/-- The end state on a finite input. -/
def endState (C : SequentialTable a b d q) (u : List (Fin a)) : Fin q :=
  (C.record u).1

/-- The finite history on output tape i. -/
def output (C : SequentialTable a b d q) (u : List (Fin a)) (i : Fin d) :
    List (Fin b) := (C.record u).2 i

/-- D3: finite information losslessness. Compare records of ALL finite
inputs, including the empty word and inputs of different lengths.
Final state cannot be discarded. This is not Becher.OneToOne. -/
def FiniteLossless (C : SequentialTable a b d q) : Prop :=
  Function.Injective C.record

/-- Reachability includes the initial state via the empty input. -/
def Reachable (C : SequentialTable a b d q) (p : Fin q) : Prop :=
  ∃ u : List (Fin a), C.endState u = p

/-- Sum of emitted lengths, including the two-output case of D7. -/
def totalLength (C : SequentialTable a b d q) (u : List (Fin a)) : ℕ :=
  ∑ i : Fin d, (C.output u i).length

/-- Sum-length productivity, not productivity of every component.
A lossless two-output table may leave one tape permanently empty. -/
def Productive (C : SequentialTable a b d q) (x : ℕ → Fin a) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ C.totalLength (prefixList x n)

@[simp] theorem runFrom_nil (C : SequentialTable a b d q) (p : Fin q) :
    C.runFrom p [] = (p, fun _ => []) := rfl

@[simp] theorem endState_nil (C : SequentialTable a b d q) :
    C.endState [] = C.start := rfl

@[simp] theorem output_nil (C : SequentialTable a b d q) (i : Fin d) :
    C.output [] i = [] := rfl

/-- Concatenation threads the state and appends each finite history. -/
theorem runFrom_append (C : SequentialTable a b d q) (p : Fin q)
    (u v : List (Fin a)) :
    C.runFrom p (u ++ v) =
      ((C.runFrom (C.runFrom p u).1 v).1,
        fun i => (C.runFrom p u).2 i ++ (C.runFrom (C.runFrom p u).1 v).2 i) := by
  induction u generalizing p with
  | nil => simp [runFrom]
  | cons x u ih =>
      simp only [List.cons_append, runFrom]
      rw [ih (C.step p x).1]
      simp only [List.append_assoc]

/-- A one-state copier is a finite-record witness, including the empty input. -/
def copy (a : ℕ) : SequentialTable a a 1 1 where
  start := 0
  step := fun _ x => (0, fun _ => [x])

theorem copy_run_output (a : ℕ) (p : Fin 1) (u : List (Fin a)) (i : Fin 1) :
    ((copy a).runFrom p u).2 i = u := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
      change [x] ++ ((copy a).runFrom 0 u).2 i = x :: u
      rw [ih 0]
      rfl

theorem copy_lossless (a : ℕ) : (copy a).FiniteLossless := by
  intro u v h
  have h' := congrArg (fun r : Fin 1 × (Fin 1 → List (Fin a)) => r.2 0) h
  change ((copy a).runFrom (copy a).start u).2 0 =
    ((copy a).runFrom (copy a).start v).2 0 at h'
  rw [copy_run_output, copy_run_output] at h'
  exact h'

/-- D7 sanity construction: a second output tape may remain empty.
This embeds the syntax of a one-output table, without an acceptance test. -/
def withEmptySecond (C : SequentialTable a b 1 q) : SequentialTable a b 2 q where
  start := C.start
  step := fun p x =>
    ((C.step p x).1, fun i => if i = (0 : Fin 2) then (C.step p x).2 0 else [])

theorem withEmptySecond_empty (C : SequentialTable a b 1 q)
    (p : Fin q) (u : List (Fin a)) :
    (C.withEmptySecond.runFrom p u).2 1 = [] := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
      change (if (1 : Fin 2) = 0 then (C.step p x).2 0 else []) ++
        (C.withEmptySecond.runFrom (C.step p x).1 u).2 1 = []
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), List.nil_append]
      exact ih (C.step p x).1

end SequentialTable

/-- D4, audit E2: the information-unit conversion is the real logarithm,
not a rounded codeword length. The valid alphabet domain is a,b ≥ 2. -/
def informationUnit (a b : ℕ) : ℝ := Real.logb (b : ℝ) (a : ℝ)

theorem informationUnit_pos {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    0 < informationUnit a b := by
  have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hb' : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  exact Real.logb_pos hb' ha'

namespace SequentialTable

variable {a b d q : ℕ}

/-- D4 finite-word ratio: only defined on the intended nonempty-word
domain, with a and b at least two. Use ENNReal to match Becher.rho.
For valid parameters the finite quotient is an ordinary real ratio. -/
def wordRatio (C : SequentialTable a b d q) (_ha : 2 ≤ a) (_hb : 2 ≤ b)
    (u : List (Fin a)) (_hu : u ≠ []) : ℝ≥0∞ :=
  (C.totalLength u : ℝ≥0∞) /
    ((u.length : ℝ≥0∞) * ENNReal.ofReal (informationUnit a b))

/-- D4 asymptotic sequence: the value at n=0 is a convention only,
not a quotient on an empty word. Defined even for nonlossless tables. -/
def prefixRatio (C : SequentialTable a b d q) (_ha : 2 ≤ a) (_hb : 2 ≤ b)
    (x : ℕ → Fin a) (n : ℕ) : ℝ≥0∞ :=
  if n = 0 then 0 else
    (C.totalLength (prefixList x n) : ℝ≥0∞) /
      ((n : ℝ≥0∞) * ENNReal.ofReal (informationUnit a b))

/-- D4/D7: normalized liminf per consumed input letter. -/
def streamRate (C : SequentialTable a b d q) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) : ℝ≥0∞ :=
  liminf (C.prefixRatio ha hb x) atTop

@[simp] theorem prefixRatio_zero (C : SequentialTable a b d q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (x : ℕ → Fin a) :
    C.prefixRatio ha hb x 0 = 0 := rfl

theorem prefixRatio_eq_wordRatio (C : SequentialTable a b d q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (x : ℕ → Fin a) (n : ℕ) (hn : 0 < n)
    (hne : prefixList x n ≠ []) :
    C.prefixRatio ha hb x n = C.wordRatio ha hb (prefixList x n) hne := by
  simp [prefixRatio, wordRatio, Nat.ne_of_gt hn]

end SequentialTable

/-- D4/D7: auxiliary fixed-output-alphabet IL infimum. Arity one is
the plain auxiliary rate and arity two is the two-output rate.
Do not replace the existing acceptance-indexed Becher.rho. -/
def ilRatio {a : ℕ} (b d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (_hd : 0 < d)
    (x : ℕ → Fin a) : ℝ≥0∞ :=
  ⨅ (q : ℕ) (C : SequentialTable a b d q) (_ : C.FiniteLossless),
    C.streamRate ha hb x

/-- D5: strict compressibility by a total finite lossless one-output
table. Equality with one is not compression. -/
def Compressible {a : ℕ} (b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) : Prop :=
  ∃ (q : ℕ) (C : SequentialTable a b 1 q),
    C.FiniteLossless ∧ C.streamRate ha hb x < 1

/-- D5: no strict gain by any total finite IL table. -/
def Incompressible {a : ℕ} (b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) : Prop := ¬ Compressible b ha hb x

/-! ## A1 adapter: unary normalized tables only -/

/-- The same-alphabet one-output specialization of a total table is a
normalized unary A1 transducer. Its enabled mask is always the singleton. -/
def SequentialTable.toA1 {a q : ℕ} (C : SequentialTable a a 1 q) :
    Transducer a 1 where
  size := q
  start := C.start
  mask := fun _ => Finset.univ
  step := fun p x =>
    let z := C.step p (x ⟨0, Finset.mem_univ _⟩)
    some (z.1, z.2 0)
  mask_nonempty := fun _ _ _ => ⟨0, Finset.mem_univ _⟩

/-- Extract the normalized unary partial letter table of A1. On a
successful transition its nonempty mask forces exactly one input read. -/
def unaryStep {a : ℕ} (M : Transducer a 1) (p : Fin M.size) (x : Fin a) :
    Option (Fin M.size × List (Fin a)) := M.step p (fun _ => x)

/-- Finite-record semantics of the same A1 partial table. In particular
a failed finite run remains undefined; no injection into Option is imposed. -/
def unaryRunFrom {a : ℕ} (M : Transducer a 1) (p : Fin M.size) :
    List (Fin a) → Option (Fin M.size × List (Fin a))
  | [] => some (p, [])
  | x :: u => (unaryStep M p x).bind fun z =>
      (unaryRunFrom M z.1 u).map fun r => (r.1, z.2 ++ r.2)

/-- Totality on all states and input letters, not just an accepting stream. -/
def UnaryTotal {a : ℕ} (M : Transducer a 1) : Prop :=
  ∀ p x, (unaryStep M p x).isSome

/-- Unwrap a total unary A1 table. No losslessness assumption is built
into the conversion. -/
def ofA1 {a : ℕ} (M : Transducer a 1) (h : UnaryTotal M) :
    SequentialTable a a 1 M.size where
  start := M.start
  step := fun p x =>
    let z := (unaryStep M p x).get (h p x)
    (z.1, fun _ => z.2)

@[simp] theorem unaryRunFrom_nil {a : ℕ} (M : Transducer a 1) (p : Fin M.size) :
    unaryRunFrom M p [] = some (p, []) := rfl

theorem toA1_total {a q : ℕ} (C : SequentialTable a a 1 q) :
    UnaryTotal C.toA1 := by
  intro p x
  rfl

/-- D2/D8: exact finite-prefix correspondence for partial A1 unary
runs. At every successful time, time equals read rank. The output
and state are the partial finite record, not a separate machine run. -/
def unaryRunCorrespondenceStatement : Prop :=
  ∀ (a : ℕ), 2 ≤ a → ∀ (M : Transducer a 1) (x : ℕ → Fin a)
    (t : ℕ) (c : Config M),
    M.config (input1 x) t = some c ↔
      unaryRunFrom M M.start (prefixList x t) = some (c.state, c.out) ∧
        (∀ i : Fin 1, c.pos i = t)

/-- D2/D8: finite records agree under both total unary adapters.
The raw A1 ratio is used below only with the stated totality. -/
def unaryTotalCompatibilityStatement : Prop :=
  (∀ (a q : ℕ), 2 ≤ a → ∀ (C : SequentialTable a a 1 q) (u : List (Fin a)),
    unaryRunFrom C.toA1 C.toA1.start u = some (C.endState u, C.output u 0)) ∧
  (∀ (a : ℕ), 2 ≤ a → ∀ (M : Transducer a 1) (h : UnaryTotal M) (u : List (Fin a)),
    unaryRunFrom M M.start u = some ((ofA1 M h).endState u, (ofA1 M h).output u 0))

/-- D4/D8: total same-alphabet one-output runs have the same rate.
A1 acceptance for the embedded table is precisely unbounded output.
Neither assertion identifies finite losslessness with stream injection. -/
def unaryRateCompatibilityStatement : Prop :=
  ∀ (a q : ℕ) (ha : 2 ≤ a) (C : SequentialTable a a 1 q) (x : ℕ → Fin a),
    C.toA1.ratio Nat.one_pos (input1 x) = C.streamRate ha ha x ∧
      (C.toA1.Accepts (input1 x) ↔ C.Productive x)

/-- D3/D8, audit E13: on a total, everywhere productive table, accepted
stream injection implies finite-record injection. The converse fails:
remember the first bit in one of two permanent states, emit nothing for
that bit, then copy the suffix. Finite records distinguish the bit;
infinite outputs do not. Dropping productivity fails in the other
direction: copy the first bit, then copy forever on 1 or discard forever
on 0. The accepted domain is injective, but 00 and 01 have equal records. -/
def productiveStreamInjectionStatement : Prop :=
  ∀ (a q : ℕ), 2 ≤ a → ∀ C : SequentialTable a a 1 q,
    (∀ x : ℕ → Fin a, C.toA1.Accepts (input1 x)) →
    OneToOne C.toA1 → C.FiniteLossless

/-- D8, audit E16: pointwise equality with the EXISTING accepted-domain
infimum, for every prescribed output alphabet of size at least two.
A1's raw ratio after a failed run is zero, not infinity; a machine
with no enabled transitions would make an unrestricted infimum zero.
Becher.rho already includes its essential Accepts binder. -/
def plainRatioCompatibilityStatement : Prop :=
  ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (x : ℕ → Fin a),
    rho x = ilRatio b 1 ha hb Nat.one_pos x

end
end Agafonov.Becher.A2
