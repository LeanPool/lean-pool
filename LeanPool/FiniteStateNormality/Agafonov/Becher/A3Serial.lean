/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.NivenBlocking
public import LeanPool.FiniteStateNormality.Agafonov.FiniteStationary
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Aligned occurrences and typed serial machines

Álvarez, Becher and Carton, *Finite-state independence and normal sequences*,
J. Comput. System Sci. 103 (2019), 1–17, Definitions 3–5, 11–12, and the
complete schedule and lookahead construction in §3.
The corrected contracts of docs/becher/A3-cold-audit.md are used.

The common-base compression contracts are the existing Becher.Compressor,
rho, rhoCond and FSIndependent. Serial execution is a different syntax
from the A1 mask syntax. Equality of accepted compressor infima is a
future representation theorem, not a definitional identification.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators ENNReal

/-- Definition 3: contained occurrences. The empty word has one occurrence
at each cut, including the terminal cut (audit §1, item 3 and M9). -/
def containedCount {a : ℕ} (u w : List (Fin a)) : ℕ :=
  if u = [] then w.length + 1 else Agafonov.finiteSlidingCount u w

/-- Definition 3: aligned contained occurrences. For nonempty u the
zero-based start is divisible by u.length. The empty case is separate. -/
def alignedCount {a : ℕ} (u w : List (Fin a)) : ℕ :=
  if u = [] then w.length + 1 else Agafonov.finiteResidueCount u w 0

@[simp] theorem containedCount_empty {a : ℕ} (w : List (Fin a)) :
    containedCount [] w = w.length + 1 := by
  simp [containedCount]

@[simp] theorem alignedCount_empty {a : ℕ} (w : List (Fin a)) :
    alignedCount [] w = w.length + 1 := by
  simp [alignedCount]

theorem containedCount_too_long {a : ℕ} (u w : List (Fin a))
    (h : w.length < u.length) : containedCount u w = 0 := by
  have hn : u ≠ [] := by
    intro he
    subst u
    simp at h
  have hz : w.length - (u.length - 1) = 0 := by omega
  simp only [containedCount, ite_eq_right hn, Agafonov.finiteSlidingCount,
    hz, Finset.range_zero, Finset.sum_empty]

theorem alignedCount_too_long {a : ℕ} (u w : List (Fin a))
    (h : w.length < u.length) : alignedCount u w = 0 := by
  have hn : u ≠ [] := by
    intro he
    subst u
    simp at h
  have hz : w.length - (u.length - 1) = 0 := by omega
  simp only [alignedCount, ite_eq_right hn, Agafonov.finiteResidueCount,
    hz, Finset.range_zero, Finset.sum_empty]

/-- Definition 3/U1: the denominator is the number of aligned blocks,
not the number of individual symbols. -/
def AlignedNormal {a : ℕ} (x : ℕ → Fin a) : Prop :=
  ∀ u : List (Fin a), 0 < u.length →
    Tendsto (fun n : ℕ =>
      (alignedCount u (prefixList x (u.length * n)) : ℝ) / (n : ℝ))
      atTop (𝓝 (((a : ℝ) ^ u.length)⁻¹))

/-- Definitions 4–5, common-base accepted-domain wrapper (audit §5.1).
A1 ratio is used unchanged on acceptance; a nonaccepting run has value
top, not the zero used internally by the A1 ratio definition. -/
noncomputable def acceptedRatio {a l : ℕ} (M : Transducer a l)
    (hl : 0 < l) (x : Fin l → ℕ → Fin a) : ℝ≥0∞ := by
  classical
  exact if M.Accepts x then M.ratio hl x else ⊤

theorem acceptedRatio_eq_of_accepts {a l : ℕ} (M : Transducer a l)
    (hl : 0 < l) (x : Fin l → ℕ → Fin a) (h : M.Accepts x) :
    acceptedRatio M hl x = M.ratio hl x := by
  classical
  simp [acceptedRatio, h]

theorem acceptedRatio_eq_top {a l : ℕ} (M : Transducer a l)
    (hl : 0 < l) (x : Fin l → ℕ → Fin a) (h : ¬ M.Accepts x) :
    acceptedRatio M hl x = ⊤ := by
  classical
  simp [acceptedRatio, h]

/-- Definition 5 uses both nonzero plain ratios and both conditional equalities. -/
theorem independent_symm {a : ℕ} {x y : ℕ → Fin a}
    (h : FSIndependent x y) : FSIndependent y x := by
  rcases h with ⟨hxy, hyx, hx, hy⟩
  exact ⟨hyx, hxy, hy, hx⟩

/-- U2: one state chooses one input tape before observing a letter.
Each table row has just that tape's alphabet as its domain. A missing
transition stops the computation, rather than going to a default state.
Finite state spaces in all numbered contracts are Fin q. -/
structure SerialDriver (a b : ℕ) (Q : Type) where
  /-- State before a partial serial driver reads either input tape. -/
  start : Q
  /-- Tape choice in each state and partial transition table for that tape. -/
  table : Q → (Fin a → Option Q) ⊕ (Fin b → Option Q)

/-- A complete schedule has a total table on the scheduled alphabet. -/
structure CompleteDriver (a b : ℕ) (Q : Type) where
  /-- State before a complete serial driver reads either input tape. -/
  start : Q
  /-- Tape choice in each state and total transition table for that tape. -/
  table : Q → (Fin a → Q) ⊕ (Fin b → Q)

/-- Absolute cursors belong to run configurations only, not to a table row. -/
structure Cursors (Q : Type) where
  /-- Current control state of the driver. -/
  state : Q
  /-- Number of characters consumed from the left input. -/
  left : ℕ
  /-- Number of characters consumed from the right input. -/
  right : ℕ

namespace SerialDriver

variable {a b : ℕ} {Q : Type}

/-- The tape choice is part of the state and precedes the observation. -/
def leftSide (M : SerialDriver a b Q) (q : Q) : Prop :=
  match M.table q with
  | .inl _ => True
  | .inr _ => False

/-- Whether the tagged letter has a defined transition at the state. -/
def allowed (M : SerialDriver a b Q) (q : Q) (c : Fin a ⊕ Fin b) : Prop :=
  match M.table q, c with
  | .inl _, .inl _ => True
  | .inr _, .inr _ => True
  | _, _ => False

/-- Read and tag the next letter from the tape selected at the cursor. -/
def readLabel (M : SerialDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (c : Cursors Q) : Fin a ⊕ Fin b :=
  match M.table c.state with
  | .inl _ => .inl (x c.left)
  | .inr _ => .inr (y c.right)

/-- Advance one partial driver step, with failure when the transition is absent. -/
def next (M : SerialDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (c : Cursors Q) : Option (Cursors Q) :=
  match M.table c.state with
  | .inl f => (f (x c.left)).map (fun q => ⟨q, c.left + 1, c.right⟩)
  | .inr f => (f (y c.right)).map (fun q => ⟨q, c.left, c.right + 1⟩)

/-- Run the partial driver for the requested number of input reads. -/
def run (M : SerialDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) :
    ℕ → Option (Cursors Q)
  | 0 => some ⟨M.start, 0, 0⟩
  | t + 1 => (M.run x y t).bind (M.next x y)

/-- A zero-output driver is productive when both input cursors are unbounded.
An infinite transition sequence alone does not suffice. -/
def Productive (M : SerialDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) : Prop :=
  (∀ t, (M.run x y t).isSome) ∧
  (∀ N, ∃ t c, M.run x y t = some c ∧ N ≤ c.left ∧ N ≤ c.right)

theorem run_zero (M : SerialDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) :
    M.run x y 0 = some ⟨M.start, 0, 0⟩ := rfl

theorem run_none_succ (M : SerialDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (t : ℕ) (h : M.run x y t = none) : M.run x y (t + 1) = none :=
  congrArg (fun c => c.bind (M.next x y)) h

end SerialDriver

namespace CompleteDriver

variable {a b : ℕ} {Q : Type}

/-- View a complete driver as a serial driver with every transition defined. -/
def toSerial (M : CompleteDriver a b Q) : SerialDriver a b Q where
  start := M.start
  table q := match M.table q with
    | .inl f => .inl (fun c => some (f c))
    | .inr f => .inr (fun c => some (f c))

/-- Whether the driver reads the left tape in a given state. -/
def leftSide (M : CompleteDriver a b Q) (q : Q) : Prop :=
  match M.table q with
  | .inl _ => True
  | .inr _ => False

/-- Whether the tag of a letter matches the tape read in a given state. -/
def allowed (M : CompleteDriver a b Q) (q : Q) (c : Fin a ⊕ Fin b) : Prop :=
  match M.table q, c with
  | .inl _, .inl _ => True
  | .inr _, .inr _ => True
  | _, _ => False

/-- Read the target state when the tagged letter matches the selected tape. -/
def target (M : CompleteDriver a b Q) (q : Q) (c : Fin a ⊕ Fin b) : Option Q :=
  match M.table q, c with
  | .inl f, .inl z => some (f z)
  | .inr f, .inr z => some (f z)
  | _, _ => none

/-- Read and tag the next symbol at the complete driver's current cursor. -/
def readLabel (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (c : Cursors Q) : Fin a ⊕ Fin b :=
  match M.table c.state with
  | .inl _ => .inl (x c.left)
  | .inr _ => .inr (y c.right)

/-- Read one symbol, advancing the selected cursor and updating the state. -/
def next (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (c : Cursors Q) : Cursors Q :=
  match M.table c.state with
  | .inl f => ⟨f (x c.left), c.left + 1, c.right⟩
  | .inr f => ⟨f (y c.right), c.left, c.right + 1⟩

/-- Compute the complete driver's cursor after a specified number of reads. -/
def run (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) :
    ℕ → Cursors Q
  | 0 => ⟨M.start, 0, 0⟩
  | t + 1 => M.next x y (M.run x y t)

theorem next_consumption (M : CompleteDriver a b Q) (x : ℕ → Fin a)
    (y : ℕ → Fin b) (c : Cursors Q) :
    (M.next x y c).left + (M.next x y c).right = c.left + c.right + 1 := by
  unfold next
  split <;> dsimp <;> omega

/-- Each physical transition consumes exactly one input symbol. -/
theorem run_consumption (M : CompleteDriver a b Q) (x : ℕ → Fin a)
    (y : ℕ → Fin b) (t : ℕ) :
    (M.run x y t).left + (M.run x y t).right = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change (M.next x y (M.run x y t)).left +
        (M.next x y (M.run x y t)).right = t + 1
      rw [M.next_consumption, ih]

theorem toSerial_run (M : CompleteDriver a b Q) (x : ℕ → Fin a)
    (y : ℕ → Fin b) (t : ℕ) : M.toSerial.run x y t = some (M.run x y t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change (M.toSerial.run x y t).bind (M.toSerial.next x y) =
        some (M.next x y (M.run x y t))
      rw [ih]
      change M.toSerial.next x y (M.run x y t) = some (M.next x y (M.run x y t))
      cases h : M.table (M.run x y t).state <;>
        simp [SerialDriver.next, toSerial, next, h]

/-- Common-alphabet total copying emission exists even when a tape is
starved. It is not the accepted shuffler function (audit items 12,17). -/
def emission (M : CompleteDriver a a Q) (x y : ℕ → Fin a) (t : ℕ) : Fin a :=
  Sum.elim id id (M.readLabel x y (M.run x y t))

/-- Word emitted by copying successive letters read from the two inputs. -/
def emissionPrefix (M : CompleteDriver a a Q) (x y : ℕ → Fin a)
    (n : ℕ) : List (Fin a) :=
  prefixList (M.emission x y) n

@[simp] theorem emissionPrefix_length (M : CompleteDriver a a Q)
    (x y : ℕ → Fin a) (n : ℕ) : (M.emissionPrefix x y n).length = n :=
  prefix_length _ _

/-- One-state permanent left reader: completeness does not imply productivity. -/
def permanentLeft (a b : ℕ) : CompleteDriver a b Unit where
  start := ()
  table _ := .inl (fun _ => ())

theorem permanentLeft_right (a b : ℕ) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (t : ℕ) : ((permanentLeft a b).run x y t).right = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem permanentLeft_not_productive (a b : ℕ) (x : ℕ → Fin a) (y : ℕ → Fin b) :
    ¬ (permanentLeft a b).toSerial.Productive x y := by
  intro h
  obtain ⟨t, c, hc, _, hr⟩ := h.2 1
  rw [toSerial_run] at hc
  have he := Option.some.inj hc
  have hz := permanentLeft_right a b x y t
  rw [he] at hz
  omega

end CompleteDriver

/-- U2/Definition 4: a typed word-output serial machine. The emission
depends only on the pre-read state and the one observed tagged letter.
The emission table at illegal labels is irrelevant to execution. -/
structure SerialTransducer (a b d : ℕ) (Q : Type) where
  /-- Partial serial driver that determines the reads and state transitions. -/
  driver : SerialDriver a b Q
  /-- Word written on each state and tagged input letter. -/
  emit : Q → (Fin a ⊕ Fin b) → List (Fin d)

/-- Cursor and finite output accumulated during a serial run. -/
structure WordConfig (Q : Type) (d : ℕ) where
  /-- Current driver state and input positions. -/
  cursor : Cursors Q
  /-- Output word accumulated so far. -/
  out : List (Fin d)

namespace SerialTransducer

variable {a b d : ℕ} {Q : Type}

/-- Read one symbol and append its emission if the transition is defined. -/
def next (M : SerialTransducer a b d Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (c : WordConfig Q d) : Option (WordConfig Q d) :=
  (M.driver.next x y c.cursor).map fun v =>
    ⟨v, c.out ++ M.emit c.cursor.state (M.driver.readLabel x y c.cursor)⟩

/-- Run the transducer for a fixed number of reads, accumulating its output. -/
def run (M : SerialTransducer a b d Q) (x : ℕ → Fin a) (y : ℕ → Fin b) :
    ℕ → Option (WordConfig Q d)
  | 0 => some ⟨⟨M.driver.start, 0, 0⟩, []⟩
  | t + 1 => (M.run x y t).bind (M.next x y)

/-- Every tape, including the output, must have unbounded length.
There is no Büchi acceptance condition and no padding of finite outputs. -/
def Accepts (M : SerialTransducer a b d Q) (x : ℕ → Fin a) (y : ℕ → Fin b) : Prop :=
  (∀ t, (M.run x y t).isSome) ∧
  (∀ N, ∃ t c, M.run x y t = some c ∧
    N ≤ c.cursor.left ∧ N ≤ c.cursor.right ∧ N ≤ c.out.length)

/-- Whether both inputs are read infinitely and their computed output is the given stream. -/
def Computes (M : SerialTransducer a b d Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (z : ℕ → Fin d) : Prop :=
  M.Accepts x y ∧ ∀ t c, M.run x y t = some c → c.out = prefixList z c.out.length

/-- Definition 4: injection is on accepting slices for a fixed oracle,
not joint injection of the two input streams. -/
def SliceCompressor (M : SerialTransducer a b d Q) : Prop :=
  ∀ x x' y z, M.Computes x y z → M.Computes x' y z → x = x'

/-- Corrected mixed-output units (audit item 4/E3): log d / log a,
never its reciprocal. Packing m primary letters into an alphabet of
size a^m has raw symbol ratio 1/m and normalized ratio 1; the printed
reciprocal would incorrectly give 1/m^2. Only primary consumption
appears in the denominator. Nonaccepting runs have value top. -/
noncomputable def normalizedRatio (M : SerialTransducer a b d Q)
    (_ha : 2 ≤ a) (_hd : 2 ≤ d) (x : ℕ → Fin a) (y : ℕ → Fin b) : ℝ≥0∞ := by
  classical
  exact if M.Accepts x y then
    liminf (fun t : ℕ => match M.run x y t with
      | none => 0
      | some c => if c.cursor.left = 0 then 0 else
          ENNReal.ofReal (Real.log (d : ℝ) / Real.log (a : ℝ)) *
            ((c.out.length : ℝ≥0∞) / (c.cursor.left : ℝ≥0∞))) atTop
    else ⊤

theorem normalizedRatio_nonaccepting (M : SerialTransducer a b d Q)
    (ha : 2 ≤ a) (hd : 2 ≤ d) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (h : ¬ M.Accepts x y) : M.normalizedRatio ha hd x y = ⊤ := by
  classical
  simp [normalizedRatio, h]

/-- Definition 11: an ordinary two-input selector emits a primary letter
or nothing, and never emits an oracle letter. -/
def IsSelector (M : SerialTransducer a b a Q) : Prop :=
  ∀ q c, M.driver.allowed q c →
    match c with
    | .inl z => M.emit q c = [] ∨ M.emit q c = [z]
    | .inr _ => M.emit q c = []

/-- Obliviousness is a state-only keep/skip decision made before the read,
not a letter-independent trajectory. The three state types are keep-left,
skip-left and read-right. -/
def IsObliviousSelector (M : SerialTransducer a b a Q) : Prop :=
  ∃ keep : Q → Bool,
    (∀ q, keep q = true → M.driver.leftSide q) ∧
    (∀ q c, M.driver.allowed q c →
      M.emit q c = match c with
        | .inl z => if keep q then [z] else []
        | .inr _ => [])

/-- Definition 12: a shuffler has a common alphabet and emits the observed
letter at each enabled transition. Its accepted output uses both tapes. -/
def IsShuffler (M : SerialTransducer a a a Q) : Prop :=
  ∀ q c, M.driver.allowed q c → M.emit q c = [Sum.elim id id c]

/-- Transducer whose emitted word at each step consists of the letter read. -/
def copying (M : CompleteDriver a a Q) : SerialTransducer a a a Q where
  driver := M.toSerial
  emit _ c := [Sum.elim id id c]

theorem copying_isShuffler (M : CompleteDriver a a Q) :
    (copying M).IsShuffler :=
  fun _ _ _ => rfl

end SerialTransducer

/-- Typed Definition 4 conditional infimum. This specifies the adapter,
but does not assert serial/mask or output-recoding equivalences. -/
noncomputable def serialRhoCond {a b : ℕ} (ha : 2 ≤ a) (_hb : 2 ≤ b)
    (x : ℕ → Fin a) (y : ℕ → Fin b) : ℝ≥0∞ :=
  ⨅ (d : ℕ) (hd : 2 ≤ d) (q : ℕ)
    (M : SerialTransducer a b d (Fin q)) (_ : M.SliceCompressor)
    (_ : M.Accepts x y), M.normalizedRatio ha hd x y

/-- Typed Definition 5 candidate interface; plain ratios are reused from
A1. The common-base adapter equivalence must be proved, not assumed. -/
def TypedIndependent {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) (y : ℕ → Fin b) : Prop :=
  serialRhoCond ha hb x y = rho x ∧ serialRhoCond hb ha y x = rho y ∧
    rho x ≠ 0 ∧ rho y ≠ 0

theorem typedIndependent_symm {a b : ℕ} {ha : 2 ≤ a} {hb : 2 ≤ b}
    {x : ℕ → Fin a} {y : ℕ → Fin b} (h : TypedIndependent ha hb x y) :
    TypedIndependent hb ha y x := by
  rcases h with ⟨hxy, hyx, hx, hy⟩
  exact ⟨hyx, hxy, hy, hx⟩

/-! ## Full-buffer lookahead (U5, Lemmas 9–10) -/

/-- Buffers contain the next k and l virtual unread letters. -/
abbrev BufferedState (a b k l : ℕ) (Q : Type) :=
  Q × (Fin k → Fin a) × (Fin l → Fin b)

/-- Drop the oldest buffered letter and append the fresh one. -/
def refill {k : ℕ} {α : Type} (u : Fin k → α) (fresh : α) : Fin k → α :=
  fun i => if h : i.val + 1 < k then u ⟨i.val + 1, h⟩ else fresh

/-- The finite initial fill has read k left and l right symbols; it is
separate from the full-buffer graph. The virtual cursor is still zero. -/
def filledStart {a b k l : ℕ} {Q : Type} (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) : Cursors (BufferedState a b k l Q) :=
  ⟨(M.start, fun i => x i.val, fun j => y j.val), k, l⟩

/-- Corrected lookahead transition: simulate using the oldest buffered
letter, move to the original TARGET q', and refill the same tape.
The printed transition erroneously retained the source control q. -/
def fullBuffer {a b k l : ℕ} {Q : Type} (M : CompleteDriver a b Q)
    (hk : 0 < k) (hl : 0 < l) (u : Fin k → Fin a) (v : Fin l → Fin b) :
    CompleteDriver a b (BufferedState a b k l Q) where
  start := (M.start, u, v)
  table s := match M.table s.1 with
    | .inl f => .inl (fun c => (f (s.2.1 ⟨0, hk⟩), refill s.2.1 c, s.2.2))
    | .inr f => .inr (fun c => (f (s.2.2 ⟨0, hl⟩), s.2.1, refill s.2.2 c))

theorem filledStart_cursors {a b k l : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) :
    (filledStart (k := k) (l := l) M x y).left = k ∧
    (filledStart (k := k) (l := l) M x y).right = l := ⟨rfl, rfl⟩

theorem refill_last {k : ℕ} {α : Type} (u : Fin k → α) (fresh : α)
    (i : Fin k) (hi : i.val + 1 = k) : refill u fresh i = fresh := by
  have hn : ¬ i.val + 1 < k := by omega
  unfold refill
  rw [dite_eq_right hn]

end Agafonov.Becher.A3
