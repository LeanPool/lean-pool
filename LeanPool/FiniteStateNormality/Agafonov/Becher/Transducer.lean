/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Normality
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality
public import LeanPool.FiniteStateNormality.Agafonov.WeightedOccupationAlmostSure
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Finite-state transducers, compression ratios and finite-state independence

Becher, Carton and Heiber, *Finite-state independence*, Theory Comput. Syst. 62 (2018),
arXiv:1611.03921v2, Sections 2 and 3, in the normalized form fixed by the paper phase
(`docs/becher/A1-paper-phase.md`, Section 2, and its cold audit).

A transducer has `ℓ` input tapes and one output tape. At every state a finite set of input
tapes, the *mask*, is read; the transition table sees only the symbols on the masked tapes,
advances exactly those cursors by one, and appends a finite word to the output. The mask is
chosen before any symbol is looked at, so unread tapes cannot influence the step; this is the
paper's `ℓ`-determinism with epsilon transitions contracted. A transition may be undefined.
Positions are zero-based throughout; the paper's one-based word `x[1..n]` is
`prefixList x n`.

A machine *accepts* an input tuple if its run is defined at every finite time and every input
cursor and the output length are unbounded. It *computes* the output stream `y` if in addition
all finite outputs are prefixes of `y`. A one-input transducer is *one-to-one* if the realized
function is injective; a two-input transducer is a *compressor* if for every fixed oracle the
map from the first input to the output is injective.

The compression ratio `ρ_T(x)` is the `liminf` over time of the output length divided by the
number of symbols read from the first tape, with the quotient `0` while nothing has been read;
`ρ(x)` and the conditional ratio `ρ(x/y)` are the infima over one-to-one transducers and over
compressors. Two streams are finite-state independent if neither helps to compress the other
and both are compressible at all in the sense `ρ ≠ 0` (Definition 3.4).

This is a contract module: definitions and the exact statements of the main results of the
paper as `Prop`-valued definitions. The automaton-free Theorem 4.4 is proved in
`Agafonov.Becher.EvenSelfSimilarNormal`.
-/

@[expose] public section



namespace Agafonov.Becher

open Filter MeasureTheory
open scoped ENNReal

/-- A deterministic transducer with `ℓ` input tapes over the alphabet `Fin b`, one output tape,
and a state-determined set of input tapes read at each state. The table is a partial function
of the symbols under the masked cursors; it returns the next state and the output word. An
enabled transition reads at least one tape. -/
structure Transducer (b ℓ : ℕ) where
  /-- Number of states of the synchronous transducer. -/
  size : ℕ
  /-- State before the transducer consumes input. -/
  start : Fin size
  /-- Set of tapes read at each state. -/
  mask : Fin size → Finset (Fin ℓ)
  /-- Partial transition and emitted word from the symbols on the selected tapes. -/
  step : (p : Fin size) → ((i : ↥(mask p)) → Fin b) → Option (Fin size × List (Fin b))
  mask_nonempty : ∀ p a, (step p a).isSome → (mask p).Nonempty

/-- A configuration of a transducer run: the state, the zero-based cursor on each input tape and
the output written so far. -/
structure Config {b ℓ : ℕ} (M : Transducer b ℓ) where
  /-- Current transducer control state. -/
  state : Fin M.size
  /-- Number of letters already read from each tape. -/
  pos : Fin ℓ → ℕ
  /-- Output word written by the execution prefix. -/
  out : List (Fin b)

namespace Transducer

variable {b ℓ : ℕ} (M : Transducer b ℓ)

/-- The initial configuration. -/
def init : Config M := ⟨M.start, fun _ => 0, []⟩

/-- One transition on the input tuple `x`, `none` when the table is undefined. -/
def next (x : Fin ℓ → ℕ → Fin b) (c : Config M) : Option (Config M) :=
  (M.step c.state (fun i => x i.1 (c.pos i.1))).map fun r =>
    ⟨r.1, fun j => if j ∈ M.mask c.state then c.pos j + 1 else c.pos j, c.out ++ r.2⟩

/-- The configuration after `t` steps, `none` once a transition is undefined. -/
def config (x : Fin ℓ → ℕ → Fin b) : ℕ → Option (Config M)
  | 0 => some M.init
  | t + 1 => (config x t).bind (M.next x)

/-- The run on `x` is accepting: defined at every finite time, every input cursor unbounded,
and the output unbounded. -/
def Accepts (x : Fin ℓ → ℕ → Fin b) : Prop :=
  (∀ t, (M.config x t).isSome) ∧
  (∀ (j : Fin ℓ) (N : ℕ), ∃ t c, M.config x t = some c ∧ N ≤ c.pos j) ∧
  (∀ N : ℕ, ∃ t c, M.config x t = some c ∧ N ≤ c.out.length)

/-- The machine accepts `x` and its output is the stream `y`: every finite output is a prefix
of `y`. The output stream is then determined uniquely by the input. -/
def Computes (x : Fin ℓ → ℕ → Fin b) (y : ℕ → Fin b) : Prop :=
  M.Accepts x ∧ ∀ t c, M.config x t = some c → c.out = prefixList y c.out.length

/-- The ratio of output length to the number of symbols read from the first tape at one
configuration; zero while nothing has been read (this only affects a finite initial segment
of an accepting run). -/
noncomputable def ratioAt (c : Config M) (hℓ : 0 < ℓ) : ℝ≥0∞ :=
  if c.pos ⟨0, hℓ⟩ = 0 then 0 else (c.out.length : ℝ≥0∞) / (c.pos ⟨0, hℓ⟩ : ℝ≥0∞)

/-- The compression ratio `ρ_T`: the `liminf` over time of the output length divided by the
number of symbols read from the first input tape. Undefined configurations count as `0`; the
quantity is only used for accepting runs. -/
noncomputable def ratio (hℓ : 0 < ℓ) (x : Fin ℓ → ℕ → Fin b) : ℝ≥0∞ :=
  liminf (fun t => match M.config x t with
    | some c => M.ratioAt c hℓ
    | none => 0) atTop

end Transducer

/-- The one input of a unary transducer. -/
def input1 {b : ℕ} (x : ℕ → Fin b) : Fin 1 → ℕ → Fin b := fun _ => x

/-- The pair `(primary, oracle)` as input tuple of a binary transducer. -/
def input2 {b : ℕ} (x y : ℕ → Fin b) : Fin 2 → ℕ → Fin b := ![x, y]

/-- A one-input transducer is one-to-one: distinct inputs that it accepts have distinct
outputs. -/
def OneToOne {b : ℕ} (M : Transducer b 1) : Prop :=
  ∀ x x' y, M.Computes (input1 x) y → M.Computes (input1 x') y → x = x'

/-- A two-input transducer is a compressor: for every fixed oracle the output determines the
first input. The map `(x, y) ↦ output` need not be injective. -/
def Compressor {b : ℕ} (M : Transducer b 2) : Prop :=
  ∀ x x' y z, M.Computes (input2 x y) z → M.Computes (input2 x' y) z → x = x'

/-- The compression ratio `ρ(x)`: the infimum of `ρ_T(x)` over one-to-one transducers
accepting `x`. -/
noncomputable def rho {b : ℕ} (x : ℕ → Fin b) : ℝ≥0∞ :=
  ⨅ (M : Transducer b 1) (_ : OneToOne M) (_ : M.Accepts (input1 x)),
    M.ratio Nat.one_pos (input1 x)

/-- The conditional compression ratio `ρ(x/y)`: the infimum of `ρ_C(x/y)` over compressors with
primary input `x` and oracle `y`. -/
noncomputable def rhoCond {b : ℕ} (x y : ℕ → Fin b) : ℝ≥0∞ :=
  ⨅ (M : Transducer b 2) (_ : Compressor M) (_ : M.Accepts (input2 x y)),
    M.ratio Nat.two_pos (input2 x y)

/-- Finite-state independence (Definition 3.4): neither helps compress the other, and both are
compressible at all in the sense that the plain ratios are nonzero. -/
def FSIndependent {b : ℕ} (x y : ℕ → Fin b) : Prop :=
  rhoCond x y = rho x ∧ rhoCond y x = rho y ∧ rho x ≠ 0 ∧ rho y ≠ 0

/-- The join `x₀ y₀ x₁ y₁ …` of two streams (zero-based). -/
def join {b : ℕ} (x y : ℕ → Fin b) : ℕ → Fin b :=
  fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

/-- The uniform Bernoulli measure on streams over `Fin b`, `b ≥ 1`. -/
noncomputable def unifMeasure (b : ℕ) (hb : 0 < b) : Measure (ℕ → Fin b) :=
  (LetterDistribution.uniform b hb).bernoulli

/-! ### Statements of the paper -/

/-- Proposition 3.2: if `y` is the output of a one-input transducer on `x`, then `ρ(y/x) = 0`. -/
def conditionalZeroStatement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (M : Transducer b 1) (x y : ℕ → Fin b),
    M.Computes (input1 x) y → rhoCond y x = 0

/-- Proposition 3.3 (the printed hypotheses, both limits existing): if along some increasing
sequence `m` the joint frequencies of `(c, d)` and `(c', d)` in `x, y` converge to different
limits, then `ρ(x/y) < 1`. -/
def frequencyDefectStatement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x y : ℕ → Fin b) (c c' d : Fin b) (m : ℕ → ℕ), StrictMono m →
    (∃ l l' : ℝ, l ≠ l' ∧
      Tendsto (fun n => (((Finset.range (m n)).filter (fun i => x i = c ∧ y i = d)).card : ℝ)
        / (m n : ℝ)) atTop (nhds l) ∧
      Tendsto (fun n => (((Finset.range (m n)).filter (fun i => x i = c' ∧ y i = d)).card : ℝ)
        / (m n : ℝ)) atTop (nhds l')) →
    rhoCond x y < 1

/-- Theorem 4.1: the join of two finite-state independent normal streams is normal. -/
def joinNormalStatement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x y : ℕ → Fin b),
    IsNormal x → IsNormal y → FSIndependent x y → IsNormal (join x y)

/-- Theorem 4.3: two normal binary streams with a normal join need not be independent. -/
def normalJoinNotIndependentStatement : Prop :=
  ∃ x y : ℕ → Fin 2, IsNormal x ∧ IsNormal y ∧ IsNormal (join x y) ∧ ¬ FSIndependent x y

/-- Theorem 5.1: the set of finite-state independent pairs has measure one for the product of
two uniform Bernoulli measures. -/
def independentPairsStatement : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b),
    ((unifMeasure b (by omega)).prod (unifMeasure b (by omega)))
      {p : (ℕ → Fin b) × (ℕ → Fin b) | ¬ FSIndependent p.1 p.2} = 0

/-- Theorem 5.4: for each normal oracle `y`, almost every `x` has `ρ(x/y) = ρ(x)`, that is,
the set where the oracle strictly helps is null. -/
def oracleDoesNotHelpStatement : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (y : ℕ → Fin b), IsNormal y →
    unifMeasure b (by omega) {x | rhoCond x y < rho x} = 0

/-- Becher and Heiber (2013), main theorem: a stream is normal iff it cannot be compressed by
one-to-one finite-state transducers, `ρ(x) = 1`. -/
def normalIffIncompressibleStatement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ x : ℕ → Fin b, IsNormal x ↔ rho x = 1

end Agafonov.Becher
