/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.Machine
public import Mathlib.Computability.DFA

/-!
# Positional independence and uniform language comparisons

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations*, TCS 286 (2002), 97–116: Definition 1, Lemmas 2 and 3,
Corollary 4, Theorem 5(1), Corollary 18 and Theorem 19.

All numbered assertions are proposition-valued definitions. In particular
neither the external unary hierarchy nor a complexity-class identity is
introduced as an axiom. The comparison contracts explicitly name their
suppliers. P, F, and U are distinct operational predicates; the tag below
only selects a predicate for the language-class wrappers.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- A padded reachable configuration is either a genuine prefix at t
or the frozen endpoint of a finite maximal prefix at some s ≤ t.
In particular a prematurely blocked Nu branch never restarts when the
instruction changes (Definition 1, audit §1.2). -/
def HolzerPaddedReach {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ)
    (c : HolzerConfig k q w.length) : Prop :=
  HolzerRun E w t c ∨
    ∃ s, s ≤ t ∧ HolzerMaximalFinite E w s c

/-- Definition 1, P: equality at common defined times, including the
last configuration of a blocked run. Quantification over all legal
prefixes includes every nondeterministic branch, not merely accepted ones.

Audit E3: stopping on an initial a and moving right on an initial b is
P but not F, so this predicate does not silently freeze stopped heads. -/
def HolzerP {α : Type} {k q : ℕ} (E : HolzerExecution α k q) : Prop :=
  ∀ (w v : List α), w.length = v.length →
    ∀ (t : ℕ) (c : HolzerConfig k q w.length)
      (d : HolzerConfig k q v.length),
      HolzerRun E w t c → HolzerRun E v t d →
        HolzerPositions c = HolzerPositions d

/-- Definition 1, F: equality of the entire padded position trajectories
of all branches, including divergent and rejecting branches. -/
def HolzerF {α : Type} {k q : ℕ} (E : HolzerExecution α k q) : Prop :=
  ∀ (w v : List α), w.length = v.length →
    ∀ (t : ℕ) (c : HolzerConfig k q w.length)
      (d : HolzerConfig k q v.length),
      HolzerPaddedReach E w t c → HolzerPaddedReach E v t d →
        HolzerPositions c = HolzerPositions d

/-- For each length there is one finite common maximal duration.
Every reachable prefix is at or before that time and is blocked
exactly at it. This excludes both premature deadlocks and divergence
(Definition 1, synchronized convention). -/
def HolzerCommonHalt {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) : Prop :=
  ∀ n : ℕ, ∃ T : ℕ, ∀ (w : List α), w.length = n →
    (∃ c, HolzerRun E w T c) ∧
      ∀ t c, HolzerRun E w t c →
        t ≤ T ∧ (HolzerBlocked E w t c ↔ t = T)

/-- Definition 1, U: common finite maximal duration and positions.
Audit M11: stationary loops and stationary finite runs can have the
same padded trajectory, so F does not imply U. -/
def HolzerU {α : Type} {k q : ℕ} (E : HolzerExecution α k q) : Prop :=
  HolzerP E ∧ HolzerCommonHalt E

/-- For Nu the synchronized duration must in addition be the entire
program length, not a common premature deadlock (Definition 1). -/
def HolzerNuU {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) : Prop :=
  HolzerU (HolzerNonuniformExecution M) ∧
    ∀ (w : List α) (t : ℕ) (c : HolzerConfig k q w.length),
      HolzerMaximalFinite (HolzerNonuniformExecution M) w t c →
        t = (M.program w.length).length

/-- The three explicitly distinct trajectory conventions. -/
inductive HolzerTrajectory where
  | definedTime
  | full
  | synchronized
  deriving DecidableEq

/-- Select the already-defined uniform trajectory convention
(Definition 1). -/
def HolzerUniformDI {α : Type} {k q : ℕ}
    (mode : HolzerTrajectory) (M : HolzerMachine α k q) : Prop :=
  match mode with
  | .definedTime => HolzerP (HolzerUniformExecution M)
  | .full => HolzerF (HolzerUniformExecution M)
  | .synchronized => HolzerU (HolzerUniformExecution M)

/-- Select the Nu convention, with full program exhaustion for U
(Definition 1). -/
def HolzerNonuniformDI {α : Type} {k q : ℕ}
    (mode : HolzerTrajectory) (M : HolzerNonuniformMachine α k q) : Prop :=
  match mode with
  | .definedTime => HolzerP (HolzerNonuniformExecution M)
  | .full => HolzerF (HolzerNonuniformExecution M)
  | .synchronized => HolzerNuU M

/-- A function of input length, time and head index supplies all
positions in the specified reach relation (Definition 1). -/
def HolzerHasSchedule {α : Type} {k q : ℕ}
    (R : (w : List α) → ℕ → HolzerConfig k q w.length → Prop) : Prop :=
  ∃ f : ℕ → ℕ → Fin k → ℕ,
    ∀ w t c, R w t c → HolzerPositions c = f w.length t

/-- F implies P because every real prefix is a padded prefix
(Definition 1). -/
theorem HolzerF_implies_P {α : Type} {k q : ℕ}
    {E : HolzerExecution α k q} (h : HolzerF E) : HolzerP E := by
  intro w v hlen t c d hc hd
  exact h w v hlen t c d (Or.inl hc) (Or.inl hd)

/-- U implies F: beyond the common halt, every padded configuration
is the endpoint at that same time (Definition 1). -/
theorem HolzerU_implies_F {α : Type} {k q : ℕ}
    {E : HolzerExecution α k q} (h : HolzerU E) : HolzerF E := by
  obtain ⟨hp, hh⟩ := h
  intro w v hlen t c d hc hd
  obtain ⟨T, hT⟩ := hh w.length
  have pull : ∀ (u : List α), u.length = w.length →
      ∀ z : HolzerConfig k q u.length,
        HolzerPaddedReach E u t z → HolzerRun E u (min t T) z := by
    intro u hu z hz
    have hb := (hT u hu).2
    rcases hz with hr | ⟨s, hst, hs, hblock⟩
    · have ht := (hb t z hr).1
      rw [Nat.min_eq_left ht]
      exact hr
    · have he : s = T := ((hb s z hs).2).mp hblock
      subst s
      rw [Nat.min_eq_right hst]
      exact hs
  exact hp w v hlen (min t T) c d
    (pull w rfl c hc) (pull v hlen.symm d hd)

/-- Definition 1: the function formulation of P and F. No values of
the P schedule are required to be realized after every branch stops.
This is a contract for equivalence, not a claim that P and F coincide. -/
def HolzerDefinitionOneStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : Nonempty α) (k q : ℕ),
    0 < k → ∀ E : HolzerExecution α k q,
      (HolzerP E ↔ HolzerHasSchedule (HolzerRun E)) ∧
      (HolzerF E ↔ HolzerHasSchedule (HolzerPaddedReach E))

/-- Lemma 2: any two enabled actions with defined source prefixes at
a common time and length have identical signed motion vectors.
Target configurations may be terminal. -/
def HolzerCommonMoves {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) : Prop :=
  ∀ (w v : List α), w.length = v.length →
    ∀ (t : ℕ) (c c' : HolzerConfig k q w.length)
      (d d' : HolzerConfig k q v.length) (a b : HolzerAction k q),
      HolzerRun E w t c → HolzerRun E v t d →
      HolzerStepVia E w t c a c' → HolzerStepVia E v t d b d' →
        a.2 = b.2

/-- Lemma 2: P has at most one realized position tuple at each time;
F has exactly one padded tuple for each length and time. The common
motion conclusion under P also covers F and U. The nonempty alphabet
ensures at least one word of every length. -/
def HolzerLemmaTwoStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : Nonempty α) (k q : ℕ),
    0 < k → ∀ E : HolzerExecution α k q,
      (HolzerP E →
        (∀ n t : ℕ, ∀ p p' : Fin k → ℕ,
          (∃ (w : List α) (c : HolzerConfig k q w.length),
            w.length = n ∧ HolzerRun E w t c ∧ HolzerPositions c = p) →
          (∃ (v : List α) (d : HolzerConfig k q v.length),
            v.length = n ∧ HolzerRun E v t d ∧ HolzerPositions d = p') →
          p = p') ∧ HolzerCommonMoves E) ∧
      (HolzerF E → ∀ n t : ℕ, ∃! p : Fin k → ℕ,
        ∃ (w : List α) (c : HolzerConfig k q w.length),
          w.length = n ∧ HolzerPaddedReach E w t c ∧ HolzerPositions c = p)

/-- Determinism for every instruction actually in a Nu program (§2). -/
def HolzerNuDeterministic {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) : Prop :=
  ∀ n δ, δ ∈ M.program n → HolzerDeterministic δ

/-- One-way movement for every instruction in a Nu program (§2). -/
def HolzerNuOneWay {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) : Prop :=
  ∀ n δ, δ ∈ M.program n → HolzerOneWay δ

/-- A uniform simulator is deterministic, preserves the selected
trajectory convention, one-way restriction if present, and language
(Lemma 3, audit E4). -/
def HolzerUniformSubsetClaim {α : Type} {k q : ℕ}
    (mode : HolzerTrajectory) (M : HolzerMachine α k q) : Prop :=
  HolzerUniformDI mode M →
    ∃ (r : ℕ) (D : HolzerMachine α k r),
      HolzerDeterministic D.instruction ∧
      HolzerUniformDI mode D ∧
      (HolzerOneWay M.instruction → HolzerOneWay D.instruction) ∧
      HolzerUniformLanguage D = HolzerUniformLanguage M

/-- Nu subset simulation must recognize only completed programs.
The deterministic simulator has the same number of heads, and
the one-way restriction if the source has it (Lemma 3). -/
def HolzerNuSubsetClaim {α : Type} {k q : ℕ}
    (mode : HolzerTrajectory) (M : HolzerNonuniformMachine α k q) : Prop :=
  HolzerNonuniformDI mode M →
    ∃ (r : ℕ) (D : HolzerNonuniformMachine α k r),
      HolzerNuDeterministic D ∧
      HolzerNonuniformDI mode D ∧
      (HolzerNuOneWay M → HolzerNuOneWay D) ∧
      HolzerNonuniformLanguage D = HolzerNonuniformLanguage M

/-- Lemma 3, all three trajectory conventions separately, uniform and
nonuniform, both one- and two-way. Audit E4: retaining only live
successors would lose an accepting deadlock coexisting with a live
nonaccepting loop. For Nu that early deadlock must instead reject.
The uniform proof requires fixed stationary terminal-decision slots. -/
def HolzerLemmaThreeStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : Nonempty α) (k : ℕ),
    0 < k → ∀ (mode : HolzerTrajectory) (q : ℕ),
      (∀ M : HolzerMachine α k q, HolzerUniformSubsetClaim mode M) ∧
      (∀ M : HolzerNonuniformMachine α k q, HolzerNuSubsetClaim mode M)

/-- Ordinary uniform language class. The flags require determinism
and one-way movement respectively when true (§2). -/
def HolzerUniformClass (α : Type) (k : ℕ)
    (det oneWay : Bool) : Set (Set (List α)) :=
  {L | Finite α ∧ Nonempty α ∧ 0 < k ∧
    ∃ (q : ℕ) (M : HolzerMachine α k q),
      (det = true → HolzerDeterministic M.instruction) ∧
      (oneWay = true → HolzerOneWay M.instruction) ∧
      HolzerUniformLanguage M = L}

/-- Ordinary nonuniform class, with the same flag meanings (§2). -/
def HolzerNuClass (α : Type) (k : ℕ)
    (det oneWay : Bool) : Set (Set (List α)) :=
  {L | Finite α ∧ Nonempty α ∧ 0 < k ∧
    ∃ (q : ℕ) (M : HolzerNonuniformMachine α k q),
      (det = true → HolzerNuDeterministic M) ∧
      (oneWay = true → HolzerNuOneWay M) ∧
      HolzerNonuniformLanguage M = L}

/-- Uniform Di language class, using exactly the chosen positional
predicate (Definition 1 and Corollary 4). -/
def HolzerUniformDiClass (α : Type) (k : ℕ)
    (det oneWay : Bool) (mode : HolzerTrajectory) : Set (Set (List α)) :=
  {L | Finite α ∧ Nonempty α ∧ 0 < k ∧
    ∃ (q : ℕ) (M : HolzerMachine α k q),
      (det = true → HolzerDeterministic M.instruction) ∧
      (oneWay = true → HolzerOneWay M.instruction) ∧
      HolzerUniformDI mode M ∧ HolzerUniformLanguage M = L}

/-- Nu Di language class; synchronized machines complete the program
(Definition 1 and Corollary 4). -/
def HolzerNuDiClass (α : Type) (k : ℕ)
    (det oneWay : Bool) (mode : HolzerTrajectory) : Set (Set (List α)) :=
  {L | Finite α ∧ Nonempty α ∧ 0 < k ∧
    ∃ (q : ℕ) (M : HolzerNonuniformMachine α k q),
      (det = true → HolzerNuDeterministic M) ∧
      (oneWay = true → HolzerNuOneWay M) ∧
      HolzerNonuniformDI mode M ∧ HolzerNonuniformLanguage M = L}

/-- Deterministic Di is contained in nondeterministic Di without any
determinization result (Corollary 4, immediate inclusion). -/
theorem HolzerUniformDi_det_subset (α : Type) (k : ℕ)
    (oneWay : Bool) (mode : HolzerTrajectory) :
    HolzerUniformDiClass α k true oneWay mode ⊆
      HolzerUniformDiClass α k false oneWay mode := by
  intro L h
  obtain ⟨hfin, hne, hk, q, M, _, hw, hi, hl⟩ := h
  exact ⟨hfin, hne, hk, q, M, (fun he => by cases he), hw, hi, hl⟩

/-- Nu deterministic inclusion, again without subset simulation
(Corollary 4, immediate inclusion). -/
theorem HolzerNuDi_det_subset (α : Type) (k : ℕ)
    (oneWay : Bool) (mode : HolzerTrajectory) :
    HolzerNuDiClass α k true oneWay mode ⊆
      HolzerNuDiClass α k false oneWay mode := by
  intro L h
  obtain ⟨hfin, hne, hk, q, M, _, hw, hi, hl⟩ := h
  exact ⟨hfin, hne, hk, q, M, (fun he => by cases he), hw, hi, hl⟩

/-- Corollary 4: same-head Di deterministic/nondeterministic equality,
separately for each convention and movement restriction. -/
def HolzerCorollaryFourStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : Nonempty α) (k : ℕ),
    0 < k → ∀ (mode : HolzerTrajectory) (oneWay : Bool),
      HolzerUniformDiClass α k true oneWay mode =
        HolzerUniformDiClass α k false oneWay mode ∧
      HolzerNuDiClass α k true oneWay mode =
        HolzerNuDiClass α k false oneWay mode

/-- Ordinary regular languages, using Mathlib's one-way DFA
definition rather than a new regularity predicate (Theorem 5(1)). -/
def HolzerRegularClass (α : Type) : Set (Set (List α)) :=
  {L | Language.IsRegular (show Language α from L)}

/-- Theorem 5(1): REG equals the uniform one-head Di classes.
The audit also accepts the stronger ordinary two-way nondeterministic
upper bound, and the lower scan is synchronized and one-way. Thus the
ordinary and Di classes below are all equal, including on epsilon. -/
def HolzerTheoremFiveRegularStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : Nonempty α),
    (∀ det oneWay : Bool,
      HolzerUniformClass α 1 det oneWay = HolzerRegularClass α) ∧
    (∀ (mode : HolzerTrajectory) (det oneWay : Bool),
      HolzerUniformDiClass α 1 det oneWay mode = HolzerRegularClass α)

/-- The strict unary ordinary deterministic hierarchy supplier
(Monien, cited as [18] in Corollary 18). This is an explicit premise,
not a newly asserted external result. -/
def HolzerUnaryHierarchySupplier : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ L : Set (List (Fin 1)),
      L ∈ HolzerUniformClass (Fin 1) (k + 1) true false ∧
      L ∉ HolzerUniformClass (Fin 1) k true false

/-- Proper inclusion of two language classes (Corollary 18). -/
def HolzerProperInclusion {α : Type}
    (small large : Set (Set (List α))) : Prop :=
  small ⊆ large ∧ ∃ L, L ∈ large ∧ L ∉ small

/-- Corollary 18 as audited: conditional on deterministic unary
two-way witnesses, the uniform two-way Di hierarchy is strict for P
and F on every nonempty finite alphabet. Audit M11: unary uniqueness
does not imply synchronized totality; a unary machine can bounce
between markers forever, so the U version is not frozen. -/
def HolzerCorollaryEighteenStatement : Prop :=
  HolzerUnaryHierarchySupplier →
    ∀ (α : Type) (_ : Fintype α) (_ : Nonempty α) (k : ℕ),
      0 < k →
      HolzerProperInclusion
        (HolzerUniformDiClass α k true false .definedTime)
        (HolzerUniformDiClass α (k + 1) true false .definedTime) ∧
      HolzerProperInclusion
        (HolzerUniformDiClass α k true false .full)
        (HolzerUniformDiClass α (k + 1) true false .full)

/-- Binary language class, for the conditional comparison only
(Theorem 19). -/
abbrev HolzerBinaryClass := Set (Set (List Bool))

/-- Union over positive head counts, with a fixed trajectory convention
(Theorem 19). -/
def HolzerDiUnion (mode : HolzerTrajectory) : HolzerBinaryClass :=
  {L | ∃ k : ℕ, 0 < k ∧ L ∈ HolzerUniformDiClass Bool k true false mode}

/-- A binary many-one reduction, preserving yes/no answers (Theorem 19).
The permitted reduction functions are supplied by the complexity layer. -/
def HolzerReduces (f : List Bool → List Bool)
    (A B : Set (List Bool)) : Prop :=
  ∀ w, w ∈ A ↔ f w ∈ B

/-- Completeness supplier for the reverse inclusion in Theorem 19:
one two-head one-way deterministic language is hard for the given
log-space class under the permitted reductions. This avoids inventing
an encoding of the graph-accessibility language of Lemma 7. -/
def HolzerCompleteWitness (Logspace : HolzerBinaryClass)
    (Red : Set (List Bool → List Bool)) : Prop :=
  ∃ G : Set (List Bool), G ∈ HolzerUniformClass Bool 2 true true ∧
    G ∈ Logspace ∧
    ∀ A ∈ Logspace, ∃ f ∈ Red, HolzerReduces f A G

/-- Closure under the permitted reductions (Theorem 19). -/
def HolzerReductionClosed (C : HolzerBinaryClass)
    (Red : Set (List Bool → List Bool)) : Prop :=
  ∀ (A B : Set (List Bool)) (f : List Bool → List Bool),
    f ∈ Red → HolzerReduces f A B → B ∈ C → A ∈ C

/-- Theorem 19, conditional supplier interface. NCone denotes the
paper's L-uniform NC¹ and Logspace denotes L; Red is its deterministic
log-time reduction family. These names are parameters, not definitions
of complexity classes. Require the NC¹ inclusion, the characterization
in the SAME F or U convention, Lemma 7 completeness and reduction
closure as premises. Audit E11: the equality premise is at some k ≥ 2,
not at k=1 or merely at the union; no converse or unconditional
separation is asserted. Bare-P use of Theorem 8 is on HOLD. -/
def HolzerTheoremNineteenStatement : Prop :=
  ∀ (NCone Logspace : HolzerBinaryClass)
    (Red : Set (List Bool → List Bool)) (mode : HolzerTrajectory),
    (mode = .full ∨ mode = .synchronized) →
    NCone ⊆ Logspace →
    NCone = HolzerDiUnion mode →
    HolzerCompleteWitness Logspace Red →
    HolzerReductionClosed NCone Red →
    (∃ k : ℕ, 2 ≤ k ∧
      HolzerUniformDiClass Bool k true false mode =
        HolzerUniformClass Bool k true false) →
    NCone = Logspace


end Agafonov.Holzer
