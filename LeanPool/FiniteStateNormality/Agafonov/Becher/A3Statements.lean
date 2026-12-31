/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Serial
public import Mathlib.Logic.Relation

/-!
# Fairness, selection and shuffling: statement contracts

Álvarez, Becher and Carton, *Finite-state independence and normal sequences*,
J. Comput. System Sci. 103 (2019), 1–17, Theorem 1, Lemmas 6,7,9,10,13,
Propositions 8 and 14; Definitions 11–12 and §3.
All numbered assertions below are propositions, not imported results.

Theorem 1 is frozen on the common alphabet, as in the readiness table
of the cold audit. Typed complete drivers and selectors are available
independently of the unresolved mixed-alphabet compression equivalence.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators

namespace CompleteDriver

variable {a b : ℕ} {Q : Type}

/-- U4: the support graph retains the existence of a letter edge. -/
def Adj (M : CompleteDriver a b Q) (p q : Q) : Prop :=
  ∃ c, M.target p c = some q

/-- Reachability in the directed transition graph of the driver. -/
def Reaches (M : CompleteDriver a b Q) (p q : Q) : Prop :=
  Relation.ReflTransGen M.Adj p q

/-- Whether every state reaches every other state. -/
def StronglyConnected (M : CompleteDriver a b Q) : Prop :=
  ∀ p q, M.Reaches p q

/-- A nonempty closed strongly connected class, necessarily a bottom SCC. -/
def ClosedClass (M : CompleteDriver a b Q) (C : Set Q) : Prop :=
  C.Nonempty ∧
  (∀ p ∈ C, ∀ q ∈ C, M.Reaches p q) ∧
  (∀ p ∈ C, ∀ q, M.Adj p q → q ∈ C)

/-- Number of letters on the tape selected at a state. -/
def degree (M : CompleteDriver a b Q) (p : Q) : ℕ :=
  match M.table p with
  | .inl _ => a
  | .inr _ => b

/-- Count letters, not distinct successor states. The denominator is the
cardinality of the scheduled alphabet, not that of the tagged union. -/
noncomputable def kernel (M : CompleteDriver a b Q) : Matrix Q Q ℝ := by
  classical
  exact fun p q => match M.table p with
    | .inl f => ((Finset.univ.filter (fun c : Fin a => f c = q)).card : ℝ) / (a : ℝ)
    | .inr f => ((Finset.univ.filter (fun c : Fin b => f c = q)).card : ℝ) / (b : ℝ)

/-- A class law is normalized on one class and zero elsewhere.
Reuse the existing finite Markov stationary-vector definition. -/
def ComponentLaw [Fintype Q] (M : CompleteDriver a b Q)
    (C : Set Q) (π : Q → ℝ) : Prop := by
  classical
  exact FiniteMarkov.IsStationary M.kernel π ∧
    (∀ p ∈ C, 0 < π p) ∧ (∀ p, p ∉ C → π p = 0)

/-- Componentwise weights are not a global probability vector:
two absorbing states each have weight 1. This is the U4/E5 correction. -/
def ComponentWeight [Fintype Q] (M : CompleteDriver a b Q) (π : Q → ℝ) : Prop := by
  classical
  exact (∀ C, M.ClosedClass C → M.ComponentLaw C (fun p => if p ∈ C then π p else 0)) ∧
    (∀ p, (¬ ∃ C, M.ClosedClass C ∧ p ∈ C) → π p = 0)

/-- Counts of pre-read states; the state at time t itself is excluded. -/
noncomputable def stateFrequency (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (t : ℕ) : ℝ := by
  classical
  exact (((Finset.range t).filter (fun i => (M.run x y i).state = p)).card : ℝ) / (t : ℝ)

/-- Edges are distinguished by source and letter even for coinciding targets. -/
noncomputable def edgeFrequency (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (c : Fin a ⊕ Fin b) (t : ℕ) : ℝ := by
  classical
  exact (((Finset.range t).filter (fun i =>
    (M.run x y i).state = p ∧ M.readLabel x y (M.run x y i) = c)).card : ℝ) / (t : ℝ)

theorem stateFrequency_zero (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) : M.stateFrequency x y p 0 = 0 := by
  simp [stateFrequency]

/-- State fairness requires an actual component weight assignment, and
tests the states visited by the total run. -/
def StateFair [Fintype Q] (M : CompleteDriver a b Q) (x : ℕ → Fin a)
    (y : ℕ → Fin b) : Prop :=
  ∃ π : Q → ℝ, M.ComponentWeight π ∧
    ∀ p, (∃ t, (M.run x y t).state = p) →
      Tendsto (M.stateFrequency x y p) atTop (𝓝 (π p))

/-- All legal outgoing edges have a common limiting frequency at their source. -/
def EdgeFair (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) : Prop :=
  ∀ p, ∃ l : ℝ, ∀ c, M.allowed p c →
    Tendsto (M.edgeFrequency x y p c) atTop (𝓝 l)

/-- Local balance is the discrepancy limit, not an assumed existence of
edge limits. The latter is a theorem. -/
def LocalBalanced (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) : Prop :=
  ∀ p c, M.allowed p c →
    Tendsto (fun t => M.edgeFrequency x y p c t -
      M.stateFrequency x y p t / (M.degree p : ℝ)) atTop (𝓝 0)

/-- Whether at least one state selects each of the two inputs. -/
def BothTypes (M : CompleteDriver a b Q) : Prop :=
  (∃ p, M.leftSide p) ∧ (∃ p, ¬ M.leftSide p)

/-- Only actual letter edges, not arbitrary source/tag pairs, are line states. -/
abbrev LegalEdge (M : CompleteDriver a b Q) :=
  {e : Q × (Fin a ⊕ Fin b) // M.allowed e.1 e.2}

/-- Destination of a legal tagged transition. -/
def edgeDestination (M : CompleteDriver a b Q) (e : M.LegalEdge) : Q :=
  (M.target e.val.1 e.val.2).getD M.start

/-- Lemma 6 line schedule. The unreachable default branch in edgeDestination
is excluded by LegalEdge. The fresh state none has no incoming edges. -/
def line (M : CompleteDriver a b Q) : CompleteDriver a b (Option M.LegalEdge) where
  start := none
  table e :=
    let q := e.elim M.start M.edgeDestination
    match he : M.table q with
    | .inl _ => .inl (fun c => some ⟨(q, .inl c), by simp [allowed, he]⟩)
    | .inr _ => .inr (fun c => some ⟨(q, .inr c), by simp [allowed, he]⟩)

end CompleteDriver

/-- U1: the repository's lookahead starts and the paper's contained aligned
counts have equivalent normality limits, not literally equal finite counts. -/
def alignedNormalStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ x : ℕ → Fin a, IsNormal x ↔ AlignedNormal x

/-- Common-base serial/mask and output-recoding adapter obligation,
with the corrected normalization. Not assumed in the common-base theorem. -/
def commonSerialRatioStatement : Prop :=
  ∀ a : ℕ, ∀ ha : 2 ≤ a, ∀ x y : ℕ → Fin a,
    serialRhoCond ha ha x y = rhoCond x y

/-- Componentwise stationary weights exist for complete schedules.
No single globally normalized weight is imposed. -/
def componentWeightStatement : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ q : ℕ,
    ∀ M : CompleteDriver a b (Fin q), ∃ π, M.ComponentWeight π

/-- Lemma 6, complete line graph: stationary mass of an edge is its
source's componentwise mass divided by the scheduled alphabet size. -/
def lineWeightStatement : Prop := by
  classical
  exact ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ q : ℕ, ∀ M : CompleteDriver a b (Fin q),
    letI : Fintype M.LegalEdge := Fintype.ofFinite _
    ∀ π : Fin q → ℝ, ∀ le : Option M.LegalEdge → ℝ,
      M.ComponentWeight π → M.line.ComponentWeight le →
      le none = 0 ∧ ∀ e : M.LegalEdge,
        le (some e) = π e.val.1 / (M.degree e.val.1 : ℝ)

/-- Lemma 7, corrected complete infinite-run scope. Local balance already
forces entry into a closed class and convergence of all state/edge limits. -/
def balancedClosedClassStatement : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ q : ℕ, ∀ M : CompleteDriver a b (Fin q),
    ∀ (x : ℕ → Fin a) (y : ℕ → Fin b),
      (M.EdgeFair x y ↔ M.LocalBalanced x y) ∧
      (M.LocalBalanced x y →
        ∃ C, M.ClosedClass C ∧
          (∃ T : ℕ, ∀ t ≥ T, (M.run x y t).state ∈ C) ∧ M.StateFair x y)

/-- State-frequency fairness for every complete finite driver. -/
def UniversalStateFair {a b : ℕ} (x : ℕ → Fin a) (y : ℕ → Fin b) : Prop :=
  ∀ q : ℕ, ∀ M : CompleteDriver a b (Fin q), M.StateFair x y

/-- Transition-frequency fairness for every complete finite driver. -/
def UniversalEdgeFair {a b : ℕ} (x : ℕ → Fin a) (y : ℕ → Fin b) : Prop :=
  ∀ q : ℕ, ∀ M : CompleteDriver a b (Fin q), M.EdgeFair x y

/-- Local transition balance for every complete finite driver. -/
def UniversalLocalBalance {a b : ℕ} (x : ℕ → Fin a) (y : ℕ → Fin b) : Prop :=
  ∀ q : ℕ, ∀ M : CompleteDriver a b (Fin q), M.LocalBalanced x y

/-- Proposition 8: universal equivalence, with no normality hypothesis.
Pointwise state fairness does not imply edge fairness: the alternating
two-state machine on two constant-zero binary streams is the counterexample. -/
def stateEdgeFairStatement : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ (x : ℕ → Fin a) (y : ℕ → Fin b),
    (UniversalStateFair x y ↔ UniversalEdgeFair x y) ∧
    (UniversalEdgeFair x y ↔ UniversalLocalBalance x y)

/-- Lemma 9, repaired: both active types give a strongly connected full
buffer graph; with only one active type each fixed inactive buffer is
a closed SCC. A permanent binary left reader with a one-letter right
buffer has two distinct such classes, refuting the unrestricted claim. -/
def lookaheadConnectivityStatement : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ q k l : ℕ,
    ∀ (hk : 0 < k) (hl : 0 < l) (M : CompleteDriver a b (Fin q)),
      M.StronglyConnected →
      ∀ (u : Fin k → Fin a) (v : Fin l → Fin b),
        (M.BothTypes → (fullBuffer M hk hl u v).StronglyConnected) ∧
        ((∀ p, M.leftSide p) →
          ∀ v' : Fin l → Fin b,
            (fullBuffer M hk hl u v).ClosedClass {s | s.2.2 = v'}) ∧
        ((∀ p, ¬ M.leftSide p) →
          ∀ u' : Fin k → Fin a,
            (fullBuffer M hk hl u v).ClosedClass {s | s.2.1 = u'})

/-- Lemma 10: per-class normalization. In a left-only graph the full
a^k b^l denominator gives a stationary mixture, not a component weight;
the denominator in each closed class is just a^k (right-only: b^l). -/
def lookaheadWeightStatement : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ q k l : ℕ,
    ∀ (hk : 0 < k) (hl : 0 < l) (M : CompleteDriver a b (Fin q)),
      M.StronglyConnected →
      ∀ (u : Fin k → Fin a) (v : Fin l → Fin b)
        (π : Fin q → ℝ) (ls : BufferedState a b k l (Fin q) → ℝ),
        M.ComponentLaw Set.univ π →
        (fullBuffer M hk hl u v).ComponentWeight ls →
        (M.BothTypes → ∀ s, ls s = π s.1 / ((a : ℝ)^k * (b : ℝ)^l)) ∧
        ((∀ p, M.leftSide p) → ∀ s, ls s = π s.1 / (a : ℝ)^k) ∧
        ((∀ p, ¬ M.leftSide p) → ∀ s, ls s = π s.1 / (b : ℝ)^l)

/-- Lemma 13: the inverse finite shuffler path has source-state/letter
edge records. The observed output letter uniquely determines the next
scheduled input letter. This does not assert infinite productivity. -/
def inverseTrace {a : ℕ} {Q : Type} (M : SerialDriver a a Q) (q : Q) :
    List (Fin a) → Option (List (Q × (Fin a ⊕ Fin a)))
  | [] => some []
  | c :: w =>
      match M.table q with
      | .inl f => (f c).bind (fun r =>
          (inverseTrace M r w).map (fun es => (q, .inl c) :: es))
      | .inr f => (f c).bind (fun r =>
          (inverseTrace M r w).map (fun es => (q, .inr c) :: es))

@[simp] theorem inverseTrace_empty {a : ℕ} {Q : Type} (M : SerialDriver a a Q)
    (q : Q) : inverseTrace M q [] = some [] := rfl

theorem inverseTrace_unique {a : ℕ} {Q : Type} (M : SerialDriver a a Q)
    (q : Q) (w : List (Fin a)) (e e' : List (Q × (Fin a ⊕ Fin a)))
    (h : inverseTrace M q w = some e) (h' : inverseTrace M q w = some e') : e = e' :=
  Option.some.inj (h.symm.trans h')

/-- Lemma 13 requires completeness for existence. A one-state reader
with only a left-0 loop has no path emitting the word [1].
The at-most-one property for incomplete tables is inverseTrace_unique. -/
def finiteInverseTraceStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ q : ℕ, ∀ M : CompleteDriver a a (Fin q),
    ∀ p : Fin q, ∀ w : List (Fin a),
      ∃! es, inverseTrace M.toSerial p w = some es

/-- One orientation of Theorem 1(iii). A machine is tested only if its
accepted infinite output exists. An alternating drop-all selector is
not an exception to the conclusion because it has no such output. -/
def AllSelectionsNormal {a b : ℕ} (x : ℕ → Fin a) (y : ℕ → Fin b) : Prop :=
  ∀ q : ℕ, ∀ M : SerialTransducer a b a (Fin q), M.IsObliviousSelector →
    ∀ z, M.Computes x y z → IsNormal z

/-- Whether every accepted shuffle computes a normal stream. -/
def AllAcceptedShufflesNormal {a : ℕ} (x y : ℕ → Fin a) : Prop :=
  ∀ q : ℕ, ∀ M : SerialTransducer a a a (Fin q), M.IsShuffler →
    ∀ z, M.Computes x y z → IsNormal z

/-- Whether every complete copying driver emits a normal stream. -/
def AllTotalEmissionsNormal {a : ℕ} (x y : ℕ → Fin a) : Prop :=
  ∀ q : ℕ, ∀ M : CompleteDriver a a (Fin q), IsNormal (M.emission x y)

/-- Theorem 1 (common alphabet), corrected scope: normal marginals,
complete total runs for fairness, both typed orientations of accepted
oblivious selection, accepting shufflers or total copying emissions.
The printed fourth item is misnumbered (1). No pointwise state-to-edge
equivalence, unconditional output existence, or mixed-base factor is used. -/
def theoremOneStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ x y : ℕ → Fin a, IsNormal x → IsNormal y →
    (FSIndependent x y ↔ UniversalStateFair x y) ∧
    (FSIndependent x y ↔ UniversalEdgeFair x y) ∧
    (FSIndependent x y ↔ UniversalLocalBalance x y) ∧
    (FSIndependent x y ↔ (AllSelectionsNormal x y ∧ AllSelectionsNormal y x)) ∧
    (FSIndependent x y ↔ AllAcceptedShufflesNormal x y) ∧
    (FSIndependent x y ↔ AllTotalEmissionsNormal x y)

/-- Proposition 14, corrected: selection is from y ALONE, by the
ordinary one-input state-only selector. InfiniteOutput is required.
No hypothesis about the discarded stream or selection density is added. -/
def propositionFourteenStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ (x y : ℕ → Fin a), IsNormal x → IsNormal y →
    FSIndependent x y → ∀ q : ℕ, ∀ S : Agafonov.Selector (Fin a) (Fin q),
      ∀ z : ℕ → Fin a, S.InfiniteOutput y → S.Produces y z →
        IsNormal x ∧ IsNormal z ∧ FSIndependent x z

end Agafonov.Becher.A3
