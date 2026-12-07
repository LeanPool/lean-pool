/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremTwoHolds

/-!
# Independence across alphabets and partial transition tables

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, Theorems 1–2, Lemmas 7, 9, 10 and 13, and Proposition 14.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology

/-- The first three clauses of Theorem 1 for two possibly distinct alphabets.
Compression is measured in units of the primary alphabet. -/
def mixedAlphabetCharacterizationStatement : Prop :=
  ∀ a b : ℕ, ∀ (ha : 2 ≤ a) (hb : 2 ≤ b),
    ∀ (x : ℕ → Fin a) (y : ℕ → Fin b), IsNormal x → IsNormal y →
      (TypedIndependent ha hb x y ↔ UniversalStateFair x y) ∧
      (TypedIndependent ha hb x y ↔ (AllSelectionsNormal x y ∧ AllSelectionsNormal y x))

/-- Proposition 14 for alphabets of different sizes and independent input streams. -/
def mixedAlphabetSelectionStatement : Prop :=
  ∀ a b : ℕ, ∀ (ha : 2 ≤ a) (hb : 2 ≤ b),
    ∀ (x : ℕ → Fin a) (y : ℕ → Fin b), IsNormal x → IsNormal y →
      TypedIndependent ha hb x y →
      ∀ q : ℕ, ∀ S : Agafonov.Selector (Fin b) (Fin q),
        ∀ z : ℕ → Fin b, S.InfiniteOutput y → S.Produces y z →
          TypedIndependent ha hb x z

/-- The wording of Theorem 2 with every nonempty finite alphabet.
The one-letter case is obstructed by the nonzero plain ratio in Definition 5. -/
def nonemptyAlphabetIndependentPairStatement : Prop :=
  ∀ a : ℕ, 0 < a → ∃ x y : ℕ → Fin a,
    Computable (fun i => (x i).val) ∧ Computable (fun i => (y i).val) ∧
      IsNormal x ∧ IsNormal y ∧ FSIndependent x y

/-- The algorithm-existence conclusion of Theorem 2 for alphabets with at least two letters. -/
def computableIndependentPairStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ x y : ℕ → Fin a,
    Computable (fun i => (x i).val) ∧ Computable (fun i => (y i).val) ∧
      IsNormal x ∧ IsNormal y ∧ FSIndependent x y

/-- The concrete construction supplies the existential form of Theorem 2. -/
theorem computableIndependentPair_holds : computableIndependentPairStatement := by
  intro a ha
  have hpos : 0 < a := by omega
  exact ⟨constructedLeft a hpos, constructedRight a hpos,
    theoremTwoStatement_holds a hpos ha⟩

/-- The partial table's edge target, defined only on actual transitions. -/
def SerialDriver.edgeTarget {a b : ℕ} {Q : Type} (M : SerialDriver a b Q)
    (p : Q) (c : Fin a ⊕ Fin b) : Option Q :=
  match M.table p, c with
  | .inl f, .inl v => f v
  | .inr f, .inr v => f v
  | _, _ => none

/-- The directed graph of a possibly incomplete two-tape driver. -/
def SerialDriver.edgeRel {a b : ℕ} {Q : Type} (M : SerialDriver a b Q)
    (p q : Q) : Prop :=
  ∃ c, M.edgeTarget p c = some q

/-- Relative count of a transition along the defined part of a run. -/
noncomputable def SerialDriver.partialEdgeFrequency {a b : ℕ} {Q : Type}
    (M : SerialDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (p : Q) (c : Fin a ⊕ Fin b) (t : ℕ) : ℝ := by
  classical
  exact (((Finset.range t).filter (fun i =>
    ∃ u, M.run x y i = some u ∧ u.state = p ∧ M.readLabel x y u = c)).card : ℝ) / t

/-- Lemma 7 for every infinite defined run of a partial deterministic table. -/
def partialEdgeFairRecurrenceStatement : Prop :=
  ∀ a b q : ℕ, ∀ M : SerialDriver a b (Fin q),
    ∀ (x : ℕ → Fin a) (y : ℕ → Fin b),
      (∀ t, ∃ c, M.run x y t = some c) →
      (∀ p, ∃ l : ℝ, ∀ c r, M.edgeTarget p c = some r →
        Tendsto (M.partialEdgeFrequency x y p c) atTop (𝓝 l)) →
      ∃ (C : Set (Fin q)) (T : ℕ), C.Nonempty ∧
        (∀ p ∈ C, ∀ r ∈ C, Relation.ReflTransGen M.edgeRel p r) ∧
        (∀ p ∈ C, ∀ r, M.edgeRel p r → r ∈ C) ∧
        ∀ t ≥ T, ∃ c, M.run x y t = some c ∧ c.state ∈ C

/-- The full-buffer transition of Lemma 9, allowing partial letter tables. -/
def partialFullBuffer {a b k l : ℕ} {Q : Type} (M : SerialDriver a b Q)
    (hk : 0 < k) (hl : 0 < l) (u : Fin k → Fin a) (v : Fin l → Fin b) :
    SerialDriver a b (BufferedState a b k l Q) where
  start := (M.start, u, v)
  table s := match M.table s.1 with
    | .inl f => .inl (fun c => (f (s.2.1 ⟨0, hk⟩)).map
        (fun q => (q, refill s.2.1 c, s.2.2)))
    | .inr f => .inr (fun c => (f (s.2.2 ⟨0, hl⟩)).map
        (fun q => (q, s.2.1, refill s.2.2 c)))

/-- Lemma 9 with the stated strong-connectivity hypothesis alone. -/
def unrestrictedLookaheadConnectivityStatement : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ q k l : ℕ,
    ∀ (hk : 0 < k) (hl : 0 < l) (M : SerialDriver a b (Fin q)),
      (∀ p q, Relation.ReflTransGen M.edgeRel p q) →
      ∀ (u : Fin k → Fin a) (v : Fin l → Fin b) s t,
        Relation.ReflTransGen (partialFullBuffer M hk hl u v).edgeRel s t

/-- A permanent left reader refutes unrestricted full-buffer
connectivity in Lemma 9 on two-letter alphabets. -/
theorem not_unrestrictedLookaheadConnectivity :
    ¬ unrestrictedLookaheadConnectivityStatement := by
  intro h
  let M : SerialDriver 2 2 (Fin 1) := ⟨0, fun _ => .inl (fun _ => some 0)⟩
  let u : Fin 1 → Fin 2 := fun _ => 0
  let v : Fin 1 → Fin 2 := fun _ => 1
  let B := partialFullBuffer M (k := 1) (l := 1) (by decide) (by decide) u u
  have hconn (p q : Fin 1) : Relation.ReflTransGen M.edgeRel p q := by
    have he : q = p := Subsingleton.elim q p
    subst q
    exact .refl
  have hkeep {s t : BufferedState 2 2 1 1 (Fin 1)} (he : B.edgeRel s t) :
      s.2.2 = t.2.2 := by
    obtain ⟨c, hc⟩ := he
    cases c with
    | inl c =>
      change some (0, refill s.2.1 c, s.2.2) = some t at hc
      have htarget : (0, refill s.2.1 c, s.2.2) = t := Option.some.inj hc
      rw [← htarget]
    | inr _ =>
      change none = some t at hc
      cases hc
  have hstay {s t : BufferedState 2 2 1 1 (Fin 1)}
      (hr : Relation.ReflTransGen B.edgeRel s t) : s.2.2 = t.2.2 := by
    induction hr with
    | refl => rfl
    | tail _ he ih => exact ih.trans (hkeep he)
  have hr : Relation.ReflTransGen B.edgeRel (0, u, u) (0, u, v) :=
    h 2 2 (by decide) (by decide) 1 1 1 (by decide) (by decide) M hconn
      u u (0, u, u) (0, u, v)
  have huv := congrFun (hstay hr) (0 : Fin 1)
  exact (by decide : (0 : Fin 2) ≠ 1) huv

/-- Lemma 10 under the componentwise stationary-weight convention of Section 3.1. -/
def unrestrictedLookaheadWeightStatement : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ q k l : ℕ,
    ∀ (hk : 0 < k) (hl : 0 < l) (M : CompleteDriver a b (Fin q)),
      M.StronglyConnected →
      ∀ (u : Fin k → Fin a) (v : Fin l → Fin b)
        (π : Fin q → ℝ) (ls : BufferedState a b k l (Fin q) → ℝ),
        M.ComponentLaw Set.univ π →
        (fullBuffer M hk hl u v).ComponentWeight ls →
        ∀ s, ls s = π s.1 / ((a : ℝ)^k * (b : ℝ)^l)

/-- Lemma 13's existence and uniqueness claim for partial shufflers. -/
def partialShufflerInverseTraceStatement : Prop :=
  ∀ a q : ℕ, ∀ M : SerialTransducer a a a (Fin q), M.IsShuffler →
    ∀ p : Fin q, ∀ w : List (Fin a), ∃! es, inverseTrace M.driver p w = some es

/-- A binary shuffler defined only on the left letter zero refutes Lemma 13
for partial tables. It cannot emit the one-letter word consisting of one. -/
theorem not_partialShufflerInverseTrace : ¬ partialShufflerInverseTraceStatement := by
  intro h
  let M : SerialTransducer 2 2 2 (Fin 1) :=
    ⟨⟨0, fun _ => .inl (fun c => if c = 0 then some 0 else none)⟩,
      fun _ c => [Sum.elim id id c]⟩
  obtain ⟨es, he, _⟩ := h 2 1 M (fun _ _ _ => rfl) 0 [1]
  change (if (1 : Fin 2) = 0 then some (0 : Fin 1) else none).bind
    (fun r => (inverseTrace M.driver r []).map (fun rs => (0, .inl 1) :: rs)) =
    some es at he
  simp at he


end Agafonov.Becher.A3
