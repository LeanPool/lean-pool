/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.Map

/-!
# A local certificate of small cuts: interface

A map is sparse up to `k` when simple minors have O(vertices + k) arcs.
If vertices have distinct bounded integer names we can partition them into
connected blocks such that, for a chosen shrink parameter `a`, across-block
darts are at most `(vertices + K * k) / a` and blocks have size at most `K`.
Importantly, this partition has a local certificate, i.e. is a function of
additional labels uniquely determined by radius-one tests. Label bits are
polylogarithmic in name space and shrink parameter; `K` polynomial in the
latter. A coarse version of this statement is `HasSeparator` below.

This will play the role of the genus-`g` canonically certified partition
in § "A uniquely certified surface separator" of *Exponential Approximate
Stabilizer Rank and Pauli Tests for Product States*, applicable both at the
bounded-patch scale and the intermediate (cutting-across-slabs) scale.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

namespace Map

variable {I V : Type}

open Classical in
/-- Arcs of a simple cluster graph on clusters in `s`. -/
def arcs (G : Map V) (p : V → I) (s : Finset I) : Finset (I × I) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2

@[simp] theorem mem_arcs (G : Map V) (p : V → I) (s : Finset I) (z : I × I) :
    z ∈ G.arcs p s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧
      ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by
  simp [arcs, and_assoc]

/-- Upper bound on edges crossing connected partition cells, expressed in terms of cell sizes. -/
def Sparse (G : Map V) (k : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] (p : V → I), G.Part p → ∀ s,
    (G.arcs p s).card ≤ 200 * (s.card + k)

/-- Number of darts whose endpoints lie in distinct partition cells. -/
def cross (G : Map V) (p : V → I) : ℕ :=
  Nat.card {d : Dart V // p d.1 ≠ p (G.flip d).1}

theorem card_range_le_cross_add_one (G : Map V) [Finite V] (h : G.Preconn)
    (p : V → I) : Nat.card (Set.range p) ≤ G.cross p + 1 := by
  cases isEmpty_or_nonempty V
  · exact (Nat.card_le_card_of_surjective (Set.rangeFactorization p)
      Set.rangeFactorization_surjective).trans (by simp)
  let x : V := Classical.arbitrary V
  let f (d : Option {d : Dart V // p d.1 ≠ p (G.flip d).1}) : Set.range p :=
    Set.rangeFactorization p (d.elim x fun d => d.val.1)
  have sur : Surjective f := by
    rintro ⟨_, y, rfl⟩
    apply (h x y).induct (P := fun z => ∃ d, f d = Set.rangeFactorization p z) ⟨none, rfl⟩
    rintro v i ⟨d, hd⟩
    by_cases hc : p v = p (G.flip (v, i)).1
    · exact ⟨d, hd.trans (Subtype.ext hc)⟩
    · exact ⟨some ⟨G.flip (v, i), by simpa using Ne.symm hc⟩, rfl⟩
  simpa [cross] using Nat.card_le_card_of_surjective f sur

end Map

/-- The separator specification. -/
structure Cut {V I : Type} (G : Map V) (name key : V → I) (a K : ℕ) : Prop where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K * k

/-- Certificate alphabet and verification rule for a bounded separator. -/
structure SepScheme (M a K : ℕ) where
  /-- Type of separator certificate labels. -/
  alphabet : Type
  finite : Finite alphabet
  /-- Local verification of the vertex's name and separator label. -/
  test : Env (Fin M × alphabet) → Prop
  /-- Partition key assigned by a separator label. -/
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun v => (n v, c v)) v)
  cut {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test (G.env (fun v => (n v, c v)) v)) :
    Cut G n (fun v => key (c v)) a K

attribute [instance] SepScheme.finite


/-- Bounded-scale statement. -/
class HasSeparator : Prop where
  scheme (a : ℕ) : ∃ K e : ℕ, 0 < K ∧ ∀ M, ∃ S : SepScheme M a K,
    Nat.card S.alphabet ≤ (M + 2)^e

/-! ## Related local certificates -/

/-- Certifies connectivity and assigns unique names. -/
structure NameScheme (M : ℕ) where
  /-- Type of labels used by the naming certificate. -/
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+2)^10
  /-- Test of the local naming certificate with the indicated root flag. -/
  test : Env alphabet → Bool → Prop
  /-- Bounded name assigned to a vertex by the certificate. -/
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn) :
    ∃! c, ∀ v, test (G.env c v) (root v)
  sound {V : Type} [Finite V] (G : Map V) (root : V → Bool) (hr : ∃! v, root v = true)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) :
    G.Preconn ∧ Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) (v : V) :
    ∃ w, root w = true

attribute [instance] NameScheme.finite

/-- Provides every vertex the total of local contributions. -/
structure SumScheme (M B : ℕ) where
  /-- Type of labels used by the sum certificate. -/
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+B+2)^10
  /-- Local test of the tree label, root flag, and vertex weight. -/
  test : Env alphabet → Bool → ℕ → Prop
  /-- Claimed subtree total stored in the certificate label. -/
  total : alphabet → ℕ

  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn)
    (wt : V → ℕ) (hw : ∀ v, wt v ≤ B) :
    ∃! c, ∀ v, test (G.env c v) (root v) (wt v)
  sound {V : Type} [Fintype V] (G : Map V) (root : V → Bool)
    (hr : ∃! v, root v = true) (wt : V → ℕ)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v) (wt v)) (v : V) :
    total (c v) = ∑ u, wt u

attribute [instance] SumScheme.finite

/-- Availability of a naming scheme for each name bound. -/
class HasNames : Prop where
  names (M : ℕ) : Nonempty (NameScheme M)
  sums (M B : ℕ) : Nonempty (SumScheme M B)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
