/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.StageRunSchemas
public import Mathlib.Order.Lattice.Nat

/-! # Forward rank construction from the literal elementary semantics

The current relators depend only on the previous rank. The current canonical
set is the actual winner image over that previous-rank input, and normal forms
choose canonical representatives of the current quotient. No completed rank
invariant, run existence theorem or Deep sequence proof enters these definitions.
-/

@[expose] public section
namespace BurnsideX.Proof.StageRaw

open ART -- Pinned upstream proof declarations

/-- An explicitly witnessed large fractional power for a specified relator set. -/
def large {m : ℕ} (n : ℕ) (R : Set (FreeGroup (Fin m))) (q : ℚ)
    (A : FreeGroup (Fin m)) : Prop :=
  ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
    FreeGroup.IsCyclicallyReduced a.toWord ∧ a ^ n ∈ R ∧
    ∃ k : ℕ, ∃ u : List (Fin m × Bool),
      u <:+: (List.replicate k a.toWord).flatten ∧ u <:+: A.toWord ∧
        q * (a.toWord.length : ℚ) < (u.length : ℚ)

/-- A fifteenth power lies in one finite cyclic rotation, without cancellation. -/
def cyclicSub {m : ℕ} (b a : FreeGroup (Fin m)) : Prop :=
  ∃ i : ℕ, (List.replicate 15 b.toWord).flatten <:+: a.toWord.rotate i

/-- The positive-rank cyclic-canonical meaning, with its positive root exponent. -/
def cyclic {m : ℕ} (n : ℕ) (C history : Set (FreeGroup (Fin m)))
    (a : FreeGroup (Fin m)) : Prop :=
  FreeGroup.IsCyclicallyReduced a.toWord ∧
    (∃ A ∈ C, (List.replicate 15 a.toWord).flatten <:+: A.toWord) ∧
    ∃ b : FreeGroup (Fin m), ∃ k : ℕ, IsPrimitive b ∧ 0 < k ∧ a = b ^ k ∧
      b ^ n ∉ history

/-- The literal bounded signed-run predicate at rank one. -/
def bounded (m n : ℕ) (x : FreeGroup (Fin m)) : Prop :=
  ∀ (i : Fin m) (b : Bool) (k : ℕ),
    List.replicate k (i, b) <:+: x.toWord → k ≤ n / 2

/-- One fixed binary sequence. Its property is used only after an explicit
existence proof is supplied; the Deep theorem is not used in its construction. -/
noncomputable def certificationSequence : ℕ → Bool :=
  firstHighSequence (Classical.epsilon (fun sequence : ℕ → Bool =>
    ∀ start period, 0 < period →
      ∃ j, j ≤ period ∧ sequence (start + j) ≠ sequence (start + period + j)))

/-- Exactly the finite-run characterization, using the explicit preceding data. -/
def winnerOutput (m n s : ℕ) (ctx : Input n s) (A B : FreeGroup (Fin m)) : Prop :=
  letI : Input n s := ctx
  A ∈ ctx.canonical m ∧ ¬large n (ctx.relators m) ((n : ℚ) - 123) A ∧
      ∃ (N : ℕ) (lengths : Fin N → ℕ),
      ∃ cores : Fin N → List (Fin m × Bool), ∃ coreRoots : Fin N → FreeGroup (Fin m),
      ∃ words : Finset (Fin N) → FreeGroup (Fin m),
      ∃ familyOcc : Finset (Fin N) → Fin N →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
      ∃ familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
      ∃ sideOcc : Finset (Fin N) → Fin N →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
      ∃ signedOcc : Finset (Fin N) → Fin N →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
      ∃ signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
      ∃ sideCores : Fin N → Bool → List (Fin m × Bool),
      ∃ sideCoreRoots : Fin N → Bool → FreeGroup (Fin m),
      ∃ cost : Fin N → Bool → Bool → Bool → ℚ,
      ∃ interacts : Fin N → Fin N → Prop,
      ∃ allowedLeft allowedRight : Fin N → Bool → Prop,
      ∃ minimum : Fin N → Bool → Bool × Bool,
      ∃ corners : Fin N → Bool → Finset (Fin N), ∃ choice : ℕ → Bool,
        RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
        familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
        sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice ∧
          B = words (Finset.univ.filter (fun i : Fin N => choice i.val = true))

/-- Mathematical stage data for all finite alphabets; there are no proof fields. -/
structure Data where
  /-- The relators introduced by this stage for each finite alphabet. -/
  relators : (m : ℕ) → Set (FreeGroup (Fin m))
  /-- The union of the relators through this stage. -/
  history : (m : ℕ) → Set (FreeGroup (Fin m))
  /-- The canonical representatives selected at this stage. -/
  canonical : (m : ℕ) → Set (FreeGroup (Fin m))
  /-- The normal-form map selected at this stage. -/
  normal : (m : ℕ) → FreeGroup (Fin m) → FreeGroup (Fin m)

/-- Select from the canonical elements of the same quotient class. Existence
and uniqueness are proved separately before any choice property is invoked. -/
noncomputable def chooseRepresentative {m : ℕ}
    (C R : Set (FreeGroup (Fin m))) (x : FreeGroup (Fin m)) : FreeGroup (Fin m) :=
  Classical.epsilon (fun y : FreeGroup (Fin m) => y ∈ C ∧
    QuotientGroup.mk' (Subgroup.normalClosure R) y =
      QuotientGroup.mk' (Subgroup.normalClosure R) x)

/-- Input to the current run: previous canonicalization and relator history,
with the new current-rank relators and the single fixed sequence. -/
@[reducible] noncomputable def ofPrevious (n s : ℕ) (previous : Data)
    (currentRelators : (m : ℕ) → Set (FreeGroup (Fin m))) : Input n s where
  canonical := previous.canonical
  normal := previous.normal
  relators := currentRelators
  oldRelators := previous.history
  sequence := certificationSequence

/-- Rank zero is the already-reduced free group. -/
def zeroStage : Data where
  relators := fun _ => {1}
  history := fun _ => {1}
  canonical := fun _ => Set.univ
  normal := fun _ x => x

/-- Rank-one relators are exactly the n-th powers of signed single letters. -/
def rankOneRelators (n m : ℕ) : Set (FreeGroup (Fin m)) :=
  {x | ∃ a : FreeGroup (Fin m), a.toWord.length = 1 ∧ x = a ^ n}

/-- Rank one uses the bounded signed-run representatives, then selects the
representative in the quotient by the rank-zero and rank-one relators. -/
noncomputable def oneStage (n : ℕ) : Data where
  relators := rankOneRelators n
  history := fun m => {1} ∪ rankOneRelators n m
  canonical := fun m => {x | bounded m n x}
  normal := fun m => chooseRepresentative {x | bounded m n x} ({1} ∪ rankOneRelators n m)

/-- The rank-two exception and the higher-rank membership rule are separate.
This constructor is used only for current ranks at least two. -/
def nextRelators (n s : ℕ) (previous : Data) (m : ℕ) : Set (FreeGroup (Fin m)) :=
  if s = 2 then
    {x | ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ 1 < a.toWord.length ∧
      x = a ^ n ∧ cyclic n (previous.canonical m) (previous.history m) x ∧
      ∀ b : FreeGroup (Fin m), FreeGroup.IsCyclicallyReduced b.toWord → b ≠ 1 →
        ¬cyclicSub b a}
  else
    {x | ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ x = a ^ n ∧
      cyclic n (previous.canonical m) (previous.history m) x ∧
      ∀ b : FreeGroup (Fin m), IsPrimitive b → FreeGroup.IsCyclicallyReduced b.toWord →
        cyclicSub b a → b ^ n ∈ previous.history m}

/-- A successor after rank one. Its canonical set is the literal winner image,
not a predicate asserting completed proof obligations or rank invariants. -/
noncomputable def nextStage (n s : ℕ) (previous : Data) : Data :=
  let currentRelators := nextRelators n s previous
  let currentHistory := fun m => previous.history m ∪ currentRelators m
  let ctx := ofPrevious n s previous currentRelators
  let currentCanonical := fun m => {B : FreeGroup (Fin m) |
    ∃ A : FreeGroup (Fin m), A ∈ previous.canonical m ∧
      ¬large n (currentRelators m) ((n : ℚ) / 2 + 46) A ∧ winnerOutput m n s ctx A B}
  { relators := currentRelators
    history := currentHistory
    canonical := currentCanonical
    normal := fun m => chooseRepresentative (currentCanonical m) (currentHistory m) }

/-- Forward recursion on rank, with explicit rank-zero and rank-one starts.
The recursor's step calls only the immediately preceding stage. -/
noncomputable def stage (n : ℕ) : ℕ → Data :=
  Nat.rec zeroStage (fun r previous => if r = 0 then oneStage n else nextStage n (r + 1) previous)

/-- The literal input used to interpret the public current-rank run vocabulary. -/
@[reducible] noncomputable def input (n s : ℕ) : Input n s :=
  ofPrevious n s (stage n (s - 1)) (stage n s).relators

/-- Adding one rank adds precisely its relator set to the accumulated history. -/
theorem history_succ (n r m : ℕ) :
    (stage n (r + 1)).history m = (stage n r).history m ∪ (stage n (r + 1)).relators m := by
  cases r <;> rfl

/-- The accumulated history is exactly the finite initial union, including Rel₀. -/
theorem normal_succ (n r m : ℕ) (x : FreeGroup (Fin m)) :
    (stage n (r + 1)).normal m x = chooseRepresentative
      ((stage n (r + 1)).canonical m) ((stage n (r + 1)).history m) x := by
  cases r <;> rfl

/-- The accumulated history is exactly the finite initial union, including Rel₀. -/
theorem history_eq (n r m : ℕ) :
    (stage n r).history m = ⋃ i ≤ r, (stage n i).relators m := by
  induction r with
  | zero => simp [stage, zeroStage]
  | succ r ih =>
      rw [history_succ, ih, Set.biUnion_le_succ]

/-- The same representative choice in the finite-union notation of the public API. -/
theorem normal_succ_union (n r m : ℕ) (x : FreeGroup (Fin m)) :
    (stage n (r + 1)).normal m x = Classical.epsilon (fun y =>
      y ∈ (stage n (r + 1)).canonical m ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, (stage n i).relators m)) y =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, (stage n i).relators m)) x) := by
  rw [normal_succ, chooseRepresentative, history_eq]

end BurnsideX.Proof.StageRaw
