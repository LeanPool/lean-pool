/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P46.Def
public import LeanPool.Dart.Proofs.RingProperties.P167.Def
public import LeanPool.Dart.Proofs.RingTheorems.T1
public import LeanPool.Dart.Proofs.RingTheorems.T112
public import LeanPool.Dart.Proofs.RingTheorems.T127
public import LeanPool.Dart.Proofs.RingTheorems.T130
public import LeanPool.Dart.Proofs.RingTheorems.T149
public import LeanPool.Dart.Proofs.RingTheorems.T180
public import LeanPool.Dart.Proofs.RingTheorems.T239
public import LeanPool.Dart.Proofs.RingTheorems.T539
public import LeanPool.Dart.Proofs.RingTheorems.T540
public import LeanPool.Dart.Proofs.RingTheorems.T543

/-! # Database of Ring Theory logic entry 000547 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000547`: *"ring is `π`-regular AND ring is commutative `===>` ring is not torch."*

`PROP_000046` (π-regular), `PROP_000001` (commutative) and `PROP_000167` (torch) all carry DART
side code `0` and are `SymmetricRingProperty`s (`P46 R`, `P1 R`, `P167 R`), so no
    `.left`/`.right`
decoration is involved.

**Proof, by contradiction.** Suppose `htorch : P167 R`. Ten already-formalized theorems combine:

1. `T539` (`LOG_000539`, torch `⟹` `?`-ring): `h175 : P175 R`.
2. `T543` (`LOG_000543`, `?`-ring `⟹` directly irreducible): `hdi : P38 R`.
3. `T1` (`LOG_000001`, commutative `⟹` duo on both sides) then `T112` (`LOG_000112`, duo `⟹`
   semicommutative) then `T180` (`LOG_000180`, semicommutative `⟹` Abelian) chain commutativity
   down to `hab : P40 R` (every idempotent is central — trivially true for a commutative ring,
   routed here through the same three theorems the redundancy certificate names).
4. `T149` (`LOG_000149`, strongly connected `↔` Abelian ∧ directly irreducible), used backwards
   on `hab`/`hdi`, gives `hconn : P37 R`.
5. `T127` (`LOG_000127`, π-regular `⟹` Zorn) then `T130` (`LOG_000130`, Zorn `↔` `I₀` ∧ nil
   radical) give `hI0 : P48 R`.
6. `T239` (`LOG_000239`, `I₀` ∧ strongly connected `⟹` local), fed `hI0`/`hconn`,
   gives `hlocal : P23 R`. Its `[Nontrivial R]` side condition is discharged from the torch
   witness itself: DART's torch clause 2 supplies a prime ideal `P ≠ ⊥`, and any nonzero element
   of `P` already makes `R` nontrivial.
7. `T540` (`LOG_000540`, local `⟹` not `?`-ring) gives `¬ P175 R`, contradicting `h175` from
   step 1. -/
@[dart_ring_theorem]
theorem T547 : P46 R ∧ P1 R → ¬ P167 R := by
  rintro ⟨hreg, hcomm⟩
  intro htorch
  have h175 : P175 R := T539 htorch
  have hdi : P38 R := T543 h175
  have hduo : P84.left R ∧ P84.right R := T1 hcomm
  have hsemi : P32 R := T112 (Or.inl hduo.1)
  have hab : P40 R := T180 hsemi
  have hconn : P37 R := T149.mpr ⟨hab, hdi⟩
  have hzorn : P49 R := T127 hreg
  have hI0 : P48 R := (T130.mp hzorn).1
  have hnt : Nontrivial R := by
    have htorch' := htorch
    dsimp only [P167] at htorch'
    obtain ⟨_, _, ⟨_, _, _, hP0, _, _, _⟩, _, _⟩ := htorch'
    obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    exact ⟨0, x, fun h => hx0 h.symm⟩
  have := hnt
  have hlocal : P23 R := T239 ⟨hI0, hconn⟩
  exact T540 hlocal h175

end DartLean
