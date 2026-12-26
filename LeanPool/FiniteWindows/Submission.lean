/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Profiles
public import LeanPool.FiniteWindows.TwoStarts
meta import LeanPoolLinters.Challenge

/-!
# Overlap witnesses, response counts and reliable occurrence tests

The first five statements concern finite rows and tables. The first and last hit theorem
requires positive width and a positive row count. Isolation requires at least one row.
Response records can have zero rows. The last five statements characterize common and
fixed-start tests under a lower bound on the number of hits.
-/

challenge_pair

open DiscreteTheory.Rows

public theorem problem_extremal_overlap.{u} :
    ∀ {α : Type u} (Q : Int) (N : Nat) (X Y : Int → α) (t : Int)
    (_positive : 0 < Q) (_nonempty : 0 < N)
    (_hit : occurs Q N X Y t)
    (_extreme : (∀ s, occurs Q N X Y s → t ≤ s) ∨ (∀ s, occurs Q N X Y s → s ≤ t)),
    witness Q N X Y t :=
  DiscreteTheory.Rows.extremal_overlap

public theorem problem_isolated_bound.{u, v, w} :
    ∀ {α : Type u} {M : Type v} {I : Type w}
    [Fintype I] [Fintype M] (W : M → Int → α)
    (Q : Int) (d : I → Int) (_inj : Function.Injective d)
    (_possible : ∀ i, isolated W Q (d i)),
    Fintype.card I ≤ 4 * (Fintype.card M) ^ 2 :=
  DiscreteTheory.Rows.isolated_bound

public theorem problem_cyclic_pulses.{u} :
    ∀ {M : Type u} (Q : Int) (P : M → Int)
    (_diff : covers Q P)
    (d : Int) (_l : -Q < d) (_r : d < Q),
    isolated (signals P) Q d :=
  DiscreteTheory.Rows.cyclic_pulses

public theorem problem_all_shifts :
    ∀ (b : Nat) (_pos : 0 < b),
    ∃ W : Option (Fin b × Bool) → Int → Bool,
      ∀ d : Int, -(2 * (b : Int) * b + 1) < d → d < 2 * (b : Int) * b + 1 →
        isolated W (2 * (b : Int) * b + 1) d :=
  DiscreteTheory.Rows.all_shifts

public theorem problem_response_bound.{u, v, w, z} :
    ∀ {α : Type u} {M : Type v} {J : Type w} {I : Type z}
    [Fintype M] [Fintype J] [Fintype I] (W : J → M → Int → α)
    (Q : J → Int) (_pos : ∀ j, 0 < Q j) (R : I → Record M) (_h : separated W Q R),
    Fintype.card I ≤ 6 * (Fintype.card M) ^ 14 +
      (Fintype.card M) ^ 28 * (2 + 4 * (Fintype.card M) ^ 2) ^ (Fintype.card J) :=
  DiscreteTheory.Rows.response_bound

public theorem problem_optimal_mask.{u} :
    ∀ (α : Type u) (_diff : ∃ x y : α, x ≠ y)
    (n D K : Nat) (_two : 2 ≤ K) (S : Int → Prop),
    reliable α n D K S ↔ coversEnds n (D + 1 - K) S :=
  DiscreteTheory.Rows.optimal_mask

public theorem problem_weak_mask.{u} :
    ∀ (α : Type u) (_diff : ∃ x y : α, x ≠ y)
    (n D K : Nat) (_few : K ≤ 1) (_space : K ≤ D) (S : Int → Prop),
    reliable α n D K S ↔ coversAll n S :=
  DiscreteTheory.Rows.weak_mask

public theorem problem_fixed_start.{u} :
    ∀ (α : Type u) (n : Nat) (S : Int → Prop),
    reliable α n 0 1 S :=
  DiscreteTheory.Rows.fixed_start

public theorem problem_optimal_at.{u} :
    ∀ (α : Type u) (_diff : ∃ x y : α, x ≠ y) (n D k f : Nat)
    (_two : 2 ≤ k) (_space : k ≤ D) (_ok : f ≤ D) (S : Int → Prop),
    reliableAt α n D (k + 1) f S ↔ localRule n D k f S :=
  DiscreteTheory.Rows.optimal_at

public theorem problem_optimal_two.{u} :
    ∀ (α : Type u) (_diff : ∃ x y : α, x ≠ y) (n D f : Nat)
    (_space : 1 ≤ D) (_ok : f ≤ D) (S : Int → Prop),
    reliableAt α n D 2 f S ↔ pairRule n D f S :=
  DiscreteTheory.Rows.optimal_two
