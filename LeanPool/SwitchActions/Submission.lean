/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.AllMinima
public import LeanPool.SwitchActions.Arity
meta import LeanPoolLinters.Challenge

/-!
# Motion and interpolation for switches on binary groups

The first seven exercises concern switches, autocorrelations and sharp motion bounds.
The last three ask when an additive color symmetry can interpolate prescribed values.
-/

challenge_pair

open DiscreteTheory.Motion

public theorem problem_criterion :
    ∀ {G C : Type*} [AddCommGroup G] (_binary : ∀ x : G, x + x = 0) (A : G → C) (u : G)
      (f : G → Bool),
    Preserves A (flip u f) ↔ ∀ d ∈ spanAt A u, ∀ x, f (x + d) = f x :=
  DiscreteTheory.Motion.criterion

public theorem problem_minimum :
    open scoped Classical in
    ∀ {G C : Type*} [AddCommGroup G] (_binary : ∀ x : G, x + x = 0) [Fintype G] (A : G → C)
      {u : G} (_ne : u ≠ 0),
    IsLeast {n : ℕ | ∃ f : G → Bool, Preserves A (flip u f) ∧
      (∃ z, flip u f z ≠ z) ∧ (moved (flip u f)).card = n} (Fintype.card (spanAt A u)) :=
  DiscreteTheory.Motion.minimum

public theorem problem_minimizers :
    open scoped Classical in
    ∀ {G C : Type*} [AddCommGroup G] (_binary : ∀ x : G, x + x = 0) [Fintype G] (A : G → C)
      {u : G} (_ne : u ≠ 0) (f : G → Bool) (_valid : Preserves A (flip u f))
      (_live : ∃ z, flip u f z ≠ z),
    (moved (flip u f)).card = Fintype.card (spanAt A u) ↔
      ∃ a, f = onBlock (spanAt A u) a :=
  DiscreteTheory.Motion.minimizers

public theorem problem_quarter_switch :
    open scoped Classical in
    ∀ {G C : Type*} [AddCommGroup G] [Fintype G] (_binary : ∀ x : G, x + x = 0) (g : G → ℤ)
      (_sign : ∀ x, g x = 1 ∨ g x = -1) {u : G} (_ne : u ≠ 0) (H : AddSubgroup G)
      (_radical : ∀ v ∈ H, ∃ k : ℤ, ∀ z, g (z + v) * g (z + v + u) = g z * g (z + u) * k)
      (_index : Fintype.card G = 4 * Fintype.card H)
      (_sum : 2 * corr g u = (Fintype.card G : ℤ)) (p : ℤ → C) (a : G),
    let σ := flip u (onBlock H a)
    Preserves (p ∘ corr g) σ ∧ 4 * (moved σ).card = Fintype.card G ∧ ¬Affine σ :=
  DiscreteTheory.Motion.quarter_switch

public theorem problem_lower :
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] (_binary : ∀ x : G, x + x = 0) (A : G → ℤ)
      (r t : ℕ) (_lower_bound : ∀ u, u ≠ 0 → t ≤ (disc A r u).card) (π : G → G)
      (_auto : Preserves A π) (_live : ∃ x, π x ≠ x),
    t ≤ (moved π).card :=
  DiscreteTheory.Motion.lower

public theorem problem_classification :
    open scoped Classical in
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] (_binary : ∀ x : G, x + x = 0) (A : G → ℤ)
      (r t : ℕ) (_ht : 0 < t) (_lower_bound : ∀ u, u ≠ 0 → t ≤ (disc A r u).card)
      (_sharp : ∀ u, tight A r t u → Fintype.card (spanAt A u) = t) (π : G → G),
    Preserves A π ∧ (moved π).card = t ↔
    ∃ u a, tight A r t u ∧ π = flip u (onBlock (spanAt A u) a) :=
  DiscreteTheory.Motion.classification

public theorem problem_exact_test :
    open scoped Classical in
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] (_binary : ∀ x : G, x + x = 0) (A : G → ℤ)
      (r t : ℕ) (_pos : 0 < t) (_sep : ∀ u : G, u ≠ 0 → t ≤ (disc A r u).card),
    (∀ u, tight A r t u → Fintype.card (spanAt A u) = t) ↔
    (∀ π : G → G, Preserves A π ∧ (moved π).card = t ↔
      ∃ u a, tight A r t u ∧ π = flip u (onBlock (spanAt A u) a)) :=
  DiscreteTheory.Motion.exact_test

public theorem problem_linear_on_pairs :
    ∀ {G C : Type*} [AddCommGroup G] (_finiteG : Fintype G) (_binary : ∀ x : G, x + x = 0)
      (A : G → C) {u : G} (_nonzero : u ≠ 0) (f : G → Bool)
      (_good : Preserves A (flip u f)) (_pointed : flip u f 0 = 0) (x y : G),
    ∃ L : G → G, Preserves A L ∧ (∀ v w, L (v + w) = L v + L w) ∧
      L x = flip u f x ∧ L y = flip u f y :=
  DiscreteTheory.Motion.linear_on_pairs

public theorem problem_independent_test :
    open scoped Classical in
    ∀ {G C : Type*} [AddCommGroup G] (_binary : ∀ x : G, x + x = 0) [Fintype G] (A : G → C)
      {u : G} (_nonzero : u ≠ 0) (f : G → Bool) (_good : Preserves A (flip u f))
      (_pointed : flip u f 0 = 0),
    obstruction A (flip u f) ↔ 2 < Fintype.card (spanAt A u) ∧
      ¬ (∀ x y, flip u f (x + y) = flip u f x + flip u f y) :=
  DiscreteTheory.Motion.independent_test

public theorem problem_cutoff :
    open scoped Classical in
    ∀ {G C : Type*} [AddCommGroup G] [Fintype G] (_binary : ∀ x : G, x + x = 0) (A : G → C)
      {u : G} (_nonzero : u ≠ 0),
    let π := flip u (outside (spanAt A u))
    Preserves A π ∧ π 0 = 0 ∧
      (obstruction A π ↔ 2 < Fintype.card (spanAt A u) ∧
        2 * Fintype.card (spanAt A u) < Fintype.card G) :=
  DiscreteTheory.Motion.cutoff
