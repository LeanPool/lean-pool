/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Shannon1949
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem1 :
    ∀ {M K E : Type*} {T : Shannon1949.SecrecySystem M K E}, T.IsPure →
      ∃ G : Subgroup (Equiv.Perm M),
        (∀ g : Equiv.Perm M, g ∈ G ↔ ∃ a ∈ T.trans, ∃ b ∈ T.trans, ∀ m : M, a (g m) = b m) ∧
          (∀ a ∈ T.trans, ∀ b ∈ T.trans, ∃ g ∈ G, ∀ m : M, a (g m) = b m) ∧
          Nat.card G = T.trans.ncard :=
  Shannon1949.SecrecySystem.theorem1

public theorem problem_theorem2 :
    ∀ {M K K' : Type*} [Finite M] {T : Shannon1949.SecrecySystem M K' M}
      {R : Shannon1949.SecrecySystem M K M}, T.IsPure → R.IsPure →
      (T.comp R).law = (R.comp T).law →
      (T.comp R.inv).law = (R.inv.comp T).law → (T.comp R).IsPure :=
  Shannon1949.SecrecySystem.theorem2

public theorem problem_theorem2_counterexample :
    Shannon1949.Counterexample.cipher.IsPure ∧
      (Shannon1949.Counterexample.cipher.comp Shannon1949.Counterexample.cipher).law =
        (Shannon1949.Counterexample.cipher.comp Shannon1949.Counterexample.cipher).law ∧
      ¬ (Shannon1949.Counterexample.cipher.comp Shannon1949.Counterexample.cipher).IsPure :=
  Shannon1949.theorem2_counterexample

public theorem problem_theorem6 :
    ∀ {M K E : Type*} {T : Shannon1949.SecrecySystem M K E} [Finite K] [Finite M] [Finite E],
      T.Perfect ↔ ∀ q : PMF M, ∀ m : M, ∀ e : E,
        T.likelihood m e = Shannon1949.prob (T.space q) T.crypt e :=
  Shannon1949.SecrecySystem.theorem6
