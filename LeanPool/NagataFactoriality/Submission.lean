/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NagataFactoriality.NagataFactoriality.Nagata.Theorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_nagata_theorem.{u_1} :
    ∀ {R : Type u_1} [CommRing R] [IsDomain R] [IsNoetherianRing R]
      (S : Submonoid R) (_hS : NagataFactoriality.PrimeGenerated S),
      UniqueFactorizationMonoid.{u_1} (NagataFactoriality.Localization S) →
        UniqueFactorizationMonoid R :=
  _root_.NagataFactoriality.nagata_theorem
