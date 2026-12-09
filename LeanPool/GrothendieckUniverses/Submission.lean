/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GrothendieckUniverses.Classification
public import LeanPool.GrothendieckUniverses.Order
public import LeanPool.GrothendieckUniverses.VonNeumann
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isGrothendieckUniverse_vonNeumann.{u} :
    ∀ {κ : Cardinal.{u}},
      κ.IsInaccessible →
        LeanPool.GrothendieckUniverses.IsGrothendieckUniverse.{u} (ZFSet.vonNeumann κ.ord) :=
  _root_.LeanPool.GrothendieckUniverses.isGrothendieckUniverse_vonNeumann

public theorem problem_isGrothendieckUniverse_vonNeumann_omega0.{u} :
    LeanPool.GrothendieckUniverses.IsGrothendieckUniverse.{u} (ZFSet.vonNeumann Ordinal.omega0) :=
  _root_.LeanPool.GrothendieckUniverses.isGrothendieckUniverse_vonNeumann_omega0

public theorem problem_isGrothendieckUniverse_iff.{u} :
    ∀ {U : ZFSet.{u}},
      LeanPool.GrothendieckUniverses.IsGrothendieckUniverse U ↔
        U = ZFSet.vonNeumann Ordinal.omega0 ∨
          ∃ (κ : Cardinal.{u}), κ.IsInaccessible ∧ U = ZFSet.vonNeumann κ.ord :=
  _root_.LeanPool.GrothendieckUniverses.isGrothendieckUniverse_iff

public theorem problem_isInaccessible_card.{u} :
    ∀ {U : ZFSet.{u}},
      LeanPool.GrothendieckUniverses.IsGrothendieckUniverse U →
        (Cardinal.IsInaccessible.{u} U.card ↔ ZFSet.omega ∈ U) :=
  _root_.LeanPool.GrothendieckUniverses.IsGrothendieckUniverse.isInaccessible_card

public theorem problem_eq_vonNeumann_card.{u} :
    ∀ {U : ZFSet.{u}},
      LeanPool.GrothendieckUniverses.IsGrothendieckUniverse U → U = ZFSet.vonNeumann U.card.ord :=
  _root_.LeanPool.GrothendieckUniverses.IsGrothendieckUniverse.eq_vonNeumann_card

public theorem problem_mem_or_eq_or_mem.{u} :
    ∀ {U V : ZFSet.{u}},
      LeanPool.GrothendieckUniverses.IsGrothendieckUniverse U →
        LeanPool.GrothendieckUniverses.IsGrothendieckUniverse V → U ∈ V ∨ U = V ∨ V ∈ U :=
  _root_.LeanPool.GrothendieckUniverses.IsGrothendieckUniverse.mem_or_eq_or_mem

public theorem problem_exists_least_isGrothendieckUniverse.{u} :
    ∀ {x : ZFSet.{u}},
      (∃ (U : ZFSet.{u}), LeanPool.GrothendieckUniverses.IsGrothendieckUniverse U ∧ x ∈ U) →
        ∃ (U : ZFSet.{u}),
          LeanPool.GrothendieckUniverses.IsGrothendieckUniverse U ∧
            x ∈ U ∧
              ∀ (V : ZFSet.{u}),
                LeanPool.GrothendieckUniverses.IsGrothendieckUniverse V → x ∈ V → U ⊆ V :=
  _root_.LeanPool.GrothendieckUniverses.exists_least_isGrothendieckUniverse

public theorem problem_forall_exists_isGrothendieckUniverse_iff.{u} :
    (∀ (x : ZFSet.{u}),
        ∃ (U : ZFSet.{u}), LeanPool.GrothendieckUniverses.IsGrothendieckUniverse U ∧ x ∈ U) ↔
      ∀ (c : Cardinal.{u}), ∃ (κ : Cardinal.{u}), κ.IsInaccessible ∧ c < κ :=
  _root_.LeanPool.GrothendieckUniverses.forall_exists_isGrothendieckUniverse_iff
