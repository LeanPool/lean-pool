/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches
meta import LeanPoolLinters.Challenge

/-! # Switch distances and the first disconnected layer in integer boxes -/

challenge_pair

open DegreeBox

public theorem finiteBoxIsometry :
    ∀ {n : Nat} (L : Graph n) (c : Caps n) (_hL : Clean L),
      (Connected (InBox L c) ↔ Isometric (InBox L c)) ∧
      (Isometric (InBox L c) ↔ Criteria c) ∧
      (Criteria c ↔ Criteria (fun e => min (c e) 2)) :=
  DegreeBox.finite_isometry

public theorem mixedBoxIsometry :
    ∀ {n : Nat} (L : Graph n) (C : Limits n) (_hL : Clean L),
      (Isometric (InMixed L C) ↔ MixedCriteria C) ∧
      (MixedCriteria C ↔ Criteria (fun e => min (cap C 2 e) 2)) :=
  DegreeBox.mixed_isometry

public theorem firstDisconnection :
    ∀ {n : Nat} (L : Graph n) (c : Caps n) (_hL : Clean L) (k : Nat),
      Disconnected L c k ↔ Obstruction c k :=
  DegreeBox.first_disconnection

public theorem layerConsequences :
    ∀ {n : Nat} (L : Graph n) (c : Caps n) (_hL : Clean L),
      ((∀ X Y, InBox L c X → InBox L c Y → Same X Y → Reach (InBox L c) X Y) ↔
        ¬ ∃ k, Obstruction c k) ∧
      (∀ k, Disconnected L c k → (∀ m, m < k → ¬ Disconnected L c m) →
        6 ≤ k ∧ k % 2 = 0) ∧
      (∀ k, Disconnected L (fun e => min (c e) 2) k ↔ Disconnected L c k) ∧
      (∀ d : Caps n, (∀ e : Edge n, e.1.val < e.2.val →
        c e ≤ d e ∧ (0 < c e ↔ 0 < d e)) →
        ∀ k, Disconnected L c k → Disconnected L d k) :=
  DegreeBox.layer_consequences

public theorem figureOneBackgrounds :
    DegreeBox.Figure.pairInBox DegreeBox.Figure.printed ∧
    (∃ P Q, Fits DegreeBox.Figure.box P ∧ Fits DegreeBox.Figure.box Q ∧
      Switch (DegreeBox.Figure.printed ++ DegreeBox.Figure.first) P ∧
      Switch P Q ∧ Switch Q (DegreeBox.Figure.printed ++ DegreeBox.Figure.second)) ∧
    Reach (Fits DegreeBox.Figure.box)
      (DegreeBox.Figure.printed ++ DegreeBox.Figure.first)
      (DegreeBox.Figure.printed ++ DegreeBox.Figure.second) ∧
    DegreeBox.Figure.pairInBox DegreeBox.Figure.saturated ∧
    ¬ Reach (Fits DegreeBox.Figure.box)
      (DegreeBox.Figure.saturated ++ DegreeBox.Figure.first)
      (DegreeBox.Figure.saturated ++ DegreeBox.Figure.second) :=
  DegreeBox.Figure.figure_one
