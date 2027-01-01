/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.LabelledPathThresholds
meta import LeanPoolLinters.Challenge

/-! # Fault thresholds for simple paths with prescribed values -/

challenge_pair

open LabelTransversal LabelAll

public theorem transversalFull.{u, v, w, z} :
    ∀ {V : Type u} {E : Type v} {A : Type w}
      {I : Type z}
      (D : Network V E A) (part : V → I)
      (_ontoParts : ∀ i : I, ∃ x : V, part x = i)
      (_two : ∃ i j : I, i ≠ j)
      (_tests : EveryTransversalFull D part),
      Full D (fun _ => True) (Crossing D part) :=
  LabelTransversal.full_after_deleting_internal_arcs

public theorem partitionsAfterFailures.{u, v, w, z} :
    ∀ {V : Type u} {E : Type v} {A : Type w}
      {I : Type z} {D : Network V E A} {vs : List V} {f : Nat}
      {U : V → Prop} {part : V → I}
      (_table : VertexTable vs) (_budget : f + 2 ≤ vs.length)
      (_tests : VertexTest D f) (_parts : AtLeastParts U part (vs.length - f)),
      Full D U (Crossing D part) :=
  LabelTransversal.full_on_partition

public theorem mixedFailureCost.{u, v, w, z} :
    ∀ {V : Type u} {E : Type v} {A : Type w}
      {J : Type z} {D : Network V E A} {key : E → J} {vs : List V}
      (_table : VertexTable vs) (_two : 2 ≤ vs.length)
      (_common : CommonEnds D key) (es : List E) (_cover : ∀ e : E, e ∈ es),
      ∃ vMin : Option Nat, ∃ mu : Nat,
        VertexMinimum D vMin ∧ LeastAt (DirectCount D key) mu ∧
        LeastAt (MixedLoss D key) (destructionCost vs.length vMin mu) ∧
        ∀ f : Nat, MixedIdentityTest D key f ↔ f < destructionCost vs.length vMin mu :=
  LabelAll.finite_threshold
