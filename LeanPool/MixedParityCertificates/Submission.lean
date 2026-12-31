/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates
meta import LeanPoolLinters.Challenge

/-! # Sharp simple-path parity certificates under mixed vertex and edge failures -/

open ParityQuota

challenge_pair

public theorem uniformCapped :
    ∀ (r f μ k : Nat),
      (∀ (V E : Type) (src dst : E → V), ParityRaw.Order V r → ParityRaw.FiniteEdges E →
        ParityRaw.Cap src dst μ → ParityRaw.Fits src dst f k) ↔ ParitySharp.value r f μ ≤ k :=
  ParityRaw.uniform_iff

public theorem uniformUncapped :
    ∀ (r f k : Nat),
      (∀ (V E : Type) (src dst : E → V), ParityRaw.Order V r → ParityRaw.FiniteEdges E →
        ParityRaw.Fits src dst f k) ↔ ParityLayerBound.optimum r (f+2) (fun i => f+3-i) ≤ k :=
  ParityRaw.uncapped_iff

public theorem packetCriterion :
    ∀ {V E : Type} {num : V → Nat} {src dst : E → V}
      {r d f : Nat} {es out : List E}
      (_A : Expansion num src dst r d 1) (_outside : d < r) (_legal : d ≤ f+2)
      (_unique : es.Nodup) (_full : ∀ e, e ∈ es) (_nd : out.Nodup),
      ParityRaw.Good src dst f out ↔
      ∀ a b, Pair r d a b →
        min (kept num src dst es a b).length (f+3-d) ≤
          (kept num src dst out a b).length :=
  ParityExactSplit.good_iff_packets

public theorem countCriterion :
    ∀ {V E : Type} {num : V → Nat} {src dst : E → V}
      {r d w f : Nat} {out : List E}
      (_A : Expansion num src dst r d w) (_outside : d < r) (_legal : d ≤ f+2),
      ParityRaw.Good src dst f out ↔ ParityReserve.CountBound src dst out (f+3-d) :=
  ParityExactSplit.good_iff_counts

public theorem splitBudget :
    ∀ {V E : Type} {num : V → Nat} {src dst : E → V}
      {r d f k : Nat} {es : List E}
      (_A : Expansion num src dst r d 1) (_outside : d < r) (_legal : d ≤ f+2)
      (_unique : es.Nodup) (_full : ∀ e, e ∈ es),
      ParityRaw.Fits src dst f k ↔ ParitySplitMinimum.value num src dst es r d f ≤ k :=
  ParitySplitMinimum.fits_iff

public theorem irredundantMinimum :
    ∀ {V E : Type} {num : V → Nat} {src dst : E → V}
      {r d f : Nat} {es out : List E}
      (_A : Expansion num src dst r d 1) (_outside : d < r) (_legal : d ≤ f+2)
      (_unique : es.Nodup) (_full : ∀ e, e ∈ es),
      Minimum src dst f out ↔ ParityRaw.Good src dst f out ∧
      ∀ ys : List E, ys.Sublist out → ParityRaw.Good src dst f ys → ys = out :=
  ParitySplitMinimum.minimum_iff_irredundant

public theorem unorderedMinimumCount :
    ∀ {E V : Type} {num : V → Nat} {src dst : E → V}
      {r d f : Nat} {es : List E}
      (_A : Expansion num src dst r d 1) (_outside : d < r) (_legal : d ≤ f+2)
      (_nd : es.Nodup) (_full : ∀ e, e ∈ es),
      ∃ sets : List (E → Prop), sets.Nodup ∧
        sets.length = ParityProduct.Split.count num src dst es r d f ∧
        ∀ P, P ∈ sets ↔ ∃ ys, Minimum src dst f ys ∧ ∀ e, P e ↔ e ∈ ys :=
  ParityProduct.Split.unordered_count
