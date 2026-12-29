/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/
module

public import LeanPool.CrossingInequalities.Bounds
meta import LeanPoolLinters.Challenge

/-! # Four-planar graphs and the crossing lemma -/

challenge_pair

open PaperLib.SimpleGraph


/-- Ackerman's edge bound. If a simple graph on at least four vertices admits
a drawing with at most four crossings on each edge, then $m ≤ 6n-12$. -/
public theorem ackerman_fourPlanar_ncard_edgeSet_le :
    ∀ {V : Type*} [Finite V] {G : SimpleGraph V},
      G.IsKPlanar 4 → 4 ≤ Nat.card V →
      G.edgeSet.ncard + 12 ≤ 6 * Nat.card V :=
  PaperLib.SimpleGraph.IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le

/-- The linear inequality of Pach, Radoičić, Tardos and Tóth. For $n ≥ 3$,
the crossing number is at least $4m-\frac{103}{6}(n-2)$. -/
public theorem pach_radoicic_tardos_toth_linear_crossing_le :
    ∀ {V : Type*} [Finite V] (G : SimpleGraph V), 3 ≤ Nat.card V →
      24 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 103 * (Nat.card V - 2) :=
  PaperLib.SimpleGraph.pach_radoicic_tardos_toth_linear_crossing_le

/-- Ackerman's linear bound for $n ≥ 4$, in integral form. The crossing number
is at least $5m-\frac{139}{6}(n-2)$. -/
public theorem ackerman_linear_topologicalCrossingNumber_le_of_four_le :
    ∀ {V : Type*} [Finite V] (G : SimpleGraph V), 4 ≤ Nat.card V →
      30 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 139 * (Nat.card V - 2) :=
  PaperLib.SimpleGraph.ackerman_linear_topologicalCrossingNumber_le_of_four_le

/-- The weaker estimate $5m-\frac{139}{6}n ≤ \mathrm{cr}(G)$ holds for every
finite simple graph, including the empty graph. -/
public theorem ackerman_linear_topologicalCrossingNumber_ge :
    ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      5 * (G.edgeSet.ncard : ℝ) - (139 / 6 : ℝ) * (Nat.card V : ℝ) ≤
      (G.topologicalCrossingNumber : ℝ) :=
  PaperLib.SimpleGraph.ackerman_linear_topologicalCrossingNumber_ge

/-- For $n > 0$ and $m ≥ 6.95n$, sampling gives the lower bound
$\frac{2000}{57963}m^3/n^2$ before rounding the coefficient. -/
public theorem ackerman_sharp_div_le_topologicalCrossingNumber :
    ∀ {V : Type*} [Finite V] (G : SimpleGraph V), 0 < Nat.card V →
      (695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
      (2000 / 57963 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) :=
  PaperLib.SimpleGraph.ackerman_sharp_div_le_topologicalCrossingNumber

/-- Ackerman's crossing lemma. For $n > 0$ and $m ≥ 6.95n$, the crossing
number is at least $m^3/(29n^2)$. -/
public theorem ackerman_div_le_topologicalCrossingNumber :
    ∀ {V : Type*} [Finite V] (G : SimpleGraph V), 0 < Nat.card V →
      (695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
      (1 / 29 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) :=
  PaperLib.SimpleGraph.ackerman_div_le_topologicalCrossingNumber
