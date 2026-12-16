/-
Copyright (c) 2026 buncho fais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: buncho fais
-/

module

public import LeanPool.BicyclicCores.Endpoints

/-!
# Bicyclic cores and the three obstructions to pseudoforests

Source: arxiv:2005.04526
Authors: buncho fais
Status: verified
Main declarations: `BicyclicCores.containsBicycle_of_excess`,
  `BicyclicCores.allSubgraphsSparse_iff`, `BicyclicCores.not_containsBicycle_iff_endpoints`
Tags: graph-theory, pseudoforests, bicyclic-graphs, cycles
MSC: 05C38, 05C75
-/

/-!
## Mathematical overview

For a simple graph, the edge bound on every finite subgraph is equivalent
to the absence of three types of subgraphs. A figure eight consists of two
cycles with just one common vertex. A dumbbell joins two vertex-disjoint
cycles by a path. A theta consists of three edge-disjoint paths between two
vertices, with no common internal vertices.

Starting from a subgraph with excess edges, retain a spanning tree and two
other edges of one component, then prune leaves. In the connected core,
the sum of the degrees above two is two. A single vertex of degree four
leads to a figure eight. Two vertices of degree three lead to a theta or
a dumbbell. The walks in the resulting decomposition cover every vertex
and edge of the core.

An application of Hall's theorem assigns a different incident vertex to every
edge precisely when the graph avoids all three shapes. The family of endpoint
sets may be infinite. To check Hall's condition on a finite collection of edges,
apply the bound to the subgraph induced by their endpoints.

D. Funk, D. Mayhew and M. Newman, *Defining bicircular matroids in monadic
logic* (arXiv:2005.04526v2, §1, p. 1, after Conjecture 1.1) recall the
classical three shapes of a bicycle. Their tight and loose handcuffs are the
figure eight and dumbbell here. We prove the finite-subgraph edge-count
criterion for simple graphs, allowing the ambient graph to be infinite.

## Provenance

The four core graph modules adapt the contributor's earlier work. This project
adds the finite-subgraph and endpoint equivalences. AI agents wrote most of the
Lean proofs.
-/
