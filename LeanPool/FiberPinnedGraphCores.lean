/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.FiberPinnedGraphCores.Solution

/-!
# Fiber-pinned counterexamples to closure of graph cores under direct product

Source: url:https://github.com/linh-math-proofs/okrasa-rzazewski-product-cores/blob/a847b1e9dcbe3a70571a31174a8ac39929babb91/RESEARCH_NOTE.pdf
Authors: Linh V. H. Le
Status: verified
Main declarations: `OkrasaRzazewski1906.productCoreConjecture_false`,
  `OkrasaRzazewski1906.theorem_fiberPinned_counterexample`,
  `OkrasaRzazewski1906.corollary_grotzsch_counterexample`,
  `OkrasaRzazewski1906.indecomposable_of_core_deg_le_three`
Tags: graph-homomorphisms, graph-cores, direct-products, graph-coloring
MSC: 05C15, 05C60, 05C76
-/
