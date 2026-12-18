/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/

module

public import LeanPool.AbstractElementaryCategoricity.Section1.Results

/-!
# Eventual categoricity for abstract elementary classes

Source: doi:10.5281/zenodo.25311689, url:https://github.com/catskillsresearch/aec/tree/08d67128459d707043be5746c969c61cee90a3e9
Authors: Lars Warren Ericson
Status: verified
Main declarations: `AEC.theorem_1_2`, `AEC.theorem_1_3`
Tags: abstract elementary classes, categoricity, model theory
MSC: 03C48, 03C35
-/

/-!
The uniform theorem gives a categoricity threshold depending only on a Löwenheim–Skolem
bound. The qualitative theorem transfers categoricity in unboundedly many cardinals to
categoricity on a tail. Both theorems are stated in an arbitrary Lean universe, shared by
the model carriers, cardinals, and chain ordinals.

This port adapts the Apache 2.0 formalization linked above. Comments citing the informal
preprint refer to the manuscript by OpenAI.
-/
