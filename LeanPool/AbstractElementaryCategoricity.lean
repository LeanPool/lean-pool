/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/

module

public import LeanPool.AbstractElementaryCategoricity.Section1.Results

/-!
# Eventual categoricity for abstract elementary classes

Source: url:https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Eventual-Categoricity-for-Abstract-Elementary-Classes-September-24-2026/paper.pdf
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

The mathematical source is the manuscript by OpenAI, Theorems 1.2 and 1.3. This port adapts
[Lars Warren Ericson's Apache-2.0 Lean formalization](https://github.com/catskillsresearch/aec/tree/08d67128459d707043be5746c969c61cee90a3e9).
The [formalization report](https://doi.org/10.5281/zenodo.25311689) describes the upstream Lean work.
-/
