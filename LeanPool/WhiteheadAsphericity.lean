/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveAlong
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TowerEuler
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Whitehead
/-!
# Whitehead asphericity and local indicability

Source: arxiv:2612.22493, url:https://github.com/madoka-wizard/whitehead-conjecture/tree/16729266c77cd8480919bcfce69f2f8c32a479bd
Authors: Vasily Ionin
Status: verified
Main declarations: `WhiteheadDirect.nullhomotopic_of_subcomplex_of_contractible`,
  `WhiteheadDirect.corollaryB`, `WhiteheadDirect.whitehead`
Tags: CW complexes, asphericity, local indicability, equations over groups
MSC: 57K20, 57M05, 20F05, 55P20
-/

/-
Upstream attribution notices

The Kervaire modules and portions of the cyclic-tower development adapt material
from OpenAI Math, released under Apache 2.0. The source is
<https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1>.
The original files are in `lean/OAI/GroupTheory/Kervaire/`, including
`Model.lean` and `Reductions.lean`, in `lean/OAI/GroupTheory/FiniteType/`
(`DiskHEP.lean` and `RelativeChains.lean`), and in
`lean/OAI/AlgebraicTopology/CWComplex/` (`Collar.lean`, `Cover.lean` and
`CoverTopology.lean`). The corresponding `CyclicTowers` and `IdentitySystem`
source headers describe the adaptations.

`CyclicTowers.CyclicCover` adapts Kim Morrison's local sheet construction
from `TauCeti/AlgebraicTopology/UniversalCover/Covering.lean` at revision
`22551463964c5558f34eb05c0bf847b3daa36760` of Tau Ceti.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
The original material was released under Apache 2.0. The pointed-cover argument
uses the universal cover from Lean Pool’s pinned Tau Ceti dependency.
-/

@[expose] public section
