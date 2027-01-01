/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import LeanPool.Shannon1949.Entropy
public import LeanPool.Shannon1949.Model
public import LeanPool.Shannon1949.Pure
public import LeanPool.Shannon1949.Product
public import LeanPool.Shannon1949.Equivocation
public import LeanPool.Shannon1949.Secrecy
public import LeanPool.Shannon1949.PureEquivocation

/-!
# Shannon's Communication Theory of Secrecy Systems

Source: doi:10.1002/j.1538-7305.1949.tb00928.x
Authors: Rodrigo Nogueira
Status: verified
Main declarations: `Shannon1949.SecrecySystem.theorem1`, `Shannon1949.SecrecySystem.theorem2`,
  `Shannon1949.theorem2_counterexample`, `Shannon1949.SecrecySystem.theorem6`
Tags: information-theory, cryptography, probability
MSC: 94A60, 68P25
-/
