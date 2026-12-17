/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Frozen.Dominance
public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.DominanceLargeOrder
public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.DominanceEventually
public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.DominanceBoundedDurfee
public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.DominanceSmallOrder

/-!
# Lieb’s permanental dominance for immanants

Source: url:https://github.com/tkunisky/lieb-permanental-dominance/tree/24bd5ac59a73b688feaaad632cd51681320f473c
Authors: Dmitriy Kunisky
Status: verified
Main declarations: `Lieb.normImmanant_le_permanent`, `Lieb.normImmanant_le_permanent_of_ge_10_132`,
  `Lieb.exists_normImmanant_le_permanent`, `Lieb.normImmanant_le_permanent_of_durfeeRank_le_seven`,
  `Lieb.normImmanant_le_permanent_of_le_63`
Tags: permanents, immanants, symmetric-group, young-tableaux
MSC: 15A15, 20C30, 05E10
-/
