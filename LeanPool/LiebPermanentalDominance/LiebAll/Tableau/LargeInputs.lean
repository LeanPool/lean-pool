/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentData

/-! # Rational shape inputs for orders 529 to 960 -/

public section

namespace Lieb.Tableau.Machine

/-- Rational tableau moment bounds used by signed-character check 101 for orders 529 through 575. -/
@[expose] def input101 : Data :=
  ⟨529, 575, (575000000, 292350389), (160552, 314721),
    (88000000000, 111618815599), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 102 for orders 576 through 675. -/
@[expose] def input102 : Data :=
  ⟨576, 675, (5200000000, 2596150997), (244720, 452929),
    (11660000000, 14258402589), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 103 for orders 676 through 728. -/
@[expose] def input103 : Data :=
  ⟨676, 728, (5400000000, 2649528259), (288847, 528529),
    (49725000000, 59370405067), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 104 for orders 729 through 850. -/
@[expose] def input104 : Data :=
  ⟨729, 850, (5700000000, 2716615541), (97221, 169744),
    (26845000000, 30867665923), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 105 for orders 851 through 960. -/
@[expose] def input105 : Data :=
  ⟨851, 960, (1300000000, 604317797), (271475, 456968),
    (39200000000, 44457383027), (0, 1)⟩

/-- Selects the input index for the large finite order band containing n. -/
@[expose] def selectLarge (n : ℕ) : ℕ :=
  if n ≤ 575 then 101 else if n ≤ 675 then 102 else if n ≤ 728 then 103 else
  if n ≤ 850 then 104 else 105

/-- Looks up one of the five large-order moment tables by index. -/
@[expose] def dataLarge (i : ℕ) : Data :=
  if i = 101 then input101 else if i = 102 then input102 else if i = 103 then input103 else
  if i = 104 then input104 else input105

end Lieb.Tableau.Machine
