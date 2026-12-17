/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Cover

/-! # Response witnesses for the two frame caps -/

public section

namespace Lieb.Scalar.Data

open Lieb.Frame

@[expose] def low375 : Data :=
  ⟨⟨375,100,by decide⟩,⟨14,100,by decide⟩,⟨59,100,by decide⟩,
    ⟨55,100,by decide⟩,⟨10,100,by decide⟩,⟨17,1000,by decide⟩⟩

@[expose] def mid375 : Data :=
  ⟨⟨375,100,by decide⟩,⟨14,100,by decide⟩,⟨59,100,by decide⟩,
    ⟨60,100,by decide⟩,⟨12,100,by decide⟩,⟨25,1000,by decide⟩⟩

@[expose] def high375 : Data :=
  ⟨⟨375,100,by decide⟩,⟨14,100,by decide⟩,⟨59,100,by decide⟩,
    ⟨90,100,by decide⟩,⟨14,100,by decide⟩,⟨52,1000,by decide⟩⟩

@[expose] def low450 : Data :=
  ⟨⟨450,100,by decide⟩,⟨11,100,by decide⟩,⟨67,100,by decide⟩,
    ⟨55,100,by decide⟩,⟨10,100,by decide⟩,⟨17,1000,by decide⟩⟩

@[expose] def mid450 : Data :=
  ⟨⟨450,100,by decide⟩,⟨11,100,by decide⟩,⟨67,100,by decide⟩,
    ⟨60,100,by decide⟩,⟨12,100,by decide⟩,⟨25,1000,by decide⟩⟩

@[expose] def high450 : Data :=
  ⟨⟨450,100,by decide⟩,⟨11,100,by decide⟩,⟨67,100,by decide⟩,
    ⟨90,100,by decide⟩,⟨14,100,by decide⟩,⟨52,1000,by decide⟩⟩

end Lieb.Scalar.Data
