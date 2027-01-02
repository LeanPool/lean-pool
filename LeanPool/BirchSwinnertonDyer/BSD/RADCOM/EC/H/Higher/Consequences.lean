/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Products
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Higher
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Proof

/-! # Consequences of `Cohigher` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG
open CategoryTheory Space

variable {A : Type} [CommRing A]

instance Space.Projective.prod (X Y : Space A) [h : X.Projective] [k : Y.Projective] :
    (X.prod Y).Projective := by
  obtain ⟨L,hl⟩ := h.exists_polar
  obtain ⟨M,hm⟩ := k.exists_polar
  exact (Cohigher.polarized_external hl hm).projective

instance Space.Projective.pi {ι : Type} [Finite ι]
    (F : ι → Space A) [h : ∀ i, (F i).Projective] :
    (Space.pi F).Projective := by
  cases nonempty_fintype ι
  choose L hl using fun i => (h i).exists_polar
  exact (Cohigher.polarized_pi L hl).projective

end OAI.NumberTheory.BSD.RADCOM.AG
