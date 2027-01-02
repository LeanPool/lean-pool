/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Padded
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Statement of the coupling extension theorem -/

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

/-- The coupling theorem as a class: standard triangle tensor walls on a separated sheet admit the
stated extension. -/
public class Coupling : Prop where
  extension (T : Tower) [T.Laws] [T.CouplingInput]
      {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor]
      [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      {Y : TensorWalls C} {pool : Set ℕ} {D₀}
      (hsep : Sep.CatSep D₀ C)
      (hstd : Y.IsStd pool false)
      (htri : Y.Triangle pool)
      {z p : Finset ℕ} {c : Color}
      (hz : ↑z ⊆ pool) (hp : ↑p ⊆ pool)
      (hd : Disjoint z p) (hb : 2 ≤ z.card)
      (hc : ∀ i ∈ z, color i = c)
      (hinf : {i ∈ pool | color i = c}.Infinite) :
      ∃ U : Ultrafilter ℕ, FreeUl U ∧
        ∃ W : Padded T (UP U (fun _ => C)), W.IsExtension z p (Y.map (UP.diag U C))

end OAI.NumberTheory.BSD.RADCOM.C05
