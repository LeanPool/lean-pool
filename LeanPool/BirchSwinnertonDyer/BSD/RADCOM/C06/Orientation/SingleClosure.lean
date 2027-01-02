/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Take a limit of single pens, preserving product ranks against a copy. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Sheet Filter Topology

/-- The property that a sequence of single pens on a face has a limit single pen preserving product
ranks with a copy on a disjoint face. -/
class SingleClosure : Prop where
  realize {T : Tower} [T.Laws] {C : Sheet}
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Compatible KB] [C.Biexact]
    [C.Length] [C.ProductLength] [C.Sat]
    (U : Ultrafilter ℕ)
    {e f : Face} (s : f.shape = e.shape) (d : Disjoint e.supp f.supp)
    {F : ℕ → Pen T C} (h : ∀ i, Single e (F i)) :
    ∃ A : Pen T C, Single e A ∧
      ∀ W : HMat ℕ, W.PD (e.supp ∪ f.supp) →
        Tendsto (fun i => (((F i).prod (place (F i) e f)).obj W).rk) U
                (𝓝 (((A.prod (place A e f)).obj W).rk))

end OAI.NumberTheory.BSD.RADCOM.Ori
