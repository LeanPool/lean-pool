/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.Objective
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Map

/-!
# Strong morphisms preserve pressure and pin cost
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong
open Sheet

variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Strong V)
  {A : W.C.Ob} {X : W.G.Cut}

/-- Pressure preservation at arbitrary index type. -/
theorem P (hA : W.Bundle A)
    {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}
    (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) (t : ℝ) :
    (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t := by
  let e := (Fintype.equivFin ι).symm
  rw [← Deg.P_reindex_equiv _ (p.map F.g.cut) t e, ← Deg.P_reindex_equiv _ p t e]
  exact F.P_fin hA (p.reindex e) t (hp.reindex _) (fun i => hle _)

theorem pinCost (hA : W.Bundle A) (hx : X ≤ (W.η.ob A).full)
    {t s : ℝ} (h : 0 ≤ t + s) :
    (V.D (F.c.ob A)).pinCost (F.g.cut X) t s = (W.D A).pinCost X t s := by
  have : F.g.ClosedSub := ⟨fun _ _ ↦ Map.Total.all _⟩
  have : F.g.LengthPreserving := .of_rk fun _ _ ↦ F.rk _
  rw [Deg.pinCost, Deg.pinCost, F.g.len_cut (Map.Total.all _) hx,
    ← F.P hA (p := .single (t + s) X) (fun _ => h) (fun _ => hx)]
  rfl

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
