/-
Copyright (c) 2026 Vasily Ilin, Brian Nugent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, Brian Nugent
-/
module

public import LeanPool.GrothendieckVanishing.CohomologyAPI
public import LeanPool.GrothendieckVanishing.ReducibleVanishing
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
import LeanPool.GrothendieckVanishing.ClosedImmersionCohomology
import LeanPool.GrothendieckVanishing.IrreducibleStep
import LeanPool.GrothendieckVanishing.TopologicalKrullDim
import Mathlib.Data.Rat.Floor

/-!
# Grothendieck's vanishing theorem

Grothendieck's vanishing theorem (Hartshorne III.2.7): for a Noetherian topological space `X`
of dimension `n` and any sheaf `F` of abelian groups on `X`, `Hⁱ(X, F) = 0` for all `i > n`.

## Main results

* `GrothendieckVanishing` — the headline theorem.
* `reducible_vanishing` — reduction to the irreducible case.
* `grothendieck_vanishing_of_irreducible` — the irreducible-case wrapper that performs the
  base-case split between `dim X = 0` and `dim X > 0`.

The reduction lives in `ReducibleVanishing.lean`. The dimension-zero case is proved here.
The positive-dimensional irreducible step lives in `IrreducibleStep.lean`.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Order Limits Opposite

private theorem irreducible_dim_zero_vanishing
    {X : TopCat.{u}} [IrreducibleSpace X]
    (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (n : ℕ) (hn : n > topologicalKrullDim X)
    (hdim : topologicalKrullDim X ≤ 0) :
    Subsingleton (Sheaf.H F n) := by
  have hFlasque : IsFlasqueSheaf F := fun {U V} i ↦ by
    rcases opens_eq_bot_or_top_of_irreducibleSpace_dim_zero hdim U with rfl | rfl
    · exact F.isTerminalOfEmpty.isZero.epi _
    · have hV := le_antisymm le_top (homOfLE le_top ≫ i |>.le); subst hV
      rw [Subsingleton.elim i (𝟙 ⊤), op_id, F.obj.map_id]; infer_instance
  have hn_ne : n ≠ 0 := fun h ↦ by
    subst h; exact absurd hn (not_lt.mpr topologicalKrullDim_nonneg)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  exact sheafH_subsingleton_of_flasque X F hFlasque m

/-! ## Main theorem -/

/-- **Grothendieck's vanishing theorem** (Hartshorne III, Theorem 2.7). -/
theorem GrothendieckVanishing (X : TopCat.{u}) [NoetherianSpace X]
    (n : ℕ) (h : n > topologicalKrullDim X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    Subsingleton (Sheaf.H F n) := by
  have hwf : WellFounded (fun (a b : WithBot ℕ∞) ↦ a < b) := inferInstance
  exact hwf.induction (C := fun d ↦
    ∀ (X : TopCat.{u}) [NoetherianSpace X]
      (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X),
      topologicalKrullDim X = d → n > d →
        Subsingleton (Sheaf.H F n))
    (topologicalKrullDim X) (fun d ih X _ n F hd hn ↦ by
      -- Reduce to irreducible X
      exact
        grothendieck_vanishing_of_irreducible X n (hd ▸ hn) F
          (fun Y _ _ m G hle hY ↦ by
            by_cases hposY : topologicalKrullDim Y > 0
            · exact irreducible_pos_vanishing (F := G.obj) G.property hposY m hY
                (by
                  intro Z _ m' G' hG' hlt hm'
                  exact ih (topologicalKrullDim Z) (lt_of_lt_of_le hlt (hd ▸ hle))
                    Z m' ⟨G', hG'⟩ rfl hm')
            · exact irreducible_dim_zero_vanishing G m hY (le_of_not_gt hposY)))
    X n F rfl h
