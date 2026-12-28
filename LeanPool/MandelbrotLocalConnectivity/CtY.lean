/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CsN
public import LeanPool.MandelbrotLocalConnectivity.CtX
public import LeanPool.MandelbrotLocalConnectivity.CtE

/-!
# The count: few leaves of the canonical foliation have an incomplete lift

The last step of the count for towers `f_{n-1} ∘ ⋯ ∘ f_0` of different maps.
* **`coverGoal`**: `Ct.Cover` exists for all instances `EscData.base` that come from towers, with
  the bound `Tb N T₀`, which depends on `N` only: `T₀` is the universal function of `countFor`.
* **`countGoal`**: `CountGoal Ce` for every `Ce`; **`countGoal_53`**: the form that `MLC/WdH.lean`
  uses.
-/

public section

open Set Filter Topology Function MeasureTheory Metric
open scoped ENNReal

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw MLC.SCov

/--
**The Galois covers exist**, with a bound for the numbers of classes that depends on `N` only.
-/
theorem coverGoal {T₀ : ℕ → ℕ → ℕ → ℕ} (hT : CountFor T₀) (N : ℕ) : CoverGoal N (Tb N T₀) :=
  by
  intro F x p _ K n R h lw P Ce D E φ Γ hn t₀ η t Z T H Tu hN hV hF w Wout hw h1 hv hRU
  obtain ⟨o, -⟩ := R.dk_surj (R.prim hn 0)
  obtain ⟨pos, hmp, hpos⟩ := exists_liftsS o Z
  exact
    ⟨coverOf o T H hRU hV Z Tu hN hF hw h1 hv hmp hpos hT
        (fun hℓ _ hj => long_hits T H hRU hV hF hpos Tu hN hw h1 hv hℓ hj)
        (utest T H hV hF hmp hpos Tu) (coord_measurable T H hRU hV hmp hpos)
        (fun _ _ => meas_label T H hRU hV hF hmp hpos Tu hN hw h1 hv rectFact)
        (fun _ _ _ => meas_term T H hRU hV hF hmp hpos Tu hN hw h1 hv)⟩

/--
**The mass of the leaves with an incomplete lift is at most `δ p K`** for `p`, `K` large, for the
lifts to the level `T p`.
-/
theorem countGoal (Ce : ℝ) : CountGoal Ce :=
  countGoal_of (fun N => countFor.elim fun _ hT => ⟨_, coverGoal hT N⟩) Ce

theorem countGoal_53 : CountGoal 53 := countGoal 53

end MLC.Ct
