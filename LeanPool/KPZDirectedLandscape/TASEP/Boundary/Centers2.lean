/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Centers
import Mathlib.Data.List.OfFn

/-! Particle coordinates in the order visited by the backward recursion in MQR (2.14c). -/

public section

namespace KPZDirectedLandscape.TASEP

theorem boundary_particle_centers_eq_ofFn {N : ℕ} (y : Config N) (n j : Fin N) :
    ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) =
      List.ofFn (fun l : Fin (n.val - j.val) => y.val ⟨n.val - l.val, by omega⟩) := by
  rw [boundary_centers_sort_eq_ofFn, List.map_ofFn, Function.comp_def]

end KPZDirectedLandscape.TASEP
