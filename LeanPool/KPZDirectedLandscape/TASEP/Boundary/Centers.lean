/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

/-! The descending enumeration of the particle labels in a finite interval. -/

public section

namespace KPZDirectedLandscape.TASEP

theorem boundary_centers_sort_eq_ofFn {N : ℕ} (n j : Fin N) :
    (Finset.Ioc j n).sort (· ≥ ·) =
      List.ofFn (fun l : Fin (n.val - j.val) => (⟨n.val - l.val, by omega⟩ : Fin N)) := by
  let label (l : Fin (n.val - j.val)) : Fin N := ⟨n.val - l.val, by omega⟩
  change (Finset.Ioc j n).sort (· ≥ ·) = List.ofFn label
  have hdesc : (List.ofFn label).Pairwise (· > ·) := by
    rw [List.pairwise_ofFn]
    intro a b hab
    change a.val < b.val at hab
    change n.val - b.val < n.val - a.val
    omega
  have hperm : List.Perm ((Finset.Ioc j n).sort (· ≥ ·)) (List.ofFn label) := by
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hdesc.nodup).2
    intro a
    rw [Finset.mem_sort, Finset.mem_Ioc, List.mem_ofFn]
    constructor
    · rintro ⟨hja, han⟩
      change j.val < a.val at hja
      change a.val ≤ n.val at han
      refine ⟨⟨n.val - a.val, by omega⟩, Fin.ext ?_⟩
      change n.val - (n.val - a.val) = a.val
      omega
    · rintro ⟨l, rfl⟩
      change j.val < n.val - l.val ∧ n.val - l.val ≤ n.val
      omega
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) (hdesc.imp fun h => h.le)

end KPZDirectedLandscape.TASEP
