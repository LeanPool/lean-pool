/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Calculation
public import LeanPool.FactorComparisons.Combine
public import LeanPool.FactorComparisons.Edges5
public import LeanPool.FactorComparisons.Edges6
public import LeanPool.FactorComparisons.Edges7
public import LeanPool.FactorComparisons.Edges8
public import LeanPool.FactorComparisons.Edges9

/-!
# One transfer system for all bases at least five

Unbounded bases reduce to the ninth. The common positive-length transfer for bases five through
nine still has separate edge certificates.
-/

public section

namespace MarkerExact
open Data Bitmap

theorem stable_route {k : ℕ} (hk : 9 ≤ k) (v : Node) (ws : List Node) :
    route k v ws ↔ route 9 v ws := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih => rw [route, route, edge_iff_large hk le_rfl, ih]

theorem stable_cost {k : ℕ} (hk : 9 ≤ k) (qs : List ℕ) (U : Block) :
    cost k qs U = cost 9 qs U := by
  have h : language k qs U = language 9 qs U := by
    ext ys
    simp only [language, Set.mem_ofPred_eq, stable_route hk]
  rw [cost, h, cost]

theorem medium {k : ℕ} (hk : 5 ≤ k) (hm : k ≤ 9) : Correct k edges5 := by
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact edges_ok_5
  · exact edges_ok_6
  · exact edges_ok_7
  · exact edges_ok_8
  · exact edges_ok_9

theorem common_eval {k s : ℕ} (hk : 5 ≤ k) (hs : 2 ≤ s)
    {V : List Block} (h : RowsOK edges5 V Base5.rows)
    (e : TailsOK edges5 4 V Base5.beta) (head : V[0]?.getD [] = [initial]) :
    cost k (widths k s) [initial] = positive Base5.rows Base5.beta s := by
  rcases le_total k 9 with t|t
  · exact evaluate (medium hk t) h (by rwa [min_eq_right (by omega : 4 ≤ k)])
      head (by omega) hs
  have w : widths k s = widths 9 s := by
    rw [widths_eq (by omega) hs, widths_eq (by decide : 2 ≤ 9) hs,
        min_eq_right (by omega : 4 ≤ k)]
    rfl
  rw [w, stable_cost t]
  exact evaluate edges_ok_9 h e head (by decide) hs

end MarkerExact
