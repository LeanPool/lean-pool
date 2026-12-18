/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import LeanPool.CompleteMultipartiteListPacking.Defs
public import LeanPool.CompleteMultipartiteListPacking.MultipartitePacking
public import LeanPool.CompleteMultipartiteListPacking.MultipartiteChoosability

/-! # Complete multipartite graphs separating list packing from list coloring -/

@[expose] public section

namespace CambieBatenburgDaviesKang230301246

/-! ### Explicit Vertex Indexing on `Fin (2 * m + 3 * d)` and Resolution of Problem 24 -/

/-- Explicit bijection between `GmdVert m d = (Fin m × Fin 2) ⊕ (Fin d × Fin 3)` and
`Fin (2 * m + 3 * d)`, placing the `m` size-`2` parts at `{2i, 2i + 1}` and the `d` size-`3` parts
at `{2m + 3j, 2m + 3j + 1, 2m + 3j + 2}`. The numbering is from the upstream Lean
declaration `gmdEquivFin` linked in `formalization.yaml`. -/
def gmdEquivFin (m d : ℕ) : GmdVert m d ≃ Fin (2 * m + 3 * d) where
  toFun
    | .inl (i, b) => ⟨2 * i.val + b.val, by omega⟩
    | .inr (j, b) => ⟨2 * m + 3 * j.val + b.val, by omega⟩
  invFun v :=
    if hv : v.val < 2 * m then
      .inl (⟨v.val / 2, by omega⟩, ⟨v.val % 2, by omega⟩)
    else
      .inr (⟨(v.val - 2 * m) / 3, by omega⟩, ⟨(v.val - 2 * m) % 3, by omega⟩)
  left_inv := by
    rintro (⟨i, b⟩ | ⟨j, b⟩)
    · dsimp only
      have hlt : 2 * i.val + b.val < 2 * m := by omega
      simp only [hlt, ↓reduceDIte]
      congr 1
      ext <;> dsimp only <;> omega
    · dsimp only
      have hlt : ¬ (2 * m + 3 * j.val + b.val < 2 * m) := by omega
      simp only [hlt, ↓reduceDIte]
      congr 1
      ext <;> dsimp only <;> omega
  right_inv := by
    intro v
    dsimp only
    split_ifs with hv <;> ext <;> dsimp only <;> omega

/-- Complete `(m + d)`-partite graph `G_{m, d} = K_{2*m, 3*d}` on `Fin (2 * m + 3 * d)`. -/
def gmdFinGraph (m d : ℕ) : SimpleGraph (Fin (2 * m + 3 * d)) :=
  completeMultipartite (fun v ↦ gmdPart ((gmdEquivFin m d).symm v))

theorem gmdFinGraph_isChoosable (m d : ℕ) (hm : 1 ≤ m) (h10 : 10 * d ≤ m + 16) :
    IsChoosable (gmdFinGraph m d) (m + d) :=
  isChoosable_transport_equiv gmdPart (gmdEquivFin m d) (isChoosable_gmd m d hm h10)

theorem gmdFinGraph_not_isListPackable (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ¬ IsListPackable (gmdFinGraph m d) (m + (4 * d + 2) / 3 - 1) :=
  not_isListPackable_transport_equiv gmdPart (gmdEquivFin m d) (not_isListPackable_gmd m d hm hd)

/-- General separation theorem on `G_{m, d}`: for every `d ≥ 4` and `m ≥ 10d - 16`,
`χ_ℓ(G_{m, d}) + 1 < χ^⋆_ℓ(G_{m, d})`. -/
theorem gmdFinGraph_gap_ge_two (m d : ℕ) (hd : 4 ≤ d) (h10 : 10 * d ≤ m + 16) :
    listChromaticNumber (gmdFinGraph m d) + 1 < listPackingNumber (gmdFinGraph m d) := by
  have hm : 1 ≤ m := by omega
  have hn : 1 ≤ 2 * m + 3 * d := by omega
  have hk : 1 ≤ m + d := by omega
  have hkr : (m + d) + 1 ≤ m + (4 * d + 2) / 3 - 1 := by omega
  exact gap_of_choosable_and_not_packable hn hk hkr
    (gmdFinGraph_isChoosable m d hm h10)
    (gmdFinGraph_not_isListPackable m d hm (by omega))

/-- The graph `G_{25, 4}` on 62 vertices satisfies `χ_ℓ ≤ 29` and `χ^⋆_ℓ ≥ 31`,
resolving Problem 24. This witness appears in the initial release note and the upstream
Lean declaration `existsListPackingGapTwo_true`, both linked in `formalization.yaml`. -/
theorem existsListPackingGapTwo_true : ExistsListPackingGapTwo := by
  refine ⟨2 * 25 + 3 * 4, by omega, gmdFinGraph 25 4, ?_⟩
  exact gmdFinGraph_gap_ge_two 25 4 (by omega) (by omega)

/-- The affirmative answer to Problem 24. -/
def answer : Bool := true

theorem main_target :
    if answer then ExistsListPackingGapTwo else ¬ ExistsListPackingGapTwo := by
  simp only [answer, ↓reduceIte]
  exact existsListPackingGapTwo_true

end CambieBatenburgDaviesKang230301246
