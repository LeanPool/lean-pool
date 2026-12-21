/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalSuffix
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicTree
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteMelonJumpRank
import Mathlib.Tactic

/-! # Finite extremal common rank -/

@[expose] public section

namespace PathLaws.DL

private theorem incoming_before {N : ℕ} {l r w : Fin (N + 1)}
    {xy : TimeInterval} {A : jumpSimplex (r.val - l.val) xy} {s : ℝ}
    (h : pathOccupies l r xy A s w) (i : Fin (r.val - l.val))
    (hi : l.val + i.val < w.val) : A.val i ≤ s := by
  -- Occupation bounds the last incoming jump; monotonicity bounds earlier ones.
  obtain ⟨j, hj, hleft, _⟩ := h
  let v : Fin (r.val - l.val) := ⟨j.val - 1, by have := j.isLt; omega⟩
  have he : j.castSucc = v.succ.castSucc := Fin.ext (by dsimp [v]; omega)
  have hm : A.val i ≤ A.val v := A.property.2 (by change i.val ≤ v.val; dsimp [v]; omega)
  exact hm.trans (by simpa [he, Simplex.withEndpoints] using hleft)

private theorem rank_le_of_thresholds {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (p : Path k ℓ xy) (q : Path k ℓ uv)
    (A : jumpSimplex k xy) (B : jumpSimplex k uv)
    (hp : HasJumpTimes p A) (hq : HasJumpTimes q B)
    (s : ℝ) (hs : s ∈ Set.Icc xy.val.1 xy.val.2)
    (ht : s ∈ Set.Icc uv.val.1 uv.val.2)
    (h : ∀ i, B.val i ≤ s → A.val i ≤ s) :
    p.val ⟨s, hs⟩ ≤ q.val ⟨s, ht⟩ := by
  -- A strict reversal would produce a cut crossed only by q.
  by_contra hn
  have hb := path_value_bounds q ⟨s, ht⟩
  have hc := path_value_bounds p ⟨s, hs⟩
  let n := (ℓ - p.val ⟨s, hs⟩).toNat
  have hn' : (n : ℤ) = ℓ - p.val ⟨s, hs⟩ := Int.toNat_of_nonneg (by omega)
  let i : Fin k := ⟨n, by omega⟩
  have hB : B.val i ≤ s := (path_cut_iff_jump_time q B hq i ⟨s, ht⟩).1 (by
    dsimp [rowLevel, i]; omega)
  have hafter := (path_cut_iff_jump_time p A hp i ⟨s, hs⟩).2 (h i hB)
  dsimp [rowLevel, i] at hafter
  omega

/-- DOV L:sheet-lem after E:mono-mono: a common completed-graph point of
rightmost finite paths with the same terminal row and time gives a common
actual right-continuous rank at that time. The outgoing coordinates use
`greatestOptimizer_suffix_coordinates`, and the rank cuts use
`path_cut_iff_jump_time`. -/
theorem greatestOptimizer_common_occupied_coincidence {N : ℕ} (f : RowProfiles N)
    {l r w : Fin (N + 1)} (hlr : l ≤ r) {xy uv : TimeInterval}
    (hend : xy.val.2 = uv.val.2) {s : ℝ}
    (p : Path (r.val - l.val) (N + 1 - l.val) xy)
    (q : Path (r.val - l.val) (N + 1 - l.val) uv)
    (hp : HasJumpTimes p (greatestOptimizer (rowSlice f l r hlr) xy))
    (hq : HasJumpTimes q (greatestOptimizer (rowSlice f l r hlr) uv))
    (ho : pathOccupies l r xy (greatestOptimizer (rowSlice f l r hlr) xy) s w)
    (ho' : pathOccupies l r uv (greatestOptimizer (rowSlice f l r hlr) uv) s w) :
    s ∈ pathCoincidenceTimes p q := by
  have hb := pathOccupies_bounds hlr ho
  have hb' := pathOccupies_bounds hlr ho'
  have hs : s ∈ Set.Icc xy.val.1 xy.val.2 := ⟨hb.2.2.1, hb.2.2.2⟩
  have ht : s ∈ Set.Icc uv.val.1 uv.val.2 := ⟨hb'.2.2.1, hb'.2.2.2⟩
  -- The common suffix is the same greatest optimizer, including jumps at s.
  have hthreshold (i : Fin (r.val - l.val)) :
      (greatestOptimizer (rowSlice f l r hlr) xy).val i ≤ s ↔
      (greatestOptimizer (rowSlice f l r hlr) uv).val i ≤ s := by
    by_cases hi : l.val + i.val < w.val
    · exact iff_of_true (incoming_before ho i hi) (incoming_before ho' i hi)
    · let j : Fin (r.val - w.val) := ⟨l.val + i.val - w.val, by have := i.isLt; omega⟩
      have h1 := greatestOptimizer_suffix_coordinates f hlr xy ho j
      have h2 := greatestOptimizer_suffix_coordinates f hlr uv ho' j
      have he : (⟨w.val - l.val + j.val, by have := j.isLt; omega⟩ :
          Fin (r.val - l.val)) = i := Fin.ext (by dsimp [j]; omega)
      rw [he] at h1 h2
      have heq : (greatestOptimizer (rowSlice f l r hlr) xy).val i =
          (greatestOptimizer (rowSlice f l r hlr) uv).val i := by
        rw [← h1, ← h2]
        cases xy with
        | mk x hx =>
          cases uv with
          | mk y hy =>
            simp only at hend ⊢
            cases x with
            | mk x₁ x₂ =>
              cases y with
              | mk y₁ y₂ =>
                simp only at hend ⊢
                subst y₂
                rfl
      rw [heq]
  -- Completed-graph occupation need not equal the actual rank at a jump;
  -- the cuts determine the right-continuous rank, also at simultaneous jumps.
  refine ⟨hs, ht, le_antisymm ?_ ?_⟩
  · exact rank_le_of_thresholds p q _ _ hp hq s hs ht (fun i h => (hthreshold i).2 h)
  · exact rank_le_of_thresholds q p _ _ hq hp s ht hs (fun i h => (hthreshold i).1 h)

end PathLaws.DL

end
