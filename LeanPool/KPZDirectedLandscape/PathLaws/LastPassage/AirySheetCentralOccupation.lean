/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathSplicing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicContinuity
import Mathlib.Tactic

/-! # Airy sheet central occupation -/

@[expose] public section

namespace PathLaws.DL

/-- A point shared by the two outer greatest optimizers also belongs to the
completed graph of the intermediate optimizer. This adapts a Kimi Low draft
for DOV L:sheet-lem, immediately before E:mono-mono. -/
theorem greatestOptimizer_occupies_between {N : ℕ} (f : RowProfiles N)
    {l r q : Fin (N + 1)} (hlr : l ≤ r) (a b c : TimeInterval)
    (hab₁ : a.val.1 ≤ b.val.1) (hbc₁ : b.val.1 ≤ c.val.1)
    (hab₂ : a.val.2 ≤ b.val.2) (hbc₂ : b.val.2 ≤ c.val.2)
    {s : ℝ}
    (ha : pathOccupies l r a (greatestOptimizer (rowSlice f l r hlr) a) s q)
    (hc : pathOccupies l r c (greatestOptimizer (rowSlice f l r hlr) c) s q) :
    pathOccupies l r b (greatestOptimizer (rowSlice f l r hlr) b) s q := by
  -- The two outer occupation witnesses identify the same local row.
  rcases ha with ⟨j, hjq, _, hja_hi⟩
  rcases hc with ⟨k, hkq, hkc_lo, _⟩
  have hjk : j = k := by
    apply Fin.ext
    exact Nat.add_left_cancel (hjq.trans hkq.symm)
  subst k
  -- DOV L:mono-path orders the greatest-optimizer jump times on both sides.
  have hab := (extremalOptimizer_mono (rowSlice f l r hlr) a b hab₁ hab₂).2
  have hbc := (extremalOptimizer_mono (rowSlice f l r hlr) b c hbc₁ hbc₂).2
  -- Extend the coordinate order to the completed graph, retaining endpoint jumps.
  have hwith : ∀ (x y : TimeInterval),
      x.val.1 ≤ y.val.1 → x.val.2 ≤ y.val.2 →
      (∀ i, (greatestOptimizer (rowSlice f l r hlr) x).val i ≤
        (greatestOptimizer (rowSlice f l r hlr) y).val i) →
      ∀ i, Simplex.withEndpoints (r.val - l.val) x.val.1 x.val.2
          (greatestOptimizer (rowSlice f l r hlr) x).val i ≤
        Simplex.withEndpoints (r.val - l.val) y.val.1 y.val.2
          (greatestOptimizer (rowSlice f l r hlr) y).val i := by
    intro x y hxy₁ hxy₂ hxy i
    refine Fin.cases ?_ (fun p => ?_) i
    · simpa [Simplex.withEndpoints] using hxy₁
    · refine Fin.lastCases ?_ (fun m => ?_) p
      · simpa [Simplex.withEndpoints] using hxy₂
      · simpa [Simplex.withEndpoints] using hxy m
  -- The middle path enters no later than the later outer path and exits
  -- no earlier than the earlier outer path, including at simultaneous jumps.
  refine ⟨j, hjq, le_trans ?_ hkc_lo, le_trans hja_hi ?_⟩
  · exact hwith b c hbc₁ hbc₂ hbc j.castSucc
  · exact hwith a b hab₁ hab₂ hab j.succ

/-- If both outer greatest paths occupy one point of the same row slice,
then the paths on [x,y] and [x,z] do as well
(DOV L:sheet-lem, immediately before E:mono-mono). -/
theorem greatestOptimizer_occupies_central_intervals {N : ℕ} (f : RowProfiles N)
    {l r q : Fin (N + 1)} (hlr : l ≤ r)
    (x₁ x x₂ y z : ℝ)
    (hleft : x₁ ≤ x) (hright : x ≤ x₂) (htime : y ≤ z)
    (hlegal₁ : x₁ ≤ y) (hlegal₂ : x ≤ y)
    (hlegal₃ : x ≤ z) (hlegal₄ : x₂ ≤ z)
    {s : ℝ}
    (h₁ : pathOccupies l r ⟨(x₁, y), hlegal₁⟩
      (greatestOptimizer (rowSlice f l r hlr) ⟨(x₁, y), hlegal₁⟩) s q)
    (h₂ : pathOccupies l r ⟨(x₂, z), hlegal₄⟩
      (greatestOptimizer (rowSlice f l r hlr) ⟨(x₂, z), hlegal₄⟩) s q) :
    pathOccupies l r ⟨(x, y), hlegal₂⟩
      (greatestOptimizer (rowSlice f l r hlr) ⟨(x, y), hlegal₂⟩) s q ∧
    pathOccupies l r ⟨(x, z), hlegal₃⟩
      (greatestOptimizer (rowSlice f l r hlr) ⟨(x, z), hlegal₃⟩) s q := by
  constructor
  · -- Apply the ordered squeeze to the [x,y] intermediate interval.
    exact greatestOptimizer_occupies_between f hlr
      ⟨(x₁, y), hlegal₁⟩ ⟨(x, y), hlegal₂⟩ ⟨(x₂, z), hlegal₄⟩
      hleft hright le_rfl htime h₁ h₂
  · -- The same outer bounds squeeze the [x,z] intermediate interval.
    exact greatestOptimizer_occupies_between f hlr
      ⟨(x₁, y), hlegal₁⟩ ⟨(x, z), hlegal₃⟩ ⟨(x₂, z), hlegal₄⟩
      hleft hright htime le_rfl h₁ h₂

end PathLaws.DL
