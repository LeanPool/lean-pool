/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge

/-! Prepare exact data used in the rational coefficient replay. -/

@[expose] public section
namespace EN.Certificate.ReplayPlan000325

/-- Each base-four digit chooses a head. Zero takes the left, one takes the
    right. Any other digit requests addition. The kernel still checks that
    the keys agree before adding. Exhausted or incorrect plans cannot discard
    terms. No hypothesis about sorting or correctness of the plan is needed. -/
def merge : ℕ → ℕ → ReplayTerms → ReplayTerms → ReplayTerms
  | 0, _, u, v => u ++ v
  | _ + 1, _, [], v => v
  | _ + 1, _, u, [] => u
  | n + 1, w, a :: u, b :: v =>
    if w % 4 = 0 then a :: merge n (w / 4) u (b :: v)
    else if w % 4 = 1 then b :: merge n (w / 4) (a :: u) v
    else if a.1 = b.1 then (a.1, a.2 + b.2) :: merge n (w / 4) u v
    else (a :: u) ++ (b :: v)

private theorem replayCoefficient_append (p : PatternKey) (u v : ReplayTerms) :
    sparseCoefficient p (u ++ v) = sparseCoefficient p u + sparseCoefficient p v := by
  simp [sparseCoefficient]

private theorem coeffCons (p : PatternKey) (a : PatternKey × ℚ) (u : ReplayTerms) :
    sparseCoefficient p (a :: u) = (if a.1 = p then a.2 else 0) + sparseCoefficient p u := rfl

theorem value (n w : ℕ) (u v : ReplayTerms) (p : PatternKey) :
    sparseCoefficient p (merge n w u v) = sparseCoefficient p u + sparseCoefficient p v := by
  induction n generalizing w u v with
  | zero => exact replayCoefficient_append p u v
  | succ n ih =>
    cases u with
    | nil => simp [merge, sparseCoefficient]
    | cons a u =>
      cases v with
      | nil => simp [merge, sparseCoefficient]
      | cons b v =>
        dsimp only [merge]
        split
        · simp only [coeffCons, ih]
          ring
        split
        · simp only [coeffCons, ih]
          ring
        split
        · rename_i hab
          simp only [coeffCons, ih]
          rw [← hab]
          split <;> ring
        · exact replayCoefficient_append _ _ _

theorem support (n w : ℕ) (u v : ReplayTerms) (p : PatternKey) :
    p ∈ (merge n w u v).map Prod.fst ↔ p ∈ u.map Prod.fst ∨ p ∈ v.map Prod.fst := by
  induction n generalizing w u v with
  | zero => simp [merge]
  | succ n ih =>
    cases u with
    | nil => simp [merge]
    | cons a u =>
      cases v with
      | nil => simp [merge]
      | cons b v =>
        dsimp only [merge]
        split
        · simp only [List.map_cons, List.mem_cons, ih]
          tauto
        split
        · simp only [List.map_cons, List.mem_cons, ih]
          tauto
        split
        · rename_i hab
          simp only [List.map_cons, List.mem_cons, ih, ← hab]
          tauto
        · rw [List.map_append, List.mem_append]

theorem coefficients {n w : ℕ} (u v rows : ReplayTerms) (h : merge n w u v = rows) :
    ReplayCoefficientsEq (u ++ v) rows := by
  intro p
  rw [← h, value, replayCoefficient_append]

theorem keys {n w : ℕ} (u v rows : ReplayTerms) (h : merge n w u v = rows) :
    ReplaySameKeys (u ++ v) rows := by
  intro p
  rw [← h, support, List.map_append, List.mem_append]

/-- Expand the shared traversal while keeping the batch's own unfolding equations. -/
scoped macro "replay_plan_slices " recur:ident : term =>
  `(fun
    | [], u, v => u ++ v
    | (a, b, w) :: more, u, v => merge (a + b) w (u.take a) (v.take b) ++
        $recur more (u.drop a) (v.drop b))

/-- Verify only the slices of two sorted lists that contribute to a batch
of output keys. The proof permits any partition of the inputs. -/
def slices : List (ℕ × ℕ × ℕ) → ReplayTerms → ReplayTerms → ReplayTerms :=
  replay_plan_slices slices

/-- Any replay with these slice equations agrees with the shared traversal. -/
theorem slices_eq_of_spec
    (other : List (ℕ × ℕ × ℕ) → ReplayTerms → ReplayTerms → ReplayTerms)
    (empty : ∀ u v, other [] u v = u ++ v)
    (step : ∀ a b w more u v,
      other ((a, b, w) :: more) u v =
        merge (a + b) w (u.take a) (v.take b) ++ other more (u.drop a) (v.drop b)) :
    other = slices := by
  funext schedule u v
  induction schedule generalizing u v with
  | nil => exact empty u v
  | cons tile more ih =>
    obtain ⟨a, b, w⟩ := tile
    rw [step, slices, ih]

theorem sliceValue
    (schedule : List (ℕ × ℕ × ℕ)) (u v : ReplayTerms) (p : PatternKey) :
    sparseCoefficient p (slices schedule u v) =
      sparseCoefficient p u + sparseCoefficient p v := by
  induction schedule generalizing u v with
  | nil => exact replayCoefficient_append p u v
  | cons tile schedule ih =>
    obtain ⟨a, b, w⟩ := tile
    simp only [slices, replayCoefficient_append, value, ih]
    calc
      _ = (sparseCoefficient p (u.take a) + sparseCoefficient p (u.drop a)) +
          (sparseCoefficient p (v.take b) + sparseCoefficient p (v.drop b)) := by ring
      _ = _ := by rw [← replayCoefficient_append, ← replayCoefficient_append, List.take_append_drop,
        List.take_append_drop]

theorem sliceSupport
    (schedule : List (ℕ × ℕ × ℕ)) (u v : ReplayTerms) (p : PatternKey) :
    p ∈ (slices schedule u v).map Prod.fst ↔ p ∈ u.map Prod.fst ∨ p ∈ v.map Prod.fst := by
  induction schedule generalizing u v with
  | nil => simp [slices]
  | cons tile schedule ih =>
    obtain ⟨a, b, w⟩ := tile
    simp only [slices, List.map_append, List.mem_append, support, ih]
    have hu : p ∈ (u.take a).map Prod.fst ∨ p ∈ (u.drop a).map Prod.fst ↔ p ∈ u.map Prod.fst := by
      rw [← List.mem_append, ← List.map_append, List.take_append_drop]
    have hv : p ∈ (v.take b).map Prod.fst ∨ p ∈ (v.drop b).map Prod.fst ↔ p ∈ v.map Prod.fst := by
      rw [← List.mem_append, ← List.map_append, List.take_append_drop]
    tauto

theorem sliceCoefficients
    (schedule : List (ℕ × ℕ × ℕ)) (u v rows : ReplayTerms) (h : slices schedule u v = rows) :
    ReplayCoefficientsEq (u ++ v) rows := by
  intro p
  rw [← h, sliceValue, replayCoefficient_append]

theorem sliceKeys
    (schedule : List (ℕ × ℕ × ℕ)) (u v rows : ReplayTerms) (h : slices schedule u v = rows) :
    ReplaySameKeys (u ++ v) rows := by
  intro p
  rw [← h, sliceSupport, List.map_append, List.mem_append]

end EN.Certificate.ReplayPlan000325
