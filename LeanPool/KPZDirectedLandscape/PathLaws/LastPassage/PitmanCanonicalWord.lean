/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AdjacentPitmanBraid
import Mathlib.Tactic

/-! # Pitman canonical word -/

@[expose] public section

namespace PathLaws.DL

/-- The literal adjacent update preserves zero starts, as in DOV E:red-decomp. -/
theorem adjacentPitmanUpdate_zero {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    ∀ j, adjacentPitmanUpdate i hi f j 0 = 0 := by
  -- The two replaced coordinates start at zero; the rest are unchanged.
  intro j
  by_cases h1 : j = i
  · subst j
    rw [adjacentPitmanUpdate_first]
    exact (adjacentPitman_zero _ _).1
  · by_cases h2 : j = (⟨i.val + 1, hi⟩ : Fin n)
    · subst j
      rw [adjacentPitmanUpdate_second]
      exact (adjacentPitman_zero _ _).2
    · rw [adjacentPitmanUpdate_other i j hi f h1 h2]
      exact hzero j

/-- A literal adjacent update fixes a zero-start ordered pair, DOV E:red-decomp. -/
theorem adjacentPitmanUpdate_fixed {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0)
    (horder : ∀ t, f ⟨i.val + 1, hi⟩ t ≤ f i t) :
    adjacentPitmanUpdate i hi f = f := by
  -- Apply the checked two-path fixedness at the two changed coordinates.
  have hfix := adjacentPitman_fixed (f i) (f ⟨i.val + 1, hi⟩)
    (hzero i) (hzero ⟨i.val + 1, hi⟩) horder
  funext j
  by_cases h1 : j = i
  · subst j
    exact (adjacentPitmanUpdate_first i hi f).trans hfix.1
  · by_cases h2 : j = (⟨i.val + 1, hi⟩ : Fin n)
    · subst j
      exact (adjacentPitmanUpdate_second i hi f).trans hfix.2
    · exact adjacentPitmanUpdate_other i j hi f h1 h2

/-- A literal adjacent update is idempotent on zero-start ensembles, DOV E:red-decomp. -/
theorem adjacentPitmanUpdate_idempotent {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    adjacentPitmanUpdate i hi (adjacentPitmanUpdate i hi f) =
      adjacentPitmanUpdate i hi f := by
  -- Its output starts at zero and its two changed coordinates are ordered.
  apply adjacentPitmanUpdate_fixed i hi _ (adjacentPitmanUpdate_zero i hi f hzero)
  intro t
  rw [adjacentPitmanUpdate_first, adjacentPitmanUpdate_second]
  exact adjacentPitman_ordered _ _ t

/-- A fixed literal adjacent update has ordered coordinates, DOV E:red-decomp. -/
theorem adjacentPitmanUpdate_ordered_of_fixed {n : ℕ} (i : Fin n)
    (hi : i.val + 1 < n) (f : Fin n → NonnegativePath)
    (hfix : adjacentPitmanUpdate i hi f = f) :
    ∀ t, f ⟨i.val + 1, hi⟩ t ≤ f i t := by
  -- Read the two coordinates of the fixed output and use its ordering.
  intro t
  have h := adjacentPitman_ordered (f i) (f ⟨i.val + 1, hi⟩) t
  rw [← adjacentPitmanUpdate_first i hi f, ← adjacentPitmanUpdate_second i hi f, hfix] at h
  exact h

/-- The three-row braid acts on any three consecutive rows, DOV E:red-decomp. -/
theorem adjacentPitmanUpdate_braid_finite {n : ℕ} (i : Fin n) (hi : i.val + 2 < n)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    adjacentPitmanUpdate i (by omega)
      (adjacentPitmanUpdate ⟨i.val + 1, by omega⟩ (by omega)
        (adjacentPitmanUpdate i (by omega) f)) =
    adjacentPitmanUpdate ⟨i.val + 1, by omega⟩ (by omega)
      (adjacentPitmanUpdate i (by omega)
        (adjacentPitmanUpdate ⟨i.val + 1, by omega⟩ (by omega) f)) := by
  -- Restrict to the three consecutive rows and use the checked three-row braid.
  let a : Fin n := i
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let c : Fin n := ⟨i.val + 2, hi⟩
  let g : Fin 3 → NonnegativePath := ![f a, f b, f c]
  have hg : ∀ j, g j 0 = 0 := by
    intro j
    fin_cases j <;> simp [g, hzero]
  have hb := adjacentPitmanUpdate_braid g hg
  have htwo : i.val ≠ i.val + 1 + 1 := by omega
  have htwo' : i.val + 1 + 1 ≠ i.val := by omega
  -- Read each affected coordinate; all other coordinates are preserved.
  funext j
  by_cases hja : j = a
  · subst j
    have h := congrFun hb 0
    simpa [adjacentPitmanUpdate, g, a, b, c, Fin.ext_iff, htwo, htwo', Nat.add_assoc] using h
  · by_cases hjb : j = b
    · subst j
      have h := congrFun hb 1
      simpa [adjacentPitmanUpdate, g, a, b, c, Fin.ext_iff, htwo, htwo', Nat.add_assoc] using h
    · by_cases hjc : j = c
      · subst j
        have h := congrFun hb 2
        simpa [adjacentPitmanUpdate, g, a, b, c, Fin.ext_iff, htwo, htwo', Nat.add_assoc] using h
      · have hja' : j ≠ i := hja
        have hjb' : j ≠ (⟨i.val + 1, by omega⟩ : Fin n) := hjb
        have hjc' : j ≠ (⟨i.val + 1 + 1, by omega⟩ : Fin n) := by
          simpa [c, Nat.add_assoc] using hjc
        simp only [adjacentPitmanUpdate, hja', hjb', hjc', ite_false]

/-- The adjacent update at a natural index, with no update outside the ensemble,
DOV E:red-decomp. -/
noncomputable def pitmanStep {n : ℕ} (i : ℕ) (f : Fin n → NonnegativePath) :
    Fin n → NonnegativePath :=
  if h : i + 1 < n then adjacentPitmanUpdate ⟨i, by omega⟩ h f else f

/-- Apply adjacent updates in list order, DOV E:red-decomp. -/
noncomputable def pitmanWordAction {n : ℕ} (w : List ℕ)
    (f : Fin n → NonnegativePath) : Fin n → NonnegativePath :=
  w.foldl (fun g i => pitmanStep i g) f

/-- The descending sequence of adjacent indices in the triangular decomposition,
DOV E:red-decomp. -/
def pitmanSweep : ℕ → List ℕ
  | 0 => []
  | k + 1 => k :: pitmanSweep k

/-- The canonical triangular word in DOV E:red-decomp and E:sWf-melon. -/
def pitmanCanonicalWord : ℕ → List ℕ
  | 0 => []
  | n + 1 => pitmanCanonicalWord n ++ pitmanSweep n

/-- The canonical finite action in DOV E:red-decomp and E:sWf-melon. -/
noncomputable def pitmanCanonicalAction {n : ℕ} (f : Fin n → NonnegativePath) :
    Fin n → NonnegativePath := pitmanWordAction (pitmanCanonicalWord n) f

private theorem pitmanStep_zero {n : ℕ} (i : ℕ) (f : Fin n → NonnegativePath)
    (hzero : ∀ j, f j 0 = 0) : ∀ j, pitmanStep i f j 0 = 0 := by
  -- A valid index uses the zero-preserving literal update.
  by_cases h : i + 1 < n
  · simpa [pitmanStep, h] using adjacentPitmanUpdate_zero ⟨i, by omega⟩ h f hzero
  · simpa [pitmanStep, h] using hzero

private theorem pitmanWordAction_zero {n : ℕ} (w : List ℕ)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    ∀ j, pitmanWordAction w f j 0 = 0 := by
  -- Propagate zero starts through the list from left to right.
  induction w generalizing f with
  | nil => exact hzero
  | cons i w ih => exact ih (pitmanStep i f) (pitmanStep_zero i f hzero)

/-- The canonical finite action preserves zero starts, DOV E:sWf-melon. -/
theorem pitmanCanonicalAction_zero {n : ℕ} (f : Fin n → NonnegativePath)
    (hzero : ∀ j, f j 0 = 0) : ∀ j, pitmanCanonicalAction f j 0 = 0 := by
  -- Each successive update preserves the zero-start property.
  exact pitmanWordAction_zero _ f hzero

/-- Every index in the descending sweep is below its length, DOV E:red-decomp. -/
theorem mem_pitmanSweep_lt {m i : ℕ} (h : i ∈ pitmanSweep m) : i < m := by
  -- A sweep consists of its largest index followed by the smaller sweep.
  induction m with
  | zero => simp [pitmanSweep] at h
  | succ m ih =>
    simp only [pitmanSweep, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

/-- Every update in the canonical word addresses a pair of rows, DOV E:red-decomp. -/
theorem mem_pitmanCanonicalWord_valid {n i : ℕ} (h : i ∈ pitmanCanonicalWord n) :
    i + 1 < n := by
  -- The prefix belongs to the smaller ensemble and the last sweep fits the new one.
  induction n with
  | zero => simp [pitmanCanonicalWord] at h
  | succ n ih =>
    simp only [pitmanCanonicalWord, List.mem_append] at h
    rcases h with h | h
    · have := ih h
      omega
    · have := mem_pitmanSweep_lt h
      omega

private theorem pitmanWordAction_append {n : ℕ} (u v : List ℕ)
    (f : Fin n → NonnegativePath) :
    pitmanWordAction (u ++ v) f = pitmanWordAction v (pitmanWordAction u f) := by
  -- Folding an append applies the first list before the second.
  simp only [pitmanWordAction, List.foldl_append]

private theorem pitmanStep_commute {n : ℕ} (i j : ℕ)
    (hi : i + 1 < n) (hj : j + 1 < n)
    (hdisjoint : i + 1 < j ∨ j + 1 < i) (f : Fin n → NonnegativePath) :
    pitmanStep i (pitmanStep j f) = pitmanStep j (pitmanStep i f) := by
  -- The guarded steps are the accepted disjoint literal updates.
  simpa only [pitmanStep, dite_eq_left hi, dite_eq_left hj] using
    adjacentPitmanUpdate_commute ⟨i, by omega⟩ ⟨j, by omega⟩ hi hj hdisjoint f

private theorem pitmanStep_idempotent {n : ℕ} (i : ℕ) (hi : i + 1 < n)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    pitmanStep i (pitmanStep i f) = pitmanStep i f := by
  -- The guarded step is the literal idempotent update.
  simpa only [pitmanStep, dite_eq_left hi] using
    adjacentPitmanUpdate_idempotent ⟨i, by omega⟩ hi f hzero

private theorem pitmanStep_braid {n : ℕ} (i : ℕ) (hi : i + 2 < n)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    pitmanStep i (pitmanStep (i + 1) (pitmanStep i f)) =
      pitmanStep (i + 1) (pitmanStep i (pitmanStep (i + 1) f)) := by
  -- Transport the established braid to the guarded natural-index steps.
  simpa only [pitmanStep, dite_eq_left (show i + 1 < n by omega),
    dite_eq_left (show i + 1 + 1 < n by omega)] using
    adjacentPitmanUpdate_braid_finite ⟨i, by omega⟩ hi f hzero

private theorem pitmanSweep_commute {n m i : ℕ} (hm : m < i)
    (hi : i + 1 < n) (f : Fin n → NonnegativePath) :
    pitmanWordAction (pitmanSweep m) (pitmanStep i f) =
      pitmanStep i (pitmanWordAction (pitmanSweep m) f) := by
  -- Move the step past each disjoint member of the sweep.
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    change pitmanWordAction (pitmanSweep m) (pitmanStep m (pitmanStep i f)) = _
    rw [pitmanStep_commute m i (by omega) hi (Or.inl (by omega)), ih (by omega)]
    rfl

private theorem pitmanSweep_absorb_shift {n m i : ℕ} (him : i < m)
    (hi0 : 0 < i) (hm : m < n) (f : Fin n → NonnegativePath)
    (hzero : ∀ j, f j 0 = 0) :
    pitmanStep i (pitmanWordAction (pitmanSweep m) f) =
      pitmanWordAction (pitmanSweep m) (pitmanStep (i - 1) f) := by
  -- At the top index, commute past the lower sweep and use the braid.
  induction m generalizing i f with
  | zero => omega
  | succ m ih =>
    by_cases htop : i = m
    · subst i
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      change pitmanStep (k + 1)
          (pitmanWordAction (pitmanSweep k) (pitmanStep k (pitmanStep (k + 1) f))) =
        pitmanWordAction (pitmanSweep k)
          (pitmanStep k (pitmanStep (k + 1) (pitmanStep k f)))
      rw [← pitmanSweep_commute (by omega) (by omega)]
      rw [← pitmanStep_braid k (by omega) f hzero]
    · -- Below the top index, use the induction hypothesis and commute the leading step.
      have hilow : i < m := by omega
      change pitmanStep i (pitmanWordAction (pitmanSweep m) (pitmanStep m f)) =
        pitmanWordAction (pitmanSweep m) (pitmanStep m (pitmanStep (i - 1) f))
      rw [ih hilow hi0 (by omega) (pitmanStep m f) (pitmanStep_zero m f hzero)]
      rw [pitmanStep_commute (i - 1) m (by omega) (by omega) (Or.inl (by omega))]

private theorem pitmanSweep_fixed_zero {n m : ℕ} (hm0 : 0 < m) (hm : m < n)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    pitmanStep 0 (pitmanWordAction (pitmanSweep m) f) =
      pitmanWordAction (pitmanSweep m) f := by
  -- The last step of a nonempty descending sweep is zero, so absorb its duplicate.
  induction m generalizing f with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      change pitmanStep 0 (pitmanStep 0 f) = pitmanStep 0 f
      exact pitmanStep_idempotent 0 (by omega) f hzero
    | succ m =>
      change pitmanStep 0 (pitmanWordAction (pitmanSweep (m + 1))
        (pitmanStep (m + 1) f)) = _
      exact ih (by omega) (by omega) _ (pitmanStep_zero _ f hzero)

private theorem pitmanCanonicalWord_fixed_aux {n m i : ℕ} (hm : m ≤ n)
    (hi : i + 1 < m) (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    pitmanStep i (pitmanWordAction (pitmanCanonicalWord m) f) =
      pitmanWordAction (pitmanCanonicalWord m) f := by
  -- Induct on the prefix word, then absorb the final update into the sweep.
  induction m generalizing i f with
  | zero => omega
  | succ m ih =>
    rw [pitmanCanonicalWord, pitmanWordAction_append]
    let g := pitmanWordAction (pitmanCanonicalWord m) f
    have hg : ∀ j, g j 0 = 0 := pitmanWordAction_zero _ f hzero
    by_cases hi0 : i = 0
    · subst i
      exact pitmanSweep_fixed_zero (by omega) (by omega) g hg
    · have hshift := pitmanSweep_absorb_shift (n := n) (m := m) (i := i)
        (by omega) (by omega) (by omega) g hg
      rw [hshift]
      have hprefix : pitmanStep (i - 1) g = g := ih (by omega) (by omega) f hzero
      rw [hprefix]

/-- Every adjacent update fixes the canonical finite action, DOV E:sWf-melon. -/
theorem pitmanCanonicalAction_fixed {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    adjacentPitmanUpdate i hi (pitmanCanonicalAction f) = pitmanCanonicalAction f := by
  -- The word induction absorbs the update at its valid natural index.
  have h := pitmanCanonicalWord_fixed_aux (n := n) (m := n) (i := i.val)
    le_rfl hi f hzero
  simpa only [pitmanCanonicalAction, pitmanStep, dite_eq_left hi] using h

/-- The canonical finite action is pointwise ordered, DOV E:sWf-melon. -/
theorem pitmanCanonicalAction_ordered {n : ℕ} (f : Fin n → NonnegativePath)
    (hzero : ∀ j, f j 0 = 0) (i : Fin n) (hi : i.val + 1 < n) :
    ∀ t, pitmanCanonicalAction f ⟨i.val + 1, hi⟩ t ≤ pitmanCanonicalAction f i t := by
  -- Fixedness identifies the output with its ordered adjacent update.
  exact adjacentPitmanUpdate_ordered_of_fixed i hi _
    (pitmanCanonicalAction_fixed i hi f hzero)

end PathLaws.DL
