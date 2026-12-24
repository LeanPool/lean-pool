/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.OrderedMelonEndpointSum
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointAttainment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteBackwardFirstPassage

/-! # Ordered melon mixed end -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- The mixed-terminal endpoint list of DOV E:almost-fp. -/
def mixedEndIntervals (k : ℕ) (τ z : ℝ) (hτ : 0 ≤ τ) (hz : τ ≤ z) :
    Fin (k + 1) → TimeInterval :=
  fun i => ⟨(0, if i.val = 0 then τ else z), by
    split
    · exact hτ
    · exact hτ.trans hz⟩

/-- The top rows of the physical profile in backwards passage order
(DOV L:k-line-prior). -/
def mixedEndTopRows {n k : ℕ} (hk : k ≤ n) (f : RowProfiles n) : RowProfiles k :=
  fun i => f ⟨n - i.val, by omega⟩

/-- With the terminal time appended, the two closed inequalities for adjacent
paths combine into one interlacing condition (DOV L:high-paths). -/
theorem mixedEnd_disjoint_iff {n k : ℕ} {ℓ : ℤ} {τ z : ℝ} (hτ : 0 < τ) (hz : τ ≤ z)
    (hk : k ≤ n)
    (t : ∀ i, jumpSimplex n (mixedEndIntervals k τ z hτ.le hz i)) :
    (∃ π : DisjointPathFamily (fun _ => n) (fun _ => ℓ) (mixedEndIntervals k τ z hτ.le hz),
      ∀ i, HasJumpTimes (π.val i) (t i)) ↔
    (∀ i : Fin k, ∀ j : Fin n,
      Fin.snoc (α := fun _ => ℝ) (t i.castSucc).val
          (mixedEndIntervals k τ z hτ.le hz i.castSucc).val.2 j.succ ≤
        (t i.succ).val j) ∧
    (∀ i : Fin k, ∀ j : Fin n, j.val = 0 → (t i.castSucc).val j = 0) := by
  classical
  -- Encode the tuples by actual paths, then use the closed overlap criterion.
  choose π hπ using fun i => jump_tuple_has_path ℓ (t i)
  cases n with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact iff_of_true ⟨⟨π, fun i => Fin.elim0 i⟩, hπ⟩
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n =>
    have hc (i : Fin k) (p : Path (n + 1) ℓ (mixedEndIntervals k τ z hτ.le hz i.castSucc))
        (q : Path (n + 1) ℓ (mixedEndIntervals k τ z hτ.le hz i.succ))
        (hp : HasJumpTimes p (t i.castSucc)) (hq : HasJumpTimes q (t i.succ)) :
        AdjacentDisjoint p q ↔
          (∀ j : Fin (n + 1), Fin.snoc (α := fun _ => ℝ) (t i.castSucc).val
            (mixedEndIntervals k τ z hτ.le hz i.castSucc).val.2 j.succ ≤ (t i.succ).val j) ∧
          (∀ j : Fin (n + 1), j.val = 0 → (t i.castSucc).val j = 0) := by
      have hy : (mixedEndIntervals k τ z hτ.le hz i.castSucc).val.2 ≤
          (mixedEndIntervals k τ z hτ.le hz i.succ).val.2 := by
        simp only [mixedEndIntervals, Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, ite_false]
        split
        · exact hz
        · exact le_rfl
      have hover : 0 < (mixedEndIntervals k τ z hτ.le hz i.castSucc).val.2 := by
        simp only [mixedEndIntervals]
        split
        · exact hτ
        · exact hτ.trans_le hz
      rw [adjacentDisjoint_iff_jump_inequalities p q _ _ hp hq le_rfl hy]
      change (0 < _ → _ ≤ 0 ∧ _ ∧ ∀ j : Fin n, _ ≤ max 0 _) ↔ _
      simp only [hover, true_implies]
      have hnonneg (a : Fin (n + 1)) : 0 ≤ (t i.succ).val a := (t i.succ).property.1.1 a
      constructor
      · rintro ⟨hfirst, hlast, hinter⟩
        refine ⟨fun j => ?_, fun j hj => ?_⟩
        · refine Fin.lastCases ?_ (fun a => ?_) j
          · rw [Fin.succ_last, Fin.snoc_last]
            exact hlast
          · rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
            simpa only [max_eq_right (hnonneg a.castSucc)] using hinter a
        · have he : j = 0 := Fin.ext hj
          subst j
          exact le_antisymm hfirst ((t i.castSucc).property.1.1 _)
      · rintro ⟨hinter, hfirst⟩
        refine ⟨(hfirst 0 rfl).le, ?_, fun j => ?_⟩
        · simpa only [Fin.succ_last, Fin.snoc_last] using hinter (Fin.last n)
        · rw [max_eq_right (hnonneg j.castSucc)]
          simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using hinter j.castSucc
    constructor
    · rintro ⟨ρ, hρ⟩
      have h (i : Fin k) := (hc i _ _ (hρ i.castSucc) (hρ i.succ)).mp
        (ρ.property ⟨i.val, by simp⟩)
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    · rintro ⟨h, hfirst⟩
      refine ⟨⟨π, ?_⟩, hπ⟩
      intro i
      let a : Fin k := ⟨i.val, by simp⟩
      exact (hc a _ _ (hπ a.castSucc) (hπ a.succ)).mpr ⟨h a, hfirst a⟩

/-- Moving the initial jumps below each prescribed plateau to zero preserves
disjointness and weakly increases length (DOV L:high-paths). -/
theorem mixedEnd_flatten {n k : ℕ} (hk : k ≤ n) (ℓ : ℤ)
    (τ z : ℝ) (hτ : 0 < τ) (hz : τ ≤ z) (f : RowProfiles n)
    (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) z, f j.castSucc s ≤ f j.succ s)
    (t : DisjointFamilyJumps n ℓ (mixedEndIntervals k τ z hτ.le hz)) :
    ∃ u : DisjointFamilyJumps n ℓ (mixedEndIntervals k τ z hτ.le hz),
      (∀ i j, (u.val i).val j = if j.val < n - i.val then 0 else (t.val i).val j) ∧
      disjointFamilyLength f _ t ≤ disjointFamilyLength f _ u := by
  let xy := mixedEndIntervals k τ z hτ.le hz
  let u : ∀ i, jumpSimplex n (xy i) := fun i =>
    ⟨fun j => if j.val < n - i.val then 0 else (t.val i).val j, by
      have hstart (j : Fin n) : 0 ≤ (t.val i).val j := (t.val i).property.1.1 j
      have hend : 0 ≤ (xy i).val.2 := (xy i).property
      refine ⟨⟨fun j => ?_, fun j => ?_⟩, fun a b hab => ?_⟩
      all_goals dsimp only
      · split
        · exact le_rfl
        · exact hstart j
      · split
        · exact hend
        · exact (t.val i).property.1.2 j
      · change a.val ≤ b.val at hab
        split <;> split
        · exact le_rfl
        · exact hstart b
        · omega
        · exact (t.val i).property.2 hab⟩
  -- In the interlacing inequalities the right jump can move only if the
  -- left jump moves too. The appended endpoint stays fixed.
  have ht := (mixedEnd_disjoint_iff (ℓ := ℓ) hτ hz hk t.val).mp t.property
  have hu : ∃ π : DisjointPathFamily (fun _ => n) (fun _ => ℓ) xy,
      ∀ i, HasJumpTimes (π.val i) (u i) := by
    apply (mixedEnd_disjoint_iff (ℓ := ℓ) hτ hz hk u).mpr
    refine ⟨fun i j => ?_, fun i j hj => ?_⟩
    · have hi := i.isLt
      by_cases hj : j.val + 1 = n
      · have he : j.succ = Fin.last n := Fin.ext hj
        have hkeep : ¬j.val < n - i.succ.val := by simp only [Fin.val_succ]; omega
        simpa only [he, Fin.snoc_last, u, ite_eq_right hkeep] using ht.1 i j
      · let a : Fin n := ⟨j.val + 1, by omega⟩
        have ha : j.succ = a.castSucc := Fin.ext rfl
        rw [ha, Fin.snoc_castSucc]
        have h := ht.1 i j
        rw [ha, Fin.snoc_castSucc] at h
        simp only [u, Fin.val_castSucc, Fin.val_succ]
        split
        · split
          · exact le_rfl
          · exact (t.val i.succ).property.1.1 j
        · rw [ite_eq_right (by dsimp [a] at *; omega)]
          exact h
    · simp only [u]
      split
      · rfl
      · exact ht.2 i j hj
  refine ⟨⟨u, hu⟩, fun _ _ => rfl, ?_⟩
  -- Ordered rows give nonnegative gap costs, and pinned starts give zero cost.
  unfold disjointFamilyLength
  apply Finset.sum_le_sum
  intro i _
  rw [pathLength_eq_endpoints_sub_gapSum_aux, pathLength_eq_endpoints_sub_gapSum_aux]
  apply sub_le_sub_left
  unfold gapSum
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j.val < n - i.val
  · simp only [u, ite_eq_left hj, gap, hzero, sub_self]
    apply sub_nonneg.mpr
    apply horder
    refine ⟨(t.val i).property.1.1 j, (t.val i).property.1.2 j |>.trans ?_⟩
    simp only [mixedEndIntervals]
    split
    · exact hz
    · exact le_rfl
  · simp only [u, ite_eq_right hj, le_refl]

end PathLaws.DL

end
