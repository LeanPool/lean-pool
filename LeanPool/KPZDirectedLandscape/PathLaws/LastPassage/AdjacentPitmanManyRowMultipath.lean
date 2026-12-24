/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointFamilyVariationalSplit

/-! # Adjacent pitman many row multipath -/

@[expose] public section

open Set

namespace PathLaws.DL

/-- DOV E:split-at-m: two successive admissible cuts express the full
family supremum through the first block and the two blocks beyond it. -/
theorem disjointFamilyLastPassage_variational_two_cut {n a b c : ℕ} {ℓ : ℤ}
    (f : RowProfiles (a + (b + c + 1) + 1)) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible (a + (b + c + 1) + 1) ℓ xy) :
    disjointFamilyLastPassage f xy h =
      sSup (Set.range (fun z : DisjointFamilySeam (a := a) (b := b + c + 1) ℓ xy =>
        disjointFamilyLastPassage (prefixRows (a := a) (b := b + c + 2) f)
            (fun i => (xy i).leftOfSeam (z.val i)) z.property.2.1 +
          sSup (Set.range (disjointFamilySeamValue (a := b) (b := c)
            (ℓ := ℓ - ((a + 1 : ℕ) : ℤ))
            (adjacentRowSuffix (a := a) (b := b + c + 1) f)
            (fun i => (xy i).rightOfSeam (z.val i)))))) := by
  -- Split at the first seam, keeping its actual admissible carrier.
  rw [disjointFamilyLastPassage_variational_split (a := a) (b := b + c + 1) f xy h]
  apply congrArg sSup
  apply congrArg Set.range
  funext z
  -- Split the suffix at the second seam, with its shifted row label.
  unfold disjointFamilySeamValue
  rw [disjointFamilyLastPassage_variational_split (a := b) (b := c)]
  rfl

/-- DOV E:jump: translating every row of a path preserves its time data. -/
def translatePath {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (ℓ' : ℤ) (π : Path k ℓ xy) : Path k ℓ' xy := by
  refine ⟨fun s => π.val s + (ℓ' - ℓ), ?_, ?_, ?_, ?_⟩
  · -- Adding a constant preserves the antitone row values.
    intro x y hxy
    have h := π.property.1 hxy
    dsimp
    omega
  · -- Continuous addition transports the càdlàg property.
    exact π.property.2.1.continuous_comp (continuous_id.add continuous_const)
  · -- Translate the initial and terminal row constraints.
    dsimp
    have h := π.property.2.2.1
    omega
  · dsimp
    have h := π.property.2.2.2
    omega

/-- DOV E:jump: a row translation leaves the jump tuple unchanged. -/
theorem hasJumpTimes_translatePath {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (ℓ' : ℤ) (π : Path k ℓ xy) (t : jumpSimplex k xy)
    (h : HasJumpTimes π t) : HasJumpTimes (translatePath ℓ' π) t := by
  -- Both the path value and each row level acquire the same offset.
  intro j s
  have hj := h j s
  dsimp [translatePath, rowLevel] at *
  constructor <;> intro hs
  · have := hj.1 hs
    omega
  · have := hj.2 hs
    omega

/-- DOV §2.1: common row translation preserves disjointness of a family. -/
def translateDisjointFamily {n k : ℕ} {ℓ : ℤ} {xy : Fin n → TimeInterval}
    (ℓ' : ℤ) (π : DisjointPathFamily (fun _ => k) (fun _ => ℓ) xy) :
    DisjointPathFamily (fun _ => k) (fun _ => ℓ') xy := by
  refine ⟨fun i => translatePath ℓ' (π.val i), ?_⟩
  -- Apply the same strictly order-preserving translation to both paths.
  intro i s hs ht
  have h := π.property i s hs ht
  dsimp [translatePath]
  omega

/-- DOV E:jump and §2.1: translated row labels encode exactly the same
families of jump tuples. -/
theorem disjointFamilyJumps_row_translation {n k : ℕ} (ℓ ℓ' : ℤ)
    (xy : Fin n → TimeInterval) (t : ∀ i, jumpSimplex k (xy i)) :
    (∃ π : DisjointPathFamily (fun _ => k) (fun _ => ℓ) xy,
      ∀ i, HasJumpTimes (π.val i) (t i)) ↔
    (∃ π : DisjointPathFamily (fun _ => k) (fun _ => ℓ') xy,
      ∀ i, HasJumpTimes (π.val i) (t i)) := by
  -- Translate the family and its jump constraints in each direction.
  constructor <;> rintro ⟨π, hπ⟩
  · exact ⟨translateDisjointFamily ℓ' π, fun i => hasJumpTimes_translatePath ℓ' _ _ (hπ i)⟩
  · exact ⟨translateDisjointFamily ℓ π, fun i => hasJumpTimes_translatePath ℓ _ _ (hπ i)⟩

/-- DOV E:jump and §2.1: admissibility is independent of a common shift
of all row labels. -/
theorem disjointFamilyAdmissible_row_translation {n k : ℕ} (ℓ ℓ' : ℤ)
    (xy : Fin n → TimeInterval) :
    DisjointFamilyAdmissible k ℓ xy ↔ DisjointFamilyAdmissible k ℓ' xy := by
  -- The ordered endpoint conditions are unchanged, as are the jump tuples.
  constructor <;> rintro ⟨hx, hy, ⟨t, ht⟩⟩
  · exact ⟨hx, hy, ⟨⟨t, (disjointFamilyJumps_row_translation ℓ ℓ' xy t).1 ht⟩⟩⟩
  · exact ⟨hx, hy, ⟨⟨t, (disjointFamilyJumps_row_translation ℓ ℓ' xy t).2 ht⟩⟩⟩

/-- DOV E:split-at-m: the literal family last-passage value is invariant
under a common translation of the row labels. -/
theorem disjointFamilyLastPassage_row_translation {n k : ℕ} (ℓ ℓ' : ℤ)
    (f : RowProfiles k) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible k ℓ xy) (h' : DisjointFamilyAdmissible k ℓ' xy) :
    disjointFamilyLastPassage f xy h = disjointFamilyLastPassage f xy h' := by
  -- The same jump tuples give the same literal length set.
  unfold disjointFamilyLastPassage
  congr 1
  ext v
  constructor <;> rintro ⟨⟨t, ht⟩, rfl⟩
  · exact ⟨⟨t, (disjointFamilyJumps_row_translation ℓ ℓ' xy t).1 ht⟩, rfl⟩
  · exact ⟨⟨t, (disjointFamilyJumps_row_translation ℓ ℓ' xy t).2 ht⟩, rfl⟩

/-- DOV L:n2-general: the actual two-row family value is preserved by the
adjacent Pitman transform at any integer row label. -/
theorem adjacentPitman_twoRow_multipath_any_label {n : ℕ} (ℓ : ℤ)
    (f g : NonnegativePath) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible 1 ℓ xy)
    (hnonneg : ∀ i, 0 ≤ (xy i).val.1) :
    disjointFamilyLastPassage (twoRowProfiles f g) xy h =
      disjointFamilyLastPassage
        (twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g)) xy h := by
  -- Translate the actual path family to the row labels used by the two-row theorem.
  let h₂ : DisjointFamilyAdmissible 1 2 xy :=
    (disjointFamilyAdmissible_row_translation ℓ 2 xy).1 h
  obtain ⟨⟨_, π, _⟩⟩ := h₂.2.2
  have hp : DisjointPathFamily (fun _ : Fin n => 1) (fun _ => 2) xy := π
  -- The accepted two-row theorem applies to the identical literal length sets.
  calc
    _ = disjointFamilyLastPassage (twoRowProfiles f g) xy h₂ :=
      disjointFamilyLastPassage_row_translation ℓ 2 _ xy h h₂
    _ = _ := by
      rw [disjointFamilyLastPassage_twoRow, disjointFamilyLastPassage_twoRow]
      exact adjacentPitman_twoRow_multipath f g xy h₂.1 h₂.2.1 hnonneg hp
    _ = _ := (disjointFamilyLastPassage_row_translation ℓ 2 _ xy h h₂).symm

/-- DOV P:wm-equivalent: in rank two, the literal adjacent update preserves
    the supremum over disjoint path families. -/
theorem adjacentPitmanUpdate_twoRow_multipath {n : ℕ} (ℓ : ℤ)
    (f : Fin 2 → NonnegativePath) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible 1 ℓ xy)
    (hnonneg : ∀ i, 0 ≤ (xy i).val.1) :
    disjointFamilyLastPassage (twoRowProfiles (f 0) (f 1)) xy h =
      disjointFamilyLastPassage
        (twoRowProfiles (adjacentPitmanUpdate 0 (by decide) f 0)
          (adjacentPitmanUpdate 0 (by decide) f 1)) xy h := by
  -- Identify the two coordinates of the update with the Pitman pair.
  have hfirst := adjacentPitmanUpdate_first (0 : Fin 2) (by decide) f
  have hsecond := adjacentPitmanUpdate_second (0 : Fin 2) (by decide) f
  change adjacentPitmanUpdate 0 (by decide) f 0 = adjacentPitmanFirst (f 0) (f 1) at hfirst
  change adjacentPitmanUpdate 0 (by decide) f 1 = adjacentPitmanSecond (f 0) (f 1) at hsecond
  rw [hfirst, hsecond]
  -- Apply the actual-family theorem at the given integer row label.
  exact adjacentPitman_twoRow_multipath_any_label ℓ (f 0) (f 1) xy h hnonneg

private theorem pair_at_top {n c : ℕ} {ℓ : ℤ}
    (F G : RowProfiles (1 + c + 1)) (f g : NonnegativePath)
    (hF : prefixRows (a := 1) (b := c + 1) F = twoRowProfiles f g)
    (hG : prefixRows (a := 1) (b := c + 1) G =
      twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g))
    (hout : adjacentRowSuffix (a := 1) (b := c) F = adjacentRowSuffix G)
    (xy : Fin n → TimeInterval) (h : DisjointFamilyAdmissible (1 + c + 1) ℓ xy)
    (hn : ∀ i, 0 ≤ (xy i).val.1) :
    disjointFamilyLastPassage F xy h = disjointFamilyLastPassage G xy h := by
  -- Cut below the changed pair, using the same admissible seam subtype.
  rw [disjointFamilyLastPassage_variational_split (a := 1) (b := c) F xy h,
    disjointFamilyLastPassage_variational_split (a := 1) (b := c) G xy h]
  apply congrArg sSup
  apply congrArg Set.range
  funext z
  -- The suffix is unchanged and the prefix is the accepted two-row theorem.
  unfold disjointFamilySeamValue
  rw [hout, hF, hG]
  rw [adjacentPitman_twoRow_multipath_any_label ℓ f g _ z.property.2.1 hn]

private theorem pair_at_bottom {n a : ℕ} {ℓ : ℤ}
    (F G : RowProfiles (a + 1 + 1)) (f g : NonnegativePath)
    (hout : prefixRows (a := a) (b := 2) F = prefixRows (a := a) (b := 2) G)
    (hF : adjacentRowSuffix (a := a) (b := 1) F = twoRowProfiles f g)
    (hG : adjacentRowSuffix (a := a) (b := 1) G =
      twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g))
    (xy : Fin n → TimeInterval) (h : DisjointFamilyAdmissible (a + 1 + 1) ℓ xy)
    (hn : ∀ i, 0 ≤ (xy i).val.1) :
    disjointFamilyLastPassage F xy h = disjointFamilyLastPassage G xy h := by
  -- Cut above the changed pair, retaining the exact seam carrier.
  rw [disjointFamilyLastPassage_variational_split (a := a) (b := 1) F xy h,
    disjointFamilyLastPassage_variational_split (a := a) (b := 1) G xy h]
  apply congrArg sSup
  apply congrArg Set.range
  funext z
  -- Seam starts remain nonnegative; the outer prefix is identical.
  have hz (i : Fin n) : 0 ≤ ((xy i).rightOfSeam (z.val i)).val.1 :=
    (hn i).trans (z.val i).property.1
  unfold disjointFamilySeamValue
  rw [hout, hF, hG]
  rw [adjacentPitman_twoRow_multipath_any_label _ f g _ z.property.2.2 hz]

private theorem pair_interior {n a c : ℕ} {ℓ : ℤ}
    (F G : RowProfiles (a + (1 + c + 1) + 1)) (f g : NonnegativePath)
    (htop : prefixRows (a := a) (b := 1 + c + 2) F = prefixRows (a := a) (b := 1 + c + 2) G)
    (hF : prefixRows (a := 1) (b := c + 1)
      (adjacentRowSuffix (a := a) (b := 1 + c + 1) F) = twoRowProfiles f g)
    (hG : prefixRows (a := 1) (b := c + 1)
      (adjacentRowSuffix (a := a) (b := 1 + c + 1) G) =
      twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g))
    (hbottom : adjacentRowSuffix (a := 1) (b := c)
      (adjacentRowSuffix (a := a) (b := 1 + c + 1) F) =
      adjacentRowSuffix (a := 1) (b := c) (adjacentRowSuffix G))
    (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible (a + (1 + c + 1) + 1) ℓ xy)
    (hn : ∀ i, 0 ≤ (xy i).val.1) :
    disjointFamilyLastPassage F xy h = disjointFamilyLastPassage G xy h := by
  -- Two cuts isolate the changed pair between the unchanged outer blocks.
  rw [disjointFamilyLastPassage_variational_two_cut (a := a) (b := 1) (c := c) F xy h,
    disjointFamilyLastPassage_variational_two_cut (a := a) (b := 1) (c := c) G xy h]
  apply congrArg sSup
  apply congrArg Set.range
  funext z
  rw [htop]
  congr 1
  apply congrArg sSup
  apply congrArg Set.range
  funext w
  -- Both nested suprema have identical admissibility proofs by proof irrelevance.
  have hz (i : Fin n) : 0 ≤
      (((xy i).rightOfSeam (z.val i)).leftOfSeam (w.val i)).val.1 :=
    (hn i).trans (z.val i).property.1
  unfold disjointFamilySeamValue
  rw [hbottom, hF, hG]
  rw [adjacentPitman_twoRow_multipath_any_label _ f g _ w.property.2.1 hz]

private theorem reversed_pair {k : ℕ} (m : Fin (k + 1)) (hm : m.val + 1 < k + 1)
    (f : Fin (k + 1) → NonnegativePath) (r : Fin 2 → Fin (k + 1))
    (h0 : (r 0).rev = ⟨m.val + 1, hm⟩) (h1 : (r 1).rev = m) :
    (fun j => (⟨fun t => f (r j).rev (Real.toNNReal t),
      (f (r j).rev).continuous.comp continuous_real_toNNReal⟩ : C(ℝ, ℝ))) =
        twoRowProfiles (f m) (f ⟨m.val + 1, hm⟩) ∧
    (fun j => (⟨fun t => adjacentPitmanUpdate m hm f (r j).rev (Real.toNNReal t),
      (adjacentPitmanUpdate m hm f (r j).rev).continuous.comp
        continuous_real_toNNReal⟩ : C(ℝ, ℝ))) =
      twoRowProfiles (adjacentPitmanFirst (f m) (f ⟨m.val + 1, hm⟩))
        (adjacentPitmanSecond (f m) (f ⟨m.val + 1, hm⟩)) := by
  -- Reversal places the second updated coordinate above the first.
  constructor
  · funext j
    fin_cases j
    · ext t
      change f (r 0).rev (Real.toNNReal t) = f ⟨m.val + 1, hm⟩ (Real.toNNReal t)
      rw [h0]
    · ext t
      change f (r 1).rev (Real.toNNReal t) = f m (Real.toNNReal t)
      rw [h1]
  · funext j
    fin_cases j
    · ext t
      change adjacentPitmanUpdate m hm f (r 0).rev (Real.toNNReal t) =
        adjacentPitmanSecond (f m) (f ⟨m.val + 1, hm⟩) (Real.toNNReal t)
      rw [h0, adjacentPitmanUpdate_second]
    · ext t
      change adjacentPitmanUpdate m hm f (r 1).rev (Real.toNNReal t) =
        adjacentPitmanFirst (f m) (f ⟨m.val + 1, hm⟩) (Real.toNNReal t)
      rw [h1, adjacentPitmanUpdate_first]

/-- DOV P:wm-equivalent, E:split-at-m: one adjacent update preserves the
literal supremum over disjoint families, with rows enumerated top to bottom. -/
theorem adjacentPitmanUpdate_multipath {n k : ℕ} (ℓ : ℤ)
    (m : Fin (k + 1)) (hm : m.val + 1 < k + 1)
    (f : Fin (k + 1) → NonnegativePath) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible k ℓ xy)
    (hnonneg : ∀ i, 0 ≤ (xy i).val.1) :
    disjointFamilyLastPassage
      (fun j => ⟨fun t => f j.rev (Real.toNNReal t),
        (f j.rev).continuous.comp continuous_real_toNNReal⟩) xy h =
    disjointFamilyLastPassage
      (fun j => ⟨fun t => adjacentPitmanUpdate m hm f j.rev (Real.toNNReal t),
        (adjacentPitmanUpdate m hm f j.rev).continuous.comp
          continuous_real_toNNReal⟩) xy h := by
  -- Separate the rank-two case before omitting either outer block.
  by_cases hk : k = 1
  · subst k
    have hm0 : m = 0 := Fin.ext (by change m.val = 0; omega)
    subst m
    have hp := reversed_pair (0 : Fin 2) hm f id rfl rfl
    dsimp only [id_eq] at hp
    rw [hp.1, hp.2]
    -- Use the checked rank-two update specialization.
    have hr := adjacentPitmanUpdate_twoRow_multipath ℓ f xy h hnonneg
    have hfirst := adjacentPitmanUpdate_first (0 : Fin 2) hm f
    have hsecond := adjacentPitmanUpdate_second (0 : Fin 2) hm f
    change adjacentPitmanUpdate 0 hm f 0 = adjacentPitmanFirst (f 0) (f 1) at hfirst
    change adjacentPitmanUpdate 0 hm f 1 = adjacentPitmanSecond (f 0) (f 1) at hsecond
    rw [hfirst, hsecond] at hr
    exact hr
  · -- At the bottom boundary there is only an upper outer block.
    by_cases hm0 : m.val = 0
    · have hrank : k = (k - 2) + 1 + 1 := by omega
      generalize ha : k - 2 = a at hrank
      subst k
      let r : Fin 2 → Fin (a + 1 + 1 + 1) := fun j => ⟨a + 1 + j.val, by omega⟩
      have hp := reversed_pair m hm f r
        (Fin.ext (by simp only [r, Fin.val_rev, Fin.val_zero]; omega))
        (Fin.ext (by simp only [r, Fin.val_rev, Fin.val_one]; omega))
      refine pair_at_bottom _ _ (f m) (f ⟨m.val + 1, hm⟩) ?_ ?_ ?_ xy h hnonneg
      rotate_left
      · exact hp.1
      · exact hp.2
      -- Every row strictly above the pair has an unaffected reversed index.
      funext j
      ext t
      dsimp only [prefixRows]
      apply congrArg (fun p : NonnegativePath => p (Real.toNNReal t))
      symm
      apply adjacentPitmanUpdate_other
      · apply Fin.ne_of_val_ne
        simp only [Fin.val_rev]
        omega
      · apply Fin.ne_of_val_ne
        simp only [Fin.val_rev]
        omega
    · -- At the top boundary there is only a lower outer block.
      by_cases hmt : m.val + 1 = k
      · have hrank : k = 1 + (k - 2) + 1 := by omega
        generalize hc : k - 2 = c at hrank
        subst k
        let r : Fin 2 → Fin (1 + c + 1 + 1) := fun j => ⟨j.val, by omega⟩
        have hp := reversed_pair m hm f r
          (Fin.ext (by simp only [r, Fin.val_rev, Fin.val_zero]; omega))
          (Fin.ext (by simp only [r, Fin.val_rev, Fin.val_one]; omega))
        refine pair_at_top _ _ (f m) (f ⟨m.val + 1, hm⟩) ?_ ?_ ?_ xy h hnonneg
        · exact hp.1
        · exact hp.2
        · -- Every row strictly below the pair is preserved.
          funext j
          ext t
          dsimp only [adjacentRowSuffix]
          apply congrArg (fun p : NonnegativePath => p (Real.toNNReal t))
          symm
          apply adjacentPitmanUpdate_other
          · apply Fin.ne_of_val_ne
            simp only [Fin.val_rev]
            omega
          · apply Fin.ne_of_val_ne
            simp only [Fin.val_rev]
            omega
      · -- For an interior pair, transport rank once into the additive two-cut form.
        have hrank : k = (k - m.val - 2) + (1 + (m.val - 1) + 1) + 1 := by omega
        generalize ha : k - m.val - 2 = a at hrank
        generalize hc : m.val - 1 = c at hrank
        have hmc : m.val = c + 1 := by omega
        subst k
        let r : Fin 2 → Fin (a + (1 + c + 1) + 1 + 1) :=
          fun j => ⟨a + 1 + j.val, by omega⟩
        have hp := reversed_pair m hm f r
          (Fin.ext (by simp only [r, Fin.val_rev, Fin.val_zero]; omega))
          (Fin.ext (by simp only [r, Fin.val_rev, Fin.val_one]; omega))
        refine pair_interior _ _ (f m) (f ⟨m.val + 1, hm⟩) ?_ ?_ ?_ ?_ xy h hnonneg
        rotate_left
        · exact hp.1
        · exact hp.2
        rotate_left
        · -- The upper block has k-m-1 rows, all outside the update.
          funext j
          ext t
          dsimp only [prefixRows]
          apply congrArg (fun p : NonnegativePath => p (Real.toNNReal t))
          symm
          apply adjacentPitmanUpdate_other
          · apply Fin.ne_of_val_ne
            simp only [Fin.val_rev]
            omega
          · apply Fin.ne_of_val_ne
            simp only [Fin.val_rev]
            omega
        · -- The lower block has m rows, also outside the update.
          funext j
          ext t
          dsimp only [adjacentRowSuffix]
          apply congrArg (fun p : NonnegativePath => p (Real.toNNReal t))
          symm
          apply adjacentPitmanUpdate_other
          · apply Fin.ne_of_val_ne
            simp only [Fin.val_rev]
            omega
          · apply Fin.ne_of_val_ne
            simp only [Fin.val_rev]
            omega

end PathLaws.DL

end
