/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanCanonicalFutureEndpoint
import Mathlib.Tactic

/-! # Pitman root word choice -/

@[expose] public section

open Relation
open scoped BigOperators

namespace PathLaws.DL

/-- Auxiliary for the type-A word choice in BBO §5.4: a decreasing locally joinable relation is
joinable. -/
theorem ranked_rewrite_join {α : Type*} (R : α → α → Prop) (rank : α → ℕ)
    (hdecrease : ∀ ⦃a b⦄, R a b → rank b < rank a)
    (hdiamond : ∀ ⦃a b c⦄, R a b → R a c →
      ∃ d, ReflTransGen R b d ∧ ReflTransGen R c d)
    {a b c : α} (hab : ReflTransGen R a b) (hac : ReflTransGen R a c) :
    ∃ d, ReflTransGen R b d ∧ ReflTransGen R c d := by
  -- Rank cannot increase along a trajectory.
  have hmono {x y : α} (h : ReflTransGen R x y) : rank y ≤ rank x := by
    induction h with
    | refl => exact le_rfl
    | tail _ hxy ih => exact (hdecrease hxy).le.trans ih
  -- Join the first steps, then join the remaining trajectories by induction.
  induction ha : rank a using Nat.strong_induction_on generalizing a b c with
  | ind k ih =>
    rcases hab.cases_head with rfl | ⟨b', hb', hbb⟩
    · exact ⟨c, hac, .refl⟩
    rcases hac.cases_head with rfl | ⟨c', hc', hcc⟩
    · exact ⟨b, .refl, hab⟩
    obtain ⟨u, hbu, hcu⟩ := hdiamond hb' hc'
    have hbr : rank b' < k := ha ▸ hdecrease hb'
    have hcr : rank c' < k := ha ▸ hdecrease hc'
    obtain ⟨v, hbv, huv⟩ := ih (rank b') hbr hbb hbu rfl
    obtain ⟨w, hcw, huw⟩ := ih (rank c') hcr hcc hcu rfl
    obtain ⟨d, hvd, hwd⟩ := ih (rank u) ((hmono hbu).trans_lt hbr) huv huw rfl
    exact ⟨d, hbv.trans hvd, hcw.trans hwd⟩

/-- Auxiliary for the type-A word choice in BBO §5.4: terminal descendants of a locally joinable
ranked relation agree. -/
theorem ranked_rewrite_terminal_unique {α : Type*} (R : α → α → Prop) (rank : α → ℕ)
    (hdecrease : ∀ ⦃a b⦄, R a b → rank b < rank a)
    (hdiamond : ∀ ⦃a b c⦄, R a b → R a c →
      ∃ d, ReflTransGen R b d ∧ ReflTransGen R c d)
    {a b c : α} (hab : ReflTransGen R a b) (hac : ReflTransGen R a c)
    (hb : ∀ x, ¬ R b x) (hc : ∀ x, ¬ R c x) : b = c := by
  -- A common descendant of terminal states must be each of those states.
  obtain ⟨d, hbd, hcd⟩ := ranked_rewrite_join R rank hdecrease hdiamond hab hac
  exact ((reflTransGen_iff_eq hb).mp hbd).symm.trans ((reflTransGen_iff_eq hc).mp hcd)

/-- Auxiliary for the type-A word choice in BBO §5.4: the weight used to rank ascending swaps. -/
def permutationWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ k : Fin n, k.val * (σ k).val

/-- Auxiliary for the type-A word choice in BBO §5.4: swapping an increasing pair strictly decreases
the weight. -/
theorem permutationWeight_swap_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hσ : σ i < σ j) :
    permutationWeight ((Equiv.swap i j).trans σ) < permutationWeight σ := by
  -- Split off the two changed summands; all other summands agree.
  classical
  let s := (Finset.univ.erase i).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [ne_of_gt hij]
  have hsplit (F : Fin n → ℕ) : ∑ k, F k = (∑ k ∈ s, F k) + F j + F i := by
    rw [show (∑ k ∈ s, F k) + F j = ∑ k ∈ Finset.univ.erase i, F k from
      Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  unfold permutationWeight
  rw [hsplit, hsplit (fun k => k.val * (σ k).val)]
  have hs : (∑ k ∈ s, k.val * (((Equiv.swap i j).trans σ) k).val) =
      ∑ k ∈ s, k.val * (σ k).val := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hs]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  -- Add the unchanged sum to the strict binary rearrangement inequality.
  rw [add_assoc, add_assoc]
  exact Nat.add_lt_add_left (mul_add_mul_lt_mul_add_mul' hij hσ) _



/-- Auxiliary for the type-A word choice in BBO §5.4: every decreasing ranked trajectory extends to
a terminal state. -/
theorem ranked_rewrite_terminal_exists {α : Type*} (R : α → α → Prop) (rank : α → ℕ)
    (hdecrease : ∀ ⦃a b⦄, R a b → rank b < rank a) (a : α) :
    ∃ b, ReflTransGen R a b ∧ ∀ c, ¬ R b c := by
  -- Induct on the rank, continuing whenever a step exists.
  classical
  induction ha : rank a using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    by_cases h : ∃ b, R a b
    · obtain ⟨b, hb⟩ := h
      obtain ⟨c, hbc, hc⟩ := ih (rank b) (ha ▸ hdecrease hb) b rfl
      exact ⟨c, hbc.head hb, hc⟩
    · exact ⟨a, .refl, fun b hb => h ⟨b, hb⟩⟩

/-- Auxiliary for the type-A word choice in BBO §5.4: a permutation with no adjacent increase is
reversal. -/
theorem perm_eq_reverse_of_no_adjacent_increase {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i : Fin n, ¬ σ i.castSucc < σ i.succ) : σ = Fin.revPerm := by
  -- Injectivity makes each weak adjacent decrease strict.
  have hanti : StrictAnti σ := Fin.strictAnti_iff_succ_lt.mpr fun i =>
    lt_of_le_of_ne (le_of_not_gt (h i)) fun he =>
      (ne_of_lt (Fin.castSucc_lt_succ (i := i))) (σ.injective he.symm)
  -- A strictly increasing self-map of a finite interval is the identity.
  have hmono : StrictMono (fun i : Fin (n + 1) => σ i.rev) := hanti.comp Fin.rev_strictAnti
  have hid : (fun i : Fin (n + 1) => σ i.rev) = id := hmono.eq_id
  apply Equiv.ext
  intro j
  simpa only [Fin.rev_rev, id_eq, Fin.revPerm_apply] using congrFun hid j.rev


/-- Zero-start ensembles for the path maps in BBO §5.4, Lemma 5.4. -/
def RootWordPaths (n : ℕ) := {f : Fin n → NonnegativePath // ∀ j, f j 0 = 0}

/-- A Pitman update on zero-start ensembles, DOV E:red-decomp. -/
noncomputable def rootWordStep {n : ℕ} (i : ℕ) (f : RootWordPaths n) : RootWordPaths n :=
  ⟨pitmanStep i f.val, by
    by_cases h : i + 1 < n
    · simpa [pitmanStep, h] using adjacentPitmanUpdate_zero ⟨i, by omega⟩ h f.val f.property
    · simpa [pitmanStep, h] using f.property⟩

/-- Disjoint zero-start updates commute, by `adjacentPitmanUpdate_commute`. -/
theorem rootWordStep_commute {n i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (h : i + 1 < j ∨ j + 1 < i) (f : RootWordPaths n) :
    rootWordStep i (rootWordStep j f) = rootWordStep j (rootWordStep i f) := by
  -- Apply the accepted identity to the underlying ensemble.
  apply Subtype.ext
  simpa only [rootWordStep, pitmanStep, dite_eq_left hi, dite_eq_left hj] using
    adjacentPitmanUpdate_commute ⟨i, by omega⟩ ⟨j, by omega⟩ hi hj h f.val

/-- Neighboring zero-start updates braid, by `adjacentPitmanUpdate_braid_finite`. -/
theorem rootWordStep_braid {n i : ℕ} (hi : i + 2 < n) (f : RootWordPaths n) :
    rootWordStep i (rootWordStep (i + 1) (rootWordStep i f)) =
      rootWordStep (i + 1) (rootWordStep i (rootWordStep (i + 1) f)) := by
  -- Apply the finite braid to the input of the map.
  apply Subtype.ext
  simpa only [rootWordStep, pitmanStep, dite_eq_left (show i + 1 < n by omega),
    dite_eq_left (show i + 1 + 1 < n by omega)] using
    adjacentPitmanUpdate_braid_finite ⟨i, by omega⟩ hi f.val f.property

/-- The permutation and accumulated first-outermost path map in BBO §5.4, Lemma 5.4. -/
def RootWordState (n : ℕ) := Equiv.Perm (Fin n) × (RootWordPaths n → RootWordPaths n)

/-- Append an adjacent update on the right of the accumulated map, BBO §5.4, Lemma 5.4. -/
noncomputable def rootWordAdvance {n : ℕ} (s : RootWordState n) (i : ℕ) : RootWordState n :=
  ((futureWordFinSwap n i).trans s.1, fun f => s.2 (rootWordStep i f))

/-- An ascending adjacent choice in the state of BBO §5.4, Lemma 5.4. -/
def rootWordAllowed {n : ℕ} (s : RootWordState n) (i : ℕ) : Prop :=
  ∃ hi : i + 1 < n, s.1 ⟨i, by omega⟩ < s.1 ⟨i + 1, hi⟩

/-- Disjoint choices have the same combined state, using `adjacentPitmanUpdate_commute`. -/
theorem rootWordAdvance_commute {n i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (h : i + 1 < j ∨ j + 1 < i) (s : RootWordState n) :
    rootWordAdvance (rootWordAdvance s i) j = rootWordAdvance (rootWordAdvance s j) i := by
  -- Disjoint swaps commute on labels and the path updates commute on inputs.
  apply Prod.ext
  · apply Equiv.ext
    intro x
    change s.1 (futureWordFinSwap n i (futureWordFinSwap n j x)) =
      s.1 (futureWordFinSwap n j (futureWordFinSwap n i x))
    apply congrArg s.1
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, hi⟩
    let c : Fin n := ⟨j, by omega⟩
    let d : Fin n := ⟨j + 1, hj⟩
    have hn : [a, b, c, d].Nodup := by
      simp [a, b, c, d, Fin.ext_iff, List.nodup_cons]
      omega
    have hc := (Equiv.Perm.disjoint_swap_swap hn).commute.eq
    simpa only [futureWordFinSwap, dite_eq_left hi, dite_eq_left hj, Equiv.Perm.mul_apply] using
      congrArg (fun π : Equiv.Perm (Fin n) => π x) hc
  · funext f
    simp only [rootWordAdvance]
    rw [rootWordStep_commute hi hj h]

/-- A disjoint swap preserves an ascending choice, BBO §5.4, Lemma 5.4. -/
theorem rootWordAllowed_after_disjoint {n i j : ℕ} (hi : i + 1 < n)
    (hj : j + 1 < n) (h : i + 1 < j ∨ j + 1 < i) (s : RootWordState n)
    (ha : rootWordAllowed s j) : rootWordAllowed (rootWordAdvance s i) j := by
  -- Both labels of the second pair lie outside the first swap.
  obtain ⟨_, ha⟩ := ha
  refine ⟨hj, ?_⟩
  simpa only [rootWordAdvance, Equiv.trans_apply, futureWordFinSwap, dite_eq_left hi,
    Equiv.swap_apply_of_ne_of_ne (show (⟨j, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ by
      intro e; have := congrArg Fin.val e; simp only at this; omega)
      (show (⟨j, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ by
      intro e; have := congrArg Fin.val e; simp only at this; omega),
    Equiv.swap_apply_of_ne_of_ne (show (⟨j + 1, hj⟩ : Fin n) ≠ ⟨i, by omega⟩ by
      intro e; have := congrArg Fin.val e; simp only at this; omega)
      (show (⟨j + 1, hj⟩ : Fin n) ≠ ⟨i + 1, hi⟩ by
      intro e; have := congrArg Fin.val e; simp only at this; omega)] using ha

/-- Two neighboring ascending choices remain ascending at the middle of each braid,
BBO §5.4, Lemma 5.4. -/
theorem rootWordAllowed_braid_middle {n i : ℕ} (hi : i + 2 < n) (s : RootWordState n)
    (ha : rootWordAllowed s i) (hb : rootWordAllowed s (i + 1)) :
    rootWordAllowed (rootWordAdvance s i) (i + 1) ∧
      rootWordAllowed (rootWordAdvance s (i + 1)) i := by
  -- The three labels are increasing, so the outer two are increasing as well.
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  have hc : s.1 ⟨i, by omega⟩ < s.1 ⟨i + 1 + 1, by omega⟩ := ha.trans hb
  constructor <;> refine ⟨by omega, ?_⟩
  · simpa [rootWordAdvance, futureWordFinSwap, show i + 1 < n by omega,
      Equiv.swap_apply_def, Fin.ext_iff, show i + 1 + 1 ≠ i by omega,
      show i ≠ i + 1 + 1 by omega] using hc
  · simpa [rootWordAdvance, futureWordFinSwap, show i + 1 + 1 < n by omega,
      Equiv.swap_apply_def, Fin.ext_iff, show i + 1 + 1 ≠ i by omega,
      show i ≠ i + 1 + 1 by omega] using hc

/-- Neighboring advances braid as combined states, using `adjacentPitmanUpdate_braid_finite`. -/
theorem rootWordAdvance_braid {n i : ℕ} (hi : i + 2 < n) (s : RootWordState n) :
    rootWordAdvance (rootWordAdvance (rootWordAdvance s i) (i + 1)) i =
      rootWordAdvance (rootWordAdvance (rootWordAdvance s (i + 1)) i) (i + 1) := by
  -- The swaps braid on labels and the path updates braid on each input.
  apply Prod.ext
  · apply Equiv.ext
    intro x
    change s.1 (futureWordFinSwap n i (futureWordFinSwap n (i + 1)
      (futureWordFinSwap n i x))) = s.1 (futureWordFinSwap n (i + 1)
      (futureWordFinSwap n i (futureWordFinSwap n (i + 1) x)))
    apply congrArg s.1
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, by omega⟩
    let c : Fin n := ⟨i + 1 + 1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hac : a ≠ c := by simp [a, c, Fin.ext_iff]; omega
    have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
    have hl : Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
      simpa only [Equiv.swap_comm b a, Equiv.swap_comm c b] using
        (Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm)
    have hr : Equiv.swap b c * Equiv.swap a b * Equiv.swap b c = Equiv.swap a c := by
      rw [Equiv.swap_mul_swap_mul_swap hab hac, Equiv.swap_comm c a]
    simpa only [futureWordFinSwap, dite_eq_left (show i + 1 < n by omega),
      dite_eq_left (show i + 1 + 1 < n by omega), Equiv.Perm.mul_apply] using
      congrArg (fun π : Equiv.Perm (Fin n) => π x) (hl.trans hr.symm)
  · funext f
    simp only [rootWordAdvance]
    rw [rootWordStep_braid hi]

/-- Both last moves in the neighboring braid are ascending, BBO §5.4, Lemma 5.4. -/
theorem rootWordAllowed_braid_last {n i : ℕ} (s : RootWordState n)
    (ha : rootWordAllowed s i) (hb : rootWordAllowed s (i + 1)) :
    rootWordAllowed (rootWordAdvance (rootWordAdvance s i) (i + 1)) i ∧
      rootWordAllowed (rootWordAdvance (rootWordAdvance s (i + 1)) i) (i + 1) := by
  -- After two swaps, the last pairs carry the original adjacent increasing labels.
  obtain ⟨_, ha⟩ := ha
  obtain ⟨hi, hb⟩ := hb
  constructor <;> refine ⟨by omega, ?_⟩
  · simpa [rootWordAdvance, futureWordFinSwap, show i + 1 < n by omega,
      show i + 1 + 1 < n by omega, Equiv.swap_apply_def, Fin.ext_iff,
      show i ≠ i + 1 + 1 by omega, show i + 1 + 1 ≠ i by omega] using hb
  · simpa [rootWordAdvance, futureWordFinSwap, show i + 1 < n by omega,
      show i + 1 + 1 < n by omega, Equiv.swap_apply_def, Fin.ext_iff,
      show i ≠ i + 1 + 1 by omega, show i + 1 + 1 ≠ i by omega] using ha

/-- One ascending move on the combined state, BBO §5.4, Lemma 5.4. -/
def rootWordRelation {n : ℕ} (s t : RootWordState n) : Prop :=
  ∃ i, rootWordAllowed s i ∧ t = rootWordAdvance s i

/-- Ascending moves decrease the permutation weight, by `permutationWeight_swap_lt`. -/
theorem rootWordRelation_decrease {n : ℕ} {s t : RootWordState n}
    (h : rootWordRelation s t) : permutationWeight t.1 < permutationWeight s.1 := by
  -- An allowed update swaps its increasing adjacent pair.
  obtain ⟨i, ⟨hi, hinc⟩, rfl⟩ := h
  simpa only [rootWordAdvance, futureWordFinSwap, dite_eq_left hi] using
    permutationWeight_swap_lt s.1 (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ by
      change i < i + 1; omega) hinc

/-- Ascending moves on the combined state are locally joinable, BBO §5.4, Lemma 5.4. -/
theorem rootWordRelation_local_join {n : ℕ} {s a b : RootWordState n}
    (ha : rootWordRelation s a) (hb : rootWordRelation s b) :
    ∃ d, ReflTransGen rootWordRelation a d ∧ ReflTransGen rootWordRelation b d := by
  -- Equal choices coincide; separated choices commute; neighbors braid.
  obtain ⟨i, hia, rfl⟩ := ha
  obtain ⟨j, hjb, rfl⟩ := hb
  have hi := hia.choose
  have hj := hjb.choose
  by_cases he : i = j
  · subst j
    exact ⟨_, .refl, .refl⟩
  by_cases hd : i + 1 < j ∨ j + 1 < i
  · refine ⟨rootWordAdvance (rootWordAdvance s i) j, ?_, ?_⟩
    · exact .single ⟨j, rootWordAllowed_after_disjoint hi hj hd s hjb, rfl⟩
    · rw [rootWordAdvance_commute hi hj hd]
      exact .single ⟨i, rootWordAllowed_after_disjoint hj hi (hd.symm) s hia, rfl⟩
  · have hn : i + 1 = j ∨ j + 1 = i := by omega
    rcases hn with rfl | h
    · have hk : i + 2 < n := by omega
      have hm := rootWordAllowed_braid_middle hk s hia hjb
      have hl := rootWordAllowed_braid_last s hia hjb
      refine ⟨rootWordAdvance (rootWordAdvance (rootWordAdvance s i) (i + 1)) i, ?_, ?_⟩
      · exact (ReflTransGen.single ⟨i + 1, hm.1, rfl⟩).tail ⟨i, hl.1, rfl⟩
      · rw [rootWordAdvance_braid hk]
        exact (ReflTransGen.single ⟨i, hm.2, rfl⟩).tail ⟨i + 1, hl.2, rfl⟩
    · subst i
      have hk : j + 2 < n := by omega
      have hm := rootWordAllowed_braid_middle hk s hjb hia
      have hl := rootWordAllowed_braid_last s hjb hia
      refine ⟨rootWordAdvance (rootWordAdvance (rootWordAdvance s (j + 1)) j) (j + 1), ?_, ?_⟩
      · exact (ReflTransGen.single ⟨j, hm.2, rfl⟩).tail ⟨j + 1, hl.2, rfl⟩
      · rw [← rootWordAdvance_braid hk]
        exact (ReflTransGen.single ⟨j + 1, hm.1, rfl⟩).tail ⟨j, hl.1, rfl⟩

/-- Every combined state has a terminal ascending descendant, BBO §5.4, Lemma 5.4. -/
theorem rootWord_terminal_exists {n : ℕ} (s : RootWordState n) :
    ∃ t, ReflTransGen rootWordRelation s t ∧ ∀ u, ¬ rootWordRelation t u := by
  -- Apply ranked termination to the permutation component.
  exact ranked_rewrite_terminal_exists rootWordRelation (fun s => permutationWeight s.1)
    (by intros a b h; exact rootWordRelation_decrease h) s

/-- Terminal descendants agree as combined states, BBO §5.4, Lemma 5.4. -/
theorem rootWord_terminal_unique {n : ℕ} {s a b : RootWordState n}
    (ha : ReflTransGen rootWordRelation s a) (hb : ReflTransGen rootWordRelation s b)
    (hta : ∀ t, ¬ rootWordRelation a t) (htb : ∀ t, ¬ rootWordRelation b t) : a = b := by
  -- Combine strict decrease with the checked local joins.
  exact ranked_rewrite_terminal_unique rootWordRelation (fun s => permutationWeight s.1)
    (by intros a b h; exact rootWordRelation_decrease h)
    (by intros a b c ha hb; exact rootWordRelation_local_join ha hb)
    ha hb hta htb

/-- A terminal combined state has reverse permutation, BBO §5.4, Lemma 5.4. -/
theorem rootWord_terminal_permutation {n : ℕ} (s : RootWordState (n + 1))
    (ht : ∀ t, ¬ rootWordRelation s t) : s.1 = Fin.revPerm := by
  -- An adjacent increase would provide another move.
  apply perm_eq_reverse_of_no_adjacent_increase
  intro i h
  apply ht (rootWordAdvance s i.val)
  refine ⟨i.val, ⟨by omega, ?_⟩, rfl⟩
  convert h using 1 <;> congr 1

/-- Any prescribed first index extends to a terminal trajectory, BBO §5.4, Lemma 5.4. -/
theorem rootWord_first_choice_extends {n i : ℕ} (s : RootWordState n)
    (hi : rootWordAllowed s i) :
    ∃ t, ReflTransGen rootWordRelation (rootWordAdvance s i) t ∧
      ReflTransGen rootWordRelation s t ∧ ∀ u, ¬ rootWordRelation t u := by
  -- Take the selected step and extend its result by ranked termination.
  obtain ⟨t, h, ht⟩ := rootWord_terminal_exists (rootWordAdvance s i)
  exact ⟨t, h, h.head ⟨i, hi, rfl⟩, ht⟩

private theorem swaps_append (n : ℕ) (u v : List ℕ) :
    futureWordFinSwaps n (u ++ v) =
      (futureWordFinSwaps n v).trans (futureWordFinSwaps n u) := by
  -- Move the prefix outside the permutation of the suffix.
  induction u with
  | nil => ext x; rfl
  | cons i u ih =>
    simp only [List.cons_append, futureWordFinSwaps, ih, Equiv.trans_assoc]

private theorem swap_symm (n i : ℕ) :
    (futureWordFinSwap n i).symm = futureWordFinSwap n i := by
  -- Each individual swap is involutive, including the out-of-range identity.
  by_cases h : i + 1 < n <;> simp [futureWordFinSwap, h]

private theorem swaps_reverse (n : ℕ) (w : List ℕ) :
    futureWordFinSwaps n w.reverse = (futureWordFinSwaps n w).symm := by
  -- Reverse the order and invert each factor.
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.reverse_cons, swaps_append, futureWordFinSwaps,
      Equiv.refl_trans, ih, Equiv.symm_trans, swap_symm]

/-- Positive conjugated roots at every step, in the order of BBO (5.3). -/
def RootWordPositive (n : ℕ) (w : List ℕ) : Prop :=
  ∀ (u v : List ℕ) (i : ℕ), w = u ++ i :: v →
    ∃ hi : i + 1 < n,
      futureWordFinSwaps n u ⟨i, by omega⟩ < futureWordFinSwaps n u ⟨i + 1, hi⟩

private noncomputable def wordState {n : ℕ} (w : List ℕ) : RootWordState n :=
  (futureWordFinSwaps n w, fun f =>
    w.reverse.foldl (fun g i => rootWordStep i g) f)

private theorem wordState_snoc {n : ℕ} (w : List ℕ) (i : ℕ) :
    wordState (n := n) (w ++ [i]) = rootWordAdvance (wordState w) i := by
  -- The new update is applied first to the input of the accumulated map.
  simp [wordState, rootWordAdvance, swaps_append, futureWordFinSwaps]
  rfl

private theorem wordState_action {n : ℕ} (w : List ℕ) (f : RootWordPaths n) :
    ((wordState w).2 f).val = pitmanWordAction w.reverse f.val := by
  -- Forget the zero-start proofs in the fold.
  change (w.reverse.foldl (fun g i => rootWordStep i g) f).val = _
  unfold pitmanWordAction
  generalize w.reverse = v
  induction v generalizing f with
  | nil => rfl
  | cons i v ih => exact ih (rootWordStep i f)

private theorem positive_snoc {n : ℕ} {w : List ℕ} {i : ℕ}
    (hw : RootWordPositive n w) (hi : rootWordAllowed (wordState (n := n) w) i) :
    RootWordPositive n (w ++ [i]) := by
  -- A step in the extended word lies either in the old word or at its end.
  intro u v j h
  have hcases := List.append_eq_append_iff.mp h
  rcases hcases with ⟨l, hl, he⟩ | ⟨l, hl, he⟩
  · cases l with
    | nil =>
      simp only [List.append_nil] at hl
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      subst u
      exact hi
    | cons k l =>
      simp at he
  · cases l with
    | nil =>
      simp only [List.append_nil] at hl
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      subst u
      exact hi
    | cons k l =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, _⟩ := he
      exact hw u l j hl

private theorem positive_reachable {n : ℕ} {w : List ℕ} (h : RootWordPositive n w) :
    ReflTransGen rootWordRelation (wordState (n := n) []) (wordState w) := by
  -- Read the prefix conditions as consecutive combined-state moves.
  induction w using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton w i ih =>
    have hp : RootWordPositive n w := by
      intro u v j hj
      exact h u (v ++ [i]) j (by simp [hj, List.append_assoc])
    have hi : rootWordAllowed (wordState (n := n) w) i := h w [] i rfl
    rw [wordState_snoc]
    exact (ih hp).tail ⟨i, hi, rfl⟩

private theorem reachable_word {n : ℕ} {s : RootWordState n} {w : List ℕ}
    (hw : RootWordPositive n w) (h : ReflTransGen rootWordRelation (wordState w) s) :
    ∃ v, RootWordPositive n (w ++ v) ∧ s = wordState (w ++ v) := by
  -- Record each traversed edge by appending its chosen index.
  induction h with
  | refl => exact ⟨[], by simpa using hw, by simp⟩
  | tail _ hstep ih =>
    obtain ⟨v, hv, rfl⟩ := ih
    obtain ⟨i, hi, rfl⟩ := hstep
    exact ⟨v ++ [i], by rw [← List.append_assoc]; exact positive_snoc hv hi,
      by rw [← List.append_assoc, wordState_snoc]⟩

private theorem state_terminal_of_reverse {n : ℕ} (s : RootWordState n)
    (hs : s.1 = Fin.revPerm) : ∀ t, ¬ rootWordRelation s t := by
  -- Reversal strictly decreases at every adjacent pair.
  rintro t ⟨i, ⟨hi, hlt⟩, _⟩
  rw [hs] at hlt
  exact (not_lt_of_ge (Fin.rev_strictAnti (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩
    by exact Nat.lt_succ_self i)).le) hlt

/-- Complete positive words have the canonical path action in BBO §5.4, Lemma 5.4,
using `futureWordFinSwaps_canonical_positive` and `futureWordFinSwaps_canonical_reverse`. -/
theorem pitmanWordAction_eq_canonical_of_positive {n : ℕ} {w : List ℕ}
    (h : RootWordPositive n w) (hw : futureWordFinSwaps n w = Fin.revPerm)
    (f : Fin n → NonnegativePath) (hf : ∀ j, f j 0 = 0) :
    pitmanWordAction w.reverse f = pitmanCanonicalAction f := by
  -- The accepted canonical reversed word reaches a terminal combined state.
  have hc : RootWordPositive n (pitmanCanonicalWord n).reverse :=
    futureWordFinSwaps_canonical_positive n
  have he := rootWord_terminal_unique (positive_reachable h) (positive_reachable hc)
    (state_terminal_of_reverse _ hw)
    (state_terminal_of_reverse _ (futureWordFinSwaps_canonical_reverse n))
  -- Evaluate the identical maps and forget their zero-start proofs.
  let g : RootWordPaths n := ⟨f, hf⟩
  have ha := congrArg (fun s : RootWordState n => (s.2 g).val) he
  have hk := (wordState_action w g).symm.trans
    (ha.trans (wordState_action (pitmanCanonicalWord n).reverse g))
  simpa only [List.reverse_reverse, pitmanCanonicalAction, g] using hk


private theorem positive_reverse {n : ℕ} {w : List ℕ}
    (hw : RootWordPositive n w) (ht : futureWordFinSwaps n w = Fin.revPerm) :
    RootWordPositive n w.reverse := by
  -- A reversed step starts at the complemented permutation after the original step.
  intro u v i h
  have he : w = v.reverse ++ i :: u.reverse := by
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using
      congrArg List.reverse h
  obtain ⟨hi, hinc⟩ := hw v.reverse u.reverse i he
  let p := futureWordFinSwaps n v.reverse
  let a := futureWordFinSwap n i
  let q := futureWordFinSwaps n u
  have hproduct : q.symm.trans (a.trans p) = Fin.revPerm := by
    rw [he, swaps_append, futureWordFinSwaps, swaps_reverse, Equiv.trans_assoc] at ht
    exact ht
  have hlabel (x : Fin n) : q x = (p (a x)).rev := by
    have hx := Equiv.congr_fun hproduct (q x)
    change p (a (q.symm (q x))) = (q x).rev at hx
    rw [Equiv.symm_apply_apply] at hx
    simpa using (congrArg Fin.rev hx).symm
  -- The swap exchanges the endpoints and complement reverses their inequality.
  refine ⟨hi, ?_⟩
  change q ⟨i, by omega⟩ < q ⟨i + 1, hi⟩
  rw [hlabel, hlabel]
  simpa [a, futureWordFinSwap, hi] using Fin.rev_strictAnti hinc

/-- BBO §5.4, Lemma 5.4: any simple positive root can occur as the last
transported root of a complete ascending word, with the canonical Pitman action.
The root coordinates use the prefix swaps of BBO (5.3). -/
theorem exists_positive_rootWord_last {n : ℕ} (j : Fin n) :
    ∃ (u : List ℕ) (i : Fin n),
      RootWordPositive (n + 1) (u ++ [i.val]) ∧
      futureWordFinSwaps (n + 1) (u ++ [i.val]) = Fin.revPerm ∧
      futureWordFinSwaps (n + 1) u i.castSucc = j.castSucc ∧
      futureWordFinSwaps (n + 1) u i.succ = j.succ ∧
      ∀ (f : Fin (n + 1) → NonnegativePath), (∀ k, f k 0 = 0) →
        pitmanWordAction (u ++ [i.val]).reverse f = pitmanCanonicalAction f := by
  -- Start with the reflected index and extend that first move to a terminal state.
  let i := j.rev
  have hi : rootWordAllowed (wordState (n := n + 1) []) i.val :=
    ⟨by omega, Nat.lt_succ_self i.val⟩
  obtain ⟨t, h, _, ht⟩ := rootWord_first_choice_extends _ hi
  rw [← wordState_snoc] at h
  have hp : RootWordPositive (n + 1) ([] ++ [i.val]) :=
    positive_snoc (by simp [RootWordPositive]) hi
  obtain ⟨v, hv, rfl⟩ := reachable_word hp h
  have he : futureWordFinSwaps (n + 1) (i.val :: v) = Fin.revPerm :=
    rootWord_terminal_permutation _ ht
  -- Reverse and complement the trajectory so the chosen index is last.
  have hr : RootWordPositive (n + 1) (v.reverse ++ [i.val]) := by
    simpa only [List.reverse_cons] using positive_reverse (w := i.val :: v) hv he
  have hend : futureWordFinSwaps (n + 1) (v.reverse ++ [i.val]) = Fin.revPerm := by
    rw [← List.reverse_cons]
    rw [swaps_reverse, he, Fin.revPerm_symm]
  -- Evaluate the terminal equation at the swapped endpoints.
  have hswap : futureWordFinSwap (n + 1) i.val = Equiv.swap i.castSucc i.succ := by
    have hib : i.val + 1 < n + 1 := by omega
    simp only [futureWordFinSwap, dite_eq_left hib]
    rfl
  have hterminal := hend
  rw [swaps_append, futureWordFinSwaps, futureWordFinSwaps, Equiv.refl_trans,
    hswap] at hterminal
  have hl := Equiv.congr_fun hterminal i.succ
  have hh := Equiv.congr_fun hterminal i.castSucc
  refine ⟨v.reverse, i, hr, hend, ?_, ?_, pitmanWordAction_eq_canonical_of_positive hr hend⟩
  · simpa [Fin.rev_succ, i] using hl
  · simpa [Fin.rev_castSucc, i] using hh

end PathLaws.DL
