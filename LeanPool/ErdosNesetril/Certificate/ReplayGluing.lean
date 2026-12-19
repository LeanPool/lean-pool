/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.GluingRecipes

/-! List-based computations for replaying certificate gluing in the kernel. -/

@[expose] public section

namespace EN.Certificate

/-- Enumerate active positions in order without eliminating a multiset quotient. -/
def activeList {n : ℕ} (status : Fin n → Bool) : List (ActivePositions status) :=
  (List.finRange n).filterMap fun i =>
    if h : status i = true then some ⟨i, h⟩ else none

theorem mem_activeList {n : ℕ} (status : Fin n → Bool) (i : ActivePositions status) :
    i ∈ activeList status := by
  apply List.mem_filterMap.2
  exact ⟨i.val, List.mem_finRange i.val, by simp [i.property]⟩

theorem activeList_nodup {n : ℕ} (status : Fin n → Bool) : (activeList status).Nodup := by
  apply (List.nodup_finRange n).filterMap
  intro a b c ha hb
  split at ha <;> split at hb <;> simp_all only [Option.mem_def, Option.some.injEq,
    reduceCtorEq, Subtype.ext_iff]

theorem activeList_length {n : ℕ} (status : Fin n → Bool) :
    (activeList status).length = Fintype.card (ActivePositions status) := by
  classical
  have he : (activeList status).toFinset = Finset.univ := by
    ext i
    simp [mem_activeList]
  rw [← List.toFinset_card_of_nodup (activeList_nodup status), he]
  rfl

/-- Number a finite type by its position in the supplied list enumeration. -/
def listNumbering {A : Type} [Fintype A] [LinearOrder A] (l : List A)
    (hn : l.Nodup) (hm : ∀ i, i ∈ l) (hc : l.length = Fintype.card A) :
    A ≃ Fin (Fintype.card A) :=
  (hn.getEquivOfForallMemList _ hm).symm.trans (finCongr hc)

/-- An executable equivalence obtained from the ordered list of active positions. -/
def activeNumbering {n : ℕ} (status : Fin n → Bool) :
    ActivePositions status ≃ Fin (Fintype.card (ActivePositions status)) :=
  listNumbering (activeList status) (activeList_nodup status) (mem_activeList status)
    (activeList_length status)

/-- The replay enumeration uses the same ordering as the reference checker. -/
theorem activeList_eq_sort {n : ℕ} (status : Fin n → Bool) :
    activeList status = (Finset.univ : Finset (ActivePositions status)).sort (· ≤ ·) := by
  have hp := (List.perm_ext_iff_of_nodup (activeList_nodup status)
    ((Finset.univ : Finset (ActivePositions status)).sort_nodup (· ≤ ·))).2
      (fun i => iff_of_true (mem_activeList status i) (Finset.mem_sort _ |>.2 (Finset.mem_univ i)))
  apply hp.eq_of_pairwise' (r := (· ≤ ·)) _ (Finset.pairwise_sort _ _)
  apply (List.pairwise_le_finRange n).filterMap
  intro a b hab x hx y hy
  split at hx <;> split at hy <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst x
  subst y
  exact hab

theorem activeNumbering_eq {n : ℕ} (status : Fin n → Bool) :
    activeNumbering status = numbering (ActivePositions status) := by
  change listNumbering (activeList status) _ _ _ =
    listNumbering ((Finset.univ : Finset (ActivePositions status)).sort (· ≤ ·))
      (Finset.sort_nodup _ _) (fun _ => by simp) (Finset.length_sort _)
  congr 1
  exact activeList_eq_sort status

/-- A canonical key computed by trying each permutation of the labelled positions. -/
def replayKey {n : Fin 6} (T : LabelledPattern (n.val + 2)) : List Nat :=
  let key (p : Equiv.Perm (Fin (n.val + 2))) := keyWithMask T (permuteMaskFast T.mask p) p
  ((permList n).map key).foldl min (key (Equiv.refl _))

theorem replayKey_eq {n : Fin 6} (T : LabelledPattern (n.val + 2)) :
    replayKey T = T.key (canonicalPerm T) := by
  have hk (p : Equiv.Perm (Fin (n.val + 2))) :
      keyWithMask T (permuteMaskFast T.mask p) p = T.key p :=
    keyWithMask_eq T _ p (permuteMaskFast_eq _ _).symm
  unfold replayKey
  simp only [hk]
  obtain ⟨hm, hmin⟩ := listMinimum_spec ((permList n).map T.key) (T.key (Equiv.refl _))
  apply le_antisymm
  · apply hmin
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, mem_permList _ _, rfl⟩)
  · rcases List.mem_cons.mp hm with he | he
    · rw [he]
      exact canonicalPerm_min _ _
    · obtain ⟨p, _, hp⟩ := List.mem_map.mp he
      rw [← hp]
      exact canonicalPerm_min _ _

/-- Numeric data for a labelled graph before canonicalization. The ordered
endpoints are retained so checking this intermediate result is inexpensive. -/
structure ReplayLabel where
  /-- The encoded adjacency of the active positions. -/
  mask : ℕ
  /-- The two active endpoint indices of the first mark. -/
  firstMark : ℕ × ℕ
  /-- The two active endpoint indices of the second mark. -/
  secondMark : ℕ × ℕ
  /-- The attached leaf counts indexed by active position. -/
  leaves : Array ℕ
  deriving DecidableEq, Inhabited

/-- Serialize the mask, marked endpoints and leaf counts of a labelled pattern. -/
def ReplayLabel.ofLabel {n : Fin 6} (T : LabelledPattern (n.val + 2)) : ReplayLabel :=
  ⟨T.mask.val, (T.firstMark.1.val, T.firstMark.2.val),
    (T.secondMark.1.val, T.secondMark.2.val), Array.ofFn fun i => (T.leaves i).val⟩

/-- Decode a replay label as finite positions at the given active size. -/
def ReplayLabel.toLabel (n : Fin 6) (p : ReplayLabel) : LabelledPattern (n.val + 2) :=
  ⟨Fin.ofNat _ p.mask, (Fin.ofNat _ p.firstMark.1, Fin.ofNat _ p.firstMark.2),
    (Fin.ofNat _ p.secondMark.1, Fin.ofNat _ p.secondMark.2),
    fun i => Fin.ofNat _ p.leaves[i.val]!⟩

theorem ReplayLabel.toLabel_ofLabel {n : Fin 6} (T : LabelledPattern (n.val + 2)) :
    (ReplayLabel.ofLabel T).toLabel n = T := by
  cases T with
  | mk mask firstMark secondMark leaves =>
    simp only [toLabel, ofLabel, Fin.ofNat_val_eq_self, Prod.eta]
    congr 1
    funext i
    rw [getElem!_pos _ _ (by simp)]
    simp [Fin.eta]

/-- Read the key of a labelled pattern without evaluating the hash-map cache. -/
def replaySerializeData {n : Fin 6} (T : LabelledPattern (n.val + 2)) : Option PatternKey :=
  match replayKey T with
  | m :: i :: j :: leaves => some ⟨n.val + 2, m, i, j, leaves.toArray⟩
  | _ => none

/-- Compute the optional canonical key of a replay label. -/
def replaySerialize {n : Fin 6} (p : CertifiedLabel n) : Option PatternKey :=
  replaySerializeData p.data

theorem replaySerializeData_eq_cached {n : Fin 6} (T : LabelledPattern (n.val + 2)) :
    replaySerializeData T = cachedSerialize (allMaskCaches n) T := by
  unfold replaySerializeData cachedSerialize
  rw [allMaskCaches_eq, cachedKey_eq, replayKey_eq]
  rfl

theorem replaySerialize_eq {n : Fin 6} (p : CertifiedLabel n) :
    replaySerialize p = some (serialize p.pattern) := by
  exact (replaySerializeData_eq_cached p.data).trans (CertifiedLabel.key_eq p)

namespace RootedFlag

variable {r x y : ℕ} {σ : SimpleGraph (Fin r)} [DecidableRel σ.Adj]
  {status : Fin r → Bool}

/-- Project the gluing completions to numeric data before minimizing their keys. -/
def replayGluingInputs (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y)) :
    Option (List (Fin 6 × ReplayLabel)) := do
  let recipe ← gluingRecipeWithNumbering F G (activeNumbering _) (activeNumbering _)
    (activeNumbering _)
  return recipe.map fun p => (p.1, ReplayLabel.ofLabel p.2.data)

/-- Compute the canonical keys of a list of numeric gluing completions. -/
def replayGluingKeys (inputs : List (Fin 6 × ReplayLabel)) : List PatternKey :=
  inputs.map fun (n, p) => (replaySerializeData (p.toLabel n)).getD ⟨0, 0, 0, 0, #[]⟩

/-- A gluing recipe using explicit lists and permutation search. -/
def replayGluing (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y)) :
    Option (List PatternKey) := do
  let recipe ← gluingRecipeWithNumbering F G (activeNumbering _) (activeNumbering _)
    (activeNumbering _)
  return recipe.map fun p => (replaySerialize p.2).getD ⟨0, 0, 0, 0, #[]⟩

theorem replayGluing_eq (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y)) :
    replayGluing F G = (replayGluingInputs F G).map replayGluingKeys := by
  unfold replayGluing replayGluingInputs
  cases gluingRecipeWithNumbering F G (activeNumbering _) (activeNumbering _) (activeNumbering _)
  · rfl
  · simp [replayGluingKeys, List.map_map, Function.comp_def, ReplayLabel.toLabel_ofLabel,
      replaySerialize]

theorem replayGluing_density [Nonempty (Fin r)] {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y))
    (keys : List PatternKey) (h : replayGluing F G = some keys) :
    ∃ ps : List Pattern, ps.map serialize = keys ∧
      (ps.map fun p => tK p H w D).sum = labelledGluingDensity H w D F G := by
  unfold replayGluing at h
  simp only [activeNumbering_eq, gluingRecipeWithNumbering_eq] at h
  cases hr : gluingRecipe F G with
  | none => simp [hr] at h
  | some labels =>
    rw [hr] at h
    change some (labels.map (fun p => (replaySerialize p.2).getD ⟨0, 0, 0, 0, #[]⟩)) =
      some keys at h
    simp only [replaySerialize_eq, Option.getD_some] at h
    refine ⟨labels.map (fun p => p.2.pattern), ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def] using Option.some.inj h
    · simpa [List.map_map, Function.comp_def] using gluingRecipe_density H w D F G labels hr

end RootedFlag

end EN.Certificate
