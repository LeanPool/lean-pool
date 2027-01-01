/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayDataCore
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms

/-! Check the full rational coefficient sum in independently agreed batches.
After a merge has been verified, subsequent merges can consume its checked
output directly. -/

@[expose] public section

namespace EN.Certificate

@[inherit_doc DataOnlyMerge.replayPatternOrderKey]
abbrev replayPatternOrderKey (p : PatternKey) : ℕ :=
  DataOnlyMerge.replayPatternOrderKey p

@[inherit_doc DataOnlyMerge.replayPatternDescending]
abbrev replayPatternDescending (p q : PatternKey) : Bool :=
  DataOnlyMerge.replayPatternDescending p q

/-- Equality of the coefficients of two replays, including coefficients
outside both supports. -/
def ReplayCoefficientsEq (u v : ReplayTerms) : Prop :=
  ∀ p, sparseCoefficient p u = sparseCoefficient p v

theorem ReplayCoefficientsEq.refl (u : ReplayTerms) : ReplayCoefficientsEq u u := fun _ => rfl

theorem ReplayCoefficientsEq.trans {u v w : ReplayTerms}
    (h₁ : ReplayCoefficientsEq u v) (h₂ : ReplayCoefficientsEq v w) :
    ReplayCoefficientsEq u w := fun p => (h₁ p).trans (h₂ p)

private theorem replayCoefficient_append (p : PatternKey) (u v : ReplayTerms) :
    sparseCoefficient p (u ++ v) = sparseCoefficient p u + sparseCoefficient p v := by
  simp [sparseCoefficient]

theorem ReplayCoefficientsEq.append {u u' v v' : ReplayTerms}
    (hu : ReplayCoefficientsEq u u') (hv : ReplayCoefficientsEq v v') :
    ReplayCoefficientsEq (u ++ v) (u' ++ v') := by
  intro p
  rw [replayCoefficient_append, replayCoefficient_append, hu p, hv p]

theorem replayCoefficientsEq_merge (le : PatternKey → PatternKey → Bool)
    (u v rows : ReplayTerms)
    (h : replayCollect le (u ++ v) = rows) :
    ReplayCoefficientsEq (u ++ v) rows := by
  intro p
  rw [← h, coefficient_replayCollect]

theorem replayCoefficientsEq_collect (le : PatternKey → PatternKey → Bool) (u rows : ReplayTerms)
    (h : replayCollect le u = rows) : ReplayCoefficientsEq u rows := by
  intro p
  rw [← h, coefficient_replayCollect]

theorem replayCoefficientsEq_map {A : Type*} (l : List A) (f g : A → ReplayTerms)
    (h : ∀ a ∈ l, ReplayCoefficientsEq (f a) (g a)) :
    ReplayCoefficientsEq (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact ReplayCoefficientsEq.refl []
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a (List.mem_cons_self ..)).append (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem ReplayCoefficientsEq.scale {u v : ReplayTerms} (h : ReplayCoefficientsEq u v) (q : ℚ) :
    ReplayCoefficientsEq (scaleReplayTerms q u) (scaleReplayTerms q v) := by
  intro p
  simp only [scaleReplayTerms, sparseCoefficient_scale, h p]

theorem scaleReplayTerms_one (terms : ReplayTerms) : scaleReplayTerms 1 terms = terms := by
  induction terms with
  | nil => rfl
  | cons a ts ih =>
    rcases a with ⟨p, q⟩
    simp only [scaleReplayTerms, List.map_cons, one_mul] at ih ⊢
    rw [ih]

theorem evaluate_replayCoefficientsEq {u v : ReplayTerms} (h : ReplayCoefficientsEq u v)
    (t : Pattern → ℝ) : evaluate (replayTermsTable u) t = evaluate (replayTermsTable v) t := by
  unfold evaluate
  apply Finset.sum_congr rfl
  intro K _
  rw [coefficient_replayTermsTable, coefficient_replayTermsTable, h (serialize K)]

@[inherit_doc DataOnlyMerge.mergeCollected]
abbrev mergeCollected (le : PatternKey → PatternKey → Bool) : ℕ → ReplayTerms → ReplayTerms →
    ReplayTerms :=
  DataOnlyMerge.mergeCollected le

private theorem replayCoefficient_cons (p : PatternKey) (a : PatternKey × ℚ) (u : ReplayTerms) :
    sparseCoefficient p (a :: u) = (if a.1 = p then a.2 else 0) + sparseCoefficient p u := rfl

theorem mergeCollected_coefficient (le : PatternKey → PatternKey → Bool) (fuel : ℕ)
    (u v : ReplayTerms) (p : PatternKey) :
    sparseCoefficient p (mergeCollected le fuel u v) =
      sparseCoefficient p u + sparseCoefficient p v := by
  induction fuel generalizing u v with
  | zero => exact replayCoefficient_append p u v
  | succ fuel ih =>
    cases u with
    | nil => simp [DataOnlyMerge.mergeCollected, sparseCoefficient]
    | cons a u =>
      cases v with
      | nil => simp [DataOnlyMerge.mergeCollected, sparseCoefficient]
      | cons b v =>
        dsimp only [mergeCollected, DataOnlyMerge.mergeCollected]
        split
        · rename_i hab
          simp only [replayCoefficient_cons, ih]
          rw [← hab]
          split <;> ring
        · split <;> simp only [replayCoefficient_cons, ih] <;> ring

theorem replayCoefficientsEq_mergeCollected (le : PatternKey → PatternKey → Bool)
    (u v rows : ReplayTerms) (h : mergeCollected le (u.length + v.length) u v = rows) :
    ReplayCoefficientsEq (u ++ v) rows := by
  intro p
  rw [← h, mergeCollected_coefficient, replayCoefficient_append]

theorem mem_mergeCollected_keys (le : PatternKey → PatternKey → Bool) (fuel : ℕ)
    (u v : ReplayTerms) (p : PatternKey) :
    p ∈ (mergeCollected le fuel u v).map Prod.fst ↔ p ∈ u.map Prod.fst ∨ p ∈ v.map Prod.fst := by
  induction fuel generalizing u v with
  | zero => simp [DataOnlyMerge.mergeCollected]
  | succ fuel ih =>
    cases u with
    | nil => simp [DataOnlyMerge.mergeCollected]
    | cons a u =>
      cases v with
      | nil => simp [DataOnlyMerge.mergeCollected]
      | cons b v =>
        dsimp only [mergeCollected, DataOnlyMerge.mergeCollected]
        split
        · rename_i hab
          simp only [List.map_cons, List.mem_cons, ih, ← hab]
          tauto
        · split <;> simp only [List.map_cons, List.mem_cons, ih] <;> tauto

private theorem mem_combineHead_keys (out : ReplayTerms) (term : PatternKey × ℚ) (p : PatternKey) :
    p ∈ (combineHead out term).map Prod.fst ↔ p ∈ out.map Prod.fst ∨ p = term.1 := by
  cases out with
  | nil => simp [combineHead]
  | cons head rest =>
    by_cases he : head.1 = term.1 <;> simp [combineHead, he] <;> tauto

private theorem mem_foldl_combineHead_keys (terms out : ReplayTerms) (p : PatternKey) :
    p ∈ (terms.foldl combineHead out).map Prod.fst ↔ p ∈ out.map Prod.fst ∨ p ∈ terms.map
      Prod.fst := by
  induction terms generalizing out with
  | nil => simp
  | cons term terms ih =>
    simp only [List.foldl_cons, ih, mem_combineHead_keys, List.map_cons, List.mem_cons]
    tauto

theorem mem_replayCollect_keys (le : PatternKey → PatternKey → Bool) (u : ReplayTerms) (p :
    PatternKey) :
    p ∈ (replayCollect le u).map Prod.fst ↔ p ∈ u.map Prod.fst := by
  rw [replayCollect, mem_foldl_combineHead_keys]
  simp only [List.map_nil, List.not_mem_nil, false_or]
  exact ((replaySort_perm _ _ _).map Prod.fst).mem_iff

/-- Two lists contain the same keys, including rows with a zero coefficient. -/
def ReplaySameKeys (u v : ReplayTerms) : Prop :=
  ∀ p, p ∈ u.map Prod.fst ↔ p ∈ v.map Prod.fst

theorem ReplaySameKeys.trans {u v w : ReplayTerms} (hu : ReplaySameKeys u v)
    (hv : ReplaySameKeys v w) : ReplaySameKeys u w := fun p => (hu p).trans (hv p)

theorem ReplaySameKeys.append {u u' v v' : ReplayTerms} (hu : ReplaySameKeys u u')
    (hv : ReplaySameKeys v v') : ReplaySameKeys (u ++ v) (u' ++ v') := by
  intro p
  simp only [List.map_append, List.mem_append, hu p, hv p]

theorem replaySameKeys_collect (le : PatternKey → PatternKey → Bool) (u rows : ReplayTerms)
    (h : replayCollect le u = rows) : ReplaySameKeys u rows :=
  fun p => h ▸ (mem_replayCollect_keys le u p).symm

theorem replaySameKeys_mergeCollected (le : PatternKey → PatternKey → Bool) (u v rows : ReplayTerms)
    (h : mergeCollected le (u.length + v.length) u v = rows) : ReplaySameKeys (u ++ v) rows := by
  intro p
  rw [← h, mem_mergeCollected_keys, List.map_append, List.mem_append]

@[inherit_doc DataOnlyMerge.mergeCollectedSlices]
abbrev mergeCollectedSlices (le : PatternKey → PatternKey → Bool) :
    List (ℕ × ℕ) → ReplayTerms → ReplayTerms → ReplayTerms :=
  DataOnlyMerge.mergeCollectedSlices le

theorem mergeCollectedSlices_coefficient (le : PatternKey → PatternKey → Bool)
    (schedule : List (ℕ × ℕ)) (u v : ReplayTerms) (p : PatternKey) :
    sparseCoefficient p (mergeCollectedSlices le schedule u v) =
      sparseCoefficient p u + sparseCoefficient p v := by
  induction schedule generalizing u v with
  | nil => exact replayCoefficient_append p u v
  | cons tile schedule ih =>
    obtain ⟨a, b⟩ := tile
    simp only [DataOnlyMerge.mergeCollectedSlices,
      replayCoefficient_append, mergeCollected_coefficient, ih]
    calc
      _ = (sparseCoefficient p (u.take a) + sparseCoefficient p (u.drop a)) +
          (sparseCoefficient p (v.take b) + sparseCoefficient p (v.drop b)) := by ring
      _ = _ := by rw [← replayCoefficient_append, ← replayCoefficient_append, List.take_append_drop,
        List.take_append_drop]

theorem mem_mergeCollectedSlices_keys (le : PatternKey → PatternKey → Bool)
    (schedule : List (ℕ × ℕ)) (u v : ReplayTerms) (p : PatternKey) :
    p ∈ (mergeCollectedSlices le schedule u v).map Prod.fst ↔ p ∈ u.map Prod.fst ∨ p ∈ v.map
      Prod.fst := by
  induction schedule generalizing u v with
  | nil => simp [DataOnlyMerge.mergeCollectedSlices]
  | cons tile schedule ih =>
    obtain ⟨a, b⟩ := tile
    simp only [DataOnlyMerge.mergeCollectedSlices, List.map_append, List.mem_append,
      mem_mergeCollected_keys, ih]
    have hu : p ∈ (u.take a).map Prod.fst ∨ p ∈ (u.drop a).map Prod.fst ↔ p ∈ u.map Prod.fst := by
      rw [← List.mem_append, ← List.map_append, List.take_append_drop]
    have hv : p ∈ (v.take b).map Prod.fst ∨ p ∈ (v.drop b).map Prod.fst ↔ p ∈ v.map Prod.fst := by
      rw [← List.mem_append, ← List.map_append, List.take_append_drop]
    tauto

theorem replayCoefficientsEq_mergeSlices (le : PatternKey → PatternKey → Bool)
    (schedule : List (ℕ × ℕ)) (u v rows : ReplayTerms) (h : mergeCollectedSlices le schedule u v
      = rows) :
    ReplayCoefficientsEq (u ++ v) rows := by
  intro p
  rw [← h, mergeCollectedSlices_coefficient, replayCoefficient_append]

theorem replaySameKeys_mergeSlices (le : PatternKey → PatternKey → Bool)
    (schedule : List (ℕ × ℕ)) (u v rows : ReplayTerms) (h : mergeCollectedSlices le schedule u v
      = rows) :
    ReplaySameKeys (u ++ v) rows := by
  intro p
  rw [← h, mem_mergeCollectedSlices_keys, List.map_append, List.mem_append]

/-- Check strict descent by comparing successive keys. -/
def replayKeysDescending : List PatternKey → Bool
  | a :: b :: rest => decide (replayPatternOrderKey b < replayPatternOrderKey a) &&
      replayKeysDescending (b :: rest)
  | _ => true

theorem replayKeysDescending_pairwise (keys : List PatternKey) (h : replayKeysDescending keys =
    true) :
    keys.Pairwise (fun a b => replayPatternOrderKey b < replayPatternOrderKey a) := by
  induction keys with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      obtain ⟨hab, hb⟩ := Bool.and_eq_true_iff.mp h
      have htail := ih hb
      refine List.pairwise_cons.mpr ⟨fun k hk => ?_, htail⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact of_decide_eq_true hab
      · exact ((List.pairwise_cons.mp htail).1 k hk).trans (of_decide_eq_true hab)

theorem replayKeysDescending_nodup (keys : List PatternKey) (h : replayKeysDescending keys = true) :
    keys.Nodup := by
  apply (replayKeysDescending_pairwise keys h).imp
  intro a b hlt (heq : a = b)
  exact (ne_of_lt hlt) (congrArg replayPatternOrderKey heq.symm)

/-- Insert all catalogue keys into the merge support with coefficient zero. -/
def zeroReplayRows (keys : List PatternKey) : ReplayTerms :=
  keys.map fun k => (k, 0)

theorem zeroReplayRows_coefficient (keys : List PatternKey) (p : PatternKey) :
    sparseCoefficient p (zeroReplayRows keys) = 0 := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    change sparseCoefficient p ((key, 0) :: zeroReplayRows keys) = 0
    rw [replayCoefficient_cons, ih]
    simp

theorem replayCoefficientsEq_append_zeroRows (source : ReplayTerms) (keys : List PatternKey) :
    ReplayCoefficientsEq source (source ++ zeroReplayRows keys) := by
  intro p
  rw [replayCoefficient_append, zeroReplayRows_coefficient, add_zero]

theorem replayZeroRows_keys (keys : List PatternKey) : (zeroReplayRows keys).map Prod.fst = keys
    := by
  simp [zeroReplayRows, List.map_map, Function.comp_def]

end EN.Certificate
