/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ObjectiveExpansion
public import LeanPool.ErdosNesetril.Certificate.CachedDegree
public import Mathlib.Data.Finset.Sort

/-! Labelled recipes for the coefficients of the objective in Lemma 3.4(iv).
The recipes use exactly the mask families in the proof of the loss formula. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- Labelled data with the size, connectedness, and mark conditions of
Definition 3.1. -/
structure CertifiedLabel (n : Fin 6) where
  /-- The labelled pattern whose encoding and size are certified. -/
  data : LabelledPattern (n.val + 2)
  sizeValid : n.val + 2 + ∑ i, (data.leaves i).val ≤ 7
  connected : data.activeConnected
  firstAdjacent : data.adjacent data.firstMark.1 data.firstMark.2 = true
  secondAdjacent : data.adjacent data.secondMark.1 data.secondMark.2 = true

/-- The valid reduced pattern certified by this label. -/
def CertifiedLabel.pattern {n : Fin 6} (p : CertifiedLabel n) : Pattern :=
  canonicalPattern p.data p.sizeValid p.connected p.firstAdjacent p.secondAdjacent

/-- The canonical serialization of the certified pattern. -/
def CertifiedLabel.key {n : Fin 6} (caches : ∀ n : Fin 6, MaskCache n)
    (p : CertifiedLabel n) : Option PatternKey :=
  cachedSerialize (caches n) p.data

theorem CertifiedLabel.key_eq {n : Fin 6} (p : CertifiedLabel n) :
    p.key allMaskCaches = some (serialize p.pattern) := by
  rw [CertifiedLabel.key, allMaskCaches_eq]
  exact cachedSerialize_eq _ _ _ _ _

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (w : Edge H → ℝ) (D : ℕ)

omit [DecidableEq V] in
theorem CertifiedLabel.density_eq {n : Fin 6} (p : CertifiedLabel n) :
    tK p.pattern H w D =
      density H w D p.data.adjacent p.data.firstMark p.data.secondMark
        (fun i => (p.data.leaves i).val) :=
  density_canonical H w D _ _ _ _ _

/-- Inserting a bounded leaf vector leaves mask adjacency unchanged. -/
def labelWithLeaves {n : Fin 6} (mask : ActiveMask n)
    (p q : Fin (n.val + 2) × Fin (n.val + 2)) (leaves : Fin (n.val + 2) → ℕ)
    (fits : n.val + 2 + ∑ i, leaves i ≤ 7)
    (conn : Stability.ConnectedAdj (maskAdj mask))
    (hp : maskAdj mask p.1 p.2 = true) (hq : maskAdj mask q.1 q.2 = true) :
    CertifiedLabel n where
  data := ⟨mask, p, q, fun i => ⟨leaves i, by
    have hle : leaves i ≤ ∑ j, leaves j :=
      Finset.single_le_sum (f := leaves) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega⟩⟩
  sizeValid := fits
  connected := conn
  firstAdjacent := hp
  secondAdjacent := hq

omit [DecidableEq V] in
theorem labelWithLeaves_density {n : Fin 6} (mask : ActiveMask n)
    (p q : Fin (n.val + 2) × Fin (n.val + 2)) (leaves : Fin (n.val + 2) → ℕ)
    (fits conn hp hq) :
    tK (labelWithLeaves mask p q leaves fits conn hp hq).pattern H w D =
      density H w D (maskAdj mask) p q leaves :=
  CertifiedLabel.density_eq H w D _

/-- Construct the labelled pattern for a deletion term in the weighted objective. -/
def deletionLabel (leaves : Fin 4 → Nat) (fits : 4 + ∑ i, leaves i ≤ 7)
    (m : {m // m ∈ deletedMasks}) : CertifiedLabel 2 :=
  let marks := (Finset.mem_filter.mp m.property).2
  labelWithLeaves m.val (0, 1) (2, 3) leaves fits
    (deletedMasks_connected m.val m.property) marks.1 marks.2.1

/-- Construct the labelled pattern for a survival term with the given boundary attachments. -/
def survivalLabel (k : Fin 3) (parents : Fin k.val → Fin 4)
    (hk : 1 ≤ k.val) (hp : ∀ j, parents j = 2 ∨ parents j = 3)
    (leaves : Fin 4 → Nat) (fits : 4 + k.val + ∑ i, leaves i ≤ 7)
    (m : {m // m ∈ survivingMasks k parents}) : CertifiedLabel (momentSize k) :=
  let marks := (Finset.mem_filter.mp m.property).2
  labelWithLeaves m.val (baseMark k (0, 1)) (baseMark k (2, 3)) (extendLeaves k leaves)
    (by
      rw (occs := .pos [1]) [momentSize_eq]
      simp only [extendLeaves]
      have h := (finCongr (momentSize_eq k)).sum_comp
        (Fin.append leaves (fun _ : Fin k.val => 0))
      rw [show (∑ i : MomentPositions k, Fin.append leaves (fun _ : Fin k.val => 0)
        (i.cast (momentSize_eq k))) = _ from h, Fin.sum_univ_add]
      simpa using fits)
    (survivingMasks_connected k parents hk hp m.val m.property) marks.1 marks.2.1

/-- Construct the base pattern used by a constant objective term. -/
def constantLabel : CertifiedLabel 0 :=
  labelWithLeaves 1 (0, 1) (0, 1) (fun _ => 0) (by decide)
    (by decide) (by decide) (by decide)

/-- A labelled certificate pattern with its rational coefficient. -/
abbrev LabelTerm := (Σ n : Fin 6, CertifiedLabel n) × ℚ

/-- Enumerate a mask family in increasing order by scanning the finite range. -/
def orderedMasks {n : Fin 6} (S : Finset (ActiveMask n)) : List {m // m ∈ S} :=
  (List.finRange _).filterMap fun m => if h : m ∈ S then some ⟨m, h⟩ else none

theorem orderedMasks_eq_sort {n : Fin 6} (S : Finset (ActiveMask n)) :
    orderedMasks S = S.attach.sort (· ≤ ·) := by
  have hm (m : {m // m ∈ S}) : m ∈ orderedMasks S := by
    apply List.mem_filterMap.mpr
    exact ⟨m.val, List.mem_finRange _, by simp [m.property]⟩
  have hn : (orderedMasks S).Nodup := by
    apply (List.nodup_finRange _).filterMap
    intro a b c ha hb
    split at ha <;> split at hb <;> simp_all only [Option.mem_def, Option.some.injEq,
      reduceCtorEq, Subtype.ext_iff]
  have hp := (List.perm_ext_iff_of_nodup hn (S.attach.sort_nodup (· ≤ ·))).mpr
    (fun m => iff_of_true (hm m) (Finset.mem_sort _ |>.mpr (Finset.mem_attach S m)))
  apply hp.eq_of_pairwise' (r := (· ≤ ·)) _ (Finset.pairwise_sort _ _)
  apply (List.pairwise_le_finRange _).filterMap
  intro a b hab x hx y hy
  split at hx <;> split at hy <;>
    simp_all only [Option.some.injEq, reduceCtorEq]
  subst x
  subst y
  exact hab

/-- Pair each label with its coefficient and collect the resulting terms. -/
def weightedTerms (n : Fin 6) (S : Finset (ActiveMask n))
    (label : {a // a ∈ S} → CertifiedLabel n) (c : ℚ) : List LabelTerm :=
  (orderedMasks S).map (fun a => (⟨n, label a⟩, c))

/-- Generate the deletion part of the loss objective. -/
def del (leaves : Fin 4 → ℕ) (fits : 4 + ∑ i, leaves i ≤ 7) (c : ℚ) :
    List LabelTerm :=
  weightedTerms 2 deletedMasks (deletionLabel leaves fits) c

/-- Generate the survival part of the loss objective. -/
def surv (k : Fin 3) (parents : Fin k.val → Fin 4)
    (hk : 1 ≤ k.val) (hp : ∀ j, parents j = 2 ∨ parents j = 3)
    (leaves : Fin 4 → ℕ) (fits : 4 + k.val + ∑ i, leaves i ≤ 7) (c : ℚ) :
    List LabelTerm :=
  weightedTerms (momentSize k) (survivingMasks k parents)
    (survivalLabel k parents hk hp leaves fits) c

/-- Every summand of the loss expansion, carrying its admissibility proof. -/
def objectiveRecipe : List LabelTerm :=
  [(⟨0, constantLabel⟩, -5 / 2)] ++
  del leaves₀ (by decide) 1 ++
  del (leaves₁ 2) (by decide) (1 / 2) ++
  del (leaves₁ 3) (by decide) (1 / 2) ++
  del (leaves₂ 2 2) (by decide) 1 ++
  del (leaves₂ 3 3) (by decide) 1 ++
  del (leaves₂ 2 3) (by decide) 2 ++
  surv 1 (fun _ => 2) (by decide) (by decide) leaves₀ (by decide) (-1 / 2) ++
  surv 1 (fun _ => 3) (by decide) (by decide) leaves₀ (by decide) (-1 / 2) ++
  surv 1 (fun _ => 2) (by decide) (by decide) (leaves₁ 2) (by decide) (-2) ++
  surv 1 (fun _ => 2) (by decide) (by decide) (leaves₁ 3) (by decide) (-2) ++
  surv 1 (fun _ => 3) (by decide) (by decide) (leaves₁ 2) (by decide) (-2) ++
  surv 1 (fun _ => 3) (by decide) (by decide) (leaves₁ 3) (by decide) (-2) ++
  surv 2 ![2, 2] (by decide) (by decide) leaves₀ (by decide) (-1) ++
  surv 2 ![2, 3] (by decide) (by decide) leaves₀ (by decide) (-1) ++
  surv 2 ![3, 2] (by decide) (by decide) leaves₀ (by decide) (-1) ++
  surv 2 ![3, 3] (by decide) (by decide) leaves₀ (by decide) (-1)

/-- The objective before combining terms with the same canonical pattern. -/
def objectivePatternTerms : List (Pattern × ℚ) :=
  objectiveRecipe.map (fun (p, c) => (p.2.pattern, c))

/-- Compute the sparse objective coefficients using the verified label cache. -/
def checkedObjective : Option (Std.HashMap PatternKey ℚ) := do
  let caches := allMaskCaches
  let terms ← objectiveRecipe.mapM (fun (p, c) => (p.2.key caches).map (fun key => (key, c)))
  return terms.foldl addSparseTerm ∅

/-- Evaluate a labelled rational term in the weighted host graph. -/
noncomputable def termValue (term : LabelTerm) : ℝ :=
  (term.2 : ℝ) * tK term.1.2.pattern H w D

private theorem weightedTerms_value (n : Fin 6) (S : Finset (ActiveMask n))
    (label : {a // a ∈ S} → CertifiedLabel n) (c : ℚ)
    (f : ActiveMask n → ℝ) (hf : ∀ a, tK (label a).pattern H w D = f a.val) :
    ((weightedTerms n S label c).map (termValue H w D)).sum = (c : ℝ) * ∑ a ∈ S, f a := by
  simp only [weightedTerms, orderedMasks_eq_sort, List.map_map]
  rw [← List.sum_toFinset _ (S.attach.sort_nodup (· ≤ ·)), Finset.sort_toFinset, Finset.mul_sum,
    ← Finset.sum_attach S (fun a => (c : ℝ) * f a)]
  exact Finset.sum_congr rfl fun a _ => by simp [termValue, hf]

private theorem del_value (leaves : Fin 4 → ℕ) (fits : 4 + ∑ i, leaves i ≤ 7) (c : ℚ) :
    ((del leaves fits c).map (termValue H w D)).sum = (c : ℝ) * deletedMoment H w D leaves := by
  apply weightedTerms_value
  intro a
  exact labelWithLeaves_density H w D _ _ _ _ _ _ _ _

private theorem surv_value (k : Fin 3) (parents : Fin k.val → Fin 4)
    (hk : 1 ≤ k.val) (hp : ∀ j, parents j = 2 ∨ parents j = 3)
    (leaves : Fin 4 → ℕ) (fits : 4 + k.val + ∑ i, leaves i ≤ 7) (c : ℚ) :
    ((surv k parents hk hp leaves fits c).map (termValue H w D)).sum =
      (c : ℝ) * survivingMoment H w D k parents leaves := by
  apply weightedTerms_value
  intro a
  exact labelWithLeaves_density H w D _ _ _ _ _ _ _ _

omit [DecidableEq V] in
private theorem constant_value (hw : w ≠ 0) :
    tK constantLabel.pattern H w D = 1 := by
  rw [CertifiedLabel.density_eq]
  have hh : constantLabel.data.adjacent = Stability.edgeAdj := by
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hh]
  exact density_singleEdge H w D hw

/-- Evaluating the recipe gives exactly the objective in the normalized loss inequality. -/
omit [DecidableEq V] in
theorem objectivePatternTerms_value (hw : w ≠ 0) :
    (objectivePatternTerms.map fun (p, c) => (c : ℝ) * tK p H w D).sum =
      objectiveExpansion H w D := by
  change (objectiveRecipe.map (fun (p, c) => (p.2.pattern, c)) |>.map
    (fun (p, c) => (c : ℝ) * tK p H w D)).sum = _
  rw [List.map_map]
  change (objectiveRecipe.map (termValue H w D)).sum = _
  simp only [objectiveRecipe, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, del_value, surv_value, termValue, constant_value H w
      D hw,
    objectiveExpansion, survives₁, survives₂]
  push_cast
  ring

/-- The executable objective table is the sparse collection of the
proved normalized loss expansion. -/
omit [DecidableEq V] in
theorem checkedObjective_value (table : Std.HashMap PatternKey ℚ) (h : checkedObjective = some
    table)
    (hw : w ≠ 0) :
    (∑ K : Pattern, (table.getD (serialize K) 0 : ℝ) * tK K H w D) =
      objectiveExpansion H w D := by
  unfold checkedObjective at h
  dsimp only at h
  rw [mapM_some_eq _ _ (fun (p, c) => (serialize p.2.pattern, c)) (by
    rintro ⟨p, c⟩ -
    rw [CertifiedLabel.key_eq]
    rfl)] at h
  have he : table = accumulatePatterns objectivePatternTerms := by
    have hh := Option.some.inj h
    rw [← hh]
    simp [objectivePatternTerms, accumulatePatterns, List.map_map, Function.comp_def]
  rw [he, dot_accumulatePatterns, objectivePatternTerms_value H w D hw]

end EN.Certificate
