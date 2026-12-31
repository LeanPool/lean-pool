/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingMinimizerSpecAux

/-!
# Helpers for `primaryBlockWalk_local`: walks, segments and the first minimizer

Source: Part V, Sections 9.2 and 9.5.

* `anyWalk_ext`, `anyWalk_copy`: two lattice walks with the same endpoints and the same support are
equal; copying a walk
  along equal endpoints does not change it as an `AnyWalk`.
* `occSegment_shift`: a segment of a parametrized walk between two occurrence indices only depends
on the vertices of the
  occurrences in between, so it is carried by a reindexing.
* `chainWalk_congr`: the concatenation of the column walks only depends on the columns used.
* `firstMin` and `firstMin_transfer`: the first minimizer of a cost with a key on a set, and its
transport along a relation
  of two sets that preserves the cost and the key (`crossingMinimizer` is a `firstMin`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

/-! ### Walks -/

/-- Two lattice walks with the same endpoints and the same support are equal as `AnyWalk`s. -/
theorem anyWalk_ext {a b a' b' : ℤ × ℤ} (w : grid.Walk a b) (w' : grid.Walk a' b') (ha : a =
  a') (hb : b = b')
    (h : w.support = w'.support) : (⟨a, b, w⟩ : AnyWalk) = ⟨a', b', w'⟩ := by
  subst ha hb
  have : w = w' := SimpleGraph.Walk.ext_support h
  subst this
  rfl

/-- Copying a walk along equal endpoints does not change it as an `AnyWalk`. -/
theorem anyWalk_copy {a b a' b' : ℤ × ℤ} (w : grid.Walk a b) (ha : a = a') (hb : b = b') :
    (⟨a, b, w⟩ : AnyWalk) = ⟨a', b', w.copy ha hb⟩ :=
  anyWalk_ext w _ ha hb (SimpleGraph.Walk.support_copy w ha hb).symm

/-- Copying a walk along equal endpoints does not change its code. -/
theorem walkCode_copy {a b a' b' : ℤ × ℤ} (w : grid.Walk a b) (ha : a = a') (hb : b = b') :
    walkCode (w.copy ha hb) = walkCode w := by
  subst ha hb
  rfl

/-- The support of the walk of `p` from the occurrence index `a` along `k` steps. -/
theorem occWalk_support (p : ParametrizedWalk) (a : ℤ) (k : ℕ) :
    (occWalk p a k).support = (List.range (k + 1)).map fun j : ℕ => p.val.1 (a + (j : ℤ)) := by
  induction k with
  | zero => simp [occWalk]
  | succ k ih =>
    simp only [occWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_concat, ih]
    rw [show List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] from List.range_succ,
      List.map_append]
    simp only [List.map_cons, List.map_nil]
    congr 2
    push_cast
    ring_nf

/-- A segment of a parametrized walk is carried by a reindexing that matches the vertices of its
occurrences.
-/
theorem occSegment_shift {p q : ParametrizedWalk} {a b : ℤ} (κ : ℤ)
    (h : ∀ c : ℤ, a ≤ c → c ≤ b → q.val.1 (c + κ) = p.val.1 c) :
    occSegment q (a + κ) (b + κ) = occSegment p a b := by
  by_cases hab : a ≤ b
  · have hab' : a + κ ≤ b + κ := by omega
    simp only [occSegment, hab, hab', ↓reduceDIte]
    congr 1
    refine anyWalk_ext _ _ (h a le_rfl hab) (h b hab le_rfl) ?_
    simp only [SimpleGraph.Walk.support_copy, occWalk_support]
    have hk : (b + κ - (a + κ)).toNat = (b - a).toNat := by omega
    rw [hk]
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < (b - a).toNat + 1 := List.mem_range.mp hj
    have := h (a + (j : ℤ)) (by omega) (by omega)
    rw [show a + κ + (j : ℤ) = a + (j : ℤ) + κ by ring, this]
  · have hab' : ¬ a + κ ≤ b + κ := by omega
    simp only [occSegment, hab, hab', ↓reduceDIte]

/-- The concatenation of the walks of the columns `t, t + 1, …` only depends on the walks of the
columns used.
-/
theorem chainWalk_congr {f f' : ℤ → Option AnyWalk} (t : ℤ) :
    ∀ k : ℕ, (∀ i : ℤ, t ≤ i → i < t + k → f i = f' i) → chainWalk f t k = chainWalk f' t k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h
    match k, ih, h with
    | 0, _, _ => rfl
    | 1, _, h => exact h t le_rfl (by simp)
    | k + 2, ih, h =>
      have h1 : chainWalk f t (k + 1) = chainWalk f' t (k + 1) :=
        ih (k + 1) (by omega) fun i hi1 hi2 => h i hi1 (by push_cast at hi2 ⊢; omega)
      have h2 : f (t + ((k + 1 : ℕ) : ℤ)) = f' (t + ((k + 1 : ℕ) : ℤ)) :=
        h _ (by omega) (by push_cast; omega)
      simp only [chainWalk, h1, h2]

/-! ### The first minimizer -/

open Classical in
/-- The first minimizer of `cost` on `S`, first in the order of `key` (`none` if `cost` has no
minimizer on `S`).
-/
noncomputable def firstMin {T : Type*} (S : Set T) (cost : T → ℝ) (key : T → ℕ) : Option T :=
  if h : ∃ N, ∃ t ∈ S, (∀ t' ∈ S, cost t ≤ cost t') ∧ key t = N then some (Classical.choose
    (Nat.find_spec h))
  else none

variable {T T' : Type*}

/-- The first minimizer is a minimizer with the least key among the minimizers. -/
theorem firstMin_spec {S : Set T} {cost : T → ℝ} {key : T → ℕ} {t : T} (h : firstMin S cost key =
  some t) :
    t ∈ S ∧ (∀ u ∈ S, cost t ≤ cost u) ∧
      ∀ u ∈ S, (∀ u' ∈ S, cost u ≤ cost u') → key t ≤ key u := by
  classical
  unfold firstMin at h
  split_ifs at h with hex
  · obtain ⟨hmem, hmin, hkey⟩ := Classical.choose_spec (Nat.find_spec hex)
    obtain rfl := Option.some.inj h
    refine ⟨hmem, hmin, fun u hu hu' => ?_⟩
    rw [hkey]
    exact Nat.find_min' hex ⟨u, hu, hu', rfl⟩

/-- There is no first minimizer exactly when `cost` has no minimizer on `S`. -/
theorem firstMin_eq_none_iff {S : Set T} {cost : T → ℝ} {key : T → ℕ} :
    firstMin S cost key = none ↔ ¬ ∃ t ∈ S, ∀ u ∈ S, cost t ≤ cost u := by
  classical
  unfold firstMin
  split_ifs with hex
  · simp only [false_iff, not_not]
    obtain ⟨N, t, ht, hmin, _⟩ := hex
    exact ⟨t, ht, hmin⟩
  · simp only [true_iff]
    rintro ⟨t, ht, hmin⟩
    exact hex ⟨key t, t, ht, hmin, rfl⟩

/-- If a minimizer exists, the first minimizer exists. -/
theorem firstMin_isSome {S : Set T} {cost : T → ℝ} {key : T → ℕ} (h : ∃ t ∈ S, ∀ u ∈ S, cost t ≤
  cost u) :
    ∃ t, firstMin S cost key = some t := by
  by_contra hne
  push Not at hne
  have : firstMin S cost key = none := by
    cases hh : firstMin S cost key with
    | none => rfl
    | some t => exact absurd hh (hne t)
  exact (firstMin_eq_none_iff.mp this) h

/-- Transport of the first minimizer along a relation between two sets that preserves the cost and
the key, when the
key is injective on the target set. -/
theorem firstMin_transfer {S : Set T} {S' : Set T'} {c : T → ℝ} {c' : T' → ℝ} {k : T → ℕ} {k' : T' →
ℕ}
    (R : T → T' → Prop) (hF : ∀ t ∈ S, ∃ t' ∈ S', R t t') (hB : ∀ t' ∈ S', ∃ t ∈ S, R t t')
    (hc : ∀ t t', R t t' → c' t' = c t) (hk : ∀ t t', R t t' → k' t' = k t)
    (hinj : ∀ u ∈ S', ∀ v ∈ S', k' u = k' v → u = v) :
    (firstMin S c k = none ∧ firstMin S' c' k' = none) ∨
      ∃ t t', firstMin S c k = some t ∧ firstMin S' c' k' = some t' ∧ R t t' := by
  cases hS : firstMin S c k with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    rw [firstMin_eq_none_iff] at hS ⊢
    rintro ⟨u', hu', hmin'⟩
    obtain ⟨u, hu, hR⟩ := hB u' hu'
    refine hS ⟨u, hu, fun v hv => ?_⟩
    obtain ⟨v', hv', hRv⟩ := hF v hv
    rw [← hc u u' hR, ← hc v v' hRv]
    exact hmin' v' hv'
  | some t =>
    right
    obtain ⟨htS, hmin, hkmin⟩ := firstMin_spec hS
    obtain ⟨t₁, ht₁, hR₁⟩ := hF t htS
    have hmin₁ : ∀ u' ∈ S', c' t₁ ≤ c' u' := by
      intro u' hu'
      obtain ⟨u, hu, hRu⟩ := hB u' hu'
      rw [hc t t₁ hR₁, hc u u' hRu]
      exact hmin u hu
    obtain ⟨t', hS'⟩ := firstMin_isSome (key := k') ⟨t₁, ht₁, hmin₁⟩
    obtain ⟨ht'S, hmin', hkmin'⟩ := firstMin_spec hS'
    have hk1 : k' t' ≤ k' t₁ := hkmin' t₁ ht₁ hmin₁
    have hk2 : k' t₁ ≤ k' t' := by
      rw [hk t t₁ hR₁]
      -- `t'` is a minimizer of the target; pull it back
      obtain ⟨u, hu, hRu⟩ := hB t' ht'S
      rw [hk u t' hRu]
      refine hkmin u hu fun v hv => ?_
      obtain ⟨v', hv', hRv⟩ := hF v hv
      rw [← hc u t' hRu, ← hc v v' hRv]
      exact hmin' v' hv'
    have heq : t' = t₁ := hinj t' ht'S t₁ ht₁ (le_antisymm hk1 hk2)
    subst heq
    exact ⟨t, t', rfl, hS', hR₁⟩

/-! ### `crossingMinimizer` is a first minimizer -/

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The key of a triple: the occurrence indices relative to the row centers and the code of the
walk.
-/
noncomputable def tripleKey (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ))
    (t : CrossingTriple π φ j x) : ℕ :=
  Encodable.encode (t.1 - ⌊wallCenter π φ j k x⌋, t.2.1 - ⌊wallCenter π φ (j + 1) k x⌋, walkCode
  t.2.2)

/-- The `linkCost` of a triple. -/
noncomputable def tripleCost (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ))
    (t : CrossingTriple π φ j x) : ℝ :=
  linkCost π φ j k x t.1 t.2.1 t.2.2

/-- `crossingMinimizer` is the first minimizer of the link cost on the simple admissible crossings,
first in the order
of the key. -/
theorem crossingMinimizer_eq_firstMin (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool ×
ℤ)) :
    crossingMinimizer π φ j k x =
      firstMin (CrossingMinimizerSpecAux.crossingSet π φ j k x) (tripleCost π φ j k x) (tripleKey π
      φ j k x) := by
  classical
  unfold crossingMinimizer firstMin
  rfl

/-- The key is injective on triples. -/
theorem tripleKey_injective (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ))
    {t u : CrossingTriple π φ j x} (h : tripleKey π φ j k x t = tripleKey π φ j k x u) : t = u := by
  obtain ⟨a, a', γ⟩ := t
  obtain ⟨b, b', δ⟩ := u
  unfold tripleKey at h
  have h' := Encodable.encode_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  have e1 : a = b := by omega
  have e2 : a' = b' := by omega
  subst e1 e2
  have := walkCode_injective h3
  subst this
  rfl

end AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux
