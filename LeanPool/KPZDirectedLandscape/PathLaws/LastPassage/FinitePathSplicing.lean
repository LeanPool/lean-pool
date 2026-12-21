/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.PathLengthEqEndpointsSubGapSum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Completed finite graphs and exchange at a common point, following DOV
§2.1, E:lp-gaps and Proposition 3.8 (P:mono-inc). Rows are enumerated forwards. -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- The literal row slice for a finite path in DOV §2.1. -/
def rowSlice {N : ℕ} (f : RowProfiles N) (l r : Fin (N + 1)) (hlr : l ≤ r) :
    RowProfiles (r.val - l.val) :=
  fun j => f ⟨l.val + j.val, by have := j.isLt; have := r.isLt; omega⟩

/-- Closed row occupation in the completed graph of DOV §2.1. Endpoint jumps
and all intermediate rows of a simultaneous jump are included. -/
def pathOccupies {N : ℕ} (l r : Fin (N + 1)) (xy : TimeInterval)
    (γ : jumpSimplex (r.val - l.val) xy) (s : ℝ) (q : Fin (N + 1)) : Prop :=
  ∃ j : Fin (r.val - l.val + 1), l.val + j.val = q.val ∧
    Simplex.withEndpoints (r.val - l.val) xy.val.1 xy.val.2 γ.val j.castSucc ≤ s ∧
    s ≤ Simplex.withEndpoints (r.val - l.val) xy.val.1 xy.val.2 γ.val j.succ

private theorem extension_bounds {k : ℕ} {xy : TimeInterval}
    (γ : jumpSimplex k xy) (i : Fin (k + 2)) :
    xy.val.1 ≤ Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ∧
      Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ≤ xy.val.2 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨le_rfl, xy.property⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Simplex.withEndpoints, Fin.succ_last, Fin.cons_last,
        Fin.snoc_last] using And.intro xy.property (le_refl xy.val.2)
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
        And.intro (γ.property.1.1 j) (γ.property.1.2 j)

private theorem extension_monotone {k : ℕ} {xy : TimeInterval}
    (γ : jumpSimplex k xy) :
    Monotone (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val) := by
  intro i j hij
  revert hij
  refine Fin.cases (fun _ => (extension_bounds γ j).1) (fun a => ?_) i
  refine Fin.lastCases (fun _ => ?_) (fun b => ?_) j
  · simpa only [Simplex.withEndpoints, Fin.cons_last, Fin.snoc_last] using
      (extension_bounds γ a.succ).2
  refine Fin.cases ?_ (fun c => ?_) b
  · intro h
    have : a.val + 1 ≤ 0 := h
    omega
  · refine Fin.lastCases ?_ (fun d => ?_) a
    · intro h
      have := c.isLt
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at h
      omega
    · intro h
      simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        ← Fin.succ_castSucc] using γ.property.2 (by simpa only [Fin.le_iff_val_le_val,
        Fin.val_succ, Fin.val_castSucc, Nat.add_le_add_iff_right] using h)

/-- Occupation in DOV's completed graph lies within both endpoint ranges (§2.1). -/
theorem pathOccupies_bounds {N : ℕ} {l r q : Fin (N + 1)} (hlr : l ≤ r)
    {xy : TimeInterval} {γ : jumpSimplex (r.val - l.val) xy} {s : ℝ}
    (h : pathOccupies l r xy γ s q) :
    l ≤ q ∧ q ≤ r ∧ xy.val.1 ≤ s ∧ s ≤ xy.val.2 := by
  obtain ⟨j, hj, hleft, hright⟩ := h
  have hb := j.isLt
  exact ⟨by omega, by omega, (extension_bounds γ j.castSucc).1.trans hleft,
    hright.trans (extension_bounds γ j.succ).2⟩

/-- Every time between the endpoints occupies a row, even for a one-row path
(DOV §2.1, completed graph). -/
theorem pathOccupies_nonempty {N : ℕ} {l r : Fin (N + 1)} (hlr : l ≤ r)
    {xy : TimeInterval} (γ : jumpSimplex (r.val - l.val) xy) {s : ℝ}
    (hs : s ∈ Set.Icc xy.val.1 xy.val.2) : ∃ q, pathOccupies l r xy γ s q := by
  classical
  -- The first extended exit at or after s brackets s with the preceding entry.
  let U := Simplex.withEndpoints (r.val - l.val) xy.val.1 xy.val.2 γ.val
  have hex : ∃ j : Fin (r.val - l.val + 1), s ≤ U j.succ :=
    ⟨Fin.last _, by simpa only [U, Simplex.withEndpoints, Fin.succ_last,
      Fin.cons_last, Fin.snoc_last] using hs.2⟩
  let j := Fin.find (fun j => s ≤ U j.succ) hex
  have hj : U j.castSucc ≤ s := by
    by_cases hz : j.val = 0
    · have he : j.castSucc = 0 := Fin.ext hz
      simpa only [he, U, Simplex.withEndpoints, Fin.cons_zero] using hs.1
    · let i : Fin (r.val - l.val + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hi : i < j := by change j.val - 1 < j.val; omega
      have he : i.succ = j.castSucc := Fin.ext (by dsimp [i]; omega)
      exact le_of_lt (lt_of_not_ge (by simpa only [he] using Fin.find_min hex hi))
  exact ⟨⟨l.val + j.val, by have := j.isLt; have := r.isLt; omega⟩,
    j, rfl, hj, Fin.find_spec hex⟩

/-- At a fixed time the occupied rows form an integer interval (DOV §2.1). -/
theorem pathOccupies_ordConnected {N : ℕ} {l r : Fin (N + 1)} (hlr : l ≤ r)
    {xy : TimeInterval} {γ : jumpSimplex (r.val - l.val) xy} {s : ℝ}
    {i j q : Fin (N + 1)} (hi : pathOccupies l r xy γ s i)
    (hj : pathOccupies l r xy γ s j) (hiq : i ≤ q) (hqj : q ≤ j) :
    pathOccupies l r xy γ s q := by
  have hlq : l ≤ q := (pathOccupies_bounds hlr hi).1.trans hiq
  obtain ⟨a, ha, hal, har⟩ := hi
  obtain ⟨b, hb, hbl, hbr⟩ := hj
  have := a.isLt
  have := b.isLt
  let c : Fin (r.val - l.val + 1) := ⟨q.val - l.val, by omega⟩
  refine ⟨c, by dsimp [c]; omega, ?_, ?_⟩
  · exact (extension_monotone γ (show c.castSucc ≤ b.castSucc by
      change q.val - l.val ≤ b.val; omega)).trans hbl
  · exact har.trans (extension_monotone γ (show a.succ ≤ c.succ by
      change a.val + 1 ≤ q.val - l.val + 1; omega))

private theorem closed_exists {ι : Type*} [Finite ι] (p : ι → ℝ → Prop)
    (h : ∀ i, IsClosed {s | p i s}) : IsClosed {s | ∃ i, p i s} := by
  have he : {s | ∃ i, p i s} = ⋃ i, {s | p i s} := by ext s; simp only [Set.mem_ofPred_eq,
    Set.mem_iUnion]
  rw [he]
  exact isClosed_iUnion_of_finite h

private theorem occupation_closed {N : ℕ} (l r q : Fin (N + 1))
    (xy : TimeInterval) (γ : jumpSimplex (r.val - l.val) xy) :
    IsClosed {s | pathOccupies l r xy γ s q} := by
  apply closed_exists
  intro j
  by_cases h : l.val + j.val = q.val
  · simp only [h, true_and]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_id continuous_const)
  · simpa only [h, false_and, Set.ofPred_false] using (isClosed_empty : IsClosed (∅ : Set ℝ))

/-- Opposite weak row orders force an intersection of completed finite graphs
(DOV Proposition 3.8, P:mono-inc; Brownian tail route, Steps 4–5). -/
theorem finite_paths_cross {N : ℕ} {lA rA lB rB : Fin (N + 1)}
    (hA : lA ≤ rA) (hB : lB ≤ rB) (xyA xyB : TimeInterval)
    (A : jumpSimplex (rA.val - lA.val) xyA) (B : jumpSimplex (rB.val - lB.val) xyB)
    {s t : ℝ} (hst : s ≤ t)
    (hIA : Set.Icc s t ⊆ Set.Icc xyA.val.1 xyA.val.2)
    (hIB : Set.Icc s t ⊆ Set.Icc xyB.val.1 xyB.val.2)
    {iA iB jA jB : Fin (N + 1)}
    (hsA : pathOccupies lA rA xyA A s iA) (hsB : pathOccupies lB rB xyB B s iB)
    (hi : iA ≤ iB)
    (htA : pathOccupies lA rA xyA A t jA) (htB : pathOccupies lB rB xyB B t jB)
    (hj : jB ≤ jA) :
    ∃ u ∈ Set.Icc s t, ∃ q, pathOccupies lA rA xyA A u q ∧ pathOccupies lB rB xyB B u q := by
  -- Each weak order is a finite union of intersections of closed row intervals.
  let C : Set ℝ := {u | ∃ a b, pathOccupies lA rA xyA A u a ∧
    pathOccupies lB rB xyB B u b ∧ a ≤ b}
  let D : Set ℝ := {u | ∃ b a, pathOccupies lB rB xyB B u b ∧
    pathOccupies lA rA xyA A u a ∧ b ≤ a}
  have hc (l r l' r' : Fin (N + 1)) (xy xy' : TimeInterval)
      (γ : jumpSimplex (r.val - l.val) xy) (γ' : jumpSimplex (r'.val - l'.val) xy') :
      IsClosed {u | ∃ a b, pathOccupies l r xy γ u a ∧ pathOccupies l' r' xy' γ' u b ∧ a ≤ b} := by
    apply closed_exists; intro a
    apply closed_exists; intro b
    exact (occupation_closed l r a xy γ).inter
      ((occupation_closed l' r' b xy' γ').inter (isClosed_le continuous_const continuous_const))
  have hcover : Set.Icc s t ⊆ C ∪ D := by
    intro u hu
    obtain ⟨a, ha⟩ := pathOccupies_nonempty hA A (hIA hu)
    obtain ⟨b, hb⟩ := pathOccupies_nonempty hB B (hIB hu)
    exact (le_total a b).elim (fun h => Or.inl ⟨a, b, ha, hb, h⟩)
      (fun h => Or.inr ⟨b, a, hb, ha, h⟩)
  -- Connectedness gives a time with both weak orders, including s = t.
  obtain ⟨u, hu, ⟨a, b, ha, hb, hab⟩, ⟨d, c, hd, hc', hdc⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc C D
      (hc lA rA lB rB xyA xyB A B) (hc lB rB lA rA xyB xyA B A)
      hcover ⟨s, ⟨le_rfl, hst⟩, iA, iB, hsA, hsB, hi⟩
      ⟨t, ⟨hst, le_rfl⟩, jB, jA, htB, htA, hj⟩
  -- The two occupied integer intervals consequently overlap.
  rcases le_total d a with hda | had
  · exact ⟨u, hu, a, ha, pathOccupies_ordConnected hB hd hb hda hab⟩
  · exact ⟨u, hu, d, pathOccupies_ordConnected hA ha hc' had hdc, hd⟩

private theorem incoming_le {N : ℕ} {l r q : Fin (N + 1)}
    {xy : TimeInterval} {γ : jumpSimplex (r.val - l.val) xy} {u : ℝ}
    (h : pathOccupies l r xy γ u q) (i : Fin (r.val - l.val))
    (hi : l.val + i.val < q.val) : γ.val i ≤ u := by
  obtain ⟨j, hj, hleft, _⟩ := h
  have hidx : i.castSucc.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
  simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
    (extension_monotone γ hidx).trans hleft

private theorem le_outgoing {N : ℕ} {l r q : Fin (N + 1)}
    {xy : TimeInterval} {γ : jumpSimplex (r.val - l.val) xy} {u : ℝ}
    (h : pathOccupies l r xy γ u q) (i : Fin (r.val - l.val))
    (hi : q.val ≤ l.val + i.val) : u ≤ γ.val i := by
  obtain ⟨j, hj, _, hright⟩ := h
  have hidx : j.succ ≤ i.castSucc.succ := by change j.val + 1 ≤ i.val + 1; omega
  simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
    hright.trans (extension_monotone γ hidx)

private theorem splice_exists {N : ℕ} {lA rA lB rB q : Fin (N + 1)}
    (hA : lA ≤ rA) (hB : lB ≤ rB) {xyA xyB : TimeInterval}
    (A : jumpSimplex (rA.val - lA.val) xyA) (B : jumpSimplex (rB.val - lB.val) xyB)
    {u : ℝ} (hOA : pathOccupies lA rA xyA A u q) (hOB : pathOccupies lB rB xyB B u q) :
    ∃ (htAB : xyA.val.1 ≤ xyB.val.2)
      (C : jumpSimplex (rB.val - lA.val) ⟨(xyA.val.1, xyB.val.2), htAB⟩),
      (∀ (i : Fin (rB.val - lA.val)) (j : Fin (rA.val - lA.val)),
        i.val = j.val → lA.val + i.val < q.val → C.val i = A.val j) ∧
      (∀ (i : Fin (rB.val - lA.val)) (j : Fin (rB.val - lB.val)),
        lA.val + i.val = lB.val + j.val → q.val ≤ lA.val + i.val → C.val i = B.val j) := by
  obtain ⟨hAlq, hAqr, hxA, hyA⟩ := pathOccupies_bounds hA hOA
  obtain ⟨hBlq, hBqr, hxB, hyB⟩ := pathOccupies_bounds hB hOB
  have hAB : lA ≤ rB := hAlq.trans hBqr
  have htAB : xyA.val.1 ≤ xyB.val.2 := hxA.trans hyB
  -- At each absolute edge use A below q and B at or above q.
  let w : Fin (rB.val - lA.val) → ℝ := fun i =>
    if h : lA.val + i.val < q.val then
      A.val ⟨i.val, by have := i.isLt; omega⟩
    else B.val ⟨lA.val + i.val - lB.val, by have := i.isLt; omega⟩
  have hw : w ∈ jumpSimplex (rB.val - lA.val) ⟨(xyA.val.1, xyB.val.2), htAB⟩ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      dsimp [w]
      split_ifs with hi
      · exact A.property.1.1 _
      · exact hxA.trans (le_outgoing hOB _ (by dsimp; omega))
    · intro i
      dsimp [w]
      split_ifs with hi
      · exact (incoming_le hOA _ hi).trans hyB
      · exact B.property.1.2 _
    -- Incoming timestamps precede u; outgoing timestamps follow u.
    · intro i j hij
      dsimp [w]
      split_ifs with hi hj hj
      · exact A.property.2 hij
      · exact (incoming_le hOA _ hi).trans (le_outgoing hOB _ (by dsimp; omega))
      · have hij' : i.val ≤ j.val := hij
        omega
      · apply B.property.2
        change lA.val + i.val - lB.val ≤ lA.val + j.val - lB.val
        have hij' : i.val ≤ j.val := hij
        omega
  refine ⟨htAB, ⟨w, hw⟩, ?_, ?_⟩
  · intro i j he hi
    dsimp [w]
    rw [dite_eq_left hi]
    apply congrArg A.val
    exact Fin.ext he
  · intro i j he hi
    dsimp [w]
    rw [dite_eq_right (by omega)]
    apply congrArg B.val
    apply Fin.ext
    dsimp
    omega

private theorem sum_cut {a b c : ℕ} (h : c = a + b) (g : Fin c → ℝ) :
    ∑ i, g i = (∑ i : Fin a, g ⟨i.val, by have := i.isLt; omega⟩) +
      ∑ i : Fin b, g ⟨a + i.val, by have := i.isLt; omega⟩ := by
  subst c
  exact Fin.sum_univ_add g

private theorem gap_rowSlice {N : ℕ} (f : RowProfiles N) (l r : Fin (N + 1))
    (hlr : l ≤ r) (i : Fin (r.val - l.val)) (z : ℝ) :
    gap (rowSlice f l r hlr) i z =
      gap f ⟨l.val + i.val, by have := i.isLt; have := r.isLt; omega⟩ z := by
  simp only [gap, rowSlice, Fin.val_succ, Fin.val_castSucc]
  apply congrArg₂ (· - ·)
  · apply congrArg (fun j => f j z)
    apply Fin.ext
    dsimp
    omega
  · apply congrArg (fun j => f j z)
    exact Fin.ext rfl

private theorem gap_partition {N : ℕ} (f : RowProfiles N) (l q r : Fin (N + 1))
    (hlq : l ≤ q) (hqr : q ≤ r) {xy : TimeInterval} (γ : jumpSimplex (r.val - l.val) xy) :
    gapSum (rowSlice f l r (hlq.trans hqr)) γ =
      (∑ i : Fin (q.val - l.val),
        gap f ⟨l.val + i.val, by have := i.isLt; have := r.isLt; omega⟩
          (γ.val ⟨i.val, by have := i.isLt; omega⟩)) +
      ∑ i : Fin (r.val - q.val),
        gap f ⟨q.val + i.val, by have := i.isLt; have := r.isLt; omega⟩
          (γ.val ⟨q.val - l.val + i.val, by have := i.isLt; omega⟩) := by
  -- Partition the actual edge sum at the fixed absolute row q.
  unfold gapSum
  rw [sum_cut (show r.val - l.val = (q.val - l.val) + (r.val - q.val) by omega)]
  simp_rw [gap_rowSlice]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Fin.ext
  dsimp
  omega

private theorem gapSum_splice {N : ℕ} (f : RowProfiles N)
    {lA rA lB rB q : Fin (N + 1)}
    (hAlq : lA ≤ q) (hAqr : q ≤ rA) (hBlq : lB ≤ q) (hBqr : q ≤ rB)
    {xyA xyB xyC : TimeInterval}
    (A : jumpSimplex (rA.val - lA.val) xyA) (B : jumpSimplex (rB.val - lB.val) xyB)
    (C : jumpSimplex (rB.val - lA.val) xyC)
    (hpre : ∀ (i : Fin (rB.val - lA.val)) (j : Fin (rA.val - lA.val)),
      i.val = j.val → lA.val + i.val < q.val → C.val i = A.val j)
    (hsuf : ∀ (i : Fin (rB.val - lA.val)) (j : Fin (rB.val - lB.val)),
      lA.val + i.val = lB.val + j.val → q.val ≤ lA.val + i.val → C.val i = B.val j) :
    gapSum (rowSlice f lA rB (hAlq.trans hBqr)) C =
      (∑ i : Fin (q.val - lA.val),
        gap f ⟨lA.val + i.val, by have := i.isLt; have := rA.isLt; omega⟩
          (A.val ⟨i.val, by have := i.isLt; omega⟩)) +
      ∑ i : Fin (rB.val - q.val),
        gap f ⟨q.val + i.val, by have := i.isLt; have := rB.isLt; omega⟩
          (B.val ⟨q.val - lB.val + i.val, by have := i.isLt; omega⟩) := by
  rw [gap_partition f lA q rB hAlq hBqr C]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg (gap f _)
    exact hpre _ _ rfl (by have := i.isLt; dsimp; omega)
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg (gap f _)
    exact hsuf _ _ (by dsimp; omega) (by dsimp; omega)

/-- The sealed gap identity on a literal ambient row slice (DOV E:lp-gaps). -/
theorem pathLength_rowSlice {N : ℕ} (f : RowProfiles N) (l r : Fin (N + 1))
    (hlr : l ≤ r) (xy : TimeInterval) (γ : jumpSimplex (r.val - l.val) xy) :
    pathLength (rowSlice f l r hlr) xy γ =
      f r xy.val.2 - f l xy.val.1 - gapSum (rowSlice f l r hlr) γ := by
  have hlast : rowSlice f l r hlr (Fin.last _) = f r := by
    apply congrArg f
    apply Fin.ext
    change l.val + (r.val - l.val) = r.val
    omega
  have hzero : rowSlice f l r hlr 0 = f l := by
    apply congrArg f
    exact Fin.ext (Nat.add_zero l.val)
  rw [pathLength_eq_endpoints_sub_gapSum, hlast, hzero]

/-- Exchange the outgoing pieces at a specified common point, preserving the
sum of lengths and every edge timestamp (DOV Proposition 3.8, P:mono-inc,
E:lp-gaps; Brownian tail route, Steps 4–5). The coordinate identities use local
indices with equal absolute edge rows; the cut is the absolute row `q`. -/
theorem finite_paths_exchange {N : ℕ} (f : RowProfiles N)
    {lA rA lB rB : Fin (N + 1)} (hA : lA ≤ rA) (hB : lB ≤ rB)
    (xyA xyB : TimeInterval)
    (A : jumpSimplex (rA.val - lA.val) xyA) (B : jumpSimplex (rB.val - lB.val) xyB)
    {u : ℝ} {q : Fin (N + 1)}
    (hOA : pathOccupies lA rA xyA A u q) (hOB : pathOccupies lB rB xyB B u q) :
    ∃ (hAB : lA ≤ rB) (hBA : lB ≤ rA)
      (htAB : xyA.val.1 ≤ xyB.val.2) (htBA : xyB.val.1 ≤ xyA.val.2)
      (A' : jumpSimplex (rB.val - lA.val) ⟨(xyA.val.1, xyB.val.2), htAB⟩)
      (B' : jumpSimplex (rA.val - lB.val) ⟨(xyB.val.1, xyA.val.2), htBA⟩),
      (∀ (i : Fin (rB.val - lA.val)) (j : Fin (rA.val - lA.val)),
        i.val = j.val → lA.val + i.val < q.val → A'.val i = A.val j) ∧
      (∀ (i : Fin (rB.val - lA.val)) (j : Fin (rB.val - lB.val)),
        lA.val + i.val = lB.val + j.val → q.val ≤ lA.val + i.val → A'.val i = B.val j) ∧
      (∀ (i : Fin (rA.val - lB.val)) (j : Fin (rB.val - lB.val)),
        i.val = j.val → lB.val + i.val < q.val → B'.val i = B.val j) ∧
      (∀ (i : Fin (rA.val - lB.val)) (j : Fin (rA.val - lA.val)),
        lB.val + i.val = lA.val + j.val → q.val ≤ lB.val + i.val → B'.val i = A.val j) ∧
      pathLength (rowSlice f lA rB hAB) ⟨(xyA.val.1, xyB.val.2), htAB⟩ A' +
        pathLength (rowSlice f lB rA hBA) ⟨(xyB.val.1, xyA.val.2), htBA⟩ B' =
      pathLength (rowSlice f lA rA hA) xyA A + pathLength (rowSlice f lB rB hB) xyB B := by
  -- The common point orders the crossed endpoints; construct both literal tuples.
  obtain ⟨hAlq, hAqr, _, _⟩ := pathOccupies_bounds hA hOA
  obtain ⟨hBlq, hBqr, _, _⟩ := pathOccupies_bounds hB hOB
  have hAB : lA ≤ rB := hAlq.trans hBqr
  have hBA : lB ≤ rA := hBlq.trans hAqr
  obtain ⟨htAB, A', hApre, hAsuf⟩ := splice_exists hA hB A B hOA hOB
  obtain ⟨htBA, B', hBpre, hBsuf⟩ := splice_exists hB hA B A hOB hOA
  refine ⟨hAB, hBA, htAB, htBA, A', B', hApre, hAsuf, hBpre, hBsuf, ?_⟩
  -- Every original row/time gap occurs once: prefixes stay, suffixes exchange.
  have hgap : gapSum (rowSlice f lA rB hAB) A' + gapSum (rowSlice f lB rA hBA) B' =
      gapSum (rowSlice f lA rA hA) A + gapSum (rowSlice f lB rB hB) B := by
    rw [gapSum_splice f hAlq hAqr hBlq hBqr A B A' hApre hAsuf,
      gapSum_splice f hBlq hBqr hAlq hAqr B A B' hBpre hBsuf,
      gap_partition f lA q rA hAlq hAqr A, gap_partition f lB q rB hBlq hBqr B]
    ring
  -- In the sealed gap formula the initial terms stay and the terminal terms exchange.
  rw [pathLength_rowSlice, pathLength_rowSlice, pathLength_rowSlice, pathLength_rowSlice]
  dsimp only
  linarith only [hgap]

end PathLaws.DL

end
