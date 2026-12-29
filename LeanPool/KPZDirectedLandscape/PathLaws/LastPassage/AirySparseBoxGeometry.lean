/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.PathLength
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteBackwardFirstPassageContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySameBoxMaximum
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySameBoxPath
import Mathlib.Tactic

/-! # Airy sparse box geometry -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

private theorem extension_bounds {k : ℕ} {xy : TimeInterval}
    (γ : jumpSimplex k xy) (i : Fin (k + 2)) :
    xy.val.1 ≤ Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ∧
      Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ≤ xy.val.2 := by
  -- The extended nodes are the time endpoints or simplex coordinates.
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
  -- Compare endpoints separately and use monotonicity of the jump coordinates.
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

private theorem sum_fin_differences {m : ℕ} (g : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (g i.succ - g i.castSucc)) = g (Fin.last m) - g 0 := by
  -- Telescope the finite interval of successive differences.
  cases m with
  | zero => simp
  | succ m =>
      have h : Finset.Iic (Fin.last m) = Finset.univ := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
        exact Fin.le_last i
      simpa only [h, Fin.succ_last] using Fin.sum_Iic_sub (Fin.last m) g

/-- T:airy-lp, Step 3: a nonempty fiber of the monotone row-block map is
the interval between its first and last rows. -/
theorem rowBlock_fiber_interval {k m : ℕ} (block : Fin (k + 1) → Fin m)
    (hb : Monotone block) (q : Fin m) (h : ∃ j, block j = q) :
    ∃ l r : Fin (k + 1), l ≤ r ∧ ∀ j, block j = q ↔ l ≤ j ∧ j ≤ r := by
  classical
  let F := Finset.univ.filter (fun j => block j = q)
  have hn : F.Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, by simp [F, hj]⟩
  let l := F.min' hn
  let r := F.max' hn
  have hl : block l = q := (Finset.mem_filter.mp (Finset.min'_mem F hn)).2
  have hr : block r = q := (Finset.mem_filter.mp (Finset.max'_mem F hn)).2
  have hlr : l ≤ r := Finset.min'_le F r (Finset.max'_mem F hn)
  refine ⟨l, r, hlr, fun j => ?_⟩
  constructor
  · intro hj
    have hjF : j ∈ F := by simp [F, hj]
    exact ⟨Finset.min'_le F j hjF, Finset.le_max' F j hjF⟩
  · rintro ⟨hlj, hjr⟩
    exact le_antisymm (by simpa [hr] using hb hjr) (by simpa [hl] using hb hlj)

/-- T:airy-lp, Step 3: clipping the grid to each actual row occupation
interval decomposes the path length into cell increments. -/
theorem pathLength_eq_sum_clipped {k m : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ)
    (hs₀ : s 0 = xy.val.1) (hs₁ : s (Fin.last m) = xy.val.2) :
    pathLength f xy γ = ∑ j : Fin (k + 1), ∑ i : Fin m,
      (f j (min (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.succ)
          (max (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.castSucc) (s i.succ))) -
       f j (min (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.succ)
          (max (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.castSucc) (s i.castSucc)))) := by
  have hrow (j : Fin (k + 1)) := extension_monotone γ (Fin.castSucc_le_succ j)
  have hbounds (j : Fin (k + 1)) :=
    And.intro (extension_bounds γ j.castSucc).1 (extension_bounds γ j.succ).2
  -- Telescope the clipped nodes on each row; the first and last are its endpoints.
  unfold pathLength
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_fin_differences (fun i => f j (min (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val
    j.succ) (max (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.castSucc) (s i))))]
  rw [hs₀, hs₁, max_eq_left (hbounds j).1, max_eq_right (le_trans (hrow j) (hbounds j).2),
    min_eq_left (hbounds j).2, min_eq_right (hrow j)]

/-- T:airy-lp, Step 3: a positive clipped interval has endpoints in its grid cell. -/
theorem clipped_interval_mem_cell {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y)
    (hpos : min b (max a x) < min b (max a y)) :
    x ≤ min b (max a x) ∧ min b (max a x) ≤ y ∧
    x ≤ min b (max a y) ∧ min b (max a y) ≤ y := by
  -- Positive length excludes a cell entirely before or after the row interval.
  have hxb : x < b := by
    by_contra h
    have hb : b ≤ x := le_of_not_gt h
    have : min b (max a x) = b := min_eq_left (le_trans hb (le_max_right _ _))
    rw [this] at hpos
    exact (not_lt_of_ge (min_le_left _ _)) hpos
  have hay : a < y := by
    by_contra h
    have hy : y ≤ a := le_of_not_gt h
    have : min b (max a y) = a := by rw [max_eq_left hy, min_eq_right hab]
    rw [this] at hpos
    exact (not_lt_of_ge (le_min hab (le_max_left _ _))) hpos
  exact ⟨le_min hxb.le (le_max_right _ _),
    le_trans (min_le_right _ _) (max_le hay.le hxy),
    le_min hxb.le (le_trans hxy (le_max_right _ _)),
    le_trans (min_le_right _ _) (max_le hay.le le_rfl)⟩

/-- T:airy-lp, Step 3: positive intervals on earlier rows cannot lie in
strictly later cells than positive intervals on later rows. -/
theorem positive_clipped_cells_ordered {k m : ℕ} (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ) (hs : Monotone s)
    (j l : Fin (k + 1)) (i q : Fin m) (hjl : j < l)
    (hi : min (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.succ)
        (max (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.castSucc) (s i.castSucc)) <
      min (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.succ)
        (max (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.castSucc) (s i.succ)))
    (hq : min (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val l.succ)
        (max (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val l.castSucc) (s q.castSucc)) <
      min (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val l.succ)
        (max (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val l.castSucc) (s q.succ))) :
    i ≤ q := by
  -- Positive pieces lie in their cells, and later rows start after earlier rows end.
  have hm := extension_monotone γ
  have hci := clipped_interval_mem_cell (hm (Fin.castSucc_le_succ j))
    (hs (Fin.castSucc_le_succ i)) hi
  have hcq := clipped_interval_mem_cell (hm (Fin.castSucc_le_succ l))
    (hs (Fin.castSucc_le_succ q)) hq
  have hrows : Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.succ ≤
      Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val l.castSucc := hm (by
    simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    exact hjl)
  by_contra hn
  have hqi : q < i := lt_of_not_ge hn
  have hgrid : s q.succ ≤ s i.castSucc := hs (by
    simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    exact hqi)
  have hleft := min_le_left (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.succ)
    (max (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val j.castSucc) (s i.succ))
  have hright : Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val l.castSucc ≤
      min (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val l.succ)
        (max (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val l.castSucc) (s q.castSucc)) :=
    le_min (hm (Fin.castSucc_le_succ l)) (le_max_left _ _)
  linarith [hci.1, hcq.2.2.2]

/-- T:airy-lp, Step 3: the boxes containing positive row intervals form a
coordinatewise chain, including when grid nodes or jump times coincide. -/
theorem positive_clipped_boxes_chain {k m : ℕ} (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ) (hs : Monotone s)
    (block : Fin (k + 1) → Fin m) (hb : Monotone block) :
    let u := Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val
    let boxes : Set (Fin m × Fin m) := {p | ∃ j : Fin (k + 1),
      block j = p.1 ∧ min (u j.succ) (max (u j.castSucc) (s p.2.castSucc)) <
        min (u j.succ) (max (u j.castSucc) (s p.2.succ))}
    IsChain (· ≤ ·) boxes := by
  -- Compare the rows; distinct ordered rows force their cell indices to agree in order.
  dsimp only
  intro p hp q hq _
  obtain ⟨j, hj, hpi⟩ := hp
  obtain ⟨l, hl, hqi⟩ := hq
  rcases lt_trichotomy j l with hjl | rfl | hlj
  · left
    exact ⟨by simpa [← hj, ← hl] using hb hjl.le,
      positive_clipped_cells_ordered xy γ s hs j l p.2 q.2 hjl hpi hqi⟩
  · rcases le_total p.2 q.2 with h | h
    · left; exact ⟨by simp [← hj, ← hl], h⟩
    · right; exact ⟨by simp [← hj, ← hl], h⟩
  · right
    exact ⟨by simpa [← hj, ← hl] using hb hlj.le,
      positive_clipped_cells_ordered xy γ s hs l j q.2 p.2 hlj hqi hpi⟩

/-- T:airy-lp, Step 3: a chain of grid boxes has at most twice the grid size minus one elements.
The proof was checked from the DeepSeek Flash public draft in
`runs/OPEN-MATH-OS-PRODUCTION/airy-sparse-box-cardinality`. The coordinate-sum
injection proves the count for the actual monotone box chain. -/
theorem airy_sparse_box_chain_card {n : ℕ} (B : Finset (Fin n × Fin n))
    (hchain : ∀ a ∈ B, ∀ b ∈ B,
      (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2)) :
    B.card ≤ n + n - 1 := by
  -- The sum of the coordinates gives an injective rank on the chain.
  let f : {x : Fin n × Fin n // x ∈ B} → Fin (n + n - 1) :=
    fun x =>
      ⟨x.val.1.val + x.val.2.val, by
        have hx1 := x.val.1.isLt
        have hx2 := x.val.2.isLt
        omega⟩
  have hf : Function.Injective f := by
    intro x y h
    have hsum : x.val.1.val + x.val.2.val = y.val.1.val + y.val.2.val :=
      congrArg Fin.val h
    have hc := hchain x.val x.property y.val y.property
    apply Subtype.ext
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change x.val.1.val ≤ y.val.1.val at h1
      change x.val.2.val ≤ y.val.2.val at h2
      have hv1 : x.val.1.val = y.val.1.val := by omega
      have hv2 : x.val.2.val = y.val.2.val := by omega
      exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
    · change y.val.1.val ≤ x.val.1.val at h1
      change y.val.2.val ≤ x.val.2.val at h2
      have hv1 : x.val.1.val = y.val.1.val := by omega
      have hv2 : x.val.2.val = y.val.2.val := by omega
      exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
  have hcard := Fintype.card_le_of_injective f hf
  simpa using hcard

/-- T:airy-lp, Step 3: the positive clipped boxes satisfy the grid chain bound. -/
theorem positive_clipped_boxes_card {k m : ℕ} (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ) (hs : Monotone s)
    (block : Fin (k + 1) → Fin m) (hb : Monotone block) :
    let u := Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val
    let boxes : Finset (Fin m × Fin m) := Finset.univ.filter (fun p =>
      ∃ j : Fin (k + 1), block j = p.1 ∧
        min (u j.succ) (max (u j.castSucc) (s p.2.castSucc)) <
          min (u j.succ) (max (u j.castSucc) (s p.2.succ)))
    boxes.card ≤ m + m - 1 := by
  classical
  -- The checked chain property applies to the finite set of positive boxes.
  dsimp only
  apply airy_sparse_box_chain_card
  intro a ha b hbmem
  have hc := positive_clipped_boxes_chain xy γ s hs block hb
  have ha := (Finset.mem_filter.mp ha).2
  have hbmem := (Finset.mem_filter.mp hbmem).2
  by_cases h : a = b
  · subst b
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · exact hc ha hbmem h

/-- T:airy-lp, Step 3: the actual clipped increment of a row in a time cell. -/
noncomputable def clippedRowIncrement {k m : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ) (j : Fin (k + 1)) (i : Fin m) : ℝ :=
  let u := Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val
  f j (min (u j.succ) (max (u j.castSucc) (s i.succ))) -
    f j (min (u j.succ) (max (u j.castSucc) (s i.castSucc)))

/-- T:airy-lp, Step 3: a box carries the sum of its actual row increments. -/
noncomputable def clippedBoxWeight {k m : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ)
    (block : Fin (k + 1) → Fin m) (p : Fin m × Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => block j = p.1),
    clippedRowIncrement f xy γ s j p.2

private theorem sum_monotone_row_fiber {k m : ℕ} (block : Fin (k + 1) → Fin m)
    (q : Fin m) (l r : Fin (k + 1)) (hlr : l ≤ r)
    (hfiber : ∀ j, block j = q ↔ l ≤ j ∧ j ≤ r)
    (weight : Fin (k + 1) → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j => block j = q), weight j) =
      ∑ j : Fin (r.val - l.val + 1),
        weight ⟨l.val + j.val, by have := j.isLt; have := r.isLt; omega⟩ := by
  -- Reindex the full fiber by its offset from its minimum.
  symm
  refine Finset.sum_bij (fun j _ => ⟨l.val + j.val, by
    have := j.isLt; have := r.isLt; omega⟩) ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply (hfiber _).2
    have hjlt := j.isLt
    have hlr' : l.val ≤ r.val := hlr
    constructor
    · change l.val ≤ l.val + j.val
      omega
    · change l.val + j.val ≤ r.val
      omega
  · intro j₁ _ j₂ _ h
    apply Fin.ext
    have hval := congrArg Fin.val h
    dsimp at hval
    omega
  · intro b hb
    have hbounds := (hfiber b).mp (Finset.mem_filter.mp hb).2
    have hlb : l.val ≤ b.val := hbounds.1
    have hbr : b.val ≤ r.val := hbounds.2
    refine ⟨⟨b.val - l.val, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp
    omega
  · intro j _
    rfl

/-- DOV T:airy-lp, Step 3: a nonempty block's clipped weight is at most
the literal same-box last passage given by `sameBox_le_lastPassage`. -/
theorem clippedBoxWeight_le_sameBox {k m : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ) (hs : Monotone s)
    (block : Fin (k + 1) → Fin m) (hb : Monotone block) (p : Fin m × Fin m)
    (hne : ∃ j, block j = p.1) :
    ∃ (l r : Fin (k + 1)) (hlr : l ≤ r),
      (∀ j, block j = p.1 ↔ l ≤ j ∧ j ≤ r) ∧
      let u := Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val
      let c := fun t : ℝ => min (s p.2.succ) (max (s p.2.castSucc) t)
      ∃ h : c (u ⟨l.val, by omega⟩) ≤ c (u ⟨r.val + 1, by omega⟩),
        clippedBoxWeight f xy γ s block p ≤
          lastPassage (rowSlice f l r hlr)
            ⟨(c (u ⟨l.val, by omega⟩), c (u ⟨r.val + 1, by omega⟩)), h⟩ := by
  -- A monotone fiber is precisely the consecutive slice between its endpoints.
  obtain ⟨l, r, hlr, hfiber⟩ := rowBlock_fiber_interval block hb p.1 hne
  refine ⟨l, r, hlr, hfiber, ?_⟩
  -- The provider clamps the actual extended tuple and bounds its slice length.
  obtain ⟨h, hpass⟩ := sameBox_le_lastPassage f xy γ l r hlr
    (s p.2.castSucc) (s p.2.succ) (hs (Fin.castSucc_le_succ p.2))
  refine ⟨h, ?_⟩
  -- Reindex the box sum by the same consecutive row ranks.
  rw [clippedBoxWeight, sum_monotone_row_fiber block p.1 l r hlr hfiber]
  exact hpass

/-- DOV T:airy-lp, Step 3: an empty row block has zero clipped weight. -/
theorem clippedBoxWeight_eq_zero_of_empty {k m : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ)
    (block : Fin (k + 1) → Fin m) (p : Fin m × Fin m)
    (h : ¬ ∃ j, block j = p.1) : clippedBoxWeight f xy γ s block p = 0 := by
  -- The summation fiber is empty.
  unfold clippedBoxWeight
  apply Finset.sum_eq_zero
  intro j hj
  exact False.elim (h ⟨j, (Finset.mem_filter.mp hj).2⟩)

/-- T:airy-lp, Step 3: rows of a box whose profiles are nonzero on its cell. -/
noncomputable def activeBoxRows {k m : ℕ} (f : RowProfiles k)
    (s : Fin (m + 1) → ℝ) (block : Fin (k + 1) → Fin m)
    (p : Fin m × Fin m) : Finset (Fin (k + 1)) := by
  classical
  exact Finset.univ.filter (fun j => block j = p.1 ∧
    ∃ t ∈ Set.Icc (s p.2.castSucc) (s p.2.succ), f j t ≠ 0)

/-- DOV T:airy-lp, Step 3 E:Xk: active rows bound the same-box supremum by N·D. -/
theorem sameBoxSup_le {k m : ℕ} (f : RowProfiles k) (s : Fin (m + 1) → ℝ)
    (block : Fin (k + 1) → Fin m) (hb : Monotone block) (N : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hinc : ∀ i : Fin m, ∀ j : Fin (k + 1), ∀ x ∈ Set.Icc (s i.castSucc) (s i.succ),
      ∀ y ∈ Set.Icc (s i.castSucc) (s i.succ), |f j y - f j x| ≤ D)
    (hcard : ∀ p, (activeBoxRows f s block p).card ≤ N) :
    (N : ℝ) * D ∈ upperBounds (sameBoxValues f s block) ∧
      sameBoxSup f s block ≤ (N : ℝ) * D := by
  classical
  have hnonneg : 0 ≤ (N : ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hD
  have hupper : (N : ℝ) * D ∈ upperBounds (sameBoxValues f s block) := by
    rintro z (rfl | ⟨p, l, r, hlr, t, hl, hr, ht₀, ht₁, rfl⟩)
    · exact hnonneg
    -- Expand an attaining simplex into increments indexed by offsets in the row interval.
    obtain ⟨γ, hγ, _⟩ := lastPassage_attained_ordinary (rowSlice f l r hlr) t
    let rank (j : Fin (r.val - l.val + 1)) : Fin (k + 1) :=
      ⟨l.val + j.val, by have := j.isLt; have := r.isLt; omega⟩
    let u := Simplex.withEndpoints (r.val - l.val) t.val.1 t.val.2 γ.val
    let w := fun j => f (rank j) (u j.succ) - f (rank j) (u j.castSucc)
    have hcell (i : Fin (r.val - l.val + 2)) :
        u i ∈ Set.Icc (s p.2.castSucc) (s p.2.succ) :=
      ⟨ht₀.1.trans (extension_bounds γ i).1, (extension_bounds γ i).2.trans ht₁.2⟩
    let A := Finset.univ.filter (fun j => rank j ∈ activeBoxRows f s block p)
    rw [← hγ]
    change (∑ j, w j) ≤ _
    -- Every selected rank is in the block, and inactive ranks vanish at both endpoints.
    have hsum : (∑ j ∈ A, w j) = ∑ j, w j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hblock : block (rank j) = p.1 := by
        apply le_antisymm
        · rw [← hr]
          exact hb (show l.val + j.val ≤ r.val by have := j.isLt; omega)
        · rw [← hl]
          exact hb (show l.val ≤ l.val + j.val by omega)
      have hz (x : ℝ) (hx : x ∈ Set.Icc (s p.2.castSucc) (s p.2.succ)) : f (rank j) x = 0 := by
        by_contra hn
        exact hj (by simp only [A, activeBoxRows, Finset.mem_filter, Finset.mem_univ, true_and]
                     exact ⟨hblock, x, hx, hn⟩)
      change f (rank j) (u j.succ) - f (rank j) (u j.castSucc) = 0
      rw [hz _ (hcell j.succ), hz _ (hcell j.castSucc), sub_self]
    -- The surviving offsets inject into the active rows of this box.
    have hA : A.card ≤ (activeBoxRows f s block p).card := by
      apply Finset.card_le_card_of_injOn rank
      · intro j hj
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      · intro i _ j _ hij
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))
    rw [← hsum]
    calc
      ∑ j ∈ A, w j ≤ ∑ _j ∈ A, D := Finset.sum_le_sum fun j _ =>
        (le_abs_self _).trans (hinc p.2 (rank j) _ (hcell _) _ (hcell _))
      _ = (A.card : ℝ) * D := by simp
      _ ≤ (N : ℝ) * D := mul_le_mul_of_nonneg_right (by exact_mod_cast hA.trans (hcard p)) hD
  exact ⟨hupper, csSup_le ⟨0, Or.inl rfl⟩ hupper⟩

/-- DOV T:airy-lp, Step 3 E:Xk: each clipped weight is bounded by the same-box supremum. -/
theorem clippedBoxWeight_le_sameBoxSup {k m : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ) (hs : Monotone s)
    (block : Fin (k + 1) → Fin m) (hb : Monotone block) (p : Fin m × Fin m) :
    clippedBoxWeight f xy γ s block p ≤ sameBoxSup f s block := by
  -- Compare with the passage between clamped endpoints in the nonempty block.
  by_cases hne : ∃ j, block j = p.1
  · obtain ⟨l, r, hlr, hfiber, h, hw⟩ := clippedBoxWeight_le_sameBox f xy γ s hs block hb p hne
    have hc (x : ℝ) : min (s p.2.succ) (max (s p.2.castSucc) x) ∈
        Set.Icc (s p.2.castSucc) (s p.2.succ) :=
      ⟨le_min (hs (Fin.castSucc_le_succ p.2)) (le_max_left _ _), min_le_left _ _⟩
    exact hw.trans ((isGreatest_sameBoxSup f s block).2 (Or.inr ⟨p, l, r, hlr, _,
      (hfiber l).2 ⟨le_rfl, hlr⟩, (hfiber r).2 ⟨hlr, le_rfl⟩, hc _, hc _, rfl⟩))
  · rw [clippedBoxWeight_eq_zero_of_empty f xy γ s block p hne]
    exact (isGreatest_sameBoxSup f s block).2 (Or.inl rfl)

/-- T:airy-lp, Step 3: boxes with a positive clipped row interval. -/
noncomputable def positiveClippedBoxes {k m : ℕ} (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ)
    (block : Fin (k + 1) → Fin m) : Finset (Fin m × Fin m) := by
  classical
  let u := Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val
  exact Finset.univ.filter (fun p => ∃ j : Fin (k + 1), block j = p.1 ∧
    min (u j.succ) (max (u j.castSucc) (s p.2.castSucc)) <
      min (u j.succ) (max (u j.castSucc) (s p.2.succ)))

/-- T:airy-lp, Step 3: the path length is the sum over its positive boxes. -/
theorem pathLength_eq_sum_positive_boxes {k m : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ) (hs : Monotone s)
    (hs₀ : s 0 = xy.val.1) (hs₁ : s (Fin.last m) = xy.val.2)
    (block : Fin (k + 1) → Fin m) :
    pathLength f xy γ = ∑ p ∈ positiveClippedBoxes xy γ s block,
      clippedBoxWeight f xy γ s block p := by
  classical
  -- Partition the row and time pairs by their row block and time cell.
  have hpartition : (∑ p : Fin m × Fin m, clippedBoxWeight f xy γ s block p) =
      ∑ j : Fin (k + 1), ∑ i : Fin m, clippedRowIncrement f xy γ s j i := by
    rw [Fintype.sum_prod_type]
    simp only [clippedBoxWeight]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_fiberwise Finset.univ block (fun j => clippedRowIncrement f xy γ s j i)
  -- A box outside this set has only equal clipped endpoints.
  have hzero (p : Fin m × Fin m) (hp : p ∉ positiveClippedBoxes xy γ s block) :
      clippedBoxWeight f xy γ s block p = 0 := by
    unfold clippedBoxWeight
    apply Finset.sum_eq_zero
    intro j hj
    have hb := (Finset.mem_filter.mp hj).2
    let u := Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val
    have hle : min (u j.succ) (max (u j.castSucc) (s p.2.castSucc)) ≤
        min (u j.succ) (max (u j.castSucc) (s p.2.succ)) :=
      min_le_min le_rfl (max_le_max le_rfl (hs (Fin.castSucc_le_succ p.2)))
    have hn : ¬ min (u j.succ) (max (u j.castSucc) (s p.2.castSucc)) <
        min (u j.succ) (max (u j.castSucc) (s p.2.succ)) := by
      intro h
      apply hp
      simp only [positiveClippedBoxes, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hb, h⟩
    have heq := le_antisymm hle (le_of_not_gt hn)
    change f j (min (u j.succ) (max (u j.castSucc) (s p.2.succ))) -
      f j (min (u j.succ) (max (u j.castSucc) (s p.2.castSucc))) = 0
    rw [← heq, sub_self]
  rw [pathLength_eq_sum_clipped f xy γ s hs₀ hs₁]
  change (∑ j : Fin (k + 1), ∑ i : Fin m, clippedRowIncrement f xy γ s j i) = _
  rw [← hpartition]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  exact hzero p hp

/-- DOV T:airy-lp, Step 3 E:Xk: the visited-box chain bounds a path by the same-box supremum. -/
theorem pathLength_le_sameBoxSup {k m : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (γ : jumpSimplex k xy) (s : Fin (m + 1) → ℝ) (hs : Monotone s)
    (hs₀ : s 0 = xy.val.1) (hs₁ : s (Fin.last m) = xy.val.2)
    (block : Fin (k + 1) → Fin m) (hb : Monotone block) :
    pathLength f xy γ ≤ ((m + m - 1 : ℕ) : ℝ) * sameBoxSup f s block := by
  -- Sum the literal clipped weights over the chain before bounding the supremum.
  have hboxes : (positiveClippedBoxes xy γ s block).card ≤ m + m - 1 :=
    positive_clipped_boxes_card xy γ s hs block hb
  have hZ : 0 ≤ sameBoxSup f s block := (isGreatest_sameBoxSup f s block).2 (Or.inl rfl)
  rw [pathLength_eq_sum_positive_boxes f xy γ s hs hs₀ hs₁ block]
  calc
    _ ≤ ∑ _p ∈ positiveClippedBoxes xy γ s block, sameBoxSup f s block :=
      Finset.sum_le_sum fun p _ => clippedBoxWeight_le_sameBoxSup f xy γ s hs block hb p
    _ = ((positiveClippedBoxes xy γ s block).card : ℝ) * sameBoxSup f s block := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hboxes) hZ

private theorem activeBoxRows_negated {k m : ℕ} (f : RowProfiles k)
    (s : Fin (m + 1) → ℝ) (block : Fin (k + 1) → Fin m) (p : Fin m × Fin m) :
    activeBoxRows (negatedRows f) s block p = activeBoxRows f s block p := by
  classical
  -- Rowwise negation preserves the nonzero test throughout the cell.
  unfold activeBoxRows
  apply Finset.filter_congr
  intro j _
  simp only [negatedRows, neg_apply, neg_ne_zero]

/-- T:airy-lp, Step 3: both attained passage values satisfy the sparse-box bound. -/
theorem passage_abs_le_sparse_boxes {k m : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (s : Fin (m + 1) → ℝ) (hs : Monotone s)
    (hs₀ : s 0 = xy.val.1) (hs₁ : s (Fin.last m) = xy.val.2)
    (block : Fin (k + 1) → Fin m) (hb : Monotone block) (N : ℕ) (D : ℝ)
    (hD : 0 ≤ D)
    (hinc : ∀ i : Fin m, ∀ j : Fin (k + 1), ∀ x ∈ Set.Icc (s i.castSucc) (s i.succ),
      ∀ y ∈ Set.Icc (s i.castSucc) (s i.succ), |f j y - f j x| ≤ D)
    (hcard : ∀ p : Fin m × Fin m, (activeBoxRows f s block p).card ≤ N) :
    |lastPassage f xy| ≤ ((m + m - 1 : ℕ) : ℝ) * ((N : ℝ) * D) ∧
    |backwardFirstPassage f xy| ≤ ((m + m - 1 : ℕ) : ℝ) * ((N : ℝ) * D) := by
  classical
  -- Bound the passage using the path estimate at its actual maximizing simplex.
  obtain ⟨γ, hγ, hγmax⟩ := lastPassage_attained_ordinary f xy
  have hpath : lastPassage f xy ≤ ((m + m - 1 : ℕ) : ℝ) * sameBoxSup f s block := by
    rw [← hγ]
    exact pathLength_le_sameBoxSup f xy γ s hs hs₀ hs₁ block hb
  have h := sameBoxSup_le f s block hb N D hD hinc hcard
  have hl : lastPassage f xy ≤ ((m + m - 1 : ℕ) : ℝ) * ((N : ℝ) * D) :=
    hpath.trans (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _))
  -- Negation preserves cell activity and increment magnitudes.
  have hninc : ∀ i : Fin m, ∀ j : Fin (k + 1), ∀ x ∈ Set.Icc (s i.castSucc) (s i.succ),
      ∀ y ∈ Set.Icc (s i.castSucc) (s i.succ),
        |negatedRows f j y - negatedRows f j x| ≤ D := by
    intro i j x hx y hy
    change |-f j y - -f j x| ≤ D
    rw [neg_sub_neg]
    exact hinc i j y hy x hx
  have hncard (p : Fin m × Fin m) : (activeBoxRows (negatedRows f) s block p).card ≤ N := by
    rw [activeBoxRows_negated]
    exact hcard p
  -- Bound the negative passage at its maximizing simplex by the same comparison.
  obtain ⟨δ, hδ, hδmax⟩ := lastPassage_attained_ordinary (negatedRows f) xy
  have hnegpath : lastPassage (negatedRows f) xy ≤
      ((m + m - 1 : ℕ) : ℝ) * sameBoxSup (negatedRows f) s block := by
    rw [← hδ]
    exact pathLength_le_sameBoxSup (negatedRows f) xy δ s hs hs₀ hs₁ block hb
  have hn := sameBoxSup_le (negatedRows f) s block hb N D hD hninc hncard
  have hf : lastPassage (negatedRows f) xy ≤
      ((m + m - 1 : ℕ) : ℝ) * ((N : ℝ) * D) :=
    hnegpath.trans (mul_le_mul_of_nonneg_left hn.2 (Nat.cast_nonneg _))
  -- The opposite maximizing tuples give the matching lower bounds by negation.
  have hnegγ : pathLength (negatedRows f) xy γ = -lastPassage f xy := by
    rw [show pathLength (negatedRows f) xy γ = -pathLength f xy γ by
      simp only [pathLength, negatedRows, neg_apply,
        neg_sub_neg, ← Finset.sum_neg_distrib, neg_sub], hγ]
  have hγδ : pathLength f xy δ = -lastPassage (negatedRows f) xy := by
    rw [show pathLength f xy δ = -pathLength (negatedRows f) xy δ by
      simp only [pathLength, negatedRows, neg_apply,
        neg_sub_neg, ← Finset.sum_neg_distrib, neg_sub], hδ]
  have hlowf : -(((m + m - 1 : ℕ) : ℝ) * ((N : ℝ) * D)) ≤ lastPassage f xy := by
    calc
      -(((m + m - 1 : ℕ) : ℝ) * ((N : ℝ) * D)) ≤ -lastPassage (negatedRows f) xy :=
        neg_le_neg hf
      _ = pathLength f xy δ := hγδ.symm
      _ ≤ lastPassage f xy := by simpa [hγ] using hγmax δ
  have hlowneg : -(((m + m - 1 : ℕ) : ℝ) * ((N : ℝ) * D)) ≤
      lastPassage (negatedRows f) xy := by
    calc
      -(((m + m - 1 : ℕ) : ℝ) * ((N : ℝ) * D)) ≤ -lastPassage f xy := neg_le_neg hl
      _ = pathLength (negatedRows f) xy γ := hnegγ.symm
      _ ≤ lastPassage (negatedRows f) xy := by simpa [hδ] using hδmax γ
  rw [backwardFirstPassage_eq_neg_lastPassage, abs_neg]
  exact ⟨abs_le.mpr ⟨hlowf, hl⟩, abs_le.mpr ⟨hlowneg, hf⟩⟩

end PathLaws.DL
end
