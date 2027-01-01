/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Audit.OwnJordan

/-! # Exactly which sets are regions

`isRegion_iff`: for polygons `C 0, .., C h` the hypothesis `VertexGuards.IsRegion C P` of the
theorem holds if and
only if the polygons are pairwise disjoint and `P` consists of the points that lie on one of them
or inside an
odd number of them. So every family of `h + 1` pairwise disjoint simple polygons bounds exactly
one region
(`exists_unique_region`). Apart from "pairwise disjoint" the hypothesis asks nothing of the
polygons. In
particular, the polygons can lie side by side or be nested to any depth, so the region may be
disconnected.

The final theorem is not used in this file. It is not proved here that a connected region has one
outer
polygon and `h` holes. The bounding-box argument draws on `Audit/OwnTheoremB.lean` from the earlier
orthogonal-polygon formalization credited in `formalization.yaml`. -/

@[expose] public section

namespace VertexGuards.InteriorForm
open VertexGuards.PolygonCoordinates Set Filter Topology

theorem on_compact {n : ℕ} (p : Poly n) : IsCompact {x | p.On x} := by
  have : {x | p.On x} = ⋃ i, between (p.v i) (p.v (nxt i)) := by ext x; simp [Poly.On]
  rw [this]
  refine isCompact_iUnion fun i => ?_
  rw [between_eq, segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

theorem odd_bounded {n : ℕ} (p : Poly n) : Bornology.IsBounded {x | par p x = 1} := by
  have : Nonempty (Fin n) := ⟨⟨0, by have := p.three; omega⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_min fun i => (p.v i).1
  obtain ⟨b, hb⟩ := Finite.exists_max fun i => (p.v i).1
  obtain ⟨a', ha'⟩ := Finite.exists_min fun i => (p.v i).2
  obtain ⟨b', hb'⟩ := Finite.exists_max fun i => (p.v i).2
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (p.v a).1 (p.v b).1 ×ˢ Icc (p.v a').2 (p.v b').2)).isBounded.subset fun y hy =>
      ?_
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, l, hl⟩ := box (show par p y = 1 from hy)
  exact ⟨⟨(ha j).trans hj, hi.le.trans (hb i)⟩, (ha' l).trans hl, hk.le.trans (hb' k)⟩

section
variable {h : ℕ} {n : Fin (h + 1) → ℕ} (p : ∀ k, Poly (n k))

/-- all the curves together -/
def curves : Set (ℝ × ℝ) := {x | ∃ k, (p k).On x}

/-- Total crossing parity over the boundary polygons. -/
noncomputable def tot (x : ℝ × ℝ) : ZMod 2 := ∑ k, par (p k) x

theorem curves_closed : IsClosed (curves p) := by
  have : curves p = ⋃ k, {x | (p k).On x} := by ext x; simp [curves]
  rw [this]; exact isClosed_iUnion_of_finite fun k => on_closed

theorem tot_iff {x : ℝ × ℝ} (hx : x ∉ curves p) : Odd {k | Inside (p k) x}.ncard ↔ tot p x = 1 := by
  classical
  have h1 : tot p x = ({k | Inside (p k) x}.ncard : ZMod 2) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : Inside (p k) x ↔ par (p k) x = 1 := by
      rw [inside_iff]; exact ⟨fun h => h.2, fun h => ⟨fun h' => hx ⟨k, h'⟩, h⟩⟩
    by_cases h3 : par (p k) x = 1
    · rw [ite_eq_left (h2.2 h3), h3]
    · rw [ite_eq_right fun h => h3 (h2.1 h), (z01 _).1 h3]
  rw [h1, ZMod.natCast_eq_one_iff_odd]

theorem tot_const {x : ℝ × ℝ} (hx : x ∉ curves p) : ∀ᶠ y in 𝓝 x, y ∉ curves p ∧ tot p y = tot p x
  := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ k, par (p k) y = par (p k) x :=
    eventually_all.2 fun k => par_const fun h => hx ⟨k, h⟩
  filter_upwards [(curves_closed p).isOpen_compl.mem_nhds hx, h1] with y h2 h3
  exact ⟨h2, Finset.sum_congr rfl fun k _ => h3 k⟩

theorem tot_open (a : ZMod 2) : IsOpen {x | x ∉ curves p ∧ tot p x = a} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h1, h2⟩
  filter_upwards [tot_const p h1] with y h3
  exact ⟨h3.1, h3.2.trans h2⟩

variable (hd : ∀ k l, k ≠ l → ∀ x, (p k).On x → ¬ (p l).On x)
include hd

/-- near a point of curve `k` there is no other curve, and the total parity is the one for curve
`k` plus a
constant -/
theorem only_one {k : Fin (h + 1)} {z : ℝ × ℝ} (hz : (p k).On z) : ∃ r : ZMod 2, ∀ᶠ y in 𝓝 z,
    (y ∈ curves p ↔ (p k).On y) ∧ tot p y = par (p k) y + r := by
  refine ⟨∑ l ∈ Finset.univ.erase k, par (p l) z, ?_⟩
  have E : ∀ᶠ y in 𝓝 z, ∀ l, l ≠ k → ¬ (p l).On y ∧ par (p l) y = par (p l) z := by
    refine eventually_all.2 fun l => ?_
    by_cases hl : l = k
    · exact .of_forall fun y h1 => absurd hl h1
    · have h1 := hd k l (fun h => hl h.symm) z hz
      filter_upwards [on_closed.isOpen_compl.mem_nhds h1, par_const h1] with y h2 h3 _
      exact ⟨h2, h3⟩
  filter_upwards [E] with y hy
  constructor
  · refine ⟨?_, fun h => ⟨k, h⟩⟩
    rintro ⟨l, hl⟩
    by_cases h1 : l = k
    · subst h1; exact hl
    · exact absurd hl (hy l h1).1
  · unfold tot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    exact Finset.sum_congr rfl fun l hl => (hy l (Finset.ne_of_mem_erase hl)).2

theorem tot_touches (a : ZMod 2) : curves p ⊆ closure {x | x ∉ curves p ∧ tot p x = a} := by
  rintro z ⟨k, hz⟩
  obtain ⟨r, hr⟩ := only_one p hd hz
  rw [mem_closure_iff_frequently]
  have h1 := mem_closure_iff_frequently.1 (touches (a - r) hz)
  refine (h1.and_eventually hr).mono ?_
  rintro y ⟨⟨h2, h3⟩, h4, h5⟩
  exact ⟨fun h => h2 (h4.1 h), by rw [h5, h3, sub_add_cancel]⟩

/-- for pairwise disjoint polygons, the points on the curves or inside an odd number of them form
a region -/
theorem odd_isRegion (C : Fin (h + 1) → VertexGuards.Polygon) (hC : ∀ k, (C k).carrier = {x | (p
  k).On x}) :
    VertexGuards.IsRegion C {x | x ∈ curves p ∨ Odd {k | Inside (p k) x}.ncard} := by
  have hU : (⋃ k, (C k).carrier) = curves p := by ext x; simp [hC, curves]
  have hQ : {x | x ∈ curves p ∨ Odd {k | Inside (p k) x}.ncard} = {x | x ∈ curves p ∨ tot p x = 1}
    := by
    ext x
    by_cases h1 : x ∈ curves p
    · simp only [mem_ofPred_eq, h1, true_or]
    · simp only [mem_ofPred_eq, tot_iff p h1]
  rw [hQ]
  set Q : Set (ℝ × ℝ) := {x | x ∈ curves p ∨ tot p x = 1} with hQ'
  have cQ : IsClosed Q := by
    have : Q = {x | x ∉ curves p ∧ tot p x = 0}ᶜ := by
      ext x
      simp only [hQ', mem_ofPred_eq, mem_compl_iff, not_and, ← z01, not_not]
      exact ⟨fun h h1 => h.resolve_left h1, fun h => or_iff_not_imp_left.2 h⟩
    rw [this]; exact (tot_open p 0).isClosed_compl
  have U1 : {x | x ∉ curves p ∧ tot p x = 1} ⊆ interior Q := interior_maximal (fun x h => .inr
    h.2) (tot_open p 1)
  have clo : Q ⊆ closure {x | x ∉ curves p ∧ tot p x = 1} := by
    intro x hx
    by_cases h1 : x ∈ curves p
    · exact tot_touches p hd 1 h1
    · exact subset_closure ⟨h1, hx.resolve_left h1⟩
  refine ⟨fun k l hkl => ?_, ?_, ?_, ?_⟩
  · rw [hC, hC, Set.disjoint_left]; exact fun x => hd k l hkl x
  · refine Metric.isCompact_of_isClosed_isBounded cQ ?_
    have h1 : Bornology.IsBounded (⋃ k, ({x | (p k).On x} ∪ {x | par (p k) x = 1})) :=
      Bornology.isBounded_iUnion.2 fun k => (on_compact (p k)).isBounded.union (odd_bounded (p k))
    refine h1.subset ?_
    rintro x (⟨k, hk⟩ | hx)
    · exact mem_iUnion.2 ⟨k, .inl hk⟩
    · by_contra h2
      have h3 : ∀ k, par (p k) x = 0 := fun k => (z01 _).1 fun h4 => h2 (mem_iUnion.2 ⟨k, .inr h4⟩)
      have h4 : tot p x = 0 := Finset.sum_eq_zero fun k _ => h3 k
      rw [h4] at hx; exact absurd hx (by decide)
  · exact (cQ.closure_subset_iff.2 interior_subset).antisymm (clo.trans (closure_mono U1))
  · rw [hU, cQ.frontier_eq]
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 (U1 ⟨h3, h1.resolve_left h3⟩)
    · intro h1
      refine ⟨.inl h1, fun h2 => ?_⟩
      obtain ⟨y, y1, y2, y3⟩ := mem_closure_iff_nhds.1 (tot_touches p hd 0 h1) _
        (isOpen_interior.mem_nhds h2)
      rcases interior_subset y1 with h4 | h4
      · exact y2 h4
      · rw [y3] at h4; exact absurd h4 (by decide)

omit hd in
/-- a region contains, off the curves, exactly the points inside an odd number of them -/
theorem region_odd (C : Fin (h + 1) → VertexGuards.Polygon) (hC : ∀ k, (C k).carrier = {x | (p
  k).On x}) {P : Set (ℝ × ℝ)}
    (H : VertexGuards.IsRegion C P) {x : ℝ × ℝ} (hx : x ∉ curves p) : x ∈ P ↔ tot p x = 1 := by
  classical
  have hd : ∀ k l, k ≠ l → ∀ x, (p k).On x → ¬ (p l).On x := by
    intro k l hkl x h1 h2
    have := H.disjoint k l hkl
    rw [hC, hC, Set.disjoint_left] at this
    exact this h1 h2
  have hK : frontier P = curves p := by rw [H.boundary]; ext x; simp [hC, curves]
  have cP := H.compact.isClosed
  have KP : curves p ⊆ P := hK ▸ cP.frontier_subset
  have int : ∀ y ∈ P, y ∉ curves p → y ∈ interior P := by
    intro y h1 h2
    by_contra h3
    exact h2 (hK ▸ cP.frontier_eq ▸ ⟨h1, h3⟩)
  have intK : ∀ y ∈ interior P, y ∉ curves p := by
    intro y h1 h2
    rw [← hK, cP.frontier_eq] at h2
    exact h2.2 h1
  let q : ℝ × ℝ → ZMod 2 := fun y => if y ∈ P then 1 else 0
  let e : ℝ × ℝ → ZMod 2 := fun y => q y + tot p y
  let V : ZMod 2 → Set (ℝ × ℝ) := fun a => interior {y | y ∉ curves p → e y = a}
  -- `e` does not change near any point, not even across an edge
  have loc : ∀ z, ∃ a, z ∈ V a := by
    intro z
    by_cases hz : z ∈ curves p
    · obtain ⟨k, hk⟩ := hz
      obtain ⟨r, hr⟩ := only_one p hd hk
      obtain ⟨O, OW, oO, hzO, A, B, hA, hB, hAB⟩ := local_two hk hr
      have off : ∀ y ∈ O, y ∉ curves p → y ∈ A ∪ B := fun y h1 h2 => hAB ▸ ⟨h1, fun h3 => h2 ⟨k,
        h3⟩⟩
      -- on a set in one piece `q` and the parity are constant
      have con : ∀ {A : Set (ℝ × ℝ)}, IsPreconnected A → A ⊆ O \ {x | (p k).On x} →
          ∀ y ∈ A, ∀ y' ∈ A, q y = q y' ∧ par (p k) y = par (p k) y' := by
        intro A hA hAO y hy y' hy'
        refine ⟨?_, par_eq_on hA (fun x hx => (hAO hx).2) hy hy'⟩
        have h1 : A ⊆ interior P ∪ Pᶜ := by
          intro w hw
          by_cases h2 : w ∈ P
          · exact .inl (int w h2 fun h3 => (hAO hw).2 ((OW (hAO hw).1).1.1 h3))
          · exact .inr h2
        have h2 : Disjoint (interior P) Pᶜ := Set.disjoint_left.2 fun w h3 h4 => h4
          (interior_subset h3)
        rcases hA.subset_or_subset isOpen_interior cP.isOpen_compl h2 h1 with h3 | h3
        · simp only [q, interior_subset (h3 hy), interior_subset (h3 hy'), ite_true]
        · have h4 : y ∉ P := h3 hy
          have h5 : y' ∉ P := h3 hy'
          simp only [q, h4, h5, ite_false]
      have cA := con hA (hAB ▸ subset_union_left)
      have cB := con hB (hAB ▸ subset_union_right)
      -- both values of `q` and both parities occur
      have hzP : z ∈ closure (interior P) := by rw [H.regular]; exact KP ⟨k, hk⟩
      obtain ⟨y1, y1O, y1P⟩ := mem_closure_iff_nhds.1 hzP O (oO.mem_nhds hzO)
      have hzP' : z ∈ closure Pᶜ := by
        have : z ∈ frontier P := hK ▸ ⟨k, hk⟩
        rw [frontier_eq_closure_inter_closure] at this; exact this.2
      obtain ⟨y0, y0O, y0P⟩ := mem_closure_iff_nhds.1 hzP' O (oO.mem_nhds hzO)
      obtain ⟨x1, x1O, x1K, x1p⟩ := mem_closure_iff_nhds.1 (touches 1 hk) O (oO.mem_nhds hzO)
      obtain ⟨x0, x0O, x0K, x0p⟩ := mem_closure_iff_nhds.1 (touches 0 hk) O (oO.mem_nhds hzO)
      have m1 := off y1 y1O (intK y1 y1P)
      have m0 := off y0 y0O fun h => y0P (KP h)
      have n1 : x1 ∈ A ∪ B := hAB ▸ ⟨x1O, x1K⟩
      have n0 : x0 ∈ A ∪ B := hAB ▸ ⟨x0O, x0K⟩
      have q1 : q y1 = 1 := ite_eq_left (interior_subset y1P)
      have q0 : q y0 = 0 := ite_eq_right y0P
      have key : ∀ y ∈ A ∪ B, ∀ y' ∈ A ∪ B, q y + par (p k) y = q y' + par (p k) y' := by
        have dec : ∀ a b c d : ZMod 2, a ≠ b → c ≠ d → a + c = b + d := by decide
        have ne : (1 : ZMod 2) ≠ 0 := by decide
        -- a point of `A` and a point of `B` differ in both
        have dif : ∀ y ∈ A, ∀ y' ∈ B, q y ≠ q y' ∧ par (p k) y ≠ par (p k) y' := by
          intro y hy y' hy'
          constructor
          · intro h1
            have all : ∀ w ∈ A ∪ B, q w = q y := by
              rintro w (hw | hw)
              · exact (cA w hw y hy).1
              · exact ((cB w hw y' hy').1).trans h1.symm
            exact ne (q1.symm.trans ((all y1 m1).trans ((all y0 m0).symm.trans q0)))
          · intro h1
            have all : ∀ w ∈ A ∪ B, par (p k) w = par (p k) y := by
              rintro w (hw | hw)
              · exact (cA w hw y hy).2
              · exact ((cB w hw y' hy').2).trans h1.symm
            exact ne (x1p.symm.trans ((all x1 n1).trans ((all x0 n0).symm.trans x0p)))
        rintro y (hy | hy) y' (hy' | hy')
        · rw [(cA y hy y' hy').1, (cA y hy y' hy').2]
        · exact dec _ _ _ _ (dif y hy y' hy').1 (dif y hy y' hy').2
        · exact (dec _ _ _ _ (dif y' hy' y hy).1 (dif y' hy' y hy).2).symm
        · rw [(cB y hy y' hy').1, (cB y hy y' hy').2]
      refine ⟨e y1, mem_interior.2 ⟨O, fun y hy hyK => ?_, oO, hzO⟩⟩
      have t1 := (OW hy).2
      have t2 := (OW y1O).2
      simp only [e]
      rw [t1, t2, ← add_assoc, ← add_assoc, key y (off y hy hyK) y1 m1]
    · refine ⟨e z, mem_interior_iff_mem_nhds.2 ?_⟩
      have h1 : ∀ᶠ y in 𝓝 z, q y = q z := by
        by_cases h2 : z ∈ P
        · filter_upwards [isOpen_interior.mem_nhds (int z h2 hz)] with y hy
          simp only [q, h2, interior_subset hy, ite_true]
        · filter_upwards [cP.isOpen_compl.mem_nhds h2] with y hy
          have hy : y ∉ P := hy
          simp only [q, h2, hy, ite_false]
      filter_upwards [h1, tot_const p hz] with y h2 h3 _
      simp only [e]; rw [h2, h3.2]
  have oV : ∀ a, IsOpen (V a) := fun a => isOpen_interior
  -- so it is the same everywhere; far away it is 0
  have zero : ∀ a : ZMod 2, a ≠ 0 → V a ≠ univ := by
    intro a ha h1
    have hb : Bornology.IsBounded (P ∪ ⋃ k, {x | par (p k) x = 1}) :=
      H.compact.isBounded.union (Bornology.isBounded_iUnion.2 fun k => odd_bounded (p k))
    obtain ⟨y, hy⟩ : ∃ y, y ∉ P ∪ ⋃ k, {x | par (p k) x = 1} := by
      by_contra h2; push Not at h2
      exact NormedSpace.unbounded_univ ℝ (ℝ × ℝ) (eq_univ_of_forall h2 ▸ hb)
    have h2 : y ∉ P := fun h => hy (.inl h)
    have h3 : tot p y = 0 := Finset.sum_eq_zero fun k _ => (z01 _).1 fun h => hy (.inr
      (mem_iUnion.2 ⟨k, h⟩))
    have h4 := interior_subset (h1 ▸ mem_univ y : y ∈ V a) fun h => h2 (KP h)
    simp only [e, q, h2, h3, ite_false, add_zero] at h4
    exact ha h4.symm
  have two' : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have dis : Disjoint (V 0) (V 1) := by
    rw [Set.disjoint_left]
    intro w h1 h2
    obtain ⟨y, y1, y2⟩ : ∃ y ∈ V 0 ∩ V 1, y ∉ curves p := by
      by_cases hw : w ∈ curves p
      · obtain ⟨y, h3, h4⟩ := mem_closure_iff_nhds.1 (tot_touches p hd 0 hw) _
          (((oV 0).inter (oV 1)).mem_nhds ⟨h1, h2⟩)
        exact ⟨y, h3, h4.1⟩
      · exact ⟨w, ⟨h1, h2⟩, hw⟩
    have h3 := interior_subset y1.1 y2
    have h4 := interior_subset y1.2 y2
    rw [h3] at h4; exact absurd h4 (by decide)
  have cov : (univ : Set (ℝ × ℝ)) ⊆ V 0 ∪ V 1 := by
    intro z _
    obtain ⟨a, ha⟩ := loc z
    rcases two' a with rfl | rfl
    · exact .inl ha
    · exact .inr ha
  have V0 : V 0 = univ := by
    rcases isPreconnected_univ.subset_or_subset (oV 0) (oV 1) dis cov with h1 | h1
    · exact univ_subset_iff.1 h1
    · exact absurd (univ_subset_iff.1 h1) (zero 1 (by decide))
  have h1 : e x = 0 := interior_subset (V0 ▸ mem_univ x : x ∈ V 0) hx
  have h2 : ∀ a b : ZMod 2, a + b = 0 → (a = 1 ↔ b = 1) := by decide
  rw [← h2 _ _ h1]
  simp only [q]
  by_cases h3 : x ∈ P <;> simp [h3]

end

/-- **What `VertexGuards.IsRegion` means**: the polygons are pairwise disjoint, and `P` is the set
of all points
that lie on one of them or inside an odd number of them. -/
theorem isRegion_iff {h : ℕ} {n : Fin (h + 1) → ℕ} (p : ∀ k, Poly (n k)) (C : Fin (h + 1) →
  VertexGuards.Polygon)
    (hC : ∀ k, (C k).carrier = {x | (p k).On x}) (P : Set (ℝ × ℝ)) : VertexGuards.IsRegion C P ↔
      (∀ k l, k ≠ l → ∀ x, (p k).On x → ¬ (p l).On x) ∧
      P = {x | (∃ k, (p k).On x) ∨ Odd {k | Inside (p k) x}.ncard} := by
  constructor
  · intro H
    refine ⟨fun k l hkl x h1 h2 => ?_, ?_⟩
    · have := H.disjoint k l hkl
      rw [hC, hC, Set.disjoint_left] at this
      exact this h1 h2
    · ext x
      by_cases hx : x ∈ curves p
      · have h1 : x ∈ P := by
          refine H.compact.isClosed.frontier_subset ?_
          rw [H.boundary]
          obtain ⟨k, hk⟩ := hx
          exact mem_iUnion.2 ⟨k, by rw [hC]; exact hk⟩
        exact ⟨fun _ => .inl hx, fun _ => h1⟩
      · rw [region_odd p C hC H hx, ← tot_iff p hx]
        exact ⟨.inr, fun h => h.resolve_left hx⟩
  · rintro ⟨hd, rfl⟩
    exact odd_isRegion p hd C hC

/-- **Every family of pairwise disjoint polygons bounds exactly one region.** -/
theorem exists_unique_region {h : ℕ} (C : Fin (h + 1) → VertexGuards.Polygon)
    (hd : ∀ k l, k ≠ l → Disjoint (C k).carrier (C l).carrier) : ∃! P, VertexGuards.IsRegion C P
      := by
  choose p _ _ hC using fun k => ofPkg (C k)
  refine ⟨_, (isRegion_iff p C hC _).2 ⟨fun k l hkl x h1 h2 => ?_, rfl⟩, fun P H => ((isRegion_iff
    p C hC P).1 H).2⟩
  have := hd k l hkl
  rw [hC, hC, Set.disjoint_left] at this
  exact this h1 h2

end VertexGuards.InteriorForm
