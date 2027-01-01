/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability
public import Mathlib.Combinatorics.Hall.Finite

/-! The size and degree estimates for the core in Section 7.1. -/

@[expose] public section

/- EN.Extension.Pairing -/
section
/- EN.Extension.Core -/
section


namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two constants u₀ and s₀ in Section 7.1, at degree bound D. -/
noncomputable def u₀ (D : ℕ) : ℝ := (D : ℝ) / 10 ^ 6

/-- The maximum number of neighbours a vertex of P has outside its prescribed parts. -/
noncomputable def s₀ (D : ℕ) : ℝ := (21 / (10 : ℝ) ^ 9) * D

/-- The union of the five original parts. -/
def regionVertices {D : ℕ} (r : NearlySaturatedRegion G D) : Finset V :=
  Finset.univ.biUnion r.part

/-- The vertices outside the region with at least four fifths of the degree
bound in neighbours inside the region. -/
noncomputable def nearRegionVertices {D : ℕ} (r : NearlySaturatedRegion G D) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    v ∉ regionVertices G r ∧ (4 : ℝ) / 5 * D ≤ (G.neighborFinset v ∩ regionVertices G r).card

private theorem adjacent_parts_ne (i : Fin 5) : i - 1 ≠ i + 1 := by
  revert i
  decide

private theorem sidePart_card {D : ℕ} (r : NearlySaturatedRegion G D) (i : Fin 5) :
    (prescribedParts r.part i).card = (r.part (i - 1)).card + (r.part (i + 1)).card :=
  Finset.card_union_of_disjoint (r.disjoint (adjacent_parts_ne i))

omit [Fintype V] in
private theorem card_inter_add_sdiff (A B : Finset V) :
    (A ∩ B).card + (A \ B).card = A.card := by
  rw [Nat.add_comm, ← Finset.sdiff_inter_self_left A B]
  exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left

private theorem prescribed_degree_lower {D : ℕ} (r : NearlySaturatedRegion G D) (i : Fin 5)
    {v : V} (hv : v ∈ r.part i) :
    ((r.part (i - 1)).card : ℝ) + (r.part (i + 1)).card - (D : ℝ) / 10 ^ 9 ≤
      ((prescribedParts r.part i ∩ G.neighborFinset v).card : ℝ) := by
  have h := r.missing_bound i v hv
  have heq := card_inter_add_sdiff (prescribedParts r.part i) (G.neighborFinset v)
  rw [sidePart_card G r i] at heq
  have heq' : (((prescribedParts r.part i) ∩ G.neighborFinset v).card : ℝ) +
      (((prescribedParts r.part i) \ G.neighborFinset v).card : ℝ) =
      ((r.part (i - 1)).card : ℝ) + (r.part (i + 1)).card := by exact_mod_cast heq
  linarith

/-- (C1), the upper bound on the size of each original part. -/
theorem part_card_upper {D : ℕ} (r : NearlySaturatedRegion G D) (hD : 0 < D)
    (hmax : G.maxDegree ≤ D) (i : Fin 5) :
    ((r.part i).card : ℝ) ≤ (1 / 2 + 11 / (10 : ℝ) ^ 9) * D := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hn : (r.part (i + 1)).Nonempty := by
    apply Finset.card_pos.mp
    have h : (0 : ℝ) < (r.part (i + 1)).card :=
      lt_of_lt_of_le (mul_pos (by norm_num) hd) (r.size_bound (i + 1))
    exact_mod_cast h
  obtain ⟨v, hv⟩ := hn
  have h := prescribed_degree_lower G r (i + 1) hv
  rw [add_sub_cancel_right] at h
  have hle :
      ((prescribedParts r.part (i + 1) ∩ G.neighborFinset v).card : ℝ) ≤ D := by
    have hh : (prescribedParts r.part (i + 1) ∩ G.neighborFinset v).card ≤ D :=
      (Finset.card_le_card Finset.inter_subset_right).trans ((G.degree_le_maxDegree v).trans hmax)
    exact_mod_cast hh
  have hlower := r.size_bound (i + 1 + 1)
  norm_num at h hlower ⊢
  linarith only [h, hle, hlower]

/-- (C2), the bound on neighbours outside the prescribed parts. -/
theorem outside_prescribed_degree_le {D : ℕ} (r : NearlySaturatedRegion G D)
    (hmax : G.maxDegree ≤ D) (i : Fin 5) {v : V} (hv : v ∈ r.part i) :
    ((G.neighborFinset v \ prescribedParts r.part i).card : ℝ) ≤ s₀ D := by
  have heq : ((G.neighborFinset v ∩ prescribedParts r.part i).card : ℝ) +
      (G.neighborFinset v \ prescribedParts r.part i).card = G.degree v := by
    exact_mod_cast card_inter_add_sdiff (G.neighborFinset v) (prescribedParts r.part i)
  rw [Finset.inter_comm] at heq
  have hd : (G.degree v : ℝ) ≤ D := by exact_mod_cast (G.degree_le_maxDegree v).trans hmax
  have hs := prescribed_degree_lower G r i hv
  have hleft := r.size_bound (i - 1)
  have hright := r.size_bound (i + 1)
  norm_num [s₀] at hs hleft hright ⊢
  linarith only [heq, hd, hs, hleft, hright]

/-- The original region has at most 2.51D vertices. -/
theorem regionVertices_card_le {D : ℕ} (r : NearlySaturatedRegion G D) (hD : 0 < D)
    (hmax : G.maxDegree ≤ D) : ((regionVertices G r).card : ℝ) ≤ (251 / 100 : ℝ) * D := by
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc
    _ ≤ ∑ i, ((r.part i).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := r.part))
    _ ≤ ∑ _i : Fin 5, (1 / 2 + 11 / (10 : ℝ) ^ 9) * D :=
      Finset.sum_le_sum fun i _ => part_card_upper G r hD hmax i
    _ ≤ _ := by norm_num; linarith

theorem count_adjacent_between (A B : Finset V) :
    (∑ v ∈ A, (G.neighborFinset v ∩ B).card) = ∑ u ∈ B, (G.neighborFinset u ∩ A).card := by
  have h1 (X : Finset V) (v : V) :
      G.neighborFinset v ∩ X = X.filter (G.Adj v) := by ext u; simp [and_comm]
  simp_rw [h1, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    have h := G.adj_comm v u
    exact if_congr h rfl rfl

/-- (C3), the number of outside vertices with at least four fifths of their
degree budget in the original region. -/
theorem nearRegionVertices_card_lt {D : ℕ} (r : NearlySaturatedRegion G D) (hD : 0 < D)
    (hmax : G.maxDegree ≤ D) :
    ((nearRegionVertices G r).card : ℝ) < u₀ D / 10 := by
  let P := regionVertices G r
  let U := nearRegionVertices G r
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hU (v : V) (hv : v ∈ U) :
      v ∉ P ∧ (4 : ℝ) / 5 * D ≤ (G.neighborFinset v ∩ P).card :=
    (Finset.mem_filter.mp hv).2
  have hbound (v : V) (hv : v ∈ P) : ((G.neighborFinset v ∩ U).card : ℝ) ≤ s₀ D := by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
    have hsub : G.neighborFinset v ∩ U ⊆ G.neighborFinset v \ prescribedParts r.part i := by
      intro u hu
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_sdiff.mpr ⟨ha, fun hp => (hU u hb).1 ?_⟩
      apply Finset.mem_biUnion.mpr
      rcases Finset.mem_union.mp hp with hl | hr
      · exact ⟨i - 1, Finset.mem_univ _, hl⟩
      · exact ⟨i + 1, Finset.mem_univ _, hr⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((G.neighborFinset v ∩ U).card : ℝ) ≤
      (G.neighborFinset v \ prescribedParts r.part i).card).trans
      (outside_prescribed_degree_le G r hmax i hi)
  have htotal :
      (U.card : ℝ) * ((4 : ℝ) / 5 * D) ≤ (P.card : ℝ) * s₀ D := by
    calc
      _ = ∑ _v ∈ U, (4 : ℝ) / 5 * D := by simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ U, ((G.neighborFinset v ∩ P).card : ℝ) :=
        Finset.sum_le_sum fun v hv => (hU v hv).2
      _ = ∑ v ∈ P, ((G.neighborFinset v ∩ U).card : ℝ) := by
        exact_mod_cast count_adjacent_between G U P
      _ ≤ ∑ _v ∈ P, s₀ D := Finset.sum_le_sum hbound
      _ = _ := by simp [nsmul_eq_mul]
  have ht : (U.card : ℝ) * ((4 : ℝ) / 5 * D) ≤
      ((251 : ℝ) / 100 * D) * s₀ D := htotal.trans (mul_le_mul_of_nonneg_right
        (regionVertices_card_le G r hD hmax) (by unfold s₀; positivity))
  change (U.card : ℝ) < _
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (4 : ℝ) / 5 * D)
  apply ht.trans_lt
  unfold s₀ u₀
  nlinarith [sq_pos_of_pos hd]

end EN.Extension
end

/- EN.Extension.Classes -/
section
/- Assembling the colouring and applying Hall's theorem in Section 7.2. -/

namespace EN.Extension

universe u v

variable {V : Type u} (G : SimpleGraph V)

/-- An edge lies in the interior family when it meets R. -/
def MeetsVertexSet (R : Set V) (e : Edge G) : Prop := ∃ v ∈ e.val, v ∈ R

/-- Lemma 7.2. Combine exterior colours with a partition of the interior family
into induced matchings, whose distinct colours avoid the exterior conflicts. -/
theorem colouring_of_classes {C : Type v} {K : Type*} (R : Set V)
    (classOf : {e : Edge G // MeetsVertexSet G R e} → K)
    (extColour : {e : Edge G // ¬MeetsVertexSet G R e} → C)
    (col : K → C) (hcol : Function.Injective col)
    (hclass : ∀ e f : {e : Edge G // MeetsVertexSet G R e},
      classOf e = classOf f → ¬Conflict G e.val f.val)
    (hext : ∀ e f : {e : Edge G // ¬MeetsVertexSet G R e},
      Conflict G e.val f.val → extColour e ≠ extColour f)
    (hforb : ∀ (e : {e : Edge G // MeetsVertexSet G R e})
      (f : {e : Edge G // ¬MeetsVertexSet G R e}), Conflict G e.val f.val →
        col (classOf e) ≠ extColour f) :
    ∃ c : Edge G → C, IsStrongEdgeColouring G c ∧ ∀ e, c e.val = extColour e := by
  classical
  let c (e : Edge G) : C :=
    if h : MeetsVertexSet G R e then col (classOf ⟨e, h⟩) else extColour ⟨e, h⟩
  refine ⟨c, ?_, fun e => dite_eq_right e.property⟩
  intro e f hf
  have hswap : Conflict G f e := by
    obtain ⟨hne, x, hx, y, hy, hxy⟩ := hf
    exact ⟨hne.symm, y, hy, x, hx, hxy.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  by_cases he : MeetsVertexSet G R e <;> by_cases hF : MeetsVertexSet G R f
  · intro heq
    exact hclass ⟨e, he⟩ ⟨f, hF⟩
      (hcol (by simpa only [c, dite_eq_left he, dite_eq_left hF] using heq)) hf
  · simpa only [c, dite_eq_left he, dite_eq_right hF] using hforb ⟨e, he⟩ ⟨f, hF⟩ hf
  · simpa only [c, dite_eq_left hF, dite_eq_right he] using (hforb ⟨f, hF⟩ ⟨e, he⟩ hswap).symm
  · simpa only [c, dite_eq_right he, dite_eq_right hF] using hext ⟨e, he⟩ ⟨f, hF⟩ hf

section Hall

variable {K C : Type*} [Finite K] [DecidableEq C]

/-- The colours in the unused palette forbidden on every class in S. -/
def commonForbidden (unused : Finset C) (forbidden : K → Finset C) (S : Finset K) : Finset C :=
  unused.filter fun c => ∀ k ∈ S, c ∈ forbidden k

omit [Finite K] in
/-- A colour is common forbidden if it is unused and every member of S forbids it. -/
theorem mem_commonForbidden {unused : Finset C} {forbidden : K → Finset C}
    {S : Finset K} {c : C} :
    c ∈ commonForbidden unused forbidden S ↔ c ∈ unused ∧ ∀ k ∈ S, c ∈ forbidden k := by
  simp only [commonForbidden, Finset.mem_filter]

/-- Hall's condition for the classes, with the common forbidden colours
subtracted from the palette. -/
theorem classHall_iff (unused : Finset C) (forbidden : K → Finset C) :
    (∃ assign : K → C, Function.Injective assign ∧
      ∀ k, assign k ∈ unused ∧ assign k ∉ forbidden k) ↔
      ∀ S : Finset K, S.Nonempty → S.card + (commonForbidden unused forbidden S).card ≤ unused.card
        := by
  classical
  let lists (k : K) := unused \ forbidden k
  have hU (S : Finset K) :
      S.biUnion lists = unused \ commonForbidden unused forbidden S := by
    ext c
    simp only [Finset.mem_biUnion, lists, Finset.mem_sdiff, commonForbidden, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, hc, hnot⟩
      exact ⟨hc, fun h => hnot (h.2 k hk)⟩
    · rintro ⟨hc, hnot⟩
      push Not at hnot
      obtain ⟨k, hk, hallowed⟩ := hnot hc
      exact ⟨k, hk, hc, hallowed⟩
  have hCard (S : Finset K) :
      (S.biUnion lists).card + (commonForbidden unused forbidden S).card = unused.card := by
    rw [hU]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  constructor
  · rintro ⟨f, hfinj, h⟩ S _
    have hf k : f k ∈ lists k := Finset.mem_sdiff.mpr (h k)
    have hle := (Finset.all_card_le_biUnion_card_iff_existsInjective' lists).2 ⟨f, hfinj, hf⟩ S
    have := hCard S
    omega
  · intro h
    have hAll (S : Finset K) : S.card ≤ (S.biUnion lists).card := by
      by_cases hS : S.Nonempty
      · have hle := h S hS
        have := hCard S
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
    obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' lists).1 hAll
    exact ⟨f, hfinj, fun i => Finset.mem_sdiff.mp (hf i)⟩

end Hall

section GreedyLists

variable {K C : Type*} [DecidableEq C]

omit [DecidableEq C] in
/-- For a finite collection of requests, extend an injective partial list assignment.
Each remaining list has more choices than the total number of other requests. -/
theorem extendListAssignment [DecidableEq K] {S T : Finset K} (hST : S ⊆ T) (allowed : K → Finset C)
    (a : S → C) (hinj : Function.Injective a) (ha : ∀ x, a x ∈ allowed x.val)
    (hsize : ∀ x ∈ T \ S, T.card ≤ (allowed x).card) :
    ∃ b : T → C, Function.Injective b ∧
      (∀ x, b x ∈ allowed x.val) ∧
      ∀ x : S, b ⟨x.val, hST x.property⟩ = a x := by
  classical
  let U := T \ S
  let used := S.attach.image a
  let listFor (x : U) := allowed x.val \ used
  have hused : used.card ≤ S.card := by
    simpa [used] using (Finset.card_image_le (s := S.attach) (f := a))
  have hU : U.card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hST
  have hlist (x : U) : U.card ≤ (listFor x).card := by
    have hcard := Finset.card_le_card (Finset.inter_subset_right (s₁ := allowed x.val) (s₂ := used))
    have heq := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left (s₁ := allowed x.val) (s₂ := used))
    have he : allowed x.val \ (allowed x.val ∩ used) = allowed x.val \ used := by
      ext c
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [he] at heq
    have hx := hsize x.val x.property
    change U.card ≤ (allowed x.val \ used).card
    omega
  have hHall (Q : Finset U) : Q.card ≤ (Q.biUnion listFor).card := by
    by_cases hQ : Q.Nonempty
    · obtain ⟨x, hx⟩ := hQ
      have hsub := Finset.subset_biUnion_of_mem listFor hx
      have hQ' := Finset.card_le_univ Q
      have hQ'' : Q.card ≤ U.card := by simpa using hQ'
      exact hQ''.trans ((hlist x).trans (Finset.card_le_card hsub))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hQ]
  obtain ⟨g, hginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' listFor).1 hHall
  have belong (x : T) (hx : x.val ∉ S) : x.val ∈ U :=
    Finset.mem_sdiff.mpr ⟨x.property, hx⟩
  let b (x : T) := if hx : x.val ∈ S then a ⟨x.val, hx⟩ else g ⟨x.val, belong x hx⟩
  have hFresh (x : U) (y : S) : g x ≠ a y := by
    intro heq
    exact (Finset.mem_sdiff.mp (hg x)).2
      (Finset.mem_image.mpr ⟨y, S.mem_attach y, heq.symm⟩)
  refine ⟨b, ?_, ?_, fun x => dite_eq_left x.property⟩
  · intro x y heq
    by_cases hx : x.val ∈ S <;> by_cases hy : y.val ∈ S
    · have h : a ⟨x.val, hx⟩ = a ⟨y.val, hy⟩ := by simpa [b, hx, hy] using heq
      exact Subtype.ext (congrArg (fun z : S => z.val) (hinj h))
    · exact (hFresh ⟨y.val, belong y hy⟩ ⟨x.val, hx⟩ (by simpa [b, hx, hy] using heq.symm)).elim
    · exact (hFresh ⟨x.val, belong x hx⟩ ⟨y.val, hy⟩ (by simpa [b, hx, hy] using heq)).elim
    · have h : g ⟨x.val, belong x hx⟩ = g ⟨y.val, belong y hy⟩ := by simpa [b, hx, hy] using heq
      exact Subtype.ext (congrArg (fun z : U => z.val) (hginj h))
  · intro x
    by_cases hx : x.val ∈ S
    · simpa [b, hx] using ha ⟨x.val, hx⟩
    · simpa [b, hx] using (Finset.mem_sdiff.mp (hg ⟨x.val, belong x hx⟩)).1

/-- Complete a precolouring using the remaining palette and Hall's condition. -/
theorem assignClassesAfterPrecolouring [DecidableEq K] {S T : Finset K}
    (hST : S ⊆ T) (palette : Finset C) (forbidden : K → Finset C)
    (a : S → C) (haInj : Function.Injective a)
    (ha : ∀ x, a x ∈ palette ∧ a x ∉ forbidden x.val)
    (hall : ∀ Q : Finset ↥(T \ S), Q.Nonempty →
      S.card + Q.card + (commonForbidden (palette \ S.attach.image a)
        (fun x : ↥(T \ S) => forbidden x.val) Q).card ≤ palette.card) :
    ∃ b : T → C, Function.Injective b ∧
      (∀ x, b x ∈ palette ∧ b x ∉ forbidden x.val) ∧
      ∀ x : S, b ⟨x.val, hST x.property⟩ = a x := by
  classical
  let U := T \ S
  let used := S.attach.image a
  let unused := palette \ used
  have hused : used ⊆ palette := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact (ha x).1
  have hcard : unused.card + S.card = palette.card := by
    have h := Finset.card_sdiff_add_card_eq_card hused
    have hs : used.card = S.card := by
      simpa [used] using (Finset.card_image_of_injective S.attach haInj)
    rw [← hs]
    exact h
  obtain ⟨g, hgInj, hg⟩ := (classHall_iff unused (fun x : U => forbidden x.val)).2
    (fun Q hQ => by
      have h := hall Q hQ
      change S.card + Q.card + (commonForbidden unused (fun x : U => forbidden x.val) Q).card ≤
        palette.card at h
      omega)
  have belong (x : T) (hx : x.val ∉ S) : x.val ∈ U :=
    Finset.mem_sdiff.mpr ⟨x.property, hx⟩
  let b (x : T) := if hx : x.val ∈ S then a ⟨x.val, hx⟩ else g ⟨x.val, belong x hx⟩
  have hFresh (x : U) (y : S) : g x ≠ a y := by
    intro heq
    exact (Finset.mem_sdiff.mp (hg x).1).2
      (Finset.mem_image.mpr ⟨y, S.mem_attach y, heq.symm⟩)
  refine ⟨b, ?_, ?_, fun x => dite_eq_left x.property⟩
  · intro x y heq
    by_cases hx : x.val ∈ S <;> by_cases hy : y.val ∈ S
    · have h : a ⟨x.val, hx⟩ = a ⟨y.val, hy⟩ := by simpa [b, hx, hy] using heq
      exact Subtype.ext (congrArg (fun z : S => z.val) (haInj h))
    · exact (hFresh ⟨y.val, belong y hy⟩ ⟨x.val, hx⟩ (by simpa [b, hx, hy] using heq.symm)).elim
    · exact (hFresh ⟨x.val, belong x hx⟩ ⟨y.val, hy⟩ (by simpa [b, hx, hy] using heq)).elim
    · have h : g ⟨x.val, belong x hx⟩ = g ⟨y.val, belong y hy⟩ := by simpa [b, hx, hy] using heq
      exact Subtype.ext (congrArg (fun z : U => z.val) (hgInj h))
  · intro x
    by_cases hx : x.val ∈ S
    · simpa [b, hx] using ha ⟨x.val, hx⟩
    · have h := hg ⟨x.val, belong x hx⟩
      simpa [b, hx] using And.intro (Finset.mem_sdiff.mp h.1).1 h.2

end GreedyLists

end EN.Extension
end

/- EN.Extension.Enlargement -/
section
/- Enlarging the original parts as in Section 7.1. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The neighbours of v in the original part i. -/
def originalPartNeighbors (v : V) (i : Fin 5) : Finset V :=
  G.neighborFinset v ∩ r.part i

/-- The outside vertices sufficiently adjacent to both prescribed original parts. -/
noncomputable def newPart (i : Fin 5) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    v ∉ regionVertices G r ∧ ∀ j ∈ cycleSides i,
      (99 / 100 : ℝ) * (r.part j).card ≤ (originalPartNeighbors G r v j).card

/-- The union of the sets of newly added vertices. -/
noncomputable def newVertices : Finset V := Finset.univ.biUnion (newPart G r)

/-- The enlarged original part, denoted R_i. -/
noncomputable def enlargedPart (i : Fin 5) : Finset V := r.part i ∪ newPart G r i

theorem mem_newPart {v : V} {i : Fin 5} :
    v ∈ newPart G r i ↔ v ∉ regionVertices G r ∧ ∀ j ∈ cycleSides i,
      (99 / 100 : ℝ) * (r.part j).card ≤ (originalPartNeighbors G r v j).card := by
  exact Finset.mem_filter.trans (by simp)

private theorem originalPartNeighbors_disjoint (v : V) {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (originalPartNeighbors G r v i) (originalPartNeighbors G r v j) :=
  (r.disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right

private theorem two_originalPartNeighbors_card_le (v : V) {i j : Fin 5} (hij : i ≠ j)
    (B : Finset V) (hI : r.part i ⊆ B) (hJ : r.part j ⊆ B) :
    (originalPartNeighbors G r v i).card + (originalPartNeighbors G r v j).card ≤
      (G.neighborFinset v ∩ B).card := by
  rw [← Finset.card_union_of_disjoint (originalPartNeighbors_disjoint G r v hij)]
  apply Finset.card_le_card (Finset.union_subset ?_ ?_)
  · intro u hu
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, hI (Finset.mem_inter.mp hu).2⟩
  · intro u hu
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, hJ (Finset.mem_inter.mp hu).2⟩

private theorem oppositeSides_ne (i : Fin 5) : i - 1 ≠ i + 1 := by
  revert i
  decide

private theorem part_subset_region (i : Fin 5) : r.part i ⊆ regionVertices G r := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩

/-- Every newly assigned vertex lies in U. -/
theorem newVertices_subset_nearRegion : newVertices G r ⊆ nearRegionVertices G r := by
  intro v hv
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
  have h := (mem_newPart G r).mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, ?_⟩
  have hcard := two_originalPartNeighbors_card_le G r v (oppositeSides_ne i)
    (regionVertices G r) (part_subset_region G r _) (part_subset_region G r _)
  have hcard' : ((originalPartNeighbors G r v (i - 1)).card : ℝ) +
      (originalPartNeighbors G r v (i + 1)).card ≤ (G.neighborFinset v ∩ regionVertices G r).card
        := by
    exact_mod_cast hcard
  have hleft := h.2 (i - 1) (by simp [cycleSides])
  have hright := h.2 (i + 1) (by simp [cycleSides])
  have hlow₁ := r.size_bound (i - 1)
  have hlow₂ := r.size_bound (i + 1)
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  norm_num at hlow₁ hlow₂
  linarith

/-- The enlarged parts inherit the lower bound on the sizes of the original parts. -/
theorem enlargedPart_card_lower (i : Fin 5) :
    (1 / 2 - 1 / (10 : ℝ) ^ 8) * D ≤ ((enlargedPart G r i).card : ℝ) :=
  (r.size_bound i).trans (by exact_mod_cast Finset.card_le_card (Finset.subset_union_left :
    r.part i ⊆ enlargedPart G r i))

/-- The upper bound on r_i in (C5). -/
theorem enlargedPart_card_upper (hD : 0 < D) (hmax : G.maxDegree ≤ D) (i : Fin 5) :
    ((enlargedPart G r i).card : ℝ) ≤ (1 / 2 + 12 / (10 : ℝ) ^ 8) * D := by
  have hC := nearRegionVertices_card_lt G r hD hmax
  have hsub : newPart G r i ⊆ nearRegionVertices G r := by
    intro v hv
    exact newVertices_subset_nearRegion G r (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)
  have hC' : ((newPart G r i).card : ℝ) ≤ (nearRegionVertices G r).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hcard : ((enlargedPart G r i).card : ℝ) ≤ (r.part i).card + (newPart G r i).card := by
    exact_mod_cast Finset.card_union_le (r.part i) (newPart G r i)
  have hP := part_card_upper G r hD hmax i
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  norm_num [u₀] at hC hP ⊢
  linarith

/-- The two original neighbour sets determining different assignments have
at least three distinct indices. Their degree lower bounds prohibit a repeated assignment. -/
theorem newPart_disjoint (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    Pairwise (fun i j => Disjoint (newPart G r i) (newPart G r j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hi hj
  obtain ⟨k, hk, hki⟩ := exists_distinguishing_cycle_neighbor hij.symm
  let A := originalPartNeighbors G r v (i - 1)
  let B := originalPartNeighbors G r v (i + 1)
  let C := originalPartNeighbors G r v k
  have hka : i - 1 ≠ k := by
    intro hh
    exact hki (by rw [← hh]; simp [cycleSides])
  have hkb : i + 1 ≠ k := by
    intro hh
    exact hki (by rw [← hh]; simp [cycleSides])
  have hab : Disjoint A B := originalPartNeighbors_disjoint G r v (oppositeSides_ne i)
  have hac : Disjoint A C := originalPartNeighbors_disjoint G r v hka
  have hbc : Disjoint B C := originalPartNeighbors_disjoint G r v hkb
  have hdisj : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
  have hsum : A.card + B.card + C.card ≤ D := by
    rw [← Finset.card_union_of_disjoint hab, ← Finset.card_union_of_disjoint hdisj]
    have hsub : A ∪ B ∪ C ⊆ G.neighborFinset v :=
      Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        Finset.inter_subset_left
    exact (Finset.card_le_card hsub).trans ((G.degree_le_maxDegree v).trans hmax)
  have hsum' : (A.card : ℝ) + B.card + C.card ≤ D := by exact_mod_cast hsum
  have hleft := ((mem_newPart G r).mp hi).2 (i - 1) (by simp [cycleSides])
  have hright := ((mem_newPart G r).mp hi).2 (i + 1) (by simp [cycleSides])
  have hthird := ((mem_newPart G r).mp hj).2 k hk
  change _ ≤ (A.card : ℝ) at hleft
  change _ ≤ (B.card : ℝ) at hright
  change _ ≤ (C.card : ℝ) at hthird
  have hlow₁ := r.size_bound (i - 1)
  have hlow₂ := r.size_bound (i + 1)
  have hlow₃ := r.size_bound k
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  norm_num at hlow₁ hlow₂ hlow₃
  linarith

/-- Enlarging the five parts keeps them pairwise disjoint. -/
theorem enlargedPart_disjoint (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    Pairwise (fun i j => Disjoint (enlargedPart G r i) (enlargedPart G r j)) := by
  intro i j hij
  unfold enlargedPart
  have hs (i j : Fin 5) : Disjoint (r.part i) (newPart G r j) := by
    rw [Finset.disjoint_left]
    exact fun _ hv hj => ((mem_newPart G r).mp hj).1 (part_subset_region G r i hv)
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨r.disjoint hij, hs i j⟩, ⟨(hs j i).symm, newPart_disjoint G r hD hmax hij⟩⟩

/-- The total number of newly added vertices is smaller than u₀/10. -/
theorem newVertices_card_lt (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    ((newVertices G r).card : ℝ) < u₀ D / 10 := by
  have h : ((newVertices G r).card : ℝ) ≤ (nearRegionVertices G r).card := by
    exact_mod_cast Finset.card_le_card (newVertices_subset_nearRegion G r)
  exact h.trans_lt (nearRegionVertices_card_lt G r hD hmax)

private theorem newPart_subset_newVertices (j : Fin 5) : newPart G r j ⊆ newVertices G r :=
  fun _ hv => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hv⟩

/-- The first bound in (C4) for one prescribed part of a newly assigned vertex. -/
theorem newPart_missing_one_side_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {i j : Fin 5} (hj : j ∈ cycleSides i) {v : V} (hv : v ∈ newPart G r i) :
    (((enlargedPart G r j) \ G.neighborFinset v).card : ℝ) ≤ (51 / 10000 : ℝ) * D := by
  have hc := newVertices_card_lt G r hD hmax
  have hp := part_card_upper G r hD hmax j
  have hN := ((mem_newPart G r).mp hv).2 j hj
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hsum : ((originalPartNeighbors G r v j).card : ℝ) +
      ((r.part j \ G.neighborFinset v).card : ℝ) = (r.part j).card := by
    have heq := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : r.part j ∩ G.neighborFinset v ⊆ r.part j)
    rw [Finset.sdiff_inter_self_left, add_comm, Finset.inter_comm] at heq
    exact_mod_cast heq
  have hu :
      (((enlargedPart G r j) \ G.neighborFinset v).card : ℝ) ≤
        ((r.part j \ G.neighborFinset v).card : ℝ) + (newVertices G r).card := by
    rw [enlargedPart, Finset.union_sdiff_distrib]
    have h := (Finset.card_union_le (r.part j \ G.neighborFinset v)
      (newPart G r j \ G.neighborFinset v)).trans (Nat.add_le_add_left (Finset.card_le_card
        (Finset.sdiff_subset.trans (newPart_subset_newVertices G r j))) _)
    exact_mod_cast h
  norm_num [u₀] at hc hp ⊢
  linarith

/-- The bound in (C4) on the remaining neighbours of a newly assigned vertex. -/
theorem newPart_outside_prescribed_lt (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {i : Fin 5} {v : V} (hv : v ∈ newPart G r i) :
    ((G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card : ℝ) <
      (101 / 10000 : ℝ) * D := by
  have hN := (mem_newPart G r).mp hv
  have hL := hN.2 (i - 1) (by simp [cycleSides])
  have hR := hN.2 (i + 1) (by simp [cycleSides])
  have hpart₁ := r.size_bound (i - 1)
  have hpart₂ := r.size_bound (i + 1)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hsum : ((originalPartNeighbors G r v (i - 1)).card : ℝ) +
      (originalPartNeighbors G r v (i + 1)).card ≤
      ((G.neighborFinset v ∩ prescribedParts (enlargedPart G r) i).card : ℝ) := by
    exact_mod_cast two_originalPartNeighbors_card_le G r v (oppositeSides_ne i)
      (prescribedParts (enlargedPart G r) i)
      (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_left.trans Finset.subset_union_right)
  have hbudget : ((G.neighborFinset v ∩ prescribedParts (enlargedPart G r) i).card : ℝ) +
      (G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card ≤ D := by
    have heq := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : G.neighborFinset v ∩ prescribedParts (enlargedPart G r) i ⊆
        G.neighborFinset v)
    rw [Finset.sdiff_inter_self_left, add_comm] at heq
    exact_mod_cast heq.le.trans ((G.degree_le_maxDegree v).trans hmax)
  norm_num at hpart₁ hpart₂ ⊢
  linarith

/-- The last bound in (C4), for a vertex in an original part. -/
theorem originalPart_missing_enlarged_lt (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {i : Fin 5} {v : V} (hv : v ∈ r.part i) :
    ((prescribedParts (enlargedPart G r) i \ G.neighborFinset v).card : ℝ) <
      (11 / (10 : ℝ) ^ 8) * D := by
  have hc := newVertices_card_lt G r hD hmax
  have hm := r.missing_bound i v hv
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hsub : prescribedParts (enlargedPart G r) i \ G.neighborFinset v ⊆
      (prescribedParts r.part i \ G.neighborFinset v) ∪ newVertices G r := by
    intro z hz
    obtain ⟨hS, hN⟩ := Finset.mem_sdiff.mp hz
    have hside : z ∈ enlargedPart G r (i - 1) ∨ z ∈ enlargedPart G r (i + 1) :=
      Finset.mem_union.mp hS
    rcases hside with hl | hr
    · rcases Finset.mem_union.mp hl with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hN⟩)
      · exact Finset.mem_union_right _ (newPart_subset_newVertices G r _ h)
    · rcases Finset.mem_union.mp hr with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h, hN⟩)
      · exact Finset.mem_union_right _ (newPart_subset_newVertices G r _ h)
  have hamount :
      ((prescribedParts (enlargedPart G r) i \ G.neighborFinset v).card : ℝ) ≤
      (prescribedParts r.part i \ G.neighborFinset v).card + (newVertices G r).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  norm_num [u₀] at hc hm ⊢
  linarith

/-- The bound on missing neighbours in one prescribed side is uniform over the
original and newly assigned vertices of the enlarged part. -/
theorem enlargedPart_missing_one_side_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {i j : Fin 5} (hj : j ∈ cycleSides i) {v : V} (hv : v ∈ enlargedPart G r i) :
    (((enlargedPart G r j) \ G.neighborFinset v).card : ℝ) ≤ (51 / 10000 : ℝ) * D := by
  rcases Finset.mem_union.mp hv with ho | hn
  · have hsub : enlargedPart G r j ⊆ prescribedParts (enlargedPart G r) i := by
      simp only [cycleSides, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hcard : ((enlargedPart G r j \ G.neighborFinset v).card : ℝ) ≤
        (prescribedParts (enlargedPart G r) i \ G.neighborFinset v).card :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ hsub))
    have h := hcard.trans_lt (originalPart_missing_enlarged_lt G r hD hmax ho)
    have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    norm_num at h
    linarith only [h, hd]
  · exact newPart_missing_one_side_le G r hD hmax hj hn

/-- An endpoint of a missing pair has at least 0.494D neighbours in either original side part. -/
theorem originalSide_neighbors_lower {i j : Fin 5} (hj : j ∈ cycleSides i)
    {v : V} (hv : v ∈ enlargedPart G r i) :
    (494 / 1000 : ℝ) * D ≤ (originalPartNeighbors G r v j).card := by
  have hp := r.size_bound j
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  rcases Finset.mem_union.mp hv with hv | hv
  · have hsub : r.part j ⊆ prescribedParts r.part i := by
      simp only [cycleSides, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hm : (((r.part j) \ G.neighborFinset v).card : ℝ) ≤ (D : ℝ) / 10 ^ 9 :=
      (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff_left (G.neighborFinset v)
        hsub) : _ ≤
          ((prescribedParts r.part i \ G.neighborFinset v).card : ℝ)).trans
        (r.missing_bound i v hv)
    have hcard := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : r.part j ∩ G.neighborFinset v ⊆ r.part j)
    rw [Finset.sdiff_inter_self_left, Finset.inter_comm] at hcard
    have hcard' : (((r.part j) \ G.neighborFinset v).card : ℝ) +
        (originalPartNeighbors G r v j).card = (r.part j).card := by
      exact_mod_cast hcard
    norm_num at hp hm ⊢
    linarith only [hp, hd, hm, hcard']
  · have hn := ((mem_newPart G r).mp hv).2 j hj
    norm_num at hp hn ⊢
    linarith only [hp, hd, hn]

/-- For any enlarged-part vertex, the neighbours outside the enlarged prescribed parts
obey the larger of the two bounds in (C2) and (C4). -/
theorem enlargedPart_outside_prescribed_lt (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {i : Fin 5} {v : V} (hv : v ∈ enlargedPart G r i) :
    ((G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card : ℝ) <
      (101 / 10000 : ℝ) * D := by
  rcases Finset.mem_union.mp hv with hv | hv
  · have hsub : prescribedParts r.part i ⊆ prescribedParts (enlargedPart G r) i :=
      Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left
    have hcard : ((G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card : ℝ) ≤
        (G.neighborFinset v \ prescribedParts r.part i).card := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff_right (G.neighborFinset v) hsub)
    have h := hcard.trans (outside_prescribed_degree_le G r hmax i hv)
    have hd : (0 : ℝ) < D := by exact_mod_cast hD
    norm_num [s₀] at h ⊢
    linarith only [hd, h]
  · exact newPart_outside_prescribed_lt G r hD hmax hv

/-- A prescribed original side has more than 0.42D candidates for a missing-pair
merge after removing neighbours of the opposite endpoint and blocked choices. -/
theorem missingPair_candidates_lower (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {x y : V} {i j k : Fin 5} (hx : x ∈ enlargedPart G r i) (hy : y ∈ enlargedPart G r k)
    (hside : j ∈ cycleSides i) (hopp : j ∉ cycleSides k) (blocked : Finset V)
    (hblocked : (blocked.card : ℝ) ≤ (63 / 1000 : ℝ) * D) :
    (42 / 100 : ℝ) * D <
      (((originalPartNeighbors G r x j \ G.neighborFinset y) \ blocked).card : ℝ) := by
  let A := originalPartNeighbors G r x j
  let B := G.neighborFinset y
  let M := prescribedParts (enlargedPart G r) k
  have hA := originalSide_neighbors_lower G r hside hx
  have hB := enlargedPart_outside_prescribed_lt G r hD hmax hy
  have hsub : A ∩ B ⊆ B \ M := by
    intro z hz
    have hz' := (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).2
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).2, fun hm => ?_⟩
    have hzR : z ∈ enlargedPart G r j := Finset.mem_union_left _ hz'
    rcases Finset.mem_union.mp hm with hm | hm
    · have hn : j ≠ k - 1 := fun h => hopp (by rw [h]; simp [cycleSides])
      exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hn) hzR hm
    · have hn : j ≠ k + 1 := fun h => hopp (by rw [h]; simp [cycleSides])
      exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hn) hzR hm
  have hcard : ((A ∩ B).card : ℝ) ≤ (B \ M).card :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have h₁ : ((A \ B).card : ℝ) + (A ∩ B).card = A.card := by
    have hh := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : A ∩ B ⊆ A)
    rw [Finset.sdiff_inter_self_left] at hh
    exact_mod_cast hh
  have h₂ : (((A \ B) \ blocked).card : ℝ) + ((A \ B) ∩ blocked).card = (A \ B).card := by
    have hh := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : (A \ B) ∩ blocked ⊆ A \ B)
    rw [Finset.sdiff_inter_self_left] at hh
    exact_mod_cast hh
  have hused : (((A \ B) ∩ blocked).card : ℝ) ≤ blocked.card :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  change (42 / 100 : ℝ) * D < (((A \ B) \ blocked).card : ℝ)
  change _ ≤ (A.card : ℝ) at hA
  change ((B \ M).card : ℝ) < _ at hB
  linarith only [hA, hB, hcard, h₁, h₂, hused, hblocked, hd]

end EN.Extension
end

/- EN.Extension.Deficits -/
section
/- The algebraic identities for the part deficits in Section 7.1. -/

namespace EN.Extension

open scoped BigOperators

/-- The deficit of part i is the degree bound less the total prescribed size. -/
noncomputable def partDeficit (r : Fin 5 → ℝ) (D : ℝ) (i : Fin 5) : ℝ :=
  D - r (i - 1) - r (i + 1)

/-- The total deficit T. -/
noncomputable def totalDeficit (r : Fin 5 → ℝ) (D : ℝ) : ℝ := ∑ i, partDeficit r D i

private theorem sum_fin_five {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _
  simp [add_assoc]

/-- The total deficit is 5D minus twice the total size of the parts. -/
theorem totalDeficit_eq (r : Fin 5 → ℝ) (D : ℝ) :
    totalDeficit r D = 5 * D - 2 * ∑ i, r i := by
  simp only [totalDeficit, sum_fin_five, partDeficit]
  change (D - r 4 - r 1) + (D - r 0 - r 2) + (D - r 1 - r 3) +
    (D - r 2 - r 4) + (D - r 3 - r 0) = _
  ring

/-- The total integer deficit has the same parity as the degree bound. -/
theorem totalDeficit_parity (r : Fin 5 → ℕ) (D : ℕ) :
    ((∑ i : Fin 5, ((D : ℤ) - (r (i - 1) : ℤ) - (r (i + 1) : ℤ))) % 2) =
      (D : ℤ) % 2 := by
  rw [sum_fin_five]
  change ((D : ℤ) - (r 4 : ℤ) - (r 1 : ℤ) +
    ((D : ℤ) - (r 0 : ℤ) - (r 2 : ℤ)) +
    ((D : ℤ) - (r 1 : ℤ) - (r 3 : ℤ)) +
    ((D : ℤ) - (r 2 : ℤ) - (r 4 : ℤ)) +
    ((D : ℤ) - (r 3 : ℤ) - (r 0 : ℤ))) % 2 = (D : ℤ) % 2
  omega

/-- The core identity, retaining the deficit weighted by the size of its part. -/
theorem core_identity (r : Fin 5 → ℝ) (D : ℝ) :
    (∑ i, r i * r (i + 1)) = 5 / 4 * D ^ 2 - D * totalDeficit r D / 4 -
      (∑ i, r i * partDeficit r D i) / 2 := by
  rw [totalDeficit_eq]
  simp only [sum_fin_five, partDeficit]
  change r 0 * r 1 + r 1 * r 2 + r 2 * r 3 + r 3 * r 4 + r 4 * r 0 = 5 / 4 * D ^ 2 - D * (5 * D -
    2 * (r 0 + r 1 + r 2 + r 3 + r 4)) / 4 -
    (r 0 * (D - r 4 - r 1) + r 1 * (D - r 0 - r 2) + r 2 * (D - r 1 - r 3) + r 3 * (D - r 2 - r 4)
      + r 4 * (D - r 3 - r 0)) / 2
  ring

/-- Each part size is determined by the total deficit and the two opposite deficits. -/
theorem partSize_eq_deficits (r : Fin 5 → ℝ) (D : ℝ) (i : Fin 5) :
    r i = (D - totalDeficit r D) / 2 +
      partDeficit r D (i - 2) + partDeficit r D (i + 2) := by
  rw [totalDeficit_eq]
  simp only [sum_fin_five, partDeficit]
  have sumIdentity (i : Fin 5) :
      (i - 2) - 1 = i + 2 ∧ (i - 2) + 1 = i - 1 ∧
        (i + 2) - 1 = i + 1 ∧ (i + 2) + 1 = i - 2 := by
    revert i
    decide
  obtain ⟨h₁, h₂, h₃, h₄⟩ := sumIdentity i
  rw [h₁, h₂, h₃, h₄]
  fin_cases i
  · change r 0 = (D - (5 * D - 2 * (r 0 + r 1 + r 2 + r 3 + r 4))) / 2 +
      (D - r 2 - r 4) + (D - r 1 - r 3)
    ring
  · change r 1 = (D - (5 * D - 2 * (r 0 + r 1 + r 2 + r 3 + r 4))) / 2 +
      (D - r 3 - r 0) + (D - r 2 - r 4)
    ring
  · change r 2 = (D - (5 * D - 2 * (r 0 + r 1 + r 2 + r 3 + r 4))) / 2 +
      (D - r 4 - r 1) + (D - r 3 - r 0)
    ring
  · change r 3 = (D - (5 * D - 2 * (r 0 + r 1 + r 2 + r 3 + r 4))) / 2 +
      (D - r 0 - r 2) + (D - r 4 - r 1)
    ring
  · change r 4 = (D - (5 * D - 2 * (r 0 + r 1 + r 2 + r 3 + r 4))) / 2 +
      (D - r 1 - r 3) + (D - r 0 - r 2)
    ring

/-- The prescribed-pair count in terms of the five deficits, equation (21). -/
theorem prescribedPairs_identity (r : Fin 5 → ℝ) (D : ℝ) :
    (∑ i, r i * r (i + 1)) =
      (5 / 4 : ℝ) * D ^ 2 - (1 / 2 : ℝ) * D * totalDeficit r D +
        (1 / 4 : ℝ) * totalDeficit r D ^ 2 -
          ∑ i, partDeficit r D i * partDeficit r D (i + 2) := by
  rw [totalDeficit_eq]
  simp only [sum_fin_five]
  rw [show ∀ i : Fin 5, i + 1 = ![1, 2, 3, 4, 0] i by decide]
  rw [show (0 : Fin 5) + 2 = 2 by decide, show (1 : Fin 5) + 2 = 3 by decide,
    show (2 : Fin 5) + 2 = 4 by decide, show (3 : Fin 5) + 2 = 0 by decide,
    show (4 : Fin 5) + 2 = 1 by decide]
  simp only [partDeficit]
  change r 0 * r 1 + r 1 * r 2 + r 2 * r 3 + r 3 * r 4 + r 4 * r 0 =
    (5 / 4 : ℝ) * D ^ 2 - (1 / 2 : ℝ) * D *
      (5 * D - 2 * (r 0 + r 1 + r 2 + r 3 + r 4)) +
      (1 / 4 : ℝ) * (5 * D - 2 * (r 0 + r 1 + r 2 + r 3 + r 4)) ^ 2 -
      ((D - r 4 - r 1) * (D - r 1 - r 3) + (D - r 0 - r 2) * (D - r 2 - r 4) +
        (D - r 1 - r 3) * (D - r 3 - r 0) + (D - r 2 - r 4) * (D - r 4 - r 1) +
        (D - r 3 - r 0) * (D - r 0 - r 2))
  ring

/-- Each negative product of nonconsecutive deficits is charged once to
one positive-deficit and one negative-deficit contribution. -/
theorem oppositeDeficitProduct_le (δ : Fin 5 → ℝ) :
    -(∑ i, δ i * δ (i + 2)) ≤
      (∑ i, max 0 (δ i)) * (∑ i, max 0 (-δ i)) := by
  let p (i : Fin 5) := max 0 (δ i)
  let n (i : Fin 5) := max 0 (-δ i)
  have hp (i) : 0 ≤ p i := le_max_left _ _
  have hn (i) : 0 ≤ n i := le_max_left _ _
  have hδ (i) : δ i = p i - n i := by
    dsimp [p, n]
    rcases le_total 0 (δ i) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hrot : (∑ i, n i * p (i + 2)) = ∑ i, p i * n (i - 2) := by
    apply Fintype.sum_equiv (Equiv.addRight (2 : Fin 5))
    intro i
    change n i * p (i + 2) = p (i + 2) * n ((i + 2) - 2)
    rw [add_sub_cancel_right]
    exact mul_comm _ _
  have hdistinct : ∀ i : Fin 5, i - 2 ≠ i + 2 := by decide
  calc
    _ = ∑ i, -(δ i * δ (i + 2)) := by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ i, (p i * n (i + 2) + n i * p (i + 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hδ i, hδ (i + 2)]
      nlinarith only [mul_nonneg (hp i) (hp (i + 2)), mul_nonneg (hn i) (hn (i + 2))]
    _ = ∑ i, p i * (n (i - 2) + n (i + 2)) := by
      simp only [mul_add, Finset.sum_add_distrib, hrot, add_comm]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
      have hsub : ({i - 2, i + 2} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hn j)
      rwa [Finset.sum_pair (hdistinct i)] at h

end EN.Extension
end

/- EN.Extension.Missing -/
section
/- The bound on the number of missing prescribed pairs in (C5). -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The pairs that are missing between the indicated sets. -/
def missingBetween (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter fun p => ¬G.Adj p.1 p.2

/-- The number of missing prescribed pairs among the indicated five parts. -/
def missingPrescribed (P : Fin 5 → Finset V) : ℕ :=
  ∑ i : Fin 5, (missingBetween G (P i) (P (i + 1))).card

private theorem missingBetween_card (A B : Finset V) :
    (missingBetween G A B).card = ∑ v ∈ A, (B \ G.neighborFinset v).card := by
  rw [missingBetween, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : B \ G.neighborFinset v = B.filter (fun u => ¬G.Adj v u) := by ext u; simp
  rw [h, Finset.card_filter]

omit [Fintype V] [DecidableEq V] in
private theorem missingBetween_card_comm (A B : Finset V) :
    (missingBetween G A B).card = (missingBetween G B A).card := by
  have h : (missingBetween G A B).map (Equiv.prodComm V V).toEmbedding =
      missingBetween G B A := by
    ext p
    simp [missingBetween, and_comm, G.adj_comm p.1 p.2]
  rw [← h, Finset.card_map]

omit [Fintype V] in
private theorem missingBetween_union_le (A B C E : Finset V) :
    (missingBetween G (A ∪ C) (B ∪ E)).card ≤
      (missingBetween G A B).card + (missingBetween G C (B ∪ E)).card +
        (missingBetween G (A ∪ C) E).card := by
  have hs : missingBetween G (A ∪ C) (B ∪ E) ⊆
      missingBetween G A B ∪ missingBetween G C (B ∪ E) ∪ missingBetween G (A ∪ C) E := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hab, hno⟩
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    rcases Finset.mem_union.mp hb with hb' | hb'
    · apply Finset.mem_union_left
      rcases Finset.mem_union.mp ha with ha' | ha'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha', hb'⟩, hno⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha', hb⟩, hno⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb'⟩, hno⟩)
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add_right (Finset.card_union_le _ _) _

theorem missingPrescribed_double (P : Fin 5 → Finset V)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j))) :
    2 * missingPrescribed G P =
      ∑ i : Fin 5, ∑ v ∈ P i, (prescribedParts P i \ G.neighborFinset v).card := by
  have hn (i : Fin 5) : i - 1 ≠ i + 1 := (by decide : ∀ j : Fin 5, j - 1 ≠ j + 1) i
  have hpoint (i : Fin 5) (v : V) :
      (prescribedParts P i \ G.neighborFinset v).card =
        (P (i - 1) \ G.neighborFinset v).card +
          (P (i + 1) \ G.neighborFinset v).card := by
    rw [prescribedParts, Finset.union_sdiff_distrib]
    exact Finset.card_union_of_disjoint ((hdisj (hn i)).mono Finset.sdiff_subset
      Finset.sdiff_subset)
  simp_rw [hpoint, Finset.sum_add_distrib, ← missingBetween_card G]
  rw [missingPrescribed, two_mul]
  congr 1
  let σ : Fin 5 ≃ Fin 5 :=
    ⟨fun i => i + 1, fun i => i - 1, by intro i; simp, by intro i; simp⟩
  apply Fintype.sum_equiv σ
  intro i
  change (missingBetween G (P i) (P (i + 1))).card =
    (missingBetween G (P (i + 1)) (P (i + 1 - 1))).card
  rw [add_sub_cancel_right, missingBetween_card_comm]

theorem sum_original_card_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    (∑ i : Fin 5, ((r.part i).card : ℝ)) ≤ (251 / 100 : ℝ) * D := by
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc
    _ ≤ ∑ _i : Fin 5, (1 / 2 + 11 / (10 : ℝ) ^ 9) * D :=
      Finset.sum_le_sum fun i _ => part_card_upper G r hD hmax i
    _ ≤ _ := by norm_num; linarith

private theorem missing_original_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    (missingPrescribed G r.part : ℝ) ≤ (251 / 100 : ℝ) * D * ((D : ℝ) / 10 ^ 9) / 2 := by
  have hcast :
      2 * (missingPrescribed G r.part : ℝ) = ∑ i : Fin 5, ∑ v ∈ r.part i,
        ((prescribedParts r.part i \ G.neighborFinset v).card : ℝ) := by
    exact_mod_cast missingPrescribed_double G r.part r.disjoint
  have hle :
      (∑ i : Fin 5, ∑ v ∈ r.part i, ((prescribedParts r.part i \ G.neighborFinset v).card : ℝ)) ≤
        (251 / 100 : ℝ) * D * ((D : ℝ) / 10 ^ 9) := by
    calc
      _ ≤ ∑ i : Fin 5, ∑ _v ∈ r.part i, (D : ℝ) / 10 ^ 9 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v hv => r.missing_bound i v hv
      _ = (∑ i : Fin 5, ((r.part i).card : ℝ)) * ((D : ℝ) / 10 ^ 9) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_original_card_le G r hD hmax) (by positivity)
  linarith only [hcast, hle]

theorem newPart_sum_card (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    (∑ i : Fin 5, (newPart G r i).card) = (newVertices G r).card := by
  unfold newVertices
  symm
  exact Finset.card_biUnion (by
    intro i _ j _ hij
    exact newPart_disjoint G r hD hmax hij)

private theorem sum_newPair_side_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) (s : Fin 5 → Fin 5)
    (hs : ∀ i, s i ∈ cycleSides i) :
    (∑ i : Fin 5, ((missingBetween G (newPart G r i) (enlargedPart G r (s i))).card : ℝ)) ≤
      ((newVertices G r).card : ℝ) * ((51 / 10000 : ℝ) * D) := by
  have hc : (∑ i : Fin 5, ((newPart G r i).card : ℝ)) = (newVertices G r).card := by
    exact_mod_cast newPart_sum_card G r hD hmax
  calc
    _ ≤ ∑ i : Fin 5, ∑ _v ∈ newPart G r i, (51 / 10000 : ℝ) * D := by
      apply Finset.sum_le_sum
      intro i _
      rw [missingBetween_card]
      norm_cast
      push_cast
      exact Finset.sum_le_sum fun v hv => newPart_missing_one_side_le G r hD hmax (hs i) hv
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hc]

/-- The number m of missing pairs is bounded by 0.0024 u₀D. -/
theorem missing_enlarged_lt (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    (missingPrescribed G (enlargedPart G r) : ℝ) < (24 / 10000 : ℝ) * u₀ D * D := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hc := newVertices_card_lt G r hD hmax
  have hOld := missing_original_le G r hD hmax
  have hR := sum_newPair_side_le G r hD hmax (fun i => i + 1) (by intro; simp [cycleSides])
  have hL := sum_newPair_side_le G r hD hmax (fun i => i - 1) (by intro; simp [cycleSides])
  have hrotate :
      (∑ i : Fin 5, ((missingBetween G (enlargedPart G r i) (newPart G r (i + 1))).card : ℝ)) =
        ∑ i : Fin 5, ((missingBetween G (newPart G r i) (enlargedPart G r (i - 1))).card : ℝ) := by
    let σ : Fin 5 ≃ Fin 5 :=
      ⟨fun i => i + 1, fun i => i - 1, by intro i; simp, by intro i; simp⟩
    apply Fintype.sum_equiv σ
    intro i
    change ((missingBetween G (enlargedPart G r i) (newPart G r (i + 1))).card : ℝ) =
      (missingBetween G (newPart G r (i + 1)) (enlargedPart G r (i + 1 - 1))).card
    rw [add_sub_cancel_right, missingBetween_card_comm]
  have hsplit : (missingPrescribed G (enlargedPart G r) : ℝ) ≤
      (missingPrescribed G r.part : ℝ) +
      (∑ i : Fin 5, ((missingBetween G (newPart G r i) (enlargedPart G r (i + 1))).card : ℝ)) +
      (∑ i : Fin 5, ((missingBetween G (enlargedPart G r i) (newPart G r (i + 1))).card : ℝ)) := by
    unfold missingPrescribed
    push_cast
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact_mod_cast missingBetween_union_le G (r.part i) (r.part (i + 1))
      (newPart G r i) (newPart G r (i + 1))
  rw [hrotate] at hsplit
  have hnew : ((newVertices G r).card : ℝ) * ((51 / 10000 : ℝ) * D) <
      (u₀ D / 10) * ((51 / 10000 : ℝ) * D) := mul_lt_mul_of_pos_right hc (by positivity)
  norm_num [u₀] at hnew hOld ⊢
  nlinarith [sq_pos_of_pos hd]

end EN.Extension
end

/- EN.Extension.Extra -/
section
/- The bound on the extra edges in (C6), counting them from their core endpoints. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The edges at v to vertices outside the prescribed parts for i. -/
noncomputable def extraEdgesAt (i : Fin 5) (v : V) : Finset (Edge G) :=
  let A := G.neighborFinset v \ prescribedParts (enlargedPart G r) i
  let f : A ↪ Edge G :=
    ⟨fun u => ⟨s(v, u.val), G.mem_edgeSet.mpr
      ((G.mem_neighborFinset v u.val).mp (Finset.mem_sdiff.mp u.property).1)⟩,
      fun a b h => Subtype.ext (by
        have he : s(v, a.val) = s(v, b.val) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp he with hh | hh
        · exact hh.2
        · exact hh.2.trans hh.1)⟩
  A.attach.map f

/-- The unordered extra edges incident with at least one vertex of the enlarged region. -/
noncomputable def extraEdges : Finset (Edge G) :=
  Finset.univ.biUnion fun i => (enlargedPart G r i).biUnion (extraEdgesAt G r i)

private theorem extraEdgesAt_card (i : Fin 5) (v : V) :
    (extraEdgesAt G r i v).card = (G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card
      := by
  simp [extraEdgesAt]

private theorem extraEdgesAt_original_le (hmax : G.maxDegree ≤ D) (i : Fin 5)
    (v : V) (hv : v ∈ r.part i) :
    ((extraEdgesAt G r i v).card : ℝ) ≤ s₀ D := by
  rw [extraEdgesAt_card]
  have hside : prescribedParts r.part i ⊆ prescribedParts (enlargedPart G r) i :=
    Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left
  have hcard : ((G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card : ℝ) ≤
      (G.neighborFinset v \ prescribedParts r.part i).card := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl hside)
  exact hcard.trans (outside_prescribed_degree_le G r hmax i hv)

/-- The number of extra edges is less than 0.055 u₀D. -/
theorem extraEdges_card_lt (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    ((extraEdges G r).card : ℝ) < (55 / 1000 : ℝ) * u₀ D * D := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hp_nonneg : 0 ≤ s₀ D := by unfold s₀; positivity
  have hc := newVertices_card_lt G r hD hmax
  have hl (i : Fin 5) : Disjoint (r.part i) (newPart G r i) := by
    rw [Finset.disjoint_left]
    intro v hv hnew
    exact (Finset.mem_filter.mp hnew).2.1 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)
  have hsum_nat :
      (extraEdges G r).card ≤ ∑ i : Fin 5, ∑ v ∈ enlargedPart G r i, (extraEdgesAt G r i v).card
        := by
    unfold extraEdges
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
  have hsum :
      ((extraEdges G r).card : ℝ) ≤ ∑ i : Fin 5, ∑ v ∈ enlargedPart G r i,
        ((extraEdgesAt G r i v).card : ℝ) := by exact_mod_cast hsum_nat
  have hnewCard : (∑ i : Fin 5, ((newPart G r i).card : ℝ)) = (newVertices G r).card := by
    exact_mod_cast newPart_sum_card G r hD hmax
  have hbounds :
      (∑ i : Fin 5, ∑ v ∈ enlargedPart G r i, ((extraEdgesAt G r i v).card : ℝ)) ≤
        ((251 / 100 : ℝ) * D) * s₀ D + ((newVertices G r).card : ℝ) * ((101 / 10000 : ℝ) * D) := by
    calc
      _ ≤ ∑ i : Fin 5, (((r.part i).card : ℝ) * s₀ D +
          ((newPart G r i).card : ℝ) * ((101 / 10000 : ℝ) * D)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [enlargedPart, Finset.sum_union (hl i)]
        have hP := Finset.sum_le_sum (s := r.part i) (extraEdgesAt_original_le G r hmax i)
        have hC := Finset.sum_le_sum (s := newPart G r i)
          (fun v hv => show ((extraEdgesAt G r i v).card : ℝ) ≤ (101 / 10000 : ℝ) * D from by
            rw [extraEdgesAt_card]
            exact (newPart_outside_prescribed_lt G r hD hmax hv).le)
        simpa only [Finset.sum_const, nsmul_eq_mul] using add_le_add hP hC
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hnewCard]
        exact add_le_add (mul_le_mul_of_nonneg_right (sum_original_card_le G r hD hmax) hp_nonneg)
          le_rfl
  have hcalc :
      ((251 / 100 : ℝ) * D) * s₀ D + ((newVertices G r).card : ℝ) * ((101 / 10000 : ℝ) * D) <
        (55 / 1000 : ℝ) * u₀ D * D := by
    have h := mul_lt_mul_of_pos_right hc (by positivity : 0 < (101 / 10000 : ℝ) * D)
    norm_num [s₀, u₀] at h ⊢
    nlinarith [sq_pos_of_pos hd]
  exact hsum.trans_lt (hbounds.trans_lt hcalc)

end EN.Extension
end

/- EN.Extension.Greedy -/
section
/- Greedy extension of a colouring when uncoloured vertices have small degree. -/

namespace EN.Extension

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {C : Type v} [Fintype C]

omit [DecidableEq V] in
/-- Extend a proper partial colouring, provided each uncoloured vertex has
degree less than the size of the palette. -/
theorem greedy_extend (U : Finset V) (c : V → C)
    (hpart : ∀ x y, x ∉ U → y ∉ U → G.Adj x y → c x ≠ c y)
    (hdeg : ∀ x ∈ U, G.degree x < Fintype.card C) :
    ∃ c' : V → C, (∀ x y, G.Adj x y → c' x ≠ c' y) ∧
      ∀ x ∉ U, c' x = c x := by
  classical
  induction U using Finset.induction_on generalizing c with
  | empty =>
    exact ⟨c, fun x y => hpart x y (Finset.notMem_empty x) (Finset.notMem_empty y),
      fun _ _ => rfl⟩
  | @insert v S hv ih =>
    let forbidden := (G.neighborFinset v).image c
    have hcard : forbidden.card < (Finset.univ : Finset C).card :=
      Finset.card_image_le.trans_lt (by simpa using hdeg v (Finset.mem_insert_self v S))
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    let d := Function.update c v a
    have hp : ∀ x y, x ∉ S → y ∉ S → G.Adj x y → d x ≠ d y := by
      intro x y hx hy hxy
      by_cases hxv : x = v
      · subst x
        have hyv : y ≠ v := fun hh => G.irrefl (hh ▸ hxy)
        have hyAdj : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr hxy
        simp only [d, Function.update_self, Function.update_of_ne hyv]
        intro he
        exact ha (Finset.mem_image.mpr ⟨y, hyAdj, he.symm⟩)
      · by_cases hyv : y = v
        · subst y
          have hxAdj : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hxy.symm
          simp only [d, Function.update_of_ne hxv, Function.update_self]
          intro he
          exact ha (Finset.mem_image.mpr ⟨x, hxAdj, he⟩)
        · simpa only [d, Function.update_of_ne hxv, Function.update_of_ne hyv] using
            hpart x y (by simp [hxv, hx]) (by simp [hyv, hy]) hxy
    obtain ⟨c', hc', hkeep⟩ := ih d hp (fun x hx => hdeg x (Finset.mem_insert_of_mem hx))
    refine ⟨c', hc', fun x hx => ?_⟩
    have hx' : x ≠ v ∧ x ∉ S := by simpa only [Finset.mem_insert, not_or] using hx
    rw [hkeep x hx'.2]
    exact Function.update_of_ne hx'.1 _ _

end EN.Extension
end

/- EN.Extension.ConflictGraph -/
section
/- Conflict graphs and the edgewise degree bound used in the greedy extension. -/

namespace EN

open scoped BigOperators

universe u

variable {V : Type u} (G : SimpleGraph V)

/-- The square of the line graph, expressed using conflicting edges. -/
def conflictGraph : SimpleGraph (Edge G) where
  Adj := Conflict G
  symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hxy⟩ =>
    ⟨hne.symm, y, hy, x, hx, hxy.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

instance : DecidableRel (conflictGraph G).Adj := fun e f => by
  change Decidable (e ≠ f ∧ ∃ x ∈ e.val, ∃ y ∈ f.val, x = y ∨ G.Adj x y)
  haveI : DecidablePred (· ∈ e.val) := inferInstance
  haveI : DecidablePred (· ∈ f.val) := inferInstance
  infer_instance

/-- Conflicting edges belong to the closed conflict neighbourhood used for
the potential. -/
theorem closedConflict_of_conflict {e f : Edge G} (h : Conflict G e f) :
    f ∈ closedConflictSet G e := by
  rw [mem_closedConflictSet]
  obtain ⟨_, x, hx, y, hy, hxy⟩ := h
  rcases hxy with rfl | hxy
  · obtain ⟨⟨u, v⟩, he⟩ := e
    have huv := G.mem_edgeSet.mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ⟨v, Sym2.mem_mk_right _ _, _, hy, huv.symm⟩
    · exact ⟨u, Sym2.mem_mk_left _ _, _, hy, huv⟩
  · exact ⟨x, hx, y, hy, hxy⟩

/-- The closed conflict neighbourhood has at most D times the deletion-set size. -/
theorem closedConflict_card_le_deletionSet (D : ℕ) (hmax : G.maxDegree ≤ D) (e : Edge G) :
    (closedConflictSet G e).card ≤ (deletionSet G e).card * D := by
  have h := closedConflict_card_add_internal_le G e hmax
  omega

/-- An edge with endpoint degrees a and b has conflict degree at most D(a+b). -/
theorem conflictDegree_le {x y : V} (hxy : G.Adj x y) (D : ℕ) (hmax : G.maxDegree ≤ D) :
    (conflictGraph G).degree (⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ : Edge G) ≤
      D * (G.degree x + G.degree y) := by
  let e : Edge G := ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩
  have hsub : (conflictGraph G).neighborFinset e ⊆ closedConflictSet G e := by
    intro f hf
    exact closedConflict_of_conflict G (((conflictGraph G).mem_neighborFinset e f).mp hf)
  have h := (Finset.card_le_card hsub).trans (closedConflict_card_le_deletionSet G D hmax e)
  have heq : deletionSet G e = G.neighborFinset x ∪ G.neighborFinset y := by
    ext v
    simp [e, deletionSet, Sym2.toFinset_mk_eq]
  rw [heq] at h
  have hb : (G.neighborFinset x ∪ G.neighborFinset y).card ≤ G.degree x + G.degree y :=
    Finset.card_union_le _ _
  exact h.trans (by simpa [mul_comm] using Nat.mul_le_mul_right D hb)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A graph embedding preserves and reflects conflicts among the embedded edges. -/
theorem conflict_mapEdgeSet_iff {W : Type*} (H : SimpleGraph W) (ι : H ↪g G) (e f : Edge H) :
    Conflict G (ι.mapEdgeSet e) (ι.mapEdgeSet f) ↔ Conflict H e f := by
  obtain ⟨⟨a, b⟩, he⟩ := e
  obtain ⟨⟨c, d⟩, hf⟩ := f
  constructor
  · rintro ⟨hne, x, hx, y, hy, hxy⟩
    change x ∈ s(ι a, ι b) at hx
    change y ∈ s(ι c, ι d) at hy
    refine ⟨fun h => hne (congrArg ι.mapEdgeSet h), ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    all_goals
      first
      | exact ⟨a, Sym2.mem_mk_left _ _, c, Sym2.mem_mk_left _ _,
          hxy.elim (fun h => Or.inl (ι.injective h)) (fun h => Or.inr (ι.map_adj_iff.mp h))⟩
      | exact ⟨a, Sym2.mem_mk_left _ _, d, Sym2.mem_mk_right _ _,
          hxy.elim (fun h => Or.inl (ι.injective h)) (fun h => Or.inr (ι.map_adj_iff.mp h))⟩
      | exact ⟨b, Sym2.mem_mk_right _ _, c, Sym2.mem_mk_left _ _,
          hxy.elim (fun h => Or.inl (ι.injective h)) (fun h => Or.inr (ι.map_adj_iff.mp h))⟩
      | exact ⟨b, Sym2.mem_mk_right _ _, d, Sym2.mem_mk_right _ _,
          hxy.elim (fun h => Or.inl (ι.injective h)) (fun h => Or.inr (ι.map_adj_iff.mp h))⟩
  · rintro ⟨hne, x, hx, y, hy, hxy⟩
    refine ⟨ι.mapEdgeSet.injective.ne hne, ι x, ?_, ι y, ?_, ?_⟩
    · change ι x ∈ s(ι a, ι b)
      exact Sym2.mem_iff.mpr ((Sym2.mem_iff.mp hx).imp (congrArg ι) (congrArg ι))
    · change ι y ∈ s(ι c, ι d)
      exact Sym2.mem_iff.mpr ((Sym2.mem_iff.mp hy).imp (congrArg ι) (congrArg ι))
    · exact hxy.imp (congrArg ι) (fun h => ι.map_adj_iff.mpr h)

end EN
end

/- EN.Extension.Exterior -/
section
/- Colouring the exterior after enlarging the five parts. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

/-- The palette size in Theorem 7.1. -/
def paletteSize (D : ℕ) : ℕ := D ^ 2 + (D / 2) ^ 2

/-- Exact palette size when the degree bound is even. -/
theorem paletteSize_even (D : ℕ) (hD : D % 2 = 0) :
    (paletteSize D : ℝ) = (5 / 4 : ℝ) * (D : ℝ) ^ 2 := by
  have h : 2 * ((D / 2 : ℕ) : ℝ) = D := by
    exact_mod_cast (show 2 * (D / 2) = D by omega)
  have e : ((D / 2 : ℕ) : ℝ) = (D : ℝ) / 2 := by linarith only [h]
  unfold paletteSize
  push_cast
  rw [e]
  ring

/-- Exact palette size when the degree bound is odd. -/
theorem paletteSize_odd (D : ℕ) (hD : D % 2 = 1) :
    (paletteSize D : ℝ) = (5 / 4 : ℝ) * (D : ℝ) ^ 2 - (D : ℝ) / 2 + 1 / 4 := by
  have h : 2 * ((D / 2 : ℕ) : ℝ) + 1 = D := by
    exact_mod_cast (show 2 * (D / 2) + 1 = D by omega)
  have e : ((D / 2 : ℕ) : ℝ) = ((D : ℝ) - 1) / 2 := by linarith only [h]
  unfold paletteSize
  push_cast
  rw [e]
  ring

/-- The lower bound for the palette size used in Section 7.1. -/
theorem paletteSize_lower (D : ℕ) :
    (5 / 4 : ℝ) * (D : ℝ) ^ 2 - (D : ℝ) / 2 ≤ (paletteSize D : ℝ) := by
  have h : (D : ℝ) - 1 ≤ 2 * ((D / 2 : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show D ≤ 2 * (D / 2) + 1 by omega)
  have hf : 0 ≤ ((D / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  by_cases hD : D = 0
  · subst D
    simp [paletteSize]
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hsq : (((D : ℝ) - 1) / 2) ^ 2 ≤ ((↑(D / 2 : ℕ)) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  unfold paletteSize
  push_cast
  nlinarith

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The union of the enlarged parts R. -/
noncomputable def enlargedRegionVertices : Finset V := Finset.univ.biUnion (enlargedPart G r)

theorem regionVertices_subset_enlarged : regionVertices G r ⊆ enlargedRegionVertices G r := by
  intro v hv
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_left _ h⟩

/-- A vertex with at least four fifths of its neighbours in a removed subset
has small degree in the induced graph on the remaining vertices. -/
theorem degree_induce_le_of_many_removed (R P : Finset V) (hPR : P ⊆ R)
    (hmax : G.maxDegree ≤ D) :
    let S : Set V := {v | v ∉ R}
    ∀ v : S, (4 / 5 : ℝ) * D ≤ ((G.neighborFinset v.val ∩ P).card : ℝ) →
      ((G.induce S).degree v : ℝ) ≤ (D : ℝ) / 5 := by
  intro S v hp
  let inclusion : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : ((G.induce S).neighborFinset v).map inclusion ⊆ G.neighborFinset v.val \ P := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => y.property (hPR h)⟩
    exact (G.mem_neighborFinset _ _).mpr (((G.induce S).mem_neighborFinset _ _).mp hy)
  have hle : (((G.induce S).degree v : ℕ) : ℝ) ≤
      ((G.neighborFinset v.val \ P).card : ℝ) := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_map] at h
    exact_mod_cast h
  have heq_nat := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : G.neighborFinset v.val ∩ P ⊆ G.neighborFinset v.val)
  rw [Finset.sdiff_inter_self_left] at heq_nat
  have heq : ((G.neighborFinset v.val \ P).card : ℝ) +
      ((G.neighborFinset v.val ∩ P).card : ℝ) = G.degree v.val := by exact_mod_cast heq_nat
  have hD : (G.degree v.val : ℝ) ≤ D := by
    exact_mod_cast (G.degree_le_maxDegree v.val).trans hmax
  linarith

/-- An uncoloured exterior edge has conflict degree smaller than the palette size. -/
theorem exteriorConflictDegree_lt (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) :
    let S : Set V := {v | v ∉ enlargedRegionVertices G r}
    let J := G.induce S
    ∀ e : Edge J, (∃ v ∈ e.val, v.val ∈ nearRegionVertices G r) →
      (conflictGraph J).degree e < paletteSize D := by
  intro S J e hUncoloured
  classical
  obtain ⟨⟨x, y⟩, he⟩ := e
  have hadj := J.mem_edgeSet.mp he
  have hmax' : J.maxDegree ≤ D := by
    apply J.maxDegree_le_of_forall_degree_le
    intro v
    exact (degree_le_of_embedding (SimpleGraph.Embedding.induce (G := G) S) v).trans
      ((G.degree_le_maxDegree v.val).trans hmax)
  have hsmall (v : S) (hv : v.val ∈ nearRegionVertices G r) :
      (J.degree v : ℝ) ≤ (D : ℝ) / 5 :=
    degree_induce_le_of_many_removed G (enlargedRegionVertices G r)
      (regionVertices G r) (regionVertices_subset_enlarged G r) hmax v (Finset.mem_filter.mp hv).2.2
  have hdegree : (conflictGraph J).degree ⟨s(x, y), he⟩ ≤ D * (J.degree x + J.degree y) :=
    conflictDegree_le J hadj D hmax'
  have hsum : (J.degree x : ℝ) + J.degree y ≤ (D : ℝ) + (D : ℝ) / 5 := by
    have hX : (J.degree x : ℝ) ≤ D := by exact_mod_cast (J.degree_le_maxDegree x).trans hmax'
    have hY : (J.degree y : ℝ) ≤ D := by exact_mod_cast (J.degree_le_maxDegree y).trans hmax'
    obtain ⟨v, hv, hu⟩ := hUncoloured
    rcases Sym2.mem_iff.mp hv with h | h
    · subst v
      linarith [hsmall x hu]
    · subst v
      linarith [hsmall y hu]
  have hD' : (10 : ℝ) ^ 12 ≤ D := by exact_mod_cast hD
  have hd : (0 : ℝ) < D := by positivity
  have hdegree' : (((conflictGraph J).degree ⟨s(x, y), he⟩ : ℕ) : ℝ) ≤
      (D : ℝ) * ((J.degree x : ℝ) + J.degree y) := by exact_mod_cast hdegree
  have hbound : (D : ℝ) * ((D : ℝ) + (D : ℝ) / 5) < (paletteSize D : ℝ) := by
    refine lt_of_lt_of_le ?_ (paletteSize_lower D)
    have h : 0 < (D : ℝ) * ((D : ℝ) - 10) := mul_pos hd (by linarith)
    nlinarith only [h]
  exact_mod_cast hdegree'.trans_lt ((mul_le_mul_of_nonneg_left hsum hd.le).trans_lt hbound)

/-- Strongly colour the exterior by extending a partial colouring whose
uncoloured edges meet U. -/
theorem colour_exterior (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) :
    let S : Set V := {v | v ∉ enlargedRegionVertices G r}
    let J := G.induce S
    let Uncoloured (e : Edge J) := ∃ v ∈ e.val, v.val ∈ nearRegionVertices G r
    ∀ c : Edge J → Fin (paletteSize D),
      (∀ e f, ¬Uncoloured e → ¬Uncoloured f → Conflict J e f → c e ≠ c f) →
      ∃ c' : Edge J → Fin (paletteSize D), IsStrongEdgeColouring J c' ∧
        ∀ e, ¬Uncoloured e → c' e = c e := by
  classical
  intro S J Uncoloured c hpart
  let U : Finset (Edge J) := Finset.univ.filter Uncoloured
  have hmem (e : Edge J) : e ∈ U ↔ Uncoloured e := by simp [U]
  obtain ⟨c', hp, hkeep⟩ := greedy_extend (conflictGraph J) U c
    (fun e f he hf h => hpart e f (fun hn => he ((hmem e).mpr hn)) (fun hn => hf ((hmem f).mpr
      hn)) h)
    (fun e he => by
      rw [Fintype.card_fin]
      exact exteriorConflictDegree_lt G r hD hmax e ((hmem e).mp he))
  exact ⟨c', hp, fun e he => hkeep e (fun h => he ((hmem e).mp h))⟩

end EN.Extension
end

/- EN.Extension.Pairing -/
section
/- The class partition operations used to construct the new colouring. -/

namespace EN.Extension

universe u

variable {V : Type u} (G : SimpleGraph V)
variable [DecidableEq V]

/-- The classes are disjoint nonempty induced matchings partitioning the edge family. -/
structure InducedClassPartition (S : Finset (Edge G)) where
  /-- The finite family of colour classes in the partition. -/
  classes : Finset (Finset (Edge G))
  nonempty : ∀ c ∈ classes, c.Nonempty
  subset : ∀ c ∈ classes, c ⊆ S
  cover : ∀ e ∈ S, ∃ c ∈ classes, e ∈ c
  disjoint : (classes : Set (Finset (Edge G))).PairwiseDisjoint id
  matching : ∀ c ∈ classes, ∀ e ∈ c, ∀ f ∈ c, ¬Conflict G e f

/-- Start from a singleton class for each edge. -/
def InducedClassPartition.singletons (S : Finset (Edge G)) : InducedClassPartition G S where
  classes := S.image (fun e => {e})
  nonempty := by
    intro c hc
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.singleton_nonempty e
  subset := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.singleton_subset_iff.mpr he
  cover := by
    intro e he
    exact ⟨{e}, Finset.mem_image.mpr ⟨e, he, rfl⟩, Finset.mem_singleton_self e⟩
  disjoint := by
    intro c hc d hd hcd
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.disjoint_singleton.mpr (fun hh => hcd (congrArg (fun g => ({g} : Finset (Edge
      G))) hh))
  matching := by
    intro c hc e he f hf h
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
    exact h.1 ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hf).symm)

omit [DecidableEq V] in
/-- Each nonsingleton class uses at least one more edge than its contribution
to the class count. -/
theorem InducedClassPartition.nonSingleton_card_le {S : Finset (Edge G)}
    (p : InducedClassPartition G S) :
    (p.classes.filter fun c => 1 < c.card).card + p.classes.card ≤ S.card := by
  classical
  have hU : p.classes.biUnion id = S := by
    ext e
    constructor
    · rintro h
      obtain ⟨c, hc, he⟩ := Finset.mem_biUnion.mp h
      exact p.subset c hc he
    · intro he
      obtain ⟨c, hc, h⟩ := p.cover e he
      exact Finset.mem_biUnion.mpr ⟨c, hc, h⟩
  have hCard : (∑ c ∈ p.classes, c.card) = S.card := by
    calc
      _ = (p.classes.biUnion id).card := (Finset.card_biUnion p.disjoint).symm
      _ = S.card := congrArg Finset.card hU
  rw [← hCard, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c hc
  have hPos := Finset.card_pos.mpr (p.nonempty c hc)
  split <;> omega

/-- Merge two available singleton classes into an induced matching. -/
def InducedClassPartition.merge {S : Finset (Edge G)} (p : InducedClassPartition G S)
    {e f : Edge G} (he : ({e} : Finset (Edge G)) ∈ p.classes)
    (hf : ({f} : Finset (Edge G)) ∈ p.classes) (hne : e ≠ f) (hnc : ¬Conflict G e f) :
    InducedClassPartition G S := by
  let old := (p.classes.erase {e}).erase {f}
  let pair : Finset (Edge G) := {e, f}
  have old_mem {c : Finset (Edge G)} (hc : c ∈ old) : c ∈ p.classes ∧ c ≠ {e} ∧ c ≠ {f} := by
    have hh₁ := Finset.mem_erase.mp hc
    have hh₂ := Finset.mem_erase.mp hh₁.2
    exact ⟨hh₂.2, hh₂.1, hh₁.1⟩
  have he' : e ∈ S := p.subset _ he (Finset.mem_singleton_self _)
  have hf' : f ∈ S := p.subset _ hf (Finset.mem_singleton_self _)
  have hnon (c : Finset (Edge G)) (hc : c ∈ old) : Disjoint pair c := by
    rw [Finset.disjoint_left]
    intro g hg hgc
    rcases Finset.mem_insert.mp hg with rfl | hg
    · have hd := p.disjoint he (old_mem hc).1 (old_mem hc).2.1.symm
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) hgc
    · obtain rfl := Finset.mem_singleton.mp hg
      have hd := p.disjoint hf (old_mem hc).1 (old_mem hc).2.2.symm
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) hgc
  refine ⟨insert pair old, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨e, Finset.mem_insert_self _ _⟩
    · exact p.nonempty c (old_mem hc).1
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Finset.insert_subset_iff.mpr ⟨he', Finset.singleton_subset_iff.mpr hf'⟩
    · exact p.subset c (old_mem hc).1
  · intro g hg
    by_cases heq : g = e ∨ g = f
    · exact ⟨pair, Finset.mem_insert_self _ _, by simpa [pair]⟩
    · obtain ⟨c, hc, hgc⟩ := p.cover g hg
      have hnotE : c ≠ {e} := fun h => heq (Or.inl (Finset.mem_singleton.mp (h ▸ hgc)))
      have hnotF : c ≠ {f} := fun h => heq (Or.inr (Finset.mem_singleton.mp (h ▸ hgc)))
      exact ⟨c, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hnotF, Finset.mem_erase.mpr ⟨hnotE, hc⟩⟩), hgc⟩
  · intro c hc d hd hcd
    rcases Finset.mem_insert.mp hc with rfl | hc <;> rcases Finset.mem_insert.mp hd with rfl | hd
    · exact (hcd rfl).elim
    · exact hnon d hd
    · exact (hnon c hc).symm
    · exact p.disjoint (old_mem hc).1 (old_mem hd).1 hcd
  · intro c hc a ha b hb h
    rcases Finset.mem_insert.mp hc with rfl | hc
    · have hne' : ¬Conflict G f e := fun hh => hnc (((conflictGraph G).adj_comm f e).mp hh)
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact h.1 rfl
      · exact hnc h
      · exact hne' h
      · exact h.1 rfl
    · exact p.matching c (old_mem hc).1 a ha b hb h

/-- Each merger saves exactly one class. -/
theorem InducedClassPartition.merge_card {S : Finset (Edge G)} (p : InducedClassPartition G S)
    {e f : Edge G} (he : ({e} : Finset (Edge G)) ∈ p.classes)
    (hf : ({f} : Finset (Edge G)) ∈ p.classes) (hne : e ≠ f) (hnc : ¬Conflict G e f) :
    (p.merge G he hf hne hnc).classes.card + 1 = p.classes.card := by
  let old := (p.classes.erase {e}).erase {f}
  let pair : Finset (Edge G) := {e, f}
  have hnPair : pair ∉ old := by
    intro hpair
    have hp := Finset.mem_erase.mp (Finset.mem_erase.mp hpair).2
    have hd := p.disjoint he hp.2 hp.1.symm
    exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self e) (Finset.mem_insert_self _ _)
  have hdiff : ({f} : Finset (Edge G)) ≠ {e} := by
    intro h
    exact hne ((Finset.singleton_inj.mp h).symm)
  have hv : ({f} : Finset (Edge G)) ∈ p.classes.erase {e} := Finset.mem_erase.mpr ⟨hdiff, hf⟩
  change (insert pair old).card + 1 = _
  rw [Finset.card_insert_of_notMem hnPair]
  change ((p.classes.erase {e}).erase {f}).card + 1 + 1 = _
  rw [Finset.card_erase_add_one hv, Finset.card_erase_add_one he]

/-- Merging two singleton classes preserves every other singleton class. -/
theorem InducedClassPartition.mem_singleton_merge {S : Finset (Edge G)} (p : InducedClassPartition
  G S)
    {e f : Edge G} (he : ({e} : Finset (Edge G)) ∈ p.classes)
    (hf : ({f} : Finset (Edge G)) ∈ p.classes) (hne : e ≠ f) (hnc : ¬Conflict G e f)
    (g : Edge G) :
    ({g} : Finset (Edge G)) ∈ (p.merge G he hf hne hnc).classes ↔
      ({g} : Finset (Edge G)) ∈ p.classes ∧ g ≠ e ∧ g ≠ f := by
  have hn : ({g} : Finset (Edge G)) ≠ {e, f} := by
    intro hp
    have h₁ : e ∈ ({g} : Finset (Edge G)) := hp ▸ Finset.mem_insert_self e {f}
    have h₂ : f ∈ ({g} : Finset (Edge G)) :=
      hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f)
    exact hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)
  change ({g} : Finset (Edge G)) ∈ insert {e, f} ((p.classes.erase {e}).erase {f}) ↔ _
  simp only [Finset.mem_insert, hn, false_or, Finset.mem_erase, ne_eq, Finset.singleton_inj]
  tauto

/-- Perform all mergers in a finite family of pairwise disjoint pairs of edges.
The resulting partition has one fewer class for each processed request. -/
theorem InducedClassPartition.mergeDisjointPairs {I : Type*} {S : Finset (Edge G)}
    (p : InducedClassPartition G S) (J : Finset I) (l r : I → Edge G)
    (hleft : ∀ i ∈ J, ({l i} : Finset (Edge G)) ∈ p.classes)
    (hright : ∀ i ∈ J, ({r i} : Finset (Edge G)) ∈ p.classes)
    (hne : ∀ i ∈ J, l i ≠ r i) (hnc : ∀ i ∈ J, ¬Conflict G (l i) (r i))
    (hdisj : (J : Set I).PairwiseDisjoint (fun i => ({l i, r i} : Finset (Edge G)))) :
    ∃ q : InducedClassPartition G S, q.classes.card + J.card = p.classes.card ∧
      (∀ g : Edge G, ({g} : Finset (Edge G)) ∈ q.classes ↔
        ({g} : Finset (Edge G)) ∈ p.classes ∧ ∀ i ∈ J, g ≠ l i ∧ g ≠ r i) ∧
      (∀ i ∈ J, ({l i, r i} : Finset (Edge G)) ∈ q.classes) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨p, by simp, by simp, by simp⟩
  | @insert i J hi ih =>
    have hj : ∀ j ∈ J, j ∈ insert i J := fun _ h => Finset.mem_insert_of_mem h
    obtain ⟨q, hqcard, hqs, hqp⟩ := ih (fun j hj' => hleft j (hj j hj'))
      (fun j hj' => hright j (hj j hj')) (fun j hj' => hne j (hj j hj'))
      (fun j hj' => hnc j (hj j hj')) (fun _ hx _ hy hxy => hdisj (hj _ hx) (hj _ hy) hxy)
    have hused (g : Edge G) (hg : g ∈ ({l i, r i} : Finset (Edge G))) :
        ∀ j ∈ J, g ≠ l j ∧ g ≠ r j := by
      intro j hj'
      have hij : i ≠ j := fun he => hi (he ▸ hj')
      have hd := Finset.disjoint_left.mp
        (hdisj (Finset.mem_insert_self i J) (hj j hj') hij) hg
      exact ⟨fun he => hd (he.symm ▸ Finset.mem_insert_self _ _),
        fun he => hd (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hli := (hqs (l i)).2 ⟨hleft i (Finset.mem_insert_self _ _),
      hused _ (Finset.mem_insert_self _ _)⟩
    have hri := (hqs (r i)).2 ⟨hright i (Finset.mem_insert_self _ _),
      hused _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hnei := hne i (Finset.mem_insert_self _ _)
    have hnci := hnc i (Finset.mem_insert_self _ _)
    refine ⟨q.merge G hli hri hnei hnci, ?_, ?_, ?_⟩
    · have h := q.merge_card G hli hri hnei hnci
      rw [Finset.card_insert_of_notMem hi]
      omega
    · intro g
      rw [q.mem_singleton_merge G hli hri hnei hnci, hqs]
      simp only [Finset.forall_mem_insert]
      tauto
    · intro j hj'
      change ({l j, r j} : Finset (Edge G)) ∈
        insert {l i, r i} ((q.classes.erase {l i}).erase {r i})
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · exact Finset.mem_insert_self _ _
      have hnot (g : Edge G) : ({l j, r j} : Finset (Edge G)) ≠ {g} := by
        intro he
        have h₁ : l j ∈ ({g} : Finset (Edge G)) := he ▸ Finset.mem_insert_self _ _
        have h₂ : r j ∈ ({g} : Finset (Edge G)) :=
          he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact hne j (hj j hj') ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp
          h₂).symm)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hnot _, Finset.mem_erase.mpr ⟨hnot _, hqp j hj'⟩⟩)

omit [DecidableEq V] in
/-- Disjoint edges with the four cross adjacencies excluded form an induced matching. -/
theorem not_conflict_of_separated {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c ∧ ¬G.Adj a c) (had : a ≠ d ∧ ¬G.Adj a d)
    (hbc : b ≠ c ∧ ¬G.Adj b c) (hbd : b ≠ d ∧ ¬G.Adj b d) :
    ¬Conflict G ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ ⟨s(c, d), G.mem_edgeSet.mpr hcd⟩ := by
  rintro ⟨_, x, hx, y, hy, h⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
  · exact h.elim hac.1 hac.2
  · exact h.elim had.1 had.2
  · exact h.elim hbc.1 hbc.2
  · exact h.elim hbd.1 hbd.2

section MissingPair

variable [Fintype V] [DecidableRel G.Adj]

/-- One pairing at a missing edge. The two candidate sets already impose
availability, distinctness, and the exclusions at the opposite endpoint.
The final choice avoids the neighbours of the first candidate. -/
theorem merge_at_missing_pair {S : Finset (Edge G)} (p : InducedClassPartition G S)
    {x y : V} (hxy : x ≠ y) (hmiss : ¬G.Adj x y) (A B : Finset V)
    (hA : A.Nonempty) (hAB : Disjoint A B)
    (hleft : ∀ a ∈ A, ∃ ha : G.Adj x a, a ≠ y ∧ ¬G.Adj a y ∧
      ({⟨s(x, a), G.mem_edgeSet.mpr ha⟩} : Finset (Edge G)) ∈ p.classes)
    (hright : ∀ b ∈ B, ∃ hb : G.Adj y b, x ≠ b ∧ ¬G.Adj x b ∧
      ({⟨s(y, b), G.mem_edgeSet.mpr hb⟩} : Finset (Edge G)) ∈ p.classes)
    (hchoices : ∀ a ∈ A, (G.neighborFinset a ∩ B).card < B.card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ (ha : G.Adj x a) (hb : G.Adj y b),
      ∃ p' : InducedClassPartition G S,
        p'.classes =
          insert {⟨s(x, a), G.mem_edgeSet.mpr ha⟩, ⟨s(y, b), G.mem_edgeSet.mpr hb⟩}
            ((p.classes.erase {⟨s(x, a), G.mem_edgeSet.mpr ha⟩}).erase
              {⟨s(y, b), G.mem_edgeSet.mpr hb⟩}) ∧
        p'.classes.card + 1 = p.classes.card := by
  obtain ⟨a, haA⟩ := hA
  obtain ⟨b, hbB, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card (hchoices a haA)
  have hab : ¬G.Adj a b := by
    intro h
    exact hba (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr h, hbB⟩)
  have hab' : a ≠ b := fun h => Finset.disjoint_left.mp hAB haA (h ▸ hbB)
  obtain ⟨ha, hay, hay', hA'⟩ := hleft a haA
  obtain ⟨hb, hxb, hxb', hB'⟩ := hright b hbB
  have hne : (⟨s(x, a), G.mem_edgeSet.mpr ha⟩ : Edge G) ≠ ⟨s(y, b), G.mem_edgeSet.mpr hb⟩ := by
    intro h
    exact (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun hh => hxy hh.1) (fun hh => hxb hh.1)
  have hnc := not_conflict_of_separated G ha hb ⟨hxy, hmiss⟩ ⟨hxb, hxb'⟩ ⟨hay, hay'⟩ ⟨hab', hab⟩
  exact ⟨a, haA, b, hbB, ha, hb, p.merge G hA' hB' hne hnc, rfl, p.merge_card G hA' hB' hne hnc⟩

end MissingPair

end EN.Extension
end
end

/- EN.Extension.PairCapacity -/
section
/- EN.Extension.BoundaryPairs -/
section
/- The heavy-part and candidate bounds for the boundary pairings in Section 7.3. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The enlarged part i is heavy at x if x sees at least 99.5% of it. -/
def HeavyPart (x : V) (i : Fin 5) : Prop :=
  (995 / 1000 : ℝ) * (enlargedPart G r i).card ≤
    (G.neighborFinset x ∩ enlargedPart G r i).card

private theorem enlargedNeighbors_card_le (x : V) (i : Fin 5) :
    (G.neighborFinset x ∩ enlargedPart G r i).card ≤
      (originalPartNeighbors G r x i).card + (newVertices G r).card := by
  rw [enlargedPart, Finset.inter_union_distrib_left]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_card ?_) _)
  exact Finset.inter_subset_right.trans
    (fun v hv => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)

/-- A heavy part gives the threshold used to enlarge the original region. -/
theorem HeavyPart.originalThreshold (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {x : V} {i : Fin 5} (hi : HeavyPart G r x i) :
    (99 / 100 : ℝ) * (r.part i).card ≤ (originalPartNeighbors G r x i).card := by
  have hp := r.size_bound i
  have hc := newVertices_card_lt G r hD hmax
  have hpr : ((r.part i).card : ℝ) ≤ (enlargedPart G r i).card := by
    exact_mod_cast Finset.card_le_card (Finset.subset_union_left :
      r.part i ⊆ enlargedPart G r i)
  have hN : ((G.neighborFinset x ∩ enlargedPart G r i).card : ℝ) ≤
      (originalPartNeighbors G r x i).card + (newVertices G r).card := by
    exact_mod_cast enlargedNeighbors_card_le G r x i
  unfold HeavyPart at hi
  norm_num [u₀] at hp hc hi ⊢
  linarith only [hp, hc, hpr, hN, hi]

/-- A heavy part has more than 0.494D original neighbours at the exterior vertex. -/
theorem HeavyPart.originalNeighbors_lower (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {x : V} {i : Fin 5} (hi : HeavyPart G r x i) :
    (494 / 1000 : ℝ) * D ≤ (originalPartNeighbors G r x i).card := by
  have hp := r.size_bound i
  have h := HeavyPart.originalThreshold G r hD hmax hi
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  norm_num at hp h ⊢
  linarith only [hp, h, hd]

/-- An exterior vertex cannot have two heavy parts at cyclic distance two. -/
theorem HeavyPart.not_heavy_two_apart (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {x : V} (hx : x ∉ enlargedRegionVertices G r) {i : Fin 5}
    (hi : HeavyPart G r x i) : ¬HeavyPart G r x (i + 2) := by
  intro hh
  have hL := HeavyPart.originalThreshold G r hD hmax hi
  have hR := HeavyPart.originalThreshold G r hD hmax hh
  have hxP : x ∉ regionVertices G r :=
    fun h => hx (regionVertices_subset_enlarged G r h)
  have hC : x ∈ newPart G r (i + 1) := by
    apply (mem_newPart G r).mpr
    refine ⟨hxP, fun j hj => ?_⟩
    simp only [cycleSides, add_sub_cancel_right, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hL
    · simpa [add_assoc] using hR
  exact hx (Finset.mem_biUnion.mpr
    ⟨i + 1, Finset.mem_univ _, Finset.mem_union_right _ hC⟩)

/-- Original neighbours whose boundary edges are left unpaired by the heavy-part test. -/
noncomputable def unpairedOriginalNeighbors (x : V) : Finset V := by
  classical
  exact Finset.univ.biUnion fun i =>
    (originalPartNeighbors G r x i).filter fun _ => HeavyPart G r x (i - 2) ∨ HeavyPart G r x (i +
      2)

/-- The unpaired original boundary neighbours satisfy the dichotomy in (25). -/
theorem unpairedOriginalNeighbors_card_bound (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {x : V} (hx : x ∉ enlargedRegionVertices G r) :
    (unpairedOriginalNeighbors G r x).card = 0 ∨
      ((unpairedOriginalNeighbors G r x).card : ℝ) ≤
        (G.neighborFinset x ∩ enlargedRegionVertices G r).card - (494 / 1000 : ℝ) * D := by
  classical
  by_cases h : ∃ j, HeavyPart G r x j
  · right
    obtain ⟨j, hj⟩ := h
    have hr := HeavyPart.not_heavy_two_apart G r hD hmax hx hj
    have hl : ¬HeavyPart G r x (j - 2) := by
      intro hleft
      exact HeavyPart.not_heavy_two_apart G r hD hmax hx hleft (by simpa using hj)
    have hdis : Disjoint (unpairedOriginalNeighbors G r x) (originalPartNeighbors G r x j) := by
      rw [Finset.disjoint_left]
      intro v hv hvj
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hvi, hheavy⟩ := Finset.mem_filter.mp hi
      have he : i = j := by
        by_contra he
        exact Finset.disjoint_left.mp (r.disjoint he) (Finset.mem_inter.mp hvi).2
          (Finset.mem_inter.mp hvj).2
      subst i
      exact hheavy.elim hl hr
    have hsub (i : Fin 5) : originalPartNeighbors G r x i ⊆
        G.neighborFinset x ∩ enlargedRegionVertices G r := by
      intro v hv
      obtain ⟨hN, hP⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨hN, Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hP⟩⟩
    have htotal : (unpairedOriginalNeighbors G r x).card +
        (originalPartNeighbors G r x j).card ≤
          (G.neighborFinset x ∩ enlargedRegionVertices G r).card := by
      rw [← Finset.card_union_of_disjoint hdis]
      refine Finset.card_le_card (Finset.union_subset ?_ (hsub j))
      intro v hv
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      exact hsub i (Finset.mem_filter.mp hvi).1
    have htotal' : ((unpairedOriginalNeighbors G r x).card : ℝ) +
        (originalPartNeighbors G r x j).card ≤
          (G.neighborFinset x ∩ enlargedRegionVertices G r).card := by exact_mod_cast htotal
    have hlower := HeavyPart.originalNeighbors_lower G r hD hmax hj
    linarith only [htotal', hlower]
  · left
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    rcases (Finset.mem_filter.mp hi).2 with hL | hR
    · exact h ⟨i - 2, hL⟩
    · exact h ⟨i + 2, hR⟩

/-- At least 0.0024D vertices are available before excluding vertices whose
reuse capacity is full and edges used in earlier merges. -/
theorem boundaryPair_candidates_lower (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {x z : V} {i j : Fin 5} (hz : z ∈ r.part i) (hj : j ∉ cycleSides i)
    (hlight : ¬HeavyPart G r x j) :
    (24 / 10000 : ℝ) * D <
      ((((r.part j) \ G.neighborFinset x) \ G.neighborFinset z).card : ℝ) := by
  let A := (r.part j) \ G.neighborFinset x
  have hp := enlargedPart_card_lower G r j
  have hc := newVertices_card_lt G r hD hmax
  have hs := outside_prescribed_degree_le G r hmax i hz
  have hpR : ((enlargedPart G r j).card : ℝ) ≤ (r.part j).card + (newVertices G r).card := by
    exact_mod_cast (Finset.card_union_le (r.part j) (newPart G r j)).trans
      (Nat.add_le_add_left (Finset.card_le_card fun v hv =>
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩) _)
  have hNx : ((r.part j ∩ G.neighborFinset x).card : ℝ) ≤
      (G.neighborFinset x ∩ enlargedPart G r j).card := by
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro v hv
    obtain ⟨hvP, hvN⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨hvN, Finset.mem_union_left _ hvP⟩
  have hNz : ((A ∩ G.neighborFinset z).card : ℝ) ≤
      (G.neighborFinset z \ prescribedParts r.part i).card := by
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro v hv
    obtain ⟨hvA, hvN⟩ := Finset.mem_inter.mp hv
    have hvP := (Finset.mem_sdiff.mp hvA).1
    refine Finset.mem_sdiff.mpr ⟨hvN, fun h => ?_⟩
    rcases Finset.mem_union.mp h with h | h
    · have he : j ≠ i - 1 := fun e => hj (by rw [e]; simp [cycleSides])
      exact Finset.disjoint_left.mp (r.disjoint he) hvP h
    · have he : j ≠ i + 1 := fun e => hj (by rw [e]; simp [cycleSides])
      exact Finset.disjoint_left.mp (r.disjoint he) hvP h
  have hAx : (A.card : ℝ) + (r.part j ∩ G.neighborFinset x).card = (r.part j).card := by
    have he := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left :
      r.part j ∩ G.neighborFinset x ⊆ r.part j)
    rw [Finset.sdiff_inter_self_left] at he
    exact_mod_cast he
  have hAz : (((A \ G.neighborFinset z).card) : ℝ) + (A ∩ G.neighborFinset z).card = A.card := by
    have he := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left :
      A ∩ G.neighborFinset z ⊆ A)
    rw [Finset.sdiff_inter_self_left] at he
    exact_mod_cast he
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hl := lt_of_not_ge hlight
  change (24 / 10000 : ℝ) * D < ((A \ G.neighborFinset z).card : ℝ)
  norm_num [s₀, u₀, HeavyPart] at hp hc hs hl ⊢
  linarith only [hp, hc, hs, hpR, hNx, hNz, hAx, hAz, hl, hd]

end EN.Extension
end

/- EN.Extension.DegreeBudget -/
section
/- The degree budget at the enlarged parts in Section 7.1. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The size of an enlarged part as a real number. -/
noncomputable def enlargedSize (i : Fin 5) : ℝ := (enlargedPart G r i).card

/-- The number of missing prescribed incidences in one enlarged part. -/
noncomputable def missingAtPart (i : Fin 5) : ℕ :=
  ∑ v ∈ enlargedPart G r i, (prescribedParts (enlargedPart G r) i \ G.neighborFinset v).card

/-- The sum of the degrees outside the prescribed parts at the vertices of R_i. -/
noncomputable def extraDegreeAtPart (i : Fin 5) : ℕ :=
  ∑ v ∈ enlargedPart G r i, (G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card

/-- The normalized excess degree, before separating exterior and internal edges. -/
noncomputable def totalExtraDegree : ℝ :=
  ∑ i : Fin 5, (extraDegreeAtPart G r i : ℝ) / enlargedSize G r i

/-- The negative part of the total deficit, summing negative deficits before
any cancellation. -/
noncomputable def negativeDeficit : ℝ :=
  ∑ i : Fin 5, max 0 (-partDeficit (enlargedSize G r) D i)

/-- The positive part of the total deficit, summing positive deficits before
any cancellation. -/
noncomputable def positiveDeficit : ℝ :=
  ∑ i : Fin 5, max 0 (partDeficit (enlargedSize G r) D i)

/-- The total deficit is the difference of its positive and negative contributions. -/
theorem totalDeficit_eq_positive_sub_negative :
    totalDeficit (enlargedSize G r) D = positiveDeficit G r - negativeDeficit G r := by
  rw [totalDeficit, positiveDeficit, negativeDeficit, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let d := partDeficit (enlargedSize G r) D i
  change d = max 0 d - max 0 (-d)
  rcases le_total 0 d with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- The part-size bounds put each signed contribution below u₀. -/
theorem signedDeficit_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    positiveDeficit G r ≤ 5 * u₀ D ∧ negativeDeficit G r ≤ 5 * u₀ D := by
  have hD' : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h₀ : (0 : ℝ) ≤ u₀ D := by unfold u₀; positivity
  have h (i : Fin 5) :
      -u₀ D ≤ partDeficit (enlargedSize G r) D i ∧ partDeficit (enlargedSize G r) D i ≤ u₀ D := by
    have hL := enlargedPart_card_lower G r (i - 1)
    have hR := enlargedPart_card_lower G r (i + 1)
    have hL' := enlargedPart_card_upper G r hD hmax (i - 1)
    have hR' := enlargedPart_card_upper G r hD hmax (i + 1)
    norm_num [u₀, partDeficit, enlargedSize] at hL hR hL' hR' ⊢
    exact ⟨by linarith only [hL', hR', hD'], by linarith only [hL, hR, hD']⟩
  constructor
  · unfold positiveDeficit
    calc
      _ ≤ ∑ _i : Fin 5, u₀ D := Finset.sum_le_sum fun i _ => max_le h₀ (h i).2
      _ = _ := by simp [nsmul_eq_mul]
  · unfold negativeDeficit
    calc
      _ ≤ ∑ _i : Fin 5, u₀ D := Finset.sum_le_sum fun i _ =>
        max_le h₀ (by linarith only [(h i).1])
      _ = _ := by simp [nsmul_eq_mul]

private theorem enlargedSize_pos (hD : 0 < D) (i : Fin 5) : 0 < enlargedSize G r i := by
  have h : (0 : ℝ) < D := by exact_mod_cast hD
  exact lt_of_lt_of_le (mul_pos (by norm_num) h) (enlargedPart_card_lower G r i)

/-- A vertex's extra neighbours are paid for by its part deficit and its
missing prescribed incidences. -/
theorem extraDegree_vertex_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) (i : Fin 5) (v : V) :
    ((G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card : ℝ) ≤
      partDeficit (enlargedSize G r) D i +
        (prescribedParts (enlargedPart G r) i \ G.neighborFinset v).card := by
  let B := prescribedParts (enlargedPart G r) i
  let N := G.neighborFinset v
  have hBN : ((B \ N).card : ℝ) + (B ∩ N).card = B.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : B ∩ N ⊆ B)
    rw [Finset.sdiff_inter_self_left] at h
    exact_mod_cast h
  have hNB : ((N \ B).card : ℝ) + (B ∩ N).card = N.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : N ∩ B ⊆ N)
    rw [Finset.sdiff_inter_self_left, Finset.inter_comm] at h
    exact_mod_cast h
  have hBd : (B.card : ℝ) = enlargedSize G r (i - 1) + enlargedSize G r (i + 1) := by
    have hne : ∀ i : Fin 5, i - 1 ≠ i + 1 := by decide
    unfold B prescribedParts enlargedSize
    exact_mod_cast Finset.card_union_of_disjoint (enlargedPart_disjoint G r hD hmax (hne i))
  have hNd : (N.card : ℝ) ≤ D := by
    exact_mod_cast (G.degree_le_maxDegree v).trans hmax
  change ((N \ B).card : ℝ) ≤ partDeficit (enlargedSize G r) D i + (B \ N).card
  unfold partDeficit
  linarith only [hBN, hNB, hBd, hNd]

/-- The unnormalized degree budget for one enlarged part. -/
theorem extraDegree_part_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) (i : Fin 5) :
    (extraDegreeAtPart G r i : ℝ) ≤
      enlargedSize G r i * partDeficit (enlargedSize G r) D i + missingAtPart G r i := by
  have h := Finset.sum_le_sum (s := enlargedPart G r i)
    (fun v _ => extraDegree_vertex_le G r hD hmax i v)
  simpa only [extraDegreeAtPart, missingAtPart, Nat.cast_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, enlargedSize] using h

private theorem missing_budget (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    (∑ i : Fin 5, (missingAtPart G r i : ℝ) / enlargedSize G r i) ≤
      (401 / 100 : ℝ) * (missingPrescribed G (enlargedPart G r) : ℝ) / D := by
  let lo : ℝ := 1 / 2 - 1 / (10 : ℝ) ^ 8
  let m : ℝ := missingPrescribed G (enlargedPart G r)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hLo : 0 < lo := by norm_num [lo]
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hsum : (∑ i : Fin 5, (missingAtPart G r i : ℝ)) = 2 * m := by
    unfold missingAtPart m
    exact_mod_cast (missingPrescribed_double G (enlargedPart G r)
      (enlargedPart_disjoint G r hD hmax)).symm
  calc
    _ ≤ ∑ i : Fin 5, (missingAtPart G r i : ℝ) / (lo * D) :=
      Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (mul_pos hLo hd) (enlargedPart_card_lower G r i)
    _ = 2 * m / (lo * D) := by rw [← Finset.sum_div, hsum]
    _ = (2 / lo) * (m / D) := by ring
    _ ≤ (401 / 100 : ℝ) * (m / D) := by
      exact mul_le_mul_of_nonneg_right (by norm_num [lo]) (div_nonneg hm hd.le)
    _ = _ := by ring

/-- The degree budget before splitting its left-hand side into exterior and internal
  contributions. -/
theorem totalExtraDegree_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    totalExtraDegree G r ≤ totalDeficit (enlargedSize G r) D +
      (401 / 100 : ℝ) * (missingPrescribed G (enlargedPart G r) : ℝ) / D := by
  unfold totalExtraDegree
  calc
    _ ≤ ∑ i : Fin 5, (partDeficit (enlargedSize G r) D i +
        (missingAtPart G r i : ℝ) / enlargedSize G r i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := enlargedSize_pos G r hD i
      apply (div_le_iff₀ hi).mpr
      have h := extraDegree_part_le G r hD hmax i
      convert h using 1
      field_simp
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add le_rfl (missing_budget G r hD hmax)

/-- The bound on T⁻ in the degree budget. -/
theorem negativeDeficit_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    negativeDeficit G r ≤
      (401 / 100 : ℝ) * (missingPrescribed G (enlargedPart G r) : ℝ) / D := by
  unfold negativeDeficit
  refine (Finset.sum_le_sum (f := fun i => max 0 (-partDeficit (enlargedSize G r) D i)) ?_).trans
    (missing_budget G r hD hmax)
  intro i _
  have hi := enlargedSize_pos G r hD i
  apply max_le
  · positivity
  · apply (le_div_iff₀ hi).mpr
    have hx := extraDegree_part_le G r hD hmax i
    have hnonneg : (0 : ℝ) ≤ extraDegreeAtPart G r i := Nat.cast_nonneg _
    nlinarith only [hx, hnonneg]

end EN.Extension
end

/- EN.Extension.ClassShape -/
section
/- The shapes of classes produced by the general construction. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

omit [Fintype V] in
/-- Membership of both endpoints gives containment of the unordered pair. -/
theorem pair_toFinset_subset {a b : V} {P : Finset V} (ha : a ∈ P) (hb : b ∈ P) :
    s(a, b).toFinset ⊆ P := by
  intro v hv
  rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl | rfl
  · exact ha
  · exact hb

/-- A class has at most two edges. If one edge meets the exterior, all
endpoints of any other edge lie in the original parts. -/
def GeneralClassShape (κ : Finset (Edge G)) : Prop :=
  κ.card ≤ 2 ∧ ∀ e ∈ κ, ∀ f ∈ κ, e ≠ f →
    ¬e.val.toFinset ⊆ enlargedRegionVertices G r → f.val.toFinset ⊆ regionVertices G r

theorem singleton_generalClassShape (e : Edge G) :
    GeneralClassShape G r {e} := by
  refine ⟨by simp, ?_⟩
  intro f hf g hg hn
  exact (hn ((Finset.mem_singleton.mp hf).trans (Finset.mem_singleton.mp hg).symm)).elim

theorem pair_inside_generalClassShape {e f : Edge G}
    (he : e.val.toFinset ⊆ enlargedRegionVertices G r)
    (hf : f.val.toFinset ⊆ enlargedRegionVertices G r) :
    GeneralClassShape G r {e, f} := by
  refine ⟨Finset.card_le_two, ?_⟩
  intro g hg _ _ _ hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  exact (hg.elim (fun h => hn (h.symm ▸ he)) (fun h => hn (h.symm ▸ hf))).elim

theorem pair_boundary_generalClassShape {e f : Edge G} (hf : f.val.toFinset ⊆ regionVertices G r) :
    GeneralClassShape G r {e, f} := by
  refine ⟨Finset.card_le_two, ?_⟩
  intro g hg k hk hne hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg hk
  rcases hg with rfl | rfl
  · exact (hk.resolve_left (fun h => hne h.symm)).symm ▸ hf
  · exact (hn (hf.trans (regionVertices_subset_enlarged G r))).elim

/-- Replacing two singleton classes preserves the class-shape bound whenever
the newly introduced pair has the required shape. -/
theorem generalClassShape_after_merge {S : Finset (Edge G)}
    (p q : InducedClassPartition G S) {e f : Edge G}
    (hq : q.classes = insert {e, f} ((p.classes.erase {e}).erase {f}))
    (hp : ∀ κ ∈ p.classes, GeneralClassShape G r κ)
    (hpair : GeneralClassShape G r {e, f}) :
    ∀ κ ∈ q.classes, GeneralClassShape G r κ := by
  rw [hq]
  intro κ hκ
  rcases Finset.mem_insert.mp hκ with rfl | h
  · exact hpair
  · exact hp κ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2

end EN.Extension
end

/- EN.Extension.Cover -/
section
/- A large set of prescribed pairs needs a cover meeting three almost full parts. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem cycle_independent_card (B : Finset (Fin 5)) :
    (∀ i ∈ B, i + 1 ∉ B) → B.card ≤ 2 := by
  revert B
  decide

/-- A set meeting a family of prescribed pairs with fewer than 0.5u₀D absent
pairs has more than 1.49D vertices in the original parts. -/
theorem largeFamily_cover_lower {D : ℕ} (r : NearlySaturatedRegion G D) (hD : 0 < D)
    (J : Finset V)
    (habsent : ∀ i,
      ((r.part i \ J).card : ℝ) * ((r.part (i + 1) \ J).card : ℝ) ≤
        (1 / 2 : ℝ) * u₀ D * D) :
    (149 / 100 : ℝ) * D < (J.card : ℝ) := by
  classical
  let B := Finset.univ.filter fun i : Fin 5 =>
    (2 / 1000 : ℝ) * D < ((r.part i \ J).card : ℝ)
  let good := Finset.univ \ B
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hB : B.card ≤ 2 := by
    apply cycle_independent_card
    intro i hi hj
    have hlo₁ := (Finset.mem_filter.mp hi).2
    have hlo₂ := (Finset.mem_filter.mp hj).2
    have hl : (0 : ℝ) < (2 / 1000 : ℝ) * D := by positivity
    have h := (mul_lt_mul_of_pos_right hlo₁ hl).trans_le
      (mul_le_mul_of_nonneg_left hlo₂.le (hl.le.trans hlo₁.le))
    have ht := habsent i
    norm_num [u₀] at h ht
    nlinarith [sq_pos_of_pos hd]
  have hg : 3 ≤ good.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    change good.card + B.card = Fintype.card (Fin 5) at h
    simp only [Fintype.card_fin] at h
    omega
  have hpart (i : Fin 5) (hi : i ∈ good) :
      (1 / 2 - 1 / (10 : ℝ) ^ 8 - 2 / 1000) * D ≤ ((r.part i ∩ J).card : ℝ) := by
    have hmi : ¬((2 / 1000 : ℝ) * D < ((r.part i \ J).card : ℝ)) := by simpa [good, B] using hi
    have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : r.part i ∩ J ⊆ r.part
      i)
    rw [Finset.sdiff_inter_self_left] at h
    have h' : ((r.part i \ J).card : ℝ) + ((r.part i ∩ J).card : ℝ) = (r.part i).card := by
      exact_mod_cast h
    have hlow := r.size_bound i
    linarith only [h', hlow, le_of_not_gt hmi]
  have hdisj : (good : Set (Fin 5)).PairwiseDisjoint (fun i => r.part i ∩ J) := by
    intro i _ j _ hij
    exact (r.disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum : (∑ i ∈ good, ((r.part i ∩ J).card : ℝ)) ≤ (J.card : ℝ) := by
    have hs : good.biUnion (fun i => r.part i ∩ J) ⊆ J := by
      intro v hv
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_inter.mp hi).2
    have h := Finset.card_le_card hs
    rw [Finset.card_biUnion hdisj] at h
    exact_mod_cast h
  have hgood : (3 : ℝ) ≤ good.card := by exact_mod_cast hg
  have hl : (0 : ℝ) ≤ (1 / 2 - 1 / (10 : ℝ) ^ 8 - 2 / 1000) * D :=
    mul_nonneg (by norm_num) hd.le
  calc
    _ < 3 * ((1 / 2 - 1 / (10 : ℝ) ^ 8 - 2 / 1000) * D) := by linarith
    _ ≤ (good.card : ℝ) * ((1 / 2 - 1 / (10 : ℝ) ^ 8 - 2 / 1000) * D) :=
      mul_le_mul_of_nonneg_right hgood hl
    _ = ∑ _i ∈ good, (1 / 2 - 1 / (10 : ℝ) ^ 8 - 2 / 1000) * D := by simp [nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum hpart).trans hsum

section Colours

variable {C : Type*} [DecidableEq C]

/-- The vertices in P with a neighbour outside R that sees colour c. -/
def neighbourCover (P E : Finset V) (seen : V → Finset C) (c : C) : Finset V :=
  (E.filter fun x => c ∈ seen x).biUnion (fun x => G.neighborFinset x ∩ P)

/-- The degree-cover estimate in (27). An exterior vertex seeing t colours can
account for at most t times its incident core-neighbour count in cover incidences. -/
theorem commonForbidden_card_le (P R E : Finset V) (hPR : P ⊆ R)
    (seen : V → Finset C) (B : Finset C) (D : ℕ) (hD : 0 < D)
    (hseen : ∀ x ∈ E, (seen x).card + (G.neighborFinset x ∩ R).card ≤ D)
    (hcov : ∀ c ∈ B, (149 / 100 : ℝ) * D ≤ (neighbourCover G P E seen c).card) :
    (B.card : ℝ) ≤
      ∑ x ∈ E, ((G.neighborFinset x ∩ R).card : ℝ) *
        ((D : ℝ) - (G.neighborFinset x ∩ R).card) / ((149 / 100 : ℝ) * D) := by
  let f (x : V) : ℝ := (G.neighborFinset x ∩ R).card
  let g (x : V) : ℝ := (G.neighborFinset x ∩ P).card
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hDpos : 0 < (149 / 100 : ℝ) * D := by positivity
  rw [← Finset.sum_div]
  apply (le_div_iff₀ hDpos).mpr
  calc
    _ = ∑ _c ∈ B, (149 / 100 : ℝ) * D := by simp [nsmul_eq_mul]
    _ ≤ ∑ c ∈ B, ((neighbourCover G P E seen c).card : ℝ) := Finset.sum_le_sum hcov
    _ ≤ ∑ c ∈ B, ∑ x ∈ E with c ∈ seen x, g x := by
      refine Finset.sum_le_sum fun c _ => ?_
      unfold neighbourCover g
      exact_mod_cast (Finset.card_biUnion_le (s := E.filter fun x => c ∈ seen x)
        (t := fun x => G.neighborFinset x ∩ P))
    _ = ∑ x ∈ E, ∑ c ∈ B with c ∈ seen x, g x := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hNum : ((B.filter fun c => c ∈ seen x).card : ℝ) ≤ (D : ℝ) - f x := by
        have hcard : (B.filter fun c => c ∈ seen x).card ≤ (seen x).card :=
          Finset.card_le_card fun c hc => (Finset.mem_filter.mp hc).2
        have hBudget : ((seen x).card : ℝ) + f x ≤ D := by
          unfold f
          exact_mod_cast hseen x hx
        have hcard' : ((B.filter fun c => c ∈ seen x).card : ℝ) ≤ (seen x).card := by
          exact_mod_cast hcard
        linarith only [hBudget, hcard']
      have hsub : g x ≤ f x := by
        unfold f g
        have hs : G.neighborFinset x ∩ P ⊆ G.neighborFinset x ∩ R := by
          intro v hv
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hPR (Finset.mem_inter.mp hv).2⟩
        exact_mod_cast Finset.card_le_card hs
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul hsub hNum (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hsub)

/-- The colours of edges from v to an exterior vertex. -/
def exteriorColoursAt (E : Finset V) (colour : Edge G → C) (v : V) : Finset C :=
  (G.neighborFinset v ∩ E).attach.image fun w =>
    colour ⟨s(v, w.val), G.mem_edgeSet.mpr
      ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp w.property).1)⟩

/-- The number of exterior edge colours incident to a vertex, plus its
degree into the core, is bounded by D. -/
theorem exteriorColoursAt_budget (R : Finset V) (colour : Edge G → C)
    (D : ℕ) (hD : G.maxDegree ≤ D) (v : V) :
    (exteriorColoursAt G (Finset.univ \ R) colour v).card +
      (G.neighborFinset v ∩ R).card ≤ D := by
  have h₁ : (exteriorColoursAt G (Finset.univ \ R) colour v).card ≤
      (G.neighborFinset v \ R).card := by
    unfold exteriorColoursAt
    have h := Finset.card_image_le
      (s := (G.neighborFinset v ∩ (Finset.univ \ R)).attach)
      (f := fun w => colour ⟨s(v, w.val), G.mem_edgeSet.mpr
        ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp w.property).1)⟩)
    have heq : G.neighborFinset v ∩ (Finset.univ \ R) = G.neighborFinset v \ R := by
      ext w
      simp
    simpa only [Finset.card_attach, heq] using h
  have h₂ := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : G.neighborFinset v ∩ R ⊆ G.neighborFinset v)
  rw [Finset.sdiff_inter_self_left] at h₂
  exact (Nat.add_le_add_right h₁ _).trans (h₂.le.trans ((G.degree_le_maxDegree v).trans hD))

/-- A conflict with an exterior edge of colour c puts a core endpoint in
the cover J_c used in the common-forbidden-colour estimate. -/
theorem conflict_has_covered_endpoint (P E : Finset V) (hPE : Disjoint P E)
    (colour : Edge G → C) {e f : Edge G}
    (hep : e.val.toFinset ⊆ P) (hfe : f.val.toFinset ⊆ E) (h : Conflict G e f) :
    ∃ v ∈ e.val, v ∈ neighbourCover G P E (exteriorColoursAt G E colour) (colour f) := by
  obtain ⟨_, v, hv, x, hx, hvx⟩ := h
  have hvp : v ∈ P := hep (Sym2.mem_toFinset.mpr hv)
  have hxe : x ∈ E := hfe (Sym2.mem_toFinset.mpr hx)
  have hadj : G.Adj x v := by
    rcases hvx with rfl | hvx
    · exact (Finset.disjoint_left.mp hPE hvp hxe).elim
    · exact hvx.symm
  have hseen : colour f ∈ exteriorColoursAt G E colour x := by
    obtain ⟨y, hxy⟩ := Sym2.mem_iff_exists.mp hx
    have hye : y ∈ E := hfe (Sym2.mem_toFinset.mpr
      (hxy.symm ▸ Sym2.mem_mk_right x y))
    have hxy' : G.Adj x y := G.mem_edgeSet.mp (hxy ▸ f.property)
    let z : ↥(G.neighborFinset x ∩ E) :=
      ⟨y, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy', hye⟩⟩
    refine Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, ?_⟩
    congr 1
    exact Subtype.ext hxy.symm
  refine ⟨v, hv, Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hxe, hseen⟩, ?_⟩⟩
  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hadj, hvp⟩

/-- The exterior colors forbidden on an induced-matching class. -/
noncomputable def forbiddenPalette (E : Finset V) (colour : Edge G → C)
    (κ : Finset (Edge G)) : Finset C := by
  classical
  exact (Finset.univ.filter fun f : Edge G =>
    f.val.toFinset ⊆ E ∧ ∃ e ∈ κ, Conflict G e f).image colour

/-- Exterior vertices which are endpoints of the class or neighbours of them. -/
def exteriorConflictVertices (E : Finset V) (κ : Finset (Edge G)) : Finset V :=
  κ.biUnion fun e => e.val.toFinset.biUnion fun v => insert v (G.neighborFinset v) ∩ E

/-- Every forbidden colour is seen at an exterior conflict vertex. -/
theorem forbiddenPalette_card_le_conflictVertices (E : Finset V) (colour : Edge G → C)
    (κ : Finset (Edge G)) (D : ℕ) (hmax : G.maxDegree ≤ D) :
    (forbiddenPalette G E colour κ).card ≤ (exteriorConflictVertices G E κ).card * D := by
  classical
  let U := exteriorConflictVertices G E κ
  let seen (x : V) := exteriorColoursAt G E colour x
  have hsub : forbiddenPalette G E colour κ ⊆ U.biUnion seen := by
    intro c hc
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hExt, e, he, _, v, hv, x, hx, hvx⟩ := (Finset.mem_filter.mp hf).2
    have hxE := hExt (Sym2.mem_toFinset.mpr hx)
    have hxU : x ∈ U :=
      Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_biUnion.mpr ⟨v, Sym2.mem_toFinset.mpr hv,
        Finset.mem_inter.mpr ⟨hvx.elim (fun h => Finset.mem_insert.mpr (Or.inl h.symm))
          (fun h => Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr h)), hxE⟩⟩⟩
    obtain ⟨y, hxy⟩ := Sym2.mem_iff_exists.mp hx
    have hyE := hExt (Sym2.mem_toFinset.mpr (hxy.symm ▸ Sym2.mem_mk_right x y))
    have ha : G.Adj x y := G.mem_edgeSet.mp (hxy ▸ f.property)
    have hy : y ∈ G.neighborFinset x ∩ E :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha, hyE⟩
    refine Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_image.mpr
      ⟨⟨y, hy⟩, Finset.mem_attach _ _, ?_⟩⟩
    exact congrArg colour (Subtype.ext hxy.symm)
  calc
    _ ≤ (U.biUnion seen).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ U, (seen x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ U, D := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact Finset.card_image_le.trans ((by
        rw [Finset.card_attach]
        exact Finset.card_le_card Finset.inter_subset_left : _ ≤ G.degree x).trans
          ((G.degree_le_maxDegree x).trans hmax))
    _ = _ := by simp [U]

/-- A class whose edges are all inside P sees exterior colours only through
neighbours of its endpoints, with at most D colours at each such neighbour. -/
theorem forbiddenPalette_card_le_of_inside (P E : Finset V) (hPE : Disjoint P E)
    (colour : Edge G → C) (κ : Finset (Edge G)) (hκ : ∀ e ∈ κ, e.val.toFinset ⊆ P)
    (D : ℕ) (hD : G.maxDegree ≤ D) :
    (forbiddenPalette G E colour κ).card ≤
      ∑ e ∈ κ, ∑ v ∈ e.val.toFinset, (G.neighborFinset v ∩ E).card * D := by
  let coloursAt (v : V) := (G.neighborFinset v ∩ E).biUnion (exteriorColoursAt G E colour)
  have hs : forbiddenPalette G E colour κ ⊆
      κ.biUnion (fun e => e.val.toFinset.biUnion coloursAt) := by
    classical
    intro c hc
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hfe, e, he, hconf⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨v, hv, hSeen⟩ := conflict_has_covered_endpoint G P E hPE colour (hκ e he) hfe hconf
    obtain ⟨x, hx, hNeighbor⟩ := Finset.mem_biUnion.mp hSeen
    have hcol := (Finset.mem_filter.mp hx).2
    have hx' : x ∈ G.neighborFinset v ∩ E := Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp
        (Finset.mem_inter.mp hNeighbor).1).symm, (Finset.mem_filter.mp hx).1⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_biUnion.mpr
      ⟨v, Sym2.mem_toFinset.mpr hv, Finset.mem_biUnion.mpr ⟨x, hx', hcol⟩⟩⟩
  calc
    _ ≤ (κ.biUnion (fun e => e.val.toFinset.biUnion coloursAt)).card := Finset.card_le_card hs
    _ ≤ ∑ e ∈ κ, (e.val.toFinset.biUnion coloursAt).card := Finset.card_biUnion_le
    _ ≤ _ := by
      refine Finset.sum_le_sum fun e _ => Finset.card_biUnion_le.trans ?_
      refine Finset.sum_le_sum fun v _ => ?_
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _x ∈ G.neighborFinset v ∩ E, D := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold exteriorColoursAt
          exact Finset.card_image_le.trans (by
            rw [Finset.card_attach]
            exact (Finset.card_le_card Finset.inter_subset_left).trans
              ((G.degree_le_maxDegree x).trans hD))
        _ = _ := by simp

end Colours

end EN.Extension
end

/- EN.Extension.InternalBudget -/
section
/- Splitting the degree budget between exterior and internal edges. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The vertices of the enlarged core. -/
abbrev CoreVertex := ↥(enlargedRegionVertices G r)

/-- Two endpoints lie in consecutive enlarged parts. -/
def PrescribedPair (x y : V) : Prop :=
  ∃ i : Fin 5, x ∈ enlargedPart G r i ∧ y ∈ prescribedParts (enlargedPart G r) i

/-- The prescribed-pair relation is symmetric. -/
theorem prescribedPair_comm (x y : V) :
    PrescribedPair G r x y ↔ PrescribedPair G r y x := by
  have h (x y : V) : PrescribedPair G r x y → PrescribedPair G r y x := by
    rintro ⟨i, hx, hy⟩
    rcases Finset.mem_union.mp hy with hy | hy
    · exact ⟨i - 1, hy, Finset.mem_union_right _ (by simpa using hx)⟩
    · exact ⟨i + 1, hy, Finset.mem_union_left _ (by simpa using hx)⟩
  exact ⟨h x y, h y x⟩

/-- The simple graph whose edge set consists of the internal extra edges. -/
noncomputable def internalExtraGraph : SimpleGraph (CoreVertex G r) where
  Adj x y := G.Adj x.val y.val ∧ ¬PrescribedPair G r x.val y.val
  symm := ⟨fun x y h => ⟨h.1.symm, fun hp => h.2 ((prescribedPair_comm G r y.val x.val).mp hp)⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

noncomputable instance : DecidableRel (internalExtraGraph G r).Adj := Classical.decRel _

/-- The number A of internal extra edges. -/
noncomputable def internalExtraCount : ℕ := Fintype.card (Edge (internalExtraGraph G r))

private theorem part_subset_core (i : Fin 5) : enlargedPart G r i ⊆ enlargedRegionVertices G r := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩

private theorem side_subset_core (i : Fin 5) :
    prescribedParts (enlargedPart G r) i ⊆ enlargedRegionVertices G r :=
  Finset.union_subset (part_subset_core G r _) (part_subset_core G r _)

/-- Membership in the prescribed sides agrees with the symmetric pair relation. -/
theorem prescribedPair_iff_of_mem (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (i : Fin 5) {v y : V} (hv : v ∈ enlargedPart G r i) :
    PrescribedPair G r v y ↔ y ∈ prescribedParts (enlargedPart G r) i := by
  constructor
  · rintro ⟨j, hj, hside⟩
    have hij : i = j := by
      by_contra he
      exact (Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax he) hv hj)
    simpa [hij] using hside
  · intro h
    exact ⟨i, hv, h⟩

/-- The internal extra neighbours of v, computed using the vertex set of G. -/
noncomputable def internalExtraNeighbors (i : Fin 5) (v : V) : Finset V :=
  (G.neighborFinset v ∩ enlargedRegionVertices G r) \ prescribedParts (enlargedPart G r) i

private theorem internalExtra_neighbour_grade (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (i : Fin 5) {v : CoreVertex G r} (hv : v.val ∈ enlargedPart G r i) :
    (internalExtraGraph G r).degree v = (internalExtraNeighbors G r i v.val).card := by
  let inclusion : CoreVertex G r ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have heq : ((internalExtraGraph G r).neighborFinset v).map inclusion =
      internalExtraNeighbors G r i v.val := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hy
      have hh := ((internalExtraGraph G r).mem_neighborFinset v u).mp hu
      change G.Adj v.val u.val ∧ ¬PrescribedPair G r v.val u.val at hh
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hh.1, u.property⟩,
        fun h => hh.2 ((prescribedPair_iff_of_mem G r hD hmax i hv).mpr h)⟩
    · intro hy
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨ha, hR⟩ := Finset.mem_inter.mp hy₁
      let u : CoreVertex G r := ⟨y, hR⟩
      refine Finset.mem_map.mpr ⟨u, ?_, rfl⟩
      apply ((internalExtraGraph G r).mem_neighborFinset v u).mpr
      exact ⟨(G.mem_neighborFinset _ _).mp ha,
        fun hp => hy₂ ((prescribedPair_iff_of_mem G r hD hmax i hv).mp hp)⟩
  rw [← heq, Finset.card_map]
  rfl

/-- The unnormalized degree to exterior vertices charged to part i. -/
noncomputable def exteriorDegreeAtPart (i : Fin 5) : ℕ :=
  ∑ v ∈ enlargedPart G r i, (G.neighborFinset v \ enlargedRegionVertices G r).card

/-- The total internal extra degree charged to part i. -/
noncomputable def internalDegreeAtPart (i : Fin 5) : ℕ :=
  ∑ v ∈ enlargedPart G r i, (internalExtraNeighbors G r i v).card

theorem extraDegreeAtPart_eq (i : Fin 5) :
    extraDegreeAtPart G r i = exteriorDegreeAtPart G r i + internalDegreeAtPart G r i := by
  simp only [extraDegreeAtPart, exteriorDegreeAtPart, internalDegreeAtPart, ←
    Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  let A := G.neighborFinset v \ prescribedParts (enlargedPart G r) i
  let R := enlargedRegionVertices G r
  have hcard :
      (A \ (A ∩ R)).card + (A ∩ R).card = A.card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  rw [Finset.sdiff_inter_self_left] at hcard
  have h₁ : A \ R = G.neighborFinset v \ R := by
    ext u
    simp only [A, Finset.mem_sdiff, and_assoc]
    exact and_congr_right fun _ => ⟨And.right, fun h => ⟨fun hp => h (side_subset_core G r i hp),
      h⟩⟩
  have h₂ : A ∩ R = internalExtraNeighbors G r i v := by
    ext u
    simp only [A, R, internalExtraNeighbors, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [h₁, h₂] at hcard
  exact hcard.symm

private theorem sum_core_part_degree (hD : 0 < D) (hmax : G.maxDegree ≤ D) (i : Fin 5) :
    (∑ v : CoreVertex G r with v.val ∈ enlargedPart G r i, (internalExtraGraph G r).degree v) =
      internalDegreeAtPart G r i := by
  let emb : (enlargedPart G r i) ↪ CoreVertex G r :=
    ⟨fun v => ⟨v.val, part_subset_core G r i v.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun v : CoreVertex G r => v.val) h)⟩
  have hmap : (enlargedPart G r i).attach.map emb =
      Finset.univ.filter (fun v : CoreVertex G r => v.val ∈ enlargedPart G r i) := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩
    · intro hv
      exact Finset.mem_map.mpr ⟨⟨v.val, (Finset.mem_filter.mp hv).2⟩, Finset.mem_attach _ _, rfl⟩
  rw [← hmap, Finset.sum_map, internalDegreeAtPart]
  calc
    _ = ∑ v ∈ (enlargedPart G r i).attach, (internalExtraNeighbors G r i v.val).card :=
      Finset.sum_congr rfl fun v _ =>
        internalExtra_neighbour_grade G r hD hmax i (v := emb v) v.property
    _ = _ := Finset.sum_attach (enlargedPart G r i) (fun v => (internalExtraNeighbors G r i v).card)

theorem internalDegree_sum (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    (∑ i, internalDegreeAtPart G r i) = 2 * internalExtraCount G r := by
  have hsum := (internalExtraGraph G r).sum_degrees_eq_twice_card_edges
  rw [internalExtraCount, ← (internalExtraGraph G r).edgeFinset_card]
  rw [← hsum]
  simp_rw [← sum_core_part_degree G r hD hmax, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp v.property
  have hu (j : Fin 5) : v.val ∈ enlargedPart G r j ↔ j = i := by
    constructor
    · intro hj
      by_contra he
      exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax he) hj hi
    · rintro rfl
      exact hi
  simp [hu, Finset.sum_ite_eq']

private theorem exteriorPart_card_sum (hD : 0 < D) (hmax : G.maxDegree ≤ D) (x : V) :
    (∑ i : Fin 5, (G.neighborFinset x ∩ enlargedPart G r i).card) =
      (G.neighborFinset x ∩ enlargedRegionVertices G r).card := by
  have hdis : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
      (fun i => G.neighborFinset x ∩ enlargedPart G r i) := by
    intro i _ j _ hij
    exact (enlargedPart_disjoint G r hD hmax hij).mono
      Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdis]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
    enlargedRegionVertices]
  exact ⟨fun ⟨i, hN, hR⟩ => ⟨hN, i, hR⟩, fun ⟨hN, i, hR⟩ => ⟨i, hN, hR⟩⟩

/-- Total deficit weighted by part sizes. -/
noncomputable def weightedDeficit : ℝ :=
  ∑ i, enlargedSize G r i * partDeficit (enlargedSize G r) D i

/-- The draft's unnormalised charge, counting both ends of an extra interior edge. -/
noncomputable def coreCharge : ℝ :=
  2 * (internalExtraCount G r : ℝ) +
    ∑ x ∈ Finset.univ \ enlargedRegionVertices G r,
      ((G.neighborFinset x ∩ enlargedRegionVertices G r).card : ℝ)

theorem core_budget (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    coreCharge G r ≤ weightedDeficit G r + 2 * missingPrescribed G (enlargedPart G r) := by
  let E := Finset.univ \ enlargedRegionVertices G r
  have hExt : (∑ i, exteriorDegreeAtPart G r i) =
      ∑ x ∈ E, (G.neighborFinset x ∩ enlargedRegionVertices G r).card := by
    have h (i : Fin 5) : exteriorDegreeAtPart G r i =
        ∑ x ∈ E, (G.neighborFinset x ∩ enlargedPart G r i).card := by
      have hc := count_adjacent_between G (enlargedPart G r i) E
      have hn (v : V) : G.neighborFinset v ∩ E =
          G.neighborFinset v \ enlargedRegionVertices G r := by ext z; simp [E]
      simp_rw [hn] at hc
      exact hc
    simp_rw [h]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => exteriorPart_card_sum G r hD hmax x
  have hi := internalDegree_sum G r hD hmax
  have hm : (∑ i, missingAtPart G r i) = 2 * missingPrescribed G (enlargedPart G r) :=
    (missingPrescribed_double G (enlargedPart G r) (enlargedPart_disjoint G r hD hmax)).symm
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => extraDegree_part_le G r hD hmax i)
  simp only [← Nat.cast_sum, Finset.sum_add_distrib, extraDegreeAtPart_eq, hm, hExt, hi] at h
  rw [add_comm] at h
  unfold coreCharge weightedDeficit
  push_cast at h
  exact h

theorem weightedDeficit_upper (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    weightedDeficit G r ≤ (501 / 1000 : ℝ) * D * positiveDeficit G r := by
  unfold weightedDeficit positiveDeficit
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := enlargedPart_card_upper G r hD hmax i
  have hu : enlargedSize G r i ≤ (501 / 1000 : ℝ) * D := by
    unfold enlargedSize
    norm_num at h ⊢
    linarith only [h, Nat.cast_nonneg D (α := ℝ)]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (enlargedSize_pos G r hD i).le).trans
    (mul_le_mul_of_nonneg_right hu (le_max_left _ _))

end EN.Extension
end

/- EN.Extension.MissingRequests -/
section
/- Indexing the five pairing requests at each missing prescribed pair. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- Each missing pair is indexed by its starting part and its ordered endpoints. -/
abbrev MissingRequest :=
  ((i : Fin 5) × ↥(missingBetween G (enlargedPart G r i) (enlargedPart G r (i + 1)))) × Fin 5

namespace MissingRequest

variable {G r}

/-- The first enlarged part incident with the missing pair. -/
abbrev part (j : MissingRequest G r) : Fin 5 := j.1.1

/-- The endpoint of the missing pair in its first part. -/
abbrev first (j : MissingRequest G r) : V := j.1.2.val.1

/-- The endpoint of the missing pair in the next part. -/
abbrev last (j : MissingRequest G r) : V := j.1.2.val.2

theorem first_mem (j : MissingRequest G r) : j.first ∈ enlargedPart G r j.part :=
  (Finset.mem_product.mp (Finset.mem_filter.mp j.1.2.property).1).1

theorem last_mem (j : MissingRequest G r) : j.last ∈ enlargedPart G r (j.part + 1) :=
  (Finset.mem_product.mp (Finset.mem_filter.mp j.1.2.property).1).2

theorem nonadjacent (j : MissingRequest G r) : ¬G.Adj j.first j.last :=
  (Finset.mem_filter.mp j.1.2.property).2

end MissingRequest

/-- There are five requests for each missing prescribed pair. -/
theorem missingRequest_card :
    Fintype.card (MissingRequest G r) =
      5 * missingPrescribed G (enlargedPart G r) := by
  simp [MissingRequest, missingPrescribed, mul_comm]

omit [Fintype V] [DecidableEq V] in
private theorem missing_between_members (A B : Finset V) (p : V × V) :
    p ∈ missingBetween G A B ↔ (p.1 ∈ A ∧ p.2 ∈ B) ∧ ¬G.Adj p.1 p.2 := by
  simp only [missingBetween, Finset.mem_filter, Finset.mem_product]

/-- For a fixed first endpoint and part, the requests inject into the missing
neighbours in the next part times the five repetitions. -/
theorem missingRequest_firstEndpoint_card_le (i : Fin 5) (x : V) :
    (Finset.univ.filter fun p : MissingRequest G r => p.1.1 = i ∧ p.1.2.val.1 = x).card ≤
      5 * (enlargedPart G r (i + 1) \ G.neighborFinset x).card := by
  let S := Finset.univ.filter fun p : MissingRequest G r => p.1.1 = i ∧ p.1.2.val.1 = x
  let B := enlargedPart G r (i + 1) \ G.neighborFinset x
  let T := B ×ˢ (Finset.univ : Finset (Fin 5))
  let toPair (p : MissingRequest G r) : V × Fin 5 := (p.1.2.val.2, p.2)
  have hf : Set.MapsTo toPair (S : Set (MissingRequest G r)) T := by
    intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    have hm := (missing_between_members G _ _ _).mp p.1.2.property
    change toPair p ∈ T
    refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
    · simpa [toPair, hh.1] using hm.1.2
    · intro hg
      exact hm.2 (hh.2.symm ▸ (G.mem_neighborFinset _ _).mp hg)
  have hinj : Set.InjOn toPair (S : Set (MissingRequest G r)) := by
    rintro ⟨⟨j, a⟩, k⟩ ha ⟨⟨j', b⟩, k'⟩ hb heq
    have hA := (Finset.mem_filter.mp ha).2
    have hB := (Finset.mem_filter.mp hb).2
    dsimp at hA hB
    obtain rfl := hA.1
    obtain rfl := hB.1
    have h₂ : a.val.2 = b.val.2 := congrArg Prod.fst heq
    have h₁ : a.val.1 = b.val.1 := hA.2.trans hB.2.symm
    have hab : a = b := Subtype.ext (Prod.ext h₁ h₂)
    have hk : k = k' := congrArg Prod.snd heq
    subst b k'
    rfl
  have hcard := Finset.card_le_card_of_injOn toPair hf hinj
  simpa [S, T, B, Finset.card_product, mul_comm] using hcard

/-- For a fixed last endpoint and part, count the requests from the previous part. -/
theorem missingRequest_lastEndpoint_card_le (i : Fin 5) (y : V) :
    (Finset.univ.filter fun p : MissingRequest G r => p.1.1 = i ∧ p.1.2.val.2 = y).card ≤
      5 * (enlargedPart G r i \ G.neighborFinset y).card := by
  let S := Finset.univ.filter fun p : MissingRequest G r => p.1.1 = i ∧ p.1.2.val.2 = y
  let A := enlargedPart G r i \ G.neighborFinset y
  let T := A ×ˢ (Finset.univ : Finset (Fin 5))
  let toPair (p : MissingRequest G r) : V × Fin 5 := (p.1.2.val.1, p.2)
  have hf : Set.MapsTo toPair (S : Set (MissingRequest G r)) T := by
    intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    have hm := (missing_between_members G _ _ _).mp p.1.2.property
    change toPair p ∈ T
    refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
    · simpa [toPair, hh.1] using hm.1.1
    · intro hg
      exact hm.2 (hh.2.symm ▸ ((G.mem_neighborFinset _ _).mp hg).symm)
  have hinj : Set.InjOn toPair (S : Set (MissingRequest G r)) := by
    rintro ⟨⟨j, a⟩, k⟩ ha ⟨⟨j', b⟩, k'⟩ hb heq
    have hA := (Finset.mem_filter.mp ha).2
    have hB := (Finset.mem_filter.mp hb).2
    dsimp at hA hB
    obtain rfl := hA.1
    obtain rfl := hB.1
    have h₁ : a.val.1 = b.val.1 := congrArg (fun p : V × Fin 5 => p.1) heq
    have h₂ : a.val.2 = b.val.2 := hA.2.trans hB.2.symm
    have hab : a = b := Subtype.ext (Prod.ext h₁ h₂)
    have hk : k = k' := congrArg Prod.snd heq
    subst b k'
    rfl
  have hcard := Finset.card_le_card_of_injOn toPair hf hinj
  simpa [S, T, A, Finset.card_product, mul_comm] using hcard

end EN.Extension
end

/- EN.Extension.PrescribedFamily -/
section
/- The size of a family of prescribed pairs and the absent-pair bound used in Hall's condition. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All unordered pairs between two indicated vertex sets. -/
def unorderedPairs (A B : Finset V) : Finset (Sym2 V) :=
  (A ×ˢ B).image fun p => s(p.1, p.2)

/-- All pairs between consecutive original parts, whether present or missing. -/
def prescribedFamily {D : ℕ} (r : NearlySaturatedRegion G D) : Finset (Sym2 V) :=
  Finset.univ.biUnion fun i => unorderedPairs (r.part i) (r.part (i + 1))

omit [Fintype V] in
private theorem unorderedPairs_card (A B : Finset V) (hdisj : Disjoint A B) :
    (unorderedPairs A B).card = A.card * B.card := by
  rw [unorderedPairs, Finset.card_image_of_injOn, Finset.card_product]
  intro x hx y hy h
  rcases Sym2.eq_iff.mp h with h₁ | h₂
  · exact Prod.ext h₁.1 h₁.2
  · have hx' := Finset.mem_product.mp hx
    have hy' := Finset.mem_product.mp hy
    exact (Finset.disjoint_left.mp hdisj hx'.1 (h₂.1.symm ▸ hy'.2)).elim

/-- The upper bound on the number of pairs between consecutive original parts. -/
theorem prescribedFamily_card_le {D : ℕ} (r : NearlySaturatedRegion G D) (hD : 0 < D)
    (hmax : G.maxDegree ≤ D) :
    (prescribedFamily G r).card ≤ (5 / 4 : ℝ) * (D : ℝ) ^ 2 + (6 / 100 : ℝ) * u₀ D * D := by
  let p := (1 / 2 + 11 / (10 : ℝ) ^ 9) * (D : ℝ)
  have hnon : 0 ≤ p := by unfold p; positivity
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hne : ∀ i : Fin 5, i ≠ i + 1 := by decide
  calc
    _ ≤ ∑ i : Fin 5, ((unorderedPairs (r.part i) (r.part (i + 1))).card : ℝ) := by
      unfold prescribedFamily
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ)
        (t := fun i => unorderedPairs (r.part i) (r.part (i + 1))))
    _ ≤ ∑ _i : Fin 5, p * p := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [unorderedPairs_card _ _ (r.disjoint (hne i)), Nat.cast_mul]
      exact mul_le_mul (part_card_upper G r hD hmax i) (part_card_upper G r hD hmax (i + 1))
        (Nat.cast_nonneg _) hnon
    _ ≤ _ := by
      unfold p u₀
      norm_num
      nlinarith only [sq_nonneg (D : ℝ)]

/-- If every pair of a large family meets J, then J covers at least 1.49D vertices. -/
theorem prescribedFamily_cover_lower {D : ℕ} (r : NearlySaturatedRegion G D) (hD : 0 < D)
    (S : Finset (Sym2 V)) (hS : S ⊆ prescribedFamily G r)
    (hlarge : ((prescribedFamily G r).card : ℝ) - S.card ≤ (1 / 2 : ℝ) * u₀ D * D)
    (J : Finset V) (hcover : ∀ p ∈ S, (p.toFinset ∩ J).Nonempty) :
    (149 / 100 : ℝ) * D < (J.card : ℝ) := by
  apply largeFamily_cover_lower G r hD J
  intro i
  let A := r.part i \ J
  let B := r.part (i + 1) \ J
  have hne : ∀ j : Fin 5, j ≠ j + 1 := by decide
  have hdisj : Disjoint A B := (r.disjoint (hne i)).mono Finset.sdiff_subset Finset.sdiff_subset
  have hsub : unorderedPairs A B ⊆ prescribedFamily G r \ S := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hq
    have ha := Finset.mem_sdiff.mp hA
    have hb := Finset.mem_sdiff.mp hB
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨q, Finset.mem_product.mpr ⟨ha.1, hb.1⟩, rfl⟩⟩
    · intro hS'
      obtain ⟨v, hv⟩ := hcover _ hS'
      obtain ⟨hmem, hvJ⟩ := Finset.mem_inter.mp hv
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hmem) with h | h
      · exact ha.2 (h ▸ hvJ)
      · exact hb.2 (h ▸ hvJ)
  have hnat := Finset.card_le_card hsub
  rw [unorderedPairs_card A B hdisj] at hnat
  have hs := Finset.card_sdiff_add_card_eq_card hS
  have hnat' : (A.card : ℝ) * B.card ≤ (prescribedFamily G r \ S).card := by
    exact_mod_cast hnat
  have hs' : ((prescribedFamily G r \ S).card : ℝ) + S.card =
      (prescribedFamily G r).card := by exact_mod_cast hs
  exact hnat'.trans (by linarith only [hs', hlarge])

/-- For a large family in Hall's condition, fewer than 0.5u₀D of the original
prescribed pairs are absent. -/
theorem largeFamily_absent_lt {D : ℕ} (r : NearlySaturatedRegion G D) (hD : 10 ^ 12 ≤ D)
    (hmax : G.maxDegree ≤ D) (S : Finset (Sym2 V)) (used : ℕ)
    (hused : (used : ℝ) ≤ (3 / 10 : ℝ) * u₀ D * D)
    (hlarge : (paletteSize D : ℝ) - used - 2 * s₀ D * D < S.card) :
    ((prescribedFamily G r).card : ℝ) - S.card < (1 / 2 : ℝ) * u₀ D * D := by
  have hD' : (10 : ℝ) ^ 12 ≤ D := by exact_mod_cast hD
  have hd : (0 : ℝ) < D := by positivity
  have hp := prescribedFamily_card_le G r (by omega) hmax
  have hk := paletteSize_lower D
  have hmul : (10 : ℝ) ^ 12 * D ≤ (D : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hD' hd.le
  norm_num [s₀, u₀] at hused hlarge hp ⊢
  nlinarith only [hused, hlarge, hp, hk, hmul, hd]

/-- A large family of original prescribed singletons contains an edge
between each two consecutive original parts. -/
theorem largeFamily_mem_each_side {D : ℕ} (r : NearlySaturatedRegion G D)
    (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) (S : Finset (Edge G))
    (hS : ∀ e ∈ S, e.val ∈ prescribedFamily G r) (used : ℕ)
    (hused : (used : ℝ) ≤ (3 / 10 : ℝ) * u₀ D * D)
    (hlarge : (paletteSize D : ℝ) - used - 2 * s₀ D * D < S.card) (i : Fin 5) :
    ∃ e ∈ S, ∃ x ∈ r.part i, ∃ y ∈ r.part (i + 1), e.val = s(x, y) := by
  classical
  let S' := S.image Subtype.val
  let F := unorderedPairs (r.part i) (r.part (i + 1))
  have hS' : S' ⊆ prescribedFamily G r := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact hS e he
  have hcard : S'.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hAbsent := largeFamily_absent_lt G r hD hmax S' used hused (by simpa only [hcard] using
    hlarge)
  by_contra hNo
  have hsub : F ⊆ prescribedFamily G r \ S' := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩, ?_⟩
    intro hp'
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hp'
    obtain ⟨⟨x, y⟩, hxy, hpEq⟩ := Finset.mem_image.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact hNo ⟨e, he, x, hx, y, hy, heq.trans hpEq.symm⟩
  have hne : ∀ j : Fin 5, j ≠ j + 1 := by decide
  have hc := Finset.card_le_card hsub
  change (unorderedPairs (r.part i) (r.part (i + 1))).card ≤ _ at hc
  rw [unorderedPairs_card _ _ (r.disjoint (hne i))] at hc
  have hc' : (((r.part i).card : ℝ) * (r.part (i + 1)).card) ≤
      (prescribedFamily G r \ S').card := by exact_mod_cast hc
  have hdiff : ((prescribedFamily G r \ S').card : ℝ) + S'.card = (prescribedFamily G r).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hS'
  have hprod := mul_le_mul (r.size_bound i) (r.size_bound (i + 1))
    (by positivity : 0 ≤ (1 / 2 - 1 / (10 : ℝ) ^ 8) * D) (Nat.cast_nonneg _)
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  norm_num [u₀] at hAbsent hprod
  nlinarith only [hprod, hAbsent, hdiff, hc', sq_pos_of_pos hd]

section Colours

variable {C : Type*} [DecidableEq C]

private theorem prescribedFamily_endpoints {D : ℕ} (r : NearlySaturatedRegion G D)
    {e : Edge G} (he : e.val ∈ prescribedFamily G r) :
    ∀ v ∈ e.val.toFinset, ∃ i : Fin 5, v ∈ r.part i := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hi
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  intro v hv
  have hv' := Sym2.mem_toFinset.mp hv
  rw [← heq] at hv'
  rcases Sym2.mem_iff.mp hv' with rfl | rfl
  · exact ⟨i, ha⟩
  · exact ⟨i + 1, hb⟩

private theorem original_and_exterior_disjoint {D : ℕ} (r : NearlySaturatedRegion G D) :
    Disjoint (regionVertices G r) (Finset.univ \ enlargedRegionVertices G r) := by
  rw [Finset.disjoint_left]
  intro x hx hxe
  exact (Finset.mem_sdiff.mp hxe).2 (regionVertices_subset_enlarged G r hx)

/-- A singleton joining consecutive original parts forbids at most 2s₀D colours. -/
theorem prescribedSingleton_forbidden_le {D : ℕ} (r : NearlySaturatedRegion G D)
    (hmax : G.maxDegree ≤ D) (colour : Edge G → C)
    {e : Edge G} (he : e.val ∈ prescribedFamily G r) :
    ((forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) colour {e}).card : ℝ) ≤
      2 * s₀ D * D := by
  let P := regionVertices G r
  let E := Finset.univ \ enlargedRegionVertices G r
  have hsub : e.val.toFinset ⊆ P := by
    intro v hv
    obtain ⟨i, hi⟩ := prescribedFamily_endpoints G r he v hv
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have h := forbiddenPalette_card_le_of_inside G P E (original_and_exterior_disjoint G r)
    colour {e} (fun f hf => (Finset.mem_singleton.mp hf).symm ▸ hsub) D hmax
  rw [Finset.sum_singleton] at h
  calc
    _ ≤ ∑ v ∈ e.val.toFinset, ((G.neighborFinset v ∩ E).card : ℝ) * D := by exact_mod_cast h
    _ ≤ ∑ _v ∈ e.val.toFinset, s₀ D * D := by
      refine Finset.sum_le_sum fun v hv => ?_
      obtain ⟨i, hi⟩ := prescribedFamily_endpoints G r he v hv
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hinc : G.neighborFinset v ∩ E ⊆ G.neighborFinset v \ prescribedParts r.part i := by
        intro w hw
        obtain ⟨hN, hE⟩ := Finset.mem_inter.mp hw
        refine Finset.mem_sdiff.mpr ⟨hN, fun hside => (Finset.mem_sdiff.mp hE).2 ?_⟩
        apply regionVertices_subset_enlarged G r
        rcases Finset.mem_union.mp hside with hL | hR
        · exact Finset.mem_biUnion.mpr ⟨i - 1, Finset.mem_univ _, hL⟩
        · exact Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_univ _, hR⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hinc)).trans
        (outside_prescribed_degree_le G r hmax i hi)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul,
        Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)]
      norm_num [mul_assoc]

/-- A large family of original singleton classes obeys the exterior bound
on common forbidden colours, as in Section 7.3. -/
theorem largeFamily_commonForbidden_le {D : ℕ} (r : NearlySaturatedRegion G D)
    (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) (S : Finset (Edge G))
    (hS : ∀ e ∈ S, e.val ∈ prescribedFamily G r) (used : ℕ)
    (hused : (used : ℝ) ≤ (3 / 10 : ℝ) * u₀ D * D)
    (hlarge : (paletteSize D : ℝ) - used - 2 * s₀ D * D < S.card)
    (unused : Finset C) (colour : Edge G → C) :
    let E := Finset.univ \ enlargedRegionVertices G r
    let forbidden (e : Edge G) := forbiddenPalette G E colour {e}
    ((commonForbidden unused forbidden S).card : ℝ) ≤
      ∑ x ∈ E, ((G.neighborFinset x ∩ enlargedRegionVertices G r).card : ℝ) *
        ((D : ℝ) - (G.neighborFinset x ∩ enlargedRegionVertices G r).card) /
        ((149 / 100 : ℝ) * D) := by
  classical
  dsimp only
  let E := Finset.univ \ enlargedRegionVertices G r
  let P := regionVertices G r
  let S' := S.image Subtype.val
  have hcard : S'.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hsub : S' ⊆ prescribedFamily G r := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact hS e he
  have hd : 0 < D := by omega
  have hp := largeFamily_absent_lt G r hD hmax S' used hused (by simpa only [hcard] using hlarge)
  have hPE : Disjoint P E := original_and_exterior_disjoint G r
  apply commonForbidden_card_le G P (enlargedRegionVertices G r) E
    (regionVertices_subset_enlarged G r) (exteriorColoursAt G E colour) _ D hd
    (fun x _ => exteriorColoursAt_budget G _ colour D hmax x)
  intro c hc
  apply (prescribedFamily_cover_lower G r hd S' hsub hp.le _ ?_).le
  intro p hp'
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp'
  have hF := (mem_commonForbidden.mp hc).2 e he
  obtain ⟨f, hf, hcf⟩ := Finset.mem_image.mp hF
  obtain ⟨hE, g, hg, hconf⟩ := (Finset.mem_filter.mp hf).2
  have hge : g = e := Finset.mem_singleton.mp hg
  subst g
  have heP : e.val.toFinset ⊆ P := by
    intro v hv
    obtain ⟨i, hi⟩ := prescribedFamily_endpoints G r (hS e he) v hv
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  obtain ⟨v, hv, hvC⟩ := conflict_has_covered_endpoint G P E hPE colour heP hE hconf
  exact ⟨v, Finset.mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hv, hcf ▸ hvC⟩⟩

end Colours

end EN.Extension
end

/- EN.Extension.GeneralArithmetic -/
section
/- Numerical inequalities for the general colouring-extension case in Section 7.3. -/

namespace EN.Extension

/-- Equation (sigma) in Section 7. The argument is the square (f − 0.8D)². -/
theorem singleton_quadratic (D f σ : ℝ) (hD : 0 < D)
    (hσ : σ = 0 ∨ σ ≤ f - (494 / 1000 : ℝ) * D) :
    σ ≤ f ^ 2 / ((8 / 5 : ℝ) * D) := by
  rcases hσ with h | h
  · rw [h]; positivity
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right h hD.le, sq_nonneg (f - 4 * D / 5), sq_nonneg D]

/-- The two quadratic charges cancel at each exterior vertex. -/
theorem boundary_cover_budget (D f σ : ℝ) (hD : 0 < D) (hf : 0 ≤ f) (hfd : f ≤ D)
    (hσ : σ = 0 ∨ σ ≤ f - (494 / 1000 : ℝ) * D) :
    σ + f * (D - f) / ((149 / 100 : ℝ) * D) ≤ (675 / 1000 : ℝ) * f ∧
      σ ≤ (5 / 8 : ℝ) * f := by
  have hs := singleton_quadratic D f σ hD hσ
  constructor
  · have h' : σ ≤ f ^ 2 / ((149 / 100 : ℝ) * D) :=
      hs.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hD]))
    refine (add_le_add_left h' _).trans ?_
    rw [← add_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg hf hD.le]
  · refine hs.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_left hfd hf]

/-- The nonnegative-deficit bound suffices in the general odd case, when
there is a missing pair or the total deficit is at least five. -/
theorem palette_le_of_general_case (D : ℕ) (T m Q b : ℝ)
    (hD : 10 ^ 12 ≤ D) (hm : 0 ≤ m) (hb : 0 ≤ b) (hT : 1 ≤ T)
    (hcase : 5 ≤ T ∨ (1 ≤ m ∧ (36 / 100 : ℝ) * D - 1 ≤ b))
    (hQ : Q ≤ (5 / 4 : ℝ) * (D : ℝ) ^ 2 - (16 / 100 : ℝ) * D * T - m - b) :
    Q ≤ (paletteSize D : ℝ) := by
  have hD' : (10 : ℝ) ^ 12 ≤ D := by exact_mod_cast hD
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  apply le_trans _ (paletteSize_lower D)
  rcases hcase with hcase | ⟨hm', hb'⟩
  · have hh := mul_le_mul_of_nonneg_left hcase (by positivity : 0 ≤ (16 / 100 : ℝ) * D)
    linarith only [hQ, hh, hd, hm, hb]
  · have hh := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ (16 / 100 : ℝ) * D)
    linarith only [hQ, hh, hD', hm', hb']

end EN.Extension
end

/- EN.Extension.PairCapacity -/
section
/- Counting vertices at full pairing capacity in Sections 7.3 and 7.4. -/

namespace EN.Extension

open scoped BigOperators

section Counts

variable {V K : Type*} [DecidableEq V]

/-- Every processed request charges one use to each of its two chosen endpoints. -/
def pairEndpointUses (done : Finset K) (left right : K → V) (v : V) : ℕ :=
  (done.filter fun i => left i = v).card + (done.filter fun i => right i = v).card

/-- In any finite set containing the used endpoints, each full vertex accounts for
at least `cap` of the two charges per request. -/
theorem fullPairEndpoints_mul_le_of_image_subset (done : Finset K) (left right : K → V)
    (vertices : Finset V) (hl : done.image left ⊆ vertices) (hr : done.image right ⊆ vertices)
    (cap : ℕ) :
    (vertices.filter fun v => cap ≤ pairEndpointUses done left right v).card * cap ≤
      2 * done.card := by
  let full := vertices.filter fun v => cap ≤ pairEndpointUses done left right v
  have total (f : K → V) (hf : done.image f ⊆ vertices) :
      ∑ v ∈ vertices, (done.filter fun i => f i = v).card = done.card :=
    (Finset.card_eq_sum_card_fiberwise (fun i hi => hf (Finset.mem_image_of_mem f hi))).symm
  calc
    full.card * cap = ∑ _v ∈ full, cap := by simp
    _ ≤ ∑ v ∈ full, pairEndpointUses done left right v :=
      Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ vertices, pairEndpointUses done left right v :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 2 * done.card := by
      simp only [pairEndpointUses, Finset.sum_add_distrib, total left hl, total right hr, two_mul]

/-- A full vertex has at least cap charges from the earlier requests. -/
theorem fullPairEndpoints_mul_le [Fintype V] (done : Finset K) (left right : K → V) (cap : ℕ) :
    (Finset.univ.filter fun v => cap ≤ pairEndpointUses done left right v).card * cap ≤
      2 * done.card :=
  fullPairEndpoints_mul_le_of_image_subset done left right Finset.univ
    (Finset.subset_univ _) (Finset.subset_univ _) cap

end Counts

section Insert

variable {V K : Type*} [DecidableEq V] [DecidableEq K]

/-- The usage cap is preserved when the new request uses two distinct endpoints
that are both below their cap. -/
theorem pairEndpointUses_insert_le (done : Finset K) {i : K} (hi : i ∉ done)
    (left right : K → V) (cap : ℕ)
    (hcap : ∀ v, pairEndpointUses done left right v ≤ cap)
    (hne : left i ≠ right i) (hl : pairEndpointUses done left right (left i) < cap)
    (hr : pairEndpointUses done left right (right i) < cap) (v : V) :
    pairEndpointUses (insert i done) left right v ≤ cap := by
  have h (f : K → V) :
      ((insert i done).filter fun j => f j = v).card =
        (done.filter fun j => f j = v).card + if f i = v then 1 else 0 := by
    rw [Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.mp h).1)]
    · rw [Nat.add_zero]
  have hOld := hcap v
  unfold pairEndpointUses at hOld hl hr ⊢
  rw [h left, h right]
  by_cases hL : left i = v <;> by_cases hR : right i = v
  · exact (hne (hL.trans hR.symm)).elim
  · rw [ite_eq_left hL, ite_eq_right hR]
    rw [hL] at hl
    omega
  · rw [ite_eq_right hL, ite_eq_left hR]
    rw [hR] at hr
    omega
  · simpa only [ite_eq_right hL, ite_eq_right hR, Nat.add_zero] using hOld

/-- Assign the two endpoints at a new request while preserving the old cap. -/
theorem pairEndpointUses_update_insert_le (done : Finset K) {i : K} (hi : i ∉ done)
    (left right : K → V) (cap : ℕ) {a b : V}
    (hcap : ∀ v, pairEndpointUses done left right v ≤ cap) (hne : a ≠ b)
    (hl : pairEndpointUses done left right a < cap)
    (hr : pairEndpointUses done left right b < cap) (v : V) :
    pairEndpointUses (insert i done) (Function.update left i a) (Function.update right i b) v ≤ cap
      := by
  have hAgree (f : K → V) (u w : V) :
      (done.filter fun j => Function.update f i u j = w) = done.filter (fun j => f j = w) := by
    apply Finset.filter_congr
    intro j hj
    simp only [Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]
  have hOld (w : V) : pairEndpointUses done (Function.update left i a) (Function.update right i b)
    w =
      pairEndpointUses done left right w := by
    unfold pairEndpointUses
    rw [hAgree, hAgree]
  apply pairEndpointUses_insert_le done hi _ _ _ (fun w => (hOld w).trans_le (hcap w))
  · simpa only [Function.update_self] using hne
  · rw [Function.update_self, hOld]
    exact hl
  · rw [Function.update_self, hOld]
    exact hr

end Insert

private theorem cast_div_le_of_large (D n : ℕ) (hn : 0 < n)
    (hD : n * (n + 1) ≤ D) :
    (D : ℝ) / (n + 1) ≤ ((D / n : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := Nat.mod_lt D hn
  have hdecomp := Nat.mod_add_div D n
  have hm' : ((D % n : ℕ) : ℝ) < n := by exact_mod_cast hm
  have hdecomp' : ((D % n : ℕ) : ℝ) + (n : ℝ) * ((D / n : ℕ) : ℝ) = D := by
    exact_mod_cast hdecomp
  have hD' : (n : ℝ) * (n + 1) ≤ D := by exact_mod_cast hD
  have hfloor : (D : ℝ) / n - 1 ≤ ((D / n : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [hm', hdecomp']
  have hcompare : (D : ℝ) / ((n : ℝ) + 1) ≤ (D : ℝ) / n - 1 := by
    rw [le_sub_iff_add_le]
    apply (le_div_iff₀ hpos).mpr
    have hp : (0 : ℝ) < n + 1 := by positivity
    have h1 : (n : ℝ) ≤ (D : ℝ) / (n + 1) := (le_div_iff₀ hp).mpr hD'
    have h2 : ((D : ℝ) / (n + 1)) * ((n : ℝ) + 1) = D := div_mul_cancel₀ _ hp.ne'
    nlinarith only [h1, h2]
  exact hcompare.trans hfloor

/-- In the missing-pair phase, fewer than 0.00016D vertices reach capacity. -/
theorem missingPair_fullEndpoints_lt {V K : Type*} [Fintype V] [DecidableEq V]
    (D : ℕ) (hD : 10 ^ 12 ≤ D) (done : Finset K) (left right : K → V)
    (hn : (done.card : ℝ) ≤ (12 / 1000 : ℝ) * u₀ D * D) :
    ((Finset.univ.filter fun v => D / 6000 ≤ pairEndpointUses done left right v).card : ℝ) <
      (16 / 100000 : ℝ) * D := by
  let F := Finset.univ.filter fun v => D / 6000 ≤ pairEndpointUses done left right v
  have hbudget : (F.card : ℝ) * ((D / 6000 : ℕ) : ℝ) ≤ 2 * done.card := by
    exact_mod_cast fullPairEndpoints_mul_le done left right (D / 6000)
  have hcap := cast_div_le_of_large D 6000 (by decide) (by omega)
  have hb := (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg F.card)).trans hbudget
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  change (F.card : ℝ) < _
  apply lt_of_mul_lt_mul_right _ hd.le
  norm_num [u₀] at hn hb ⊢
  nlinarith only [hn, hb, sq_pos_of_pos hd]

/-- The missing-pair bound supplies the capacity count throughout the
five-requests-per-pair phase. -/
theorem missingRequest_fullEndpoints_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (r : Stability.NearlySaturatedRegion G D)
    (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) (done : Finset (MissingRequest G r))
    (left right : MissingRequest G r → V) :
    ((Finset.univ.filter fun v => D / 6000 ≤ pairEndpointUses done left right v).card : ℝ) <
      (16 / 100000 : ℝ) * D := by
  apply missingPair_fullEndpoints_lt D hD done left right
  have hcard := Finset.card_le_univ done
  rw [missingRequest_card G r] at hcard
  have hc : (done.card : ℝ) ≤ 5 * (missingPrescribed G (enlargedPart G r) : ℝ) := by
    exact_mod_cast hcard
  have hm := missing_enlarged_lt G r (by omega) hmax
  have hu : 0 ≤ u₀ D * D := by unfold u₀; positivity
  linarith only [hc, hm, hu]

/-- In the boundary phase, fewer than 0.00016D vertices reach the reuse capacity. -/
theorem boundaryPair_fullEndpoints_lt {V K : Type*} [Fintype V] [DecidableEq V]
    (D : ℕ) (hD : 10 ^ 12 ≤ D) (done : Finset K) (left right : K → V)
    (hn : (done.card : ℝ) ≤ (55 / 1000 : ℝ) * u₀ D * D) :
    ((Finset.univ.filter fun v => D / 1250 ≤ pairEndpointUses done left right v).card : ℝ) <
      (16 / 100000 : ℝ) * D := by
  let F := Finset.univ.filter fun v => D / 1250 ≤ pairEndpointUses done left right v
  have hbudget : (F.card : ℝ) * ((D / 1250 : ℕ) : ℝ) ≤ 2 * done.card := by
    exact_mod_cast fullPairEndpoints_mul_le done left right (D / 1250)
  have hcap := cast_div_le_of_large D 1250 (by decide) (by omega)
  have hb := (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg F.card)).trans hbudget
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  change (F.card : ℝ) < _
  apply lt_of_mul_lt_mul_right _ hd.le
  norm_num [u₀] at hn hb ⊢
  nlinarith only [hn, hb, sq_pos_of_pos hd]

end EN.Extension
end
end
