/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.Packing
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures

/-!
# The charge-two defect gap and stress at small charge

For a four-polytope `X` write `v, u, z, e, g` for `vertexSurplus`, `charge`, `flagDefect`,
`facetSurplus`, `toricG2`, and `α_w`, `β_w`, `δ_K` for `degreeExcess`, `facetExcess`,
`edgeDefect`. All arithmetic is in `ℤ`.
* `flagDefect_le_three_or_of_charge_eq_two`: at `u = 2`, either `z ≤ 3`,
  or `z = 6` with exactly four nonsimple vertices, all of label `(α, β) = (1, 2)`, pairwise joined
  by edges of defect `1`, and defect `0` on every other edge. The corner identity is summed over
  the neighbours `b` of `w` (`s_w = ∑_b δ_{wb} = 2 β_w - α_w`), with `0 ≤ δ_{wb} ≤ min(α_w, α_b)`
  and `∑_w α_w = 4`. With `h` nonsimple vertices, `s_w ≤ 4 - α_w` and `s_w ≤ (h - 1) α_w`; for
  `h ≤ 3` this gives `s_w ≤ 2` and `2 z = ∑_w s_w ≤ 6`. For `h = 4` every `α_w = 1`, `β_w ∈ {1, 2}`
  (`five_vertex_counts` through `exists_vertexFigure_labels`), so `s_w ∈ {1, 3}`, and two vertices
  with `s_w = 3` force `s_w = 3` everywhere.
* The packing inequalities with denominators cleared: `two_mul_charge_add_le_packing`,
  `charge_add_two_mul_le_packing`, `two_mul_charge_add_le_packing_sq`, `three_mul_toricG2_le`,
  `toricG2_le_one_of_le_five_of_le_two`, `signature_of_toricG2_eq_one_of_facetSurplus_eq_one`.
  From the packing bound (`disjointFacetPairs_add_le_charge`,
  `disjointFacetPairs_add_le_flagDefect`)
  with `D ≥ 0` and `g = v - 3 e + z + u`.
* The stress bound at small charge: `toricG2_le_one_of_charge_le_two` and
  `signature_of_charge_eq_one_of_toricG2_pos`, by cases on `u ∈ {0, 1, 2}`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

variable {w : E}

/-! ### The corner identity over the neighbours -/

/-- The segment face of the edge `[w, b]` of `X`, as a face of rank `2` through `w`. -/
private noncomputable def edgeFaceAt (X : Set E) (w : E) (b : {b // IsEdge X w b}) :
    {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} :=
  ⟨⟨segment ℝ w b.val, (isEdge_iff_isFaceOf_segment.1 b.property).2⟩,
    (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 (isEdge_iff_isFaceOf_segment.1 b.property).1,
    left_mem_segment ℝ w b.val⟩

/-- The edges of `X` through a vertex `w` are the segments `[w, b]` to its neighbours `b`. -/
private theorem edgeFaceAt_bijective (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X) :
    Function.Bijective (edgeFaceAt X w) := by
  have := hX.finite_face
  refine Function.Injective.bijective_of_nat_card_le (fun b b' h ↦ ?_) ?_
  · have hseg : segment ℝ w b.val = segment ℝ w b'.val :=
      congrArg (fun K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} ↦ (K.val : Set E)) h
    have hmem : b.val ∈ extremePoints ℝ (segment ℝ w b'.val) := by
      rw [← hseg, extremePoints_segment]
      exact mem_insert_of_mem _ rfl
    rw [extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hmem
    exact Subtype.ext (hmem.resolve_left (isEdge_iff_isFaceOf_segment.1 b.property).1.symm)
  · rw [hX.natCard_edges_mem_eq_ncard_isEdge hw, ← Nat.card_coe_set_eq]
    rfl

/-- **The corner identity over the neighbours**: `2 β_w - α_w = ∑_b t(w, b)` over the vertices
`b` of `X`, where `t(w, b) = δ_{wb}` if `[w, b]` is an edge and `0` otherwise
(`two_mul_facetExcess_sub_degreeExcess`, with the edges at `w` indexed by their far endpoints). -/
private theorem two_mul_facetExcess_sub_degreeExcess_eq_sum (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X)
    [DecidablePred (IsEdge X w)] :
    2 * facetExcess X w - degreeExcess X w =
      ∑ b ∈ hX.extremePoints_finite.toFinset,
        if IsEdge X w b then edgeDefect X (segment ℝ w b) else 0 := by
  have hNfin : {b | IsEdge X w b}.Finite :=
    hX.extremePoints_finite.subset fun b hb ↦ IsEdge.mem_extremePoints_right hb
  have : Finite {b // IsEdge X w b} := hNfin.to_subtype
  have hset : {b | IsEdge X w b} =
      ↑(hX.extremePoints_finite.toFinset.filter (IsEdge X w)) := by
    ext b
    simp only [mem_ofPred_eq, Finset.coe_filter, Finite.mem_toFinset]
    exact ⟨fun h ↦ ⟨h.mem_extremePoints_right, h⟩, fun h ↦ h.2⟩
  rw [hX.two_mul_facetExcess_sub_degreeExcess h4 hw,
    ← finsum_comp_equiv (Equiv.ofBijective _ (edgeFaceAt_bijective hX hw)),
    ← Finset.sum_filter, ← finsum_mem_coe_finset, ← hset, ← finsum_set_coe_eq_finsum_mem]
  rfl

/-! ### The charge-two gap -/

/-- A four-polytope of charge `2` has `z ≤ 3`, or `z = 6` and then
exactly four vertices `S` are nonsimple, each with `(α_w, β_w) = (1, 2)`, any two of them span an
edge of defect `1`, and every edge with an endpoint outside `S` has defect `0`. -/
theorem flagDefect_le_three_or_of_charge_eq_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) :
    flagDefect X ≤ 3 ∨ (flagDefect X = 6 ∧ ∃ S : Finset E, S.card = 4 ∧
      (↑S ⊆ extremePoints ℝ X) ∧ (∀ w ∈ extremePoints ℝ X, w ∈ S ↔ degreeExcess X w ≠ 0) ∧
      (∀ w ∈ S, degreeExcess X w = 1 ∧ facetExcess X w = 2) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsEdge X a b ∧ edgeDefect X (segment ℝ a b) = 1) ∧
      ∀ a b, IsEdge X a b → (a ∉ S ∨ b ∉ S) → edgeDefect X (segment ℝ a b) = 0) := by
  classical
  set V := hX.extremePoints_finite.toFinset with hV
  have hmemV : ∀ {x}, x ∈ V ↔ x ∈ extremePoints ℝ X := hX.extremePoints_finite.mem_toFinset
  set α : E → ℤ := degreeExcess X with hα
  -- `t a b`: the defect of the edge `[a, b]`, or `0` if `[a, b]` is not an edge
  set t : E → E → ℤ := fun a b ↦ if IsEdge X a b then edgeDefect X (segment ℝ a b) else 0
    with ht
  set s : E → ℤ := fun a ↦ ∑ b ∈ V, t a b with hs
  set N := V.filter fun x ↦ α x ≠ 0 with hN
  have hNV : N ⊆ V := Finset.filter_subset _ _
  have hα0 : ∀ x ∈ V, 0 ≤ α x := fun x hx ↦ hX.degreeExcess_nonneg h4 (hmemV.1 hx)
  have hαN : ∀ x ∈ V, x ∉ N → α x = 0 := fun x hx hxN ↦ by
    by_contra h
    exact hxN (Finset.mem_filter.2 ⟨hx, h⟩)
  have hαsum : ∑ x ∈ V, α x = 4 := by
    rw [hα, hX.sum_degreeExcess h4, hu]
    norm_num
  have hcorner : ∀ x ∈ V, s x = 2 * facetExcess X x - α x := fun x hx ↦
    (hX.two_mul_facetExcess_sub_degreeExcess_eq_sum h4 (hmemV.1 hx)).symm
  have hz : 2 * flagDefect X = ∑ x ∈ V, s x := by
    rw [Finset.sum_congr rfl hcorner, Finset.sum_sub_distrib, ← Finset.mul_sum, hα,
      hX.sum_facetExcess h4, hX.sum_degreeExcess h4]
    ring
  -- the bounds `0 ≤ t a b ≤ min (α a, α b)`
  have hedge : ∀ {a b}, IsEdge X a b → a ∈ V ∧ b ∈ V :=
    fun h ↦ ⟨hmemV.2 h.symm.mem_extremePoints_right, hmemV.2 h.mem_extremePoints_right⟩
  have htb : ∀ a ∈ V, ∀ b ∈ V, 0 ≤ t a b ∧ t a b ≤ α a ∧ t a b ≤ α b := by
    intro a ha b hb
    simp only [ht]
    split_ifs with h
    · have h' := hX.edgeDefect_le_degreeExcess h4 h.mem_extremePoints_right h.symm
      rw [segment_symm] at h'
      exact ⟨hX.edgeDefect_nonneg h4 (hmemV.1 ha) h,
        hX.edgeDefect_le_degreeExcess h4 (hmemV.1 ha) h, h'⟩
    · exact ⟨le_rfl, hα0 a ha, hα0 b hb⟩
  have htself : ∀ a, t a a = 0 := fun a ↦
    ite_eq_right fun h ↦ (isEdge_iff_isFaceOf_segment.1 h).1 rfl
  have htsymm : ∀ a b, t a b = t b a := by
    intro a b
    simp only [ht]
    by_cases h : IsEdge X a b
    · rw [ite_eq_left h, ite_eq_left h.symm, segment_symm]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm]
  -- `t a b` vanishes unless `b ∈ N \ {a}`
  have htN : ∀ a ∈ V, ∀ b ∈ V, b ∉ N.erase a → t a b = 0 := by
    intro a ha b hb hbN
    by_cases hba : b = a
    · rw [hba, htself]
    · have := htb a ha b hb
      have := hαN b hb fun h ↦ hbN (Finset.mem_erase.2 ⟨hba, h⟩)
      omega
  have hsN : ∀ a ∈ V, s a = ∑ b ∈ N.erase a, t a b := fun a ha ↦
    (Finset.sum_subset ((Finset.erase_subset _ _).trans hNV) fun b hb hbN ↦
      htN a ha b hb hbN).symm
  have hs0 : ∀ a ∈ V, 0 ≤ s a := fun a ha ↦
    Finset.sum_nonneg fun b hb ↦ (htb a ha b hb).1
  -- `s a ≤ 4 - α a` and `s a ≤ |N \ {a}| α a`
  have hs1 : ∀ a ∈ V, s a ≤ 4 - α a := by
    intro a ha
    have h1 : s a ≤ ∑ b ∈ V.erase a, α b := by
      change ∑ b ∈ V, t a b ≤ _
      rw [← Finset.add_sum_erase V _ ha, htself, zero_add]
      exact Finset.sum_le_sum fun b hb ↦ (htb a ha b (Finset.mem_of_mem_erase hb)).2.2
    have h2 := Finset.add_sum_erase V α ha
    omega
  have hs2 : ∀ a ∈ V, s a ≤ ((N.erase a).card : ℤ) * α a := by
    intro a ha
    rw [hsN a ha, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun b hb ↦
      (htb a ha b (hNV (Finset.mem_of_mem_erase hb))).2.1
  have hNsum : ∑ x ∈ N, α x = 4 := by
    rw [← hαsum]
    exact Finset.sum_subset hNV fun x hx hxN ↦ hαN x hx hxN
  have hNcard : N.card ≤ 4 := by
    have : ∑ x ∈ N, (1 : ℤ) ≤ ∑ x ∈ N, α x := Finset.sum_le_sum fun x hx ↦ by
      have := (Finset.mem_filter.1 hx).2
      have := hα0 x (hNV hx)
      omega
    rw [Finset.sum_const, nsmul_one, hNsum] at this
    exact_mod_cast this
  rcases Nat.lt_or_ge N.card 4 with hlt | hge
  · -- at most three nonsimple vertices: every `s a ≤ 2`
    left
    have hle : ∀ a ∈ V, s a ≤ if a ∈ N then 2 else 0 := by
      intro a ha
      have h2 := hs2 a ha
      split_ifs with haN
      · have hc : ((N.erase a).card : ℤ) ≤ 2 := by
          rw [Finset.card_erase_of_mem haN]
          omega
        have := hs1 a ha
        have := hα0 a ha
        nlinarith
      · rwa [hαN a ha haN, mul_zero] at h2
    have := Finset.sum_le_sum hle
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hNV, Finset.sum_const, nsmul_eq_mul] at this
    have hc : (N.card : ℤ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 hlt
    omega
  · -- four nonsimple vertices
    have hN4 : N.card = 4 := le_antisymm hNcard hge
    have hα1 : ∀ x ∈ N, α x = 1 := by
      have h : ∑ x ∈ N, (α x - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hNsum, Finset.sum_const, hN4]
        norm_num
      intro x hx
      have := (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦ by
        have := (Finset.mem_filter.1 hy).2
        have := hα0 y (hNV hy)
        omega).1 h x hx
      omega
    -- `β_w ∈ {1, 2}` from the five-vertex vertex figure
    have hβ : ∀ x ∈ N, facetExcess X x = 1 ∨ facetExcess X x = 2 := by
      intro x hx
      obtain ⟨Y, hY, hdY, h0, -, h2⟩ := hX.exists_vertexFigure_labels h4 (hmemV.1 (hNV hx))
      have h5 : (extremePoints ℝ Y).ncard = 5 := by
        have := hα1 x hx
        simp only [hα] at this
        omega
      obtain ⟨hf | hf, -⟩ := hY.five_vertex_counts hdY h5 <;> omega
    have hs13 : ∀ x ∈ N, s x = 1 ∨ s x = 3 := fun x hx ↦ by
      have := hcorner x (hNV hx)
      have := hα1 x hx
      have := hβ x hx
      omega
    have hsoff : ∀ x ∈ V, x ∉ N → s x = 0 := fun x hx hxN ↦ by
      have := hs2 x hx
      rw [hαN x hx hxN, mul_zero] at this
      have := hs0 x hx
      omega
    have hsum : ∑ x ∈ V, s x = 4 + 2 * ((N.filter fun x ↦ s x = 3).card : ℤ) := by
      rw [← Finset.sum_subset hNV fun x hx hxN ↦ hsoff x hx hxN,
        Finset.sum_congr rfl fun x hx ↦ (show s x = 1 + 2 * if s x = 3 then 1 else 0 by
          rcases hs13 x hx with h | h <;> simp [h]),
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, hN4]
      norm_num
    rcases Nat.lt_or_ge (N.filter fun x ↦ s x = 3).card 2 with hT | hT
    · left
      have : ((N.filter fun x ↦ s x = 3).card : ℤ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hT
      omega
    -- two vertices with `s = 3` force the complete graph
    right
    -- at a vertex with `s a = 3` every `t a b`, `b ∈ N \ {a}`, is `1`
    have hfull : ∀ a ∈ N, s a = 3 → ∀ b ∈ N, b ≠ a → t a b = 1 := by
      intro a ha hsa b hb hba
      have hcard : (N.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hN4]
      have h0 : ∑ c ∈ N.erase a, (1 - t a c) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, ← hsN a (hNV ha), hsa]
        norm_num
      have := (Finset.sum_eq_zero_iff_of_nonneg fun c hc ↦ by
        have := (htb a (hNV ha) c (hNV (Finset.mem_of_mem_erase hc))).2.1
        have := hα1 a ha
        omega).1 h0 b (Finset.mem_erase.2 ⟨hba, hb⟩)
      omega
    obtain ⟨a, haT, a', ha'T, haa'⟩ := Finset.one_lt_card.1 hT
    obtain ⟨ha, hsa⟩ := Finset.mem_filter.1 haT
    obtain ⟨ha', hsa'⟩ := Finset.mem_filter.1 ha'T
    have hall : ∀ c ∈ N, s c = 3 := by
      intro c hc
      by_cases hca : c = a
      · rw [hca, hsa]
      by_cases hca' : c = a'
      · rw [hca', hsa']
      have h1 : t c a = 1 := by rw [htsymm]; exact hfull a ha hsa c hc hca
      have h2 : t c a' = 1 := by rw [htsymm]; exact hfull a' ha' hsa' c hc hca'
      have hsub : ({a, a'} : Finset E) ⊆ V := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [hNV ha, hNV ha']
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦
        (htb c (hNV hc) x hx).1
      rw [Finset.sum_pair haa', h1, h2] at this
      have : 2 ≤ s c := this
      rcases hs13 c hc with h | h <;> omega
    have hTN : (N.filter fun x ↦ s x = 3) = N := Finset.filter_true_of_mem hall
    refine ⟨?_, N, hN4, fun x hx ↦ hmemV.1 (hNV hx), fun x hx ↦ ?_, fun x hx ↦ ?_,
      fun b hb c hc hbc ↦ ?_, fun b c hbc hout ↦ ?_⟩
    · rw [hTN, hN4] at hsum
      omega
    · simp only [hN, Finset.mem_filter, hmemV.2 hx, true_and]
    · have := hcorner x (hNV hx)
      have := hα1 x hx
      have := hall x hx
      exact ⟨hα1 x hx, by omega⟩
    · have h := hfull b hb (hall b hb) c hc (Ne.symm hbc)
      simp only [ht] at h
      split_ifs at h with hE
      · exact ⟨hE, h⟩
      · exact absurd h zero_ne_one
    · obtain ⟨hb, hc⟩ := hedge hbc
      have h := htb b hb c hc
      simp only [ht, ite_eq_left hbc] at h
      rcases hout with hbN | hcN
      · have := hαN b hb hbN
        omega
      · have := hαN c hc hcN
        omega

/-! ### The packing inequalities -/

/-- The packing bound with `D ≥ 0`, both forms, and `g = v - 3 e + z + u`. -/
private theorem packing_facts (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    2 * toricG2 X + 2 * charge X ≤ facetSurplus X * (facetSurplus X + 1) ∧
      2 * toricG2 X + 2 * flagDefect X ≤ facetSurplus X * (facetSurplus X + 1) ∧
      toricG2 X = vertexSurplus X - 3 * facetSurplus X + flagDefect X + charge X := by
  have hD : (0 : ℤ) ≤ disjointFacetPairs X := Int.natCast_nonneg _
  have h1 := hX.disjointFacetPairs_add_le_charge h4
  have h2 := hX.disjointFacetPairs_add_le_flagDefect h4
  exact ⟨by linarith, by linarith, hX.toricG2_eq_of_finrank_eq_four h4⟩

/-- First inequality, doubled: `2 (2 u + z + v) ≤ e (e + 7)`. -/
theorem two_mul_charge_add_le_packing (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    2 * (2 * charge X + flagDefect X + vertexSurplus X) ≤
      facetSurplus X * (facetSurplus X + 7) := by
  obtain ⟨h1, -, hg⟩ := hX.packing_facts h4
  rw [hg] at h1
  linarith

/-- Second inequality, doubled: `2 (u + 2 z + v) ≤ e (e + 7)`. -/
theorem charge_add_two_mul_le_packing (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    2 * (charge X + 2 * flagDefect X + vertexSurplus X) ≤
      facetSurplus X * (facetSurplus X + 7) := by
  obtain ⟨-, h2, hg⟩ := hX.packing_facts h4
  rw [hg] at h2
  linarith

/-- Doubled: `2 (2 u + v) ≤ e (e + 7) + z (z - 3)`, from (a) and
`-2 z ≤ z (z - 3)` for an integer `z`. -/
theorem two_mul_charge_add_le_packing_sq (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    2 * (2 * charge X + vertexSurplus X) ≤
      facetSurplus X * (facetSurplus X + 7) + flagDefect X * (flagDefect X - 3) := by
  have h := hX.two_mul_charge_add_le_packing h4
  have hz : 0 ≤ flagDefect X * (flagDefect X - 1) := by
    rcases le_or_gt (flagDefect X) 0 with h | h <;> nlinarith
  linarith

/-- `3 g ≤ v + e (e - 2)`. -/
theorem three_mul_toricG2_le (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    3 * toricG2 X ≤ vertexSurplus X + facetSurplus X * (facetSurplus X - 2) := by
  obtain ⟨h1, h2, hg⟩ := hX.packing_facts h4
  linarith

/-- If `v ≤ 5` and `e ≤ 2` then `g ≤ 1`. -/
theorem toricG2_le_one_of_le_five_of_le_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h5 : vertexSurplus X ≤ 5) (he : facetSurplus X ≤ 2) :
    toricG2 X ≤ 1 := by
  have h := hX.three_mul_toricG2_le h4
  have he0 := hX.facetSurplus_nonneg h4
  have : facetSurplus X * (facetSurplus X - 2) ≤ 0 := by nlinarith
  omega

/-- If `v ≤ 4`, `e = 1` and `g = 1`, then
`(v, u, z) = (4, 0, 0)`. -/
theorem signature_of_toricG2_eq_one_of_facetSurplus_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X ≤ 4) (he : facetSurplus X = 1)
    (hg : toricG2 X = 1) :
    vertexSurplus X = 4 ∧ charge X = 0 ∧ flagDefect X = 0 := by
  have h := hX.three_mul_toricG2_le h4
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hu := hX.charge_nonneg_of_finrank_eq_four h4
  have hz := hX.flagDefect_nonneg h4
  rw [he, hg] at h hid
  omega

/-! ### Stress at small charge with at most ten vertices -/

/-- First clause: a four-polytope with at most ten vertices
(`v ≤ 5`) and charge `u ≤ 2` has `g ≤ 1`. -/
theorem toricG2_le_one_of_charge_le_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h10 : vertexSurplus X ≤ 5) (hu : charge X ≤ 2) :
    toricG2 X ≤ 1 := by
  obtain ⟨h1, h2, hg⟩ := hX.packing_facts h4
  have hu0 := hX.charge_nonneg_of_finrank_eq_four h4
  have he0 := hX.facetSurplus_nonneg h4
  have hz0 := hX.flagDefect_nonneg h4
  by_contra hg2
  push Not at hg2
  rcases (show charge X = 0 ∨ charge X = 1 ∨ charge X = 2 by omega) with h | h | h
  · obtain ⟨-, h' | h' | h'⟩ := hX.signature_of_charge_eq_zero h4 h h10 <;> omega
  · have hz := hX.flagDefect_le_one_of_charge_eq_one h4 h
    have he : facetSurplus X ≤ 1 := by omega
    interval_cases (facetSurplus X) <;> omega
  · have hz := hX.flagDefect_le_three_or_of_charge_eq_two h4 h
    have hz6 : flagDefect X ≤ 6 := by rcases hz with hz | ⟨hz, -⟩ <;> omega
    have he : facetSurplus X ≤ 3 := by omega
    interval_cases (facetSurplus X)
    · omega
    · omega
    · omega
    · rcases hz with hz | ⟨hz, -⟩ <;> omega

/-- Second clause: if moreover `u = 1` and `g > 0`, then
`(v, u, z, e, g) = (5, 1, 1, 2, 1)`. -/
theorem signature_of_charge_eq_one_of_toricG2_pos (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h10 : vertexSurplus X ≤ 5) (hu : charge X = 1)
    (hg : 0 < toricG2 X) :
    vertexSurplus X = 5 ∧ flagDefect X = 1 ∧ facetSurplus X = 2 ∧ toricG2 X = 1 := by
  have hg1 := hX.toricG2_le_one_of_charge_le_two h4 h10 (by omega)
  obtain ⟨h1, -, hid⟩ := hX.packing_facts h4
  have he0 := hX.facetSurplus_nonneg h4
  have hz0 := hX.flagDefect_nonneg h4
  have hz := hX.flagDefect_le_one_of_charge_eq_one h4 hu
  have he : facetSurplus X ≤ 2 := by omega
  interval_cases (facetSurplus X) <;> omega

end PolytopeSet

end KalaiD5
