/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceInterval
public import LeanPool.KalaiD5.Geometry.VertexRemoval
public import LeanPool.KalaiD5.Rigidity.VertexDeletionStress

/-!
# Deleting a flat vertex

Let `X` be a polytope with `dim X = 3`, `a` an apex choice, `ω ≠ 0` a stress of `B_X`, and `x` a
vertex flat for `ω`: some 2-face `C ∋ x` contains both endpoints of every stressed bar at `x`. Then
`X' = conv (V(X) \ {x})` has dimension `3` and one vertex fewer, and carries an apex choice with a
nonzero stress (`PolytopeSet.exists_apexChoice_stressSpace_ne_bot_of_flat`).

Stresses are compared across the frameworks `B_X` and `B_{X'}` by extending them by zero to all of
`Sym2 E` (`stressSpace_ne_bot_iff`, in `KalaiD5.Rigidity.VertexDeletionStress`). The proof has
the following steps:
* (1) `deleteVertexApex`: the apex choice on `X'`. A 2-face `C₁ ∌ x` of `X` keeps its apex, and so
  does `C₁' = conv (V(C₁) \ {x})` for a 2-face `C₁ ∋ x` with four vertices and apex `≠ x`; this is
  well defined by the vertex-removal lemma (d) (`deleteVertexApex_apex`).
* (2) `mem_twoSkeleton_deleteVertexApex`: every bar of `B_X` missing `x` is a bar of `B_{X'}`. A
  fan diagonal needs four vertices, since in a triangle any two vertices span an edge
  (`isEdge_of_ncard_extremePoints_eq_three`).
* (3) `exists_load_decomp`: the load `L = ∑_{e ∋ x} ω_e ρ_e` vanishes at `x` (equilibrium) and
  equals `∑ μ_e ρ_e` for some `μ` supported on bars of `B_{X'}` inside `C`. If `C` is a triangle,
  `ω` vanishes on the bars at `x` (case A, `eq_zero_of_ncard_extremePoints_eq_three`, from
  `eq_zero_of_support_subset_pair`: equilibrium at a vertex with two independent stressed
  directions) and `μ = 0`. Otherwise `L ∈ Eq(V(C')) = Row(B_{C'})`.
* (4) `stressSpace_deleteVertexApex_ne_bot`: `ω' = ω|_{x ∉ e} + μ` is a stress of `B_{X'}`; it is
  nonzero, since otherwise `ω` would be a nonzero stress of `B_C`
  (`eq_zero_of_support_subset_face`).
* (0) If `dim X' ≤ 2`, then `dim X' = 2` by the vertex-removal lemma (e), so `S(B_{X'}) = 0` for
  every apex choice, contradicting (4).

Remarks on the proof:
* The case split of step (3) is on `f₀(C)` alone. If `C` is a triangle, the stressed bars at `x` go
  to the two other vertices of `C`, so equilibrium at `x` forces `ω` to vanish there; this covers
  case A and the triangle subcases of B1 and B2. If `f₀(C) ≥ 4`, then in every case `L` is
  supported on `V(C) \ {x} = V(C')` with values in `W_C = W_{C'}`, so `L ∈ Eq(V(C'))`, and
  `Row(B_{C'}) = Eq(V(C'))` holds for every apex of `C'`. Hence the treatment of case B1 through the
  triangle `{x⁻, c, x⁺}` (the complete-framework lemma with `k = 2`) and the neighbours `x⁻, x⁺` of
  `x` are not needed.
* Step (0) is proved last, from the stress of steps (1)-(4), which do not use `dim X' = 3`, instead
  of restricting `ω` to the face `X'` of `X`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {x : E}

/-! ### Step (1): the apex choice on `X'` -/

/-- The 2-face `C₁` of `X`, with apex other than `x`, corresponds to the subset `G` of
`X' = conv (V(X) \ {x})` (step (1)): either `x ∉ C₁` and `G = C₁`, or `x ∈ C₁`, `C₁` has
at least four vertices, and `G = conv (V(C₁) \ {x})`. -/
private def Corresponds (a : ApexChoice X) (x : E) (C₁ : Face X) (G : Set E) : Prop :=
  C₁.rank = 3 ∧ a.apex C₁ ≠ x ∧
    ((x ∉ (C₁ : Set E) ∧ (C₁ : Set E) = G) ∨
      (x ∈ (C₁ : Set E) ∧ 4 ≤ (Set.extremePoints ℝ (C₁ : Set E)).ncard ∧
        convexHull ℝ (Set.extremePoints ℝ (C₁ : Set E) \ {x}) = G))

open Classical in
/-- A corresponding 2-face lies in the domain of the map of the vertex-removal lemma (d), and is
sent to `G`. -/
private theorem Corresponds.removeVertex {a : ApexChoice X} {C₁ : Face X} {G : Set E}
    (h : Corresponds a x C₁ G) :
    (C₁ : Set E) ∈ {C | IsFaceOf C X ∧ finrank ℝ (vectorSpan ℝ C) = 2 ∧
        (x ∈ C → 4 ≤ (Set.extremePoints ℝ C).ncard)} ∧
      (if x ∈ (C₁ : Set E) then convexHull ℝ (Set.extremePoints ℝ (C₁ : Set E) \ {x})
        else (C₁ : Set E)) = G := by
  obtain ⟨hr, -, ⟨hxC, h1⟩ | ⟨hxC, h4, h1⟩⟩ := h
  · exact ⟨⟨C₁.isFaceOf, Face.finrank_vectorSpan_eq_two_of_rank_eq_three hr,
      fun h ↦ absurd h hxC⟩, by rw [ite_eq_right hxC, h1]⟩
  · exact ⟨⟨C₁.isFaceOf, Face.finrank_vectorSpan_eq_two_of_rank_eq_three hr, fun _ ↦ h4⟩,
      by rw [ite_eq_left hxC, h1]⟩

open Classical in
/-- **The apex choice on `X' = conv (V(X) \ {x})`** (step (1)): a face `G` of `X'`
corresponding to a 2-face `C₁` of `X` gets the apex of `C₁`; every other face gets its apex from
an arbitrary apex choice (`ApexChoice.nonempty`). -/
private noncomputable def deleteVertexApex (hX : PolytopeSet X) (hx : x ∈ Set.extremePoints ℝ X)
    (a : ApexChoice X) : ApexChoice (convexHull ℝ (Set.extremePoints ℝ X \ {x})) where
  apex G := if h : ∃ C₁ : Face X, Corresponds a x C₁ G then a.apex h.choose
    else (ApexChoice.nonempty (hX.polytopeSet_convexHull_diff_singleton x)).some.apex G
  apex_mem G hG := by
    split_ifs with h
    · obtain ⟨hr, hne, ⟨-, h1⟩ | ⟨hxC, -, h1⟩⟩ := h.choose_spec
      · have := a.apex_mem _ hr
        rwa [h1] at this
      · have hC : IsFaceOf (h.choose : Set E) X := h.choose.isFaceOf
        have hV := (hC.polytopeSet hX).extremePoints_convexHull_diff_singleton
          (by rw [hC.extremePoints_eq]; exact ⟨hxC, hx⟩)
        rw [h1] at hV
        rw [hV]
        exact ⟨a.apex_mem _ hr, hne⟩
    · exact (ApexChoice.nonempty (hX.polytopeSet_convexHull_diff_singleton x)).some.apex_mem G hG

/-- The apex choice of step (1) gives a corresponding face the apex of its 2-face of `X`. This is
well defined: by the vertex-removal lemma (d) at most one 2-face of `X` corresponds to a given set.
-/
private theorem deleteVertexApex_apex (hX : PolytopeSet X) (hx : x ∈ Set.extremePoints ℝ X)
    (a : ApexChoice X) {C₁ : Face X} {G : Face (convexHull ℝ (Set.extremePoints ℝ X \ {x}))}
    (h : Corresponds a x C₁ G) : (deleteVertexApex hX hx a).apex G = a.apex C₁ := by
  have hex : ∃ C₁ : Face X, Corresponds a x C₁ G := ⟨C₁, h⟩
  simp only [deleteVertexApex]
  rw [dite_eq_left hex]
  obtain ⟨hm₁, hi₁⟩ := hex.choose_spec.removeVertex
  obtain ⟨hm₂, hi₂⟩ := h.removeVertex
  exact congrArg a.apex
    (SetLike.coe_injective (hX.injOn_removeVertex hx hm₁ hm₂ (hi₁.trans hi₂.symm)))

/-! ### Step (2): old bars survive -/

/-- **Old bars survive** (step (2)): every bar of `B_X` not containing `x` is a bar of
`B_{X'}` for the apex choice of step (1). An edge of `X` missing `x` is an edge of `X'`; a fan
diagonal of a 2-face `C₁ ∌ x` is one of `C₁` in `X'`; a fan diagonal `{c, z}` of a 2-face `C₁ ∋ x`
with `c, z ≠ x` joins the apex of `C₁'` to a vertex of `C₁'`, and `C₁` has four vertices because it
has a diagonal. Each such pair is a bar of `B_{X'}`, as an edge of `X'` or as a fan diagonal. -/
private theorem mem_twoSkeleton_deleteVertexApex (hX : PolytopeSet X)
    (hx : x ∈ Set.extremePoints ℝ X) (a : ApexChoice X) {e : Sym2 E}
    (he : e ∈ twoSkeleton X a) (hxe : x ∉ e) :
    e ∈ twoSkeleton (convexHull ℝ (Set.extremePoints ℝ X \ {x})) (deleteVertexApex hX hx a) := by
  obtain ⟨p, q, rfl, h⟩ := he
  rw [Sym2.mem_iff, not_or] at hxe
  by_cases hE' : IsEdge (convexHull ℝ (Set.extremePoints ℝ X \ {x})) p q
  · exact ⟨p, q, rfl, Or.inl hE'⟩
  refine ⟨p, q, rfl, Or.inr ?_⟩
  rcases h with hE | ⟨C₁, hC₁, rfl, hq, hqp, hnE⟩
  · refine absurd ?_ hE'
    obtain ⟨hpq, hF⟩ := isEdge_iff_isFaceOf_segment.1 hE
    refine isEdge_iff_isFaceOf_segment.2 ⟨hpq, hF.convexHull_diff_singleton hX fun hxs ↦ ?_⟩
    have : x ∈ Set.extremePoints ℝ (segment ℝ p q) := hF.extremePoints_eq ▸ ⟨hxs, hx⟩
    rw [extremePoints_segment] at this
    rcases this with h | h
    exacts [hxe.1 h, hxe.2 h]
  have hapex := a.apex_mem C₁ hC₁
  have h2 := Face.finrank_vectorSpan_eq_two_of_rank_eq_three hC₁
  have hC₁f : IsFaceOf (C₁ : Set E) X := C₁.isFaceOf
  have hC₁p : PolytopeSet (C₁ : Set E) := hC₁f.polytopeSet hX
  by_cases hxC : x ∈ (C₁ : Set E)
  · have h4 : 4 ≤ (Set.extremePoints ℝ (C₁ : Set E)).ncard := by
      have := hC₁p.finrank_vectorSpan_add_one_le_ncard ⟨x, hxC⟩
      by_contra h4
      exact hnE ((isEdge_face_iff C₁ hapex.1 hq.1).1
        (isEdge_of_ncard_extremePoints_eq_three hC₁p h2 (by omega) hapex hq hqp.symm))
    obtain ⟨hface, hspan, hext⟩ := hC₁f.convexHull_extremePoints_diff_singleton hX hx h2 hxC h4
    let G : Face (convexHull ℝ (Set.extremePoints ℝ X \ {x})) := ⟨_, hface⟩
    have hqG : q ∈ Set.extremePoints ℝ (G : Set E) := by
      change q ∈ Set.extremePoints ℝ (convexHull ℝ (Set.extremePoints ℝ (C₁ : Set E) \ {x}))
      rw [hext]
      exact ⟨hq, fun h ↦ hxe.2 h.symm⟩
    have hG3 : G.rank = 3 := by
      rw [G.rank_eq_finrank_vectorSpan_add_one ⟨q, hqG.1⟩]
      change finrank ℝ (vectorSpan ℝ (convexHull ℝ _)) + 1 = 3
      rw [hspan, h2]
    exact ⟨G, hG3, (deleteVertexApex_apex hX hx a
      ⟨hC₁, fun h ↦ hxe.1 h.symm, Or.inr ⟨hxC, h4, rfl⟩⟩).symm, hqG, hqp, hE'⟩
  · let G : Face (convexHull ℝ (Set.extremePoints ℝ X \ {x})) :=
      ⟨C₁, C₁.isFaceOf.convexHull_diff_singleton hX hxC⟩
    exact ⟨G, (Face.rank_eq_of_coe_eq (K := G) (L := C₁) rfl).trans hC₁,
      (deleteVertexApex_apex hX hx a
        ⟨hC₁, fun h ↦ hxC (h ▸ hapex.1), Or.inl ⟨hxC, rfl⟩⟩).symm, hq, hqp, hE'⟩

/-! ### Steps (3) and (4): the new stress -/

/-- **Step (3): removing the bars at `x`.** For a function `f` on bars of `B_X` that contain `x`
and lie in the 2-face `C ∋ x`, whose load `L = ∑ f_e ρ_e` vanishes at `x`, there is `μ`
supported on bars of `B_{X'}` lying in `C` with `∑ μ_e ρ_e = L`. If `C` is a triangle then
`f = 0` (case A) and `μ = 0`; otherwise `L ∈ Eq(V(C')) = Row(B_{C'})` for `C' = conv (V(C) \ {x})`.
-/
private theorem exists_load_decomp (hX : PolytopeSet X) (hx : x ∈ Set.extremePoints ℝ X)
    (a : ApexChoice X) (C : Face X) (hC3 : C.rank = 3) (hxC : x ∈ (C : Set E))
    {f : Sym2 E →₀ ℝ} (hB : ↑f.support ⊆ twoSkeleton X a)
    (hfx : ∀ e ∈ f.support, x ∈ e ∧ ∀ z ∈ e, z ∈ (C : Set E))
    (h0 : Finsupp.linearCombination ℝ barRow f x = 0) :
    ∃ μ : Sym2 E →₀ ℝ,
      ↑μ.support ⊆ twoSkeleton (convexHull ℝ (Set.extremePoints ℝ X \ {x}))
        (deleteVertexApex hX hx a) ∧
      (∀ e ∈ μ.support, ∀ z ∈ e, z ∈ (C : Set E)) ∧
      Finsupp.linearCombination ℝ barRow μ = Finsupp.linearCombination ℝ barRow f := by
  have hCf : IsFaceOf (C : Set E) X := C.isFaceOf
  have hCp : PolytopeSet (C : Set E) := hCf.polytopeSet hX
  have h2C := Face.finrank_vectorSpan_eq_two_of_rank_eq_three hC3
  have hxV : x ∈ Set.extremePoints ℝ (C : Set E) := hCf.extremePoints_eq ▸ ⟨hxC, hx⟩
  have h3 := hCp.finrank_vectorSpan_add_one_le_ncard ⟨x, hxC⟩
  rcases (show (Set.extremePoints ℝ (C : Set E)).ncard = 3 ∨
      4 ≤ (Set.extremePoints ℝ (C : Set E)).ncard by omega) with h3 | h4
  · -- Case A: a triangle carries no stress at `x`.
    refine ⟨0, by simp, by simp, ?_⟩
    rw [eq_zero_of_ncard_extremePoints_eq_three C hxV h3 hB hfx h0]
  -- Case B: `L ∈ Eq(V(C')) = Row(B_{C'})`.
  obtain ⟨hface, hspan, hext⟩ := hCf.convexHull_extremePoints_diff_singleton hX hx h2C hxC h4
  let G : Face (convexHull ℝ (Set.extremePoints ℝ X \ {x})) := ⟨_, hface⟩
  have hGp : PolytopeSet (G : Set E) := hCp.polytopeSet_convexHull_diff_singleton x
  have hG2 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 2 := by
    change finrank ℝ (vectorSpan ℝ (convexHull ℝ _)) = 2
    rw [hspan, h2C]
  have hLC : Finsupp.linearCombination ℝ barRow f ∈
      eqLoads (Set.extremePoints ℝ (C : Set E)) := by
    refine linearCombination_barRow_mem_eqLoads fun e he z hz ↦ ?_
    rw [hCf.extremePoints_eq]
    exact ⟨(hfx e he).2 z hz, mem_extremePoints_of_mem_twoSkeleton (hB he) hz⟩
  have hW : vectorSpan ℝ (Set.extremePoints ℝ (C : Set E)) ≤
      vectorSpan ℝ (Set.extremePoints ℝ (C : Set E) \ {x}) :=
    calc vectorSpan ℝ (Set.extremePoints ℝ (C : Set E))
        ≤ vectorSpan ℝ (C : Set E) := vectorSpan_mono ℝ extremePoints_subset
      _ = vectorSpan ℝ (convexHull ℝ (Set.extremePoints ℝ (C : Set E) \ {x})) := hspan.symm
      _ = _ := by rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  have hLG : Finsupp.linearCombination ℝ barRow f ∈
      eqLoads (Set.extremePoints ℝ (G : Set E)) := by
    change _ ∈ eqLoads (Set.extremePoints ℝ
      (convexHull ℝ (Set.extremePoints ℝ (C : Set E) \ {x})))
    rw [hext]
    rw [← insert_eq_of_mem hxV, ← Set.insert_sdiff_singleton] at hLC
    refine mem_eqLoads_of_apply_eq_zero hLC h0 fun z ↦ hW ?_
    have h1 := (mem_eqLoads_iff.1 hLC).2.1 z
    rwa [Set.insert_sdiff_singleton, insert_eq_of_mem hxV] at h1
  rw [← hGp.rowspace_twoSkeleton_of_finrank_eq_two hG2 ((deleteVertexApex hX hx a).restrict G),
    rowspace] at hLG
  obtain ⟨μ, hμs, hμL⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hLG
  rw [Finsupp.mem_supported] at hμs
  have hres := twoSkeleton_restrict (hX.polytopeSet_convexHull_diff_singleton x)
    (deleteVertexApex hX hx a) G
  refine ⟨μ, fun e he ↦ (hres ▸ hμs he).1, fun e he z hz ↦ ?_, hμL⟩
  exact hCp.convexHull_diff_singleton_subset x
    (mem_extremePoints_of_mem_twoSkeleton (hμs he) hz).1

/-- **Steps (3)–(4): the new stress.** Let `Ω ≠ 0` be a stress of `B_X`, extended by zero to all
bars, such that the bars of `Ω` at `x` lie in the 2-face `C ∋ x`. Then `B_{X'}`, for the apex
choice of step (1), carries a nonzero stress: `ω' = Ω|_{x ∉ e} + μ` with `μ` from step (3). If
`ω' = 0`, every bar of `Ω` would lie in `C`, and `Ω` would be a nonzero stress of `B_C`. -/
private theorem stressSpace_deleteVertexApex_ne_bot (hX : PolytopeSet X)
    (hx : x ∈ Set.extremePoints ℝ X) (a : ApexChoice X) (C : Face X) (hC3 : C.rank = 3)
    (hxC : x ∈ (C : Set E)) {Ω : Sym2 E →₀ ℝ} (hΩ0 : Ω ≠ 0) (hΩB : ↑Ω.support ⊆ twoSkeleton X a)
    (hΩ : Finsupp.linearCombination ℝ barRow Ω = 0)
    (hflat : ∀ e ∈ Ω.support, x ∈ e → ∀ z ∈ e, z ∈ (C : Set E)) :
    stressSpace (twoSkeleton (convexHull ℝ (Set.extremePoints ℝ X \ {x}))
      (deleteVertexApex hX hx a)) ≠ ⊥ := by
  classical
  -- Split `Ω` into the bars at `x` and the old bars.
  have hsplit := Finsupp.filter_add_filter_not Ω (fun e ↦ x ∈ e)
  set Ωx := Finsupp.filter (fun e ↦ x ∈ e) Ω
  set Ωo := Finsupp.filter (fun e ↦ x ∉ e) Ω
  have hmemx : ∀ e ∈ Ωx.support, e ∈ Ω.support ∧ x ∈ e := fun e he ↦ by
    rwa [Finsupp.support_filter, Finset.mem_filter] at he
  have hmemo : ∀ e ∈ Ωo.support, e ∈ Ω.support ∧ x ∉ e := fun e he ↦ by
    rwa [Finsupp.support_filter, Finset.mem_filter] at he
  have hLo : Finsupp.linearCombination ℝ barRow Ωo =
      -Finsupp.linearCombination ℝ barRow Ωx := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add, hsplit, hΩ]
  -- Equilibrium at `x`: the load of the bars at `x` vanishes at `x`.
  have hLx : Finsupp.linearCombination ℝ barRow Ωx x = 0 := by
    have := linearCombination_barRow_apply_of_notMem fun e he ↦ (hmemo e he).2
    rwa [hLo, Finsupp.neg_apply, neg_eq_zero] at this
  obtain ⟨μ, hμB, hμC, hμL⟩ := exists_load_decomp hX hx a C hC3 hxC
    (fun e he ↦ hΩB (hmemx e he).1)
    (fun e he ↦ ⟨(hmemx e he).2, hflat e (hmemx e he).1 (hmemx e he).2⟩) hLx
  rw [stressSpace_ne_bot_iff]
  refine ⟨Ωo + μ, fun h0 ↦ hΩ0 ?_, fun e he ↦ ?_, ?_⟩
  · -- If `ω' = 0`, every bar of `Ω` lies in `C`.
    refine eq_zero_of_support_subset_face hX a C
      (Face.finrank_vectorSpan_eq_two_of_rank_eq_three hC3) hΩB (fun e he z hz ↦ ?_) hΩ
    by_cases hxe : x ∈ e
    · exact hflat e he hxe z hz
    refine hμC e (Finsupp.mem_support_iff.2 fun hμ ↦ Finsupp.mem_support_iff.1 he ?_) z hz
    have h1 := congrArg (fun g : Sym2 E →₀ ℝ ↦ g e) h0
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, hμ, add_zero] at h1
    rwa [show Ωo e = Ω e from Finsupp.filter_apply_pos (fun e ↦ x ∉ e) Ω hxe] at h1
  · rcases Finset.mem_union.1 (Finsupp.support_add he) with h | h
    · exact mem_twoSkeleton_deleteVertexApex hX hx a (hΩB (hmemo e h).1) (hmemo e h).2
    · exact hμB h
  · rw [map_add, hLo, hμL, neg_add_cancel]

/-! ### The lemma -/

/-- **Deleting a flat vertex**. Let `X` be a polytope of dimension `3`
with an apex choice `a`, `ω` a nonzero stress of the triangulated two-skeleton `B_X`, and `x` a
vertex of `X` that is flat for `ω` (flatness, stated inline as `hflat`): some 2-face
`C ∋ x` contains both endpoints of every stressed bar at `x`. Then `X' = conv (V(X) \ {x})` has
dimension `3` and `f₀(X') + 1 = f₀(X)`, and some apex choice on `X'` has `S(B_{X'}) ≠ 0`. -/
theorem PolytopeSet.exists_apexChoice_stressSpace_ne_bot_of_flat {X : Set E} (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) (a : ApexChoice X)
    {ω : ↥(twoSkeleton X a) →₀ ℝ} (hω : ω ∈ stressSpace (twoSkeleton X a)) (hω0 : ω ≠ 0)
    {x : E} (hx : x ∈ Set.extremePoints ℝ X)
    (hflat : ∃ C : Face X, C.rank = 3 ∧ x ∈ (C : Set E) ∧
      ∀ e : ↥(twoSkeleton X a), ω e ≠ 0 → x ∈ (e : Sym2 E) →
        ∀ z ∈ (e : Sym2 E), z ∈ (C : Set E)) :
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.extremePoints ℝ X \ {x}))) = 3 ∧
      (Set.extremePoints ℝ (convexHull ℝ (Set.extremePoints ℝ X \ {x}))).ncard + 1 =
        (Set.extremePoints ℝ X).ncard ∧
      ∃ a' : ApexChoice (convexHull ℝ (Set.extremePoints ℝ X \ {x})),
        stressSpace (twoSkeleton (convexHull ℝ (Set.extremePoints ℝ X \ {x})) a') ≠ ⊥ := by
  obtain ⟨C, hC3, hxC, hflatC⟩ := hflat
  -- The stress `ω`, extended by zero to all bars.
  have hflatΩ : ∀ e ∈ (Finsupp.mapDomain Subtype.val ω).support, x ∈ e → ∀ z ∈ e,
      z ∈ (C : Set E) := by
    intro e he hxe z hz
    have heB := support_mapDomain_subtypeVal_subset ω he
    refine hflatC ⟨e, heB⟩ ?_ hxe z hz
    rw [← Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    exact Finsupp.mem_support_iff.1 he
  have hstress := stressSpace_deleteVertexApex_ne_bot hX hx a C hC3 hxC
    (mapDomain_subtypeVal_ne_zero hω0) (support_mapDomain_subtypeVal_subset ω)
    (by rw [← equilibriumMap_apply_eq_linearCombination]; exact hω) hflatΩ
  refine ⟨?_, ?_, _, hstress⟩
  · -- Step (0): if `dim X' ≤ 2`, then `X'` is a polygon, which carries no stress.
    have := hX.finiteDimensional_vectorSpan
    have hle := Submodule.finrank_mono (vectorSpan_mono ℝ (hX.convexHull_diff_singleton_subset x))
    by_contra hne
    obtain ⟨-, h2, -⟩ := hX.removeVertex_of_finrank_le_two hx h3 (by omega)
    exact hstress
      ((hX.polytopeSet_convexHull_diff_singleton x).stressSpace_twoSkeleton_of_finrank_eq_two h2 _)
  · rw [hX.extremePoints_convexHull_diff_singleton hx]
    exact Set.ncard_sdiff_singleton_add_one hx hX.extremePoints_finite

end KalaiD5
