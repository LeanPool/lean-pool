/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Pyramid
public import LeanPool.KalaiD5.Geometry.Stacking

/-!
# The faces of a stacking

Let `X` be obtained from `Y` by stacking `w` on the simplex facet `G` (`IsStacking X Y G w`).
* `IsStacking.isFaceOf_iff`: the faces of `X` are the faces of `Y` other than `G` and `Y`, the joins
  `conv (H ∪ {w})` of the faces `H ≠ G` of `G`, and `X`.
* `IsStacking.isPyramid_convexHull_insert`: the join of a face `H` of `G` is the pyramid over `H`
  with apex `w`.
* `IsStacking.convexHull_insert_inter`: the join of `H` determines `H = conv (H ∪ {w}) ∩ Y`.
* `IsStacking.inter_subset_facet`: a face `F ≠ X` of `X` through `w` meets `Y` inside `G`, and not
  in all of `G`.

Steps (2) and (4) are `IsStacking.isFaceOf_of_ne`, `IsStacking.not_isFaceOf_facet` and
`IsStacking.not_isFaceOf_self`. Step (5) (`IsStacking.isFaceOf_convexHull_insert`) cuts the join out
of `X` by `χ = ψ + λ φ_G`, where `ψ` exposes `H` in `X` and `φ_G` is the beyond functional. Step (6)
uses the facet-functional lemmas of `KalaiD5/Geometry/FacetFunctionals.lean` for the two cases `H ⊄
G` and `H = G`.

No hypothesis `d ≥ 2` is needed. The usual argument obtains `F ∩ Y` as a face of
`Y = conv (V(X) \ {w})`, which uses `V(X) = V(Y) ∪ {w}` and so `d ≥ 2`; here only
`V(X) ⊆ V(Y) ∪ {w}` is used (`IsStacking.extremePoints_subset_insert_inter`), together with
`IsFaceOf.inter_of_subset` for the convex subset `Y ⊆ X`. For `d = 1` the statements hold as well:
for `Y = [a, b]`, `G = {b}` and `X = [a, w]` the faces of `X` are `∅`, `{a}`, `{w}` and `X`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace IsStacking

variable {X Y G : Set E} {w : E}

/-! ### Preliminaries -/

/-- The facet `G` stacked on is a face of `Y`. -/
theorem isFaceOf_facet (h : IsStacking X Y G w) : IsFaceOf G Y := by
  obtain ⟨K, hK, -⟩ := h.isFacet
  exact hK ▸ K.isFaceOf

/-- The stacked point lies in the stacking. -/
theorem mem_self (h : IsStacking X Y G w) : w ∈ X :=
  h.eq_convexHull ▸ subset_convexHull ℝ _ (mem_insert w Y)

/-- The vertices of a face `F` of a stacking lie in `F ∩ Y` or are the stacked point, since the
extreme points of `X = conv (Y ∪ {w})` lie in `Y ∪ {w}`. -/
theorem extremePoints_subset_insert_inter (h : IsStacking X Y G w) {F : Set E}
    (hF : IsFaceOf F X) : extremePoints ℝ F ⊆ insert w (F ∩ Y) := by
  intro v hv
  rw [hF.extremePoints_eq] at hv
  obtain ⟨hvF, hvX⟩ := hv
  have hv' : v ∈ insert w Y := by
    rw [h.eq_convexHull] at hvX
    exact extremePoints_convexHull_subset hvX
  rcases hv' with rfl | hvY
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨hvF, hvY⟩

/-- A face of a stacking avoiding the stacked point is a face of `Y` (first part of step (6) of
the proof of `IsStacking.isFaceOf_iff`): its vertices lie in `Y`, and it is extreme in `X ⊇ Y`. -/
theorem isFaceOf_of_notMem (h : IsStacking X Y G w) {F : Set E} (hF : IsFaceOf F X)
    (hw : w ∉ F) : IsFaceOf F Y := by
  have hFY : F ⊆ Y := by
    rw [← (hF.polytopeSet h.polytopeSet_self).convexHull_extremePoints]
    refine convexHull_min (fun v hv ↦ ?_) h.polytopeSet.convex
    rcases h.extremePoints_subset_insert_inter hF hv with rfl | hv'
    · exact absurd (extremePoints_subset hv) hw
    · exact hv'.2
  have h' := hF.inter_of_subset h.polytopeSet.convex h.subset
  rwa [inter_eq_left.2 hFY] at h'

/-- A face of a stacking through the stacked point is the join of its trace on `Y` (second part
of step (6) of the proof of `IsStacking.isFaceOf_iff`): `F = conv ((F ∩ Y) ∪ {w})`. -/
theorem eq_convexHull_insert_inter (h : IsStacking X Y G w) {F : Set E} (hF : IsFaceOf F X)
    (hw : w ∈ F) : F = convexHull ℝ (insert w (F ∩ Y)) := by
  refine Subset.antisymm ?_ (convexHull_min (insert_subset hw inter_subset_left) hF.convex)
  conv_lhs => rw [← (hF.polytopeSet h.polytopeSet_self).convexHull_extremePoints]
  exact convexHull_mono (h.extremePoints_subset_insert_inter hF)

/-! ### Joins (step (5)) -/

/-- The join of a face `H` of `G` determines `H` (step (5) of the proof of
`IsStacking.isFaceOf_iff`): `conv (H ∪ {w}) ∩ Y = H`. A point `(1 - t) w + t h` with `h ∈ H` and `t
< 1` has a larger value than `G` under the beyond functional, so it is not in `Y`. -/
theorem convexHull_insert_inter (h : IsStacking X Y G w) {H : Set E} (hH : IsFaceOf H G) :
    convexHull ℝ (insert w H) ∩ Y = H := by
  have hHY : H ⊆ Y := hH.isExtreme.subset.trans h.facet_subset
  refine Subset.antisymm (fun x hx ↦ ?_)
    (subset_inter ((subset_insert w H).trans (subset_convexHull ℝ _)) hHY)
  obtain ⟨hx, hxY⟩ := hx
  rcases H.eq_empty_or_nonempty with rfl | hne
  · rw [insert_empty_eq, convexHull_singleton, mem_singleton_iff] at hx
    rw [hx] at hxY
    exact (h.notMem hxY).elim
  obtain ⟨φ, hφ, hlt⟩ := h.beyond
  obtain ⟨y, hy, a, b, ha, hb, hab, rfl⟩ := exists_mem_segment hH.convex hne hx
  have hyG : y ∈ G := hH.isExtreme.subset hy
  have hymax : ∀ y' ∈ Y, φ y' ≤ φ y := by
    rw [hφ] at hyG
    exact hyG.2
  have hval : φ (a • w + b • y) = a * φ w + b * φ y := by simp
  have hle := hymax _ hxY
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
  · have e : a * φ y + b * φ y = φ y := by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left (hlt y (hHY hy)) ha']

/-- The join of a face `H` of `G` is the pyramid over `H` with apex `w` (step (5) of the proof of
`IsStacking.isFaceOf_iff`): `aff H ⊆ aff G` lies in the hyperplane where the beyond functional
takes its value on `G`, and that value is smaller at `w`. -/
theorem isPyramid_convexHull_insert (h : IsStacking X Y G w) {H : Set E} (hH : IsFaceOf H G) :
    IsPyramid (convexHull ℝ (insert w H)) H w := by
  refine ⟨hH.polytopeSet (h.isFaceOf_facet.polytopeSet h.polytopeSet), fun hw ↦ ?_, rfl⟩
  obtain ⟨φ, hφ, hlt⟩ := h.beyond
  rcases H.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩
  · rw [AffineSubspace.span_empty] at hw
    exact AffineSubspace.notMem_bot ℝ E w hw
  have hGm : ∀ g ∈ G, g ∈ Y ∧ ∀ y ∈ Y, φ y ≤ φ g := fun g hg ↦ by
    rw [hφ] at hg
    exact hg
  have hh₀G : h₀ ∈ G := hH.isExtreme.subset hh₀
  have hc : ∀ g ∈ H, φ g = φ h₀ := fun g hg ↦ by
    have hgG : g ∈ G := hH.isExtreme.subset hg
    exact le_antisymm ((hGm h₀ hh₀G).2 g (hGm g hgG).1) ((hGm g hgG).2 h₀ (hGm h₀ hh₀G).1)
  have hker : vectorSpan ℝ H ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [hc a ha, hc b hb]
  have hmem : w -ᵥ h₀ ∈ vectorSpan ℝ H := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hw (subset_affineSpan ℝ _ hh₀)
  have hφw : φ w = φ h₀ := by
    have := LinearMap.mem_ker.1 (hker hmem)
    rwa [vsub_eq_sub, map_sub, sub_eq_zero] at this
  exact lt_irrefl _ (hφw ▸ hlt h₀ (hGm h₀ hh₀G).1)

/-- Joins are faces (step (5) of the proof of `IsStacking.isFaceOf_iff`): for a face `H ≠ G` of `G`,
`conv (H ∪ {w})` is a face of `X`. For `H = ∅` it is `{w}`, cut out by the beyond functional `φ_G`.
Otherwise `H` is a face of `X` (step (2)), exposed by some `ψ`, and `χ = ψ + λ φ_G` with `λ > 0`
chosen so that `χ w = max_X ψ + λ max_Y φ_G` cuts out a face of `X` whose trace on `Y` is `H`. -/
theorem isFaceOf_convexHull_insert (h : IsStacking X Y G w) {H : Set E} (hH : IsFaceOf H G)
    (hHG : H ≠ G) : IsFaceOf (convexHull ℝ (insert w H)) X := by
  obtain ⟨φ, hφ, hlt⟩ := h.beyond
  rcases H.eq_empty_or_nonempty with rfl | hne
  · have hF := isFaceOf_argmax (convex_convexHull ℝ (insert w Y)) φ
    rw [argmax_convexHull_insert_eq_singleton h.polytopeSet.convex hlt, ← h.eq_convexHull] at hF
    rwa [insert_empty_eq, convexHull_singleton]
  have hHY : IsFaceOf H Y := hH.trans h.isFaceOf_facet
  have hHY' : H ≠ Y := fun e ↦
    hHG (Subset.antisymm hH.isExtreme.subset (by rw [e]; exact h.facet_subset))
  have hHX : IsFaceOf H X := h.isFaceOf_of_ne ⟨H, hHY⟩ hHG hHY'
  obtain ⟨ψ, hψ⟩ := hHX.exists_eq_argmax h.polytopeSet_self hne
  obtain ⟨h₀, hh₀⟩ := hne
  have hHm : ∀ g ∈ H, g ∈ X ∧ ∀ x ∈ X, ψ x ≤ ψ g := fun g hg ↦ by
    rw [hψ] at hg
    exact hg
  have hGm : ∀ g ∈ G, g ∈ Y ∧ ∀ y ∈ Y, φ y ≤ φ g := fun g hg ↦ by
    rw [hφ] at hg
    exact hg
  have hh₀G : h₀ ∈ G := hH.isExtreme.subset hh₀
  have hwH : w ∉ H := fun hw ↦ h.notMem (h.facet_subset (hH.isExtreme.subset hw))
  have hψw : ψ w < ψ h₀ := by
    refine lt_of_le_of_ne ((hHm h₀ hh₀).2 w h.mem_self) fun e ↦ hwH ?_
    rw [hψ]
    exact ⟨h.mem_self, fun x hx ↦ e ▸ (hHm h₀ hh₀).2 x hx⟩
  have hφw : φ h₀ < φ w := hlt h₀ (hGm h₀ hh₀G).1
  obtain ⟨l, hl, hlw⟩ : ∃ l : ℝ, 0 < l ∧ l * (φ w - φ h₀) = ψ h₀ - ψ w :=
    ⟨(ψ h₀ - ψ w) / (φ w - φ h₀), div_pos (sub_pos.2 hψw) (sub_pos.2 hφw),
      div_mul_cancel₀ _ (sub_pos.2 hφw).ne'⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Module.Dual ℝ E, ∀ x, χ x = ψ x + l * φ x :=
    ⟨ψ + l • φ, fun x ↦ by simp⟩
  have hχw : χ w = χ h₀ := by
    rw [hχ, hχ]
    linarith
  have hle : ∀ x ∈ X, χ x ≤ χ h₀ := by
    intro x hx
    rw [h.eq_convexHull] at hx
    refine convexHull_min (t := {z | χ z ≤ χ h₀}) (insert_subset hχw.le fun y hy ↦ ?_)
      (convex_halfSpace_le χ.isLinear _) hx
    change χ y ≤ χ h₀
    rw [hχ, hχ]
    have h1 := (hHm h₀ hh₀).2 y (h.subset hy)
    have h2 := mul_le_mul_of_nonneg_left ((hGm h₀ hh₀G).2 y hy) hl.le
    linarith
  obtain ⟨F, hFeq⟩ : ∃ F : Set E, F = {x ∈ X | ∀ y ∈ X, χ y ≤ χ x} := ⟨_, rfl⟩
  have hF : IsFaceOf F X := hFeq ▸ isFaceOf_argmax h.polytopeSet_self.convex χ
  have hwF : w ∈ F := by
    rw [hFeq]
    exact ⟨h.mem_self, fun y hy ↦ hχw ▸ hle y hy⟩
  have hinter : F ∩ Y = H := by
    ext y
    constructor
    · rintro ⟨hyF, hyY⟩
      rw [hFeq] at hyF
      obtain ⟨hyX, hymax⟩ := hyF
      have e1 := hymax h₀ (hHm h₀ hh₀).1
      have h1 := (hHm h₀ hh₀).2 y hyX
      have h2 := mul_le_mul_of_nonneg_left ((hGm h₀ hh₀G).2 y hyY) hl.le
      rw [hχ, hχ] at e1
      have hψy : ψ y = ψ h₀ := by linarith
      rw [hψ]
      exact ⟨hyX, fun x hx ↦ hψy ▸ (hHm h₀ hh₀).2 x hx⟩
    · intro hy
      have hyG : y ∈ G := hH.isExtreme.subset hy
      have hyY : y ∈ Y := (hGm y hyG).1
      have hψy : ψ y = ψ h₀ :=
        le_antisymm ((hHm h₀ hh₀).2 y (hHm y hy).1) ((hHm y hy).2 h₀ (hHm h₀ hh₀).1)
      have hφy : φ y = φ h₀ :=
        le_antisymm ((hGm h₀ hh₀G).2 y hyY) ((hGm y hyG).2 h₀ (hGm h₀ hh₀G).1)
      have hχy : χ y = χ h₀ := by rw [hχ, hχ, hψy, hφy]
      refine ⟨?_, hyY⟩
      rw [hFeq]
      exact ⟨h.subset hyY, fun x hx ↦ hχy ▸ hle x hx⟩
  rw [← hinter, ← h.eq_convexHull_insert_inter hF hwF]
  exact hF

/-! ### Faces through the stacked point (step (6)) -/

/-- A face `F ≠ X` of a stacking through the stacked point meets `Y` inside `G`, and not in all of
`G` (step (6) of the proof of `IsStacking.isFaceOf_iff`). Write `F = X^ψ`; if `F ∩ Y` is nonempty
it is `Y^ψ ≠ Y`. If `F ∩ Y ⊄ G`, every facet of `Y` containing `Y^ψ` is beneath `w`, so
the facet-functional lemma puts `w` strictly below `max_Y ψ`; if `F ∩ Y = G`, then `ψ` exposes `G`
and the facet-functional lemma puts `w` strictly above `max_Y ψ`. Both contradict `w ∈ X^ψ`. -/
theorem inter_subset_facet (h : IsStacking X Y G w) (F : Face X) (hw : w ∈ (F : Set E))
    (hF : (F : Set E) ≠ X) : (F : Set E) ∩ Y ⊆ G ∧ (F : Set E) ∩ Y ≠ G := by
  obtain ⟨φ, hφ, hlt⟩ := h.beyond
  obtain ⟨K, hK, hrk⟩ := h.isFacet
  obtain ⟨ψ, hψ⟩ := F.isFaceOf.exists_eq_argmax h.polytopeSet_self ⟨w, hw⟩
  replace hψ : (F : Set E) = {x ∈ X | ∀ x' ∈ X, ψ x' ≤ ψ x} := hψ
  rcases ((F : Set E) ∩ Y).eq_empty_or_nonempty with hHe | ⟨h₀, hh₀F, hh₀Y⟩
  · rw [hHe]
    exact ⟨empty_subset _, fun e ↦ h.nonempty_facet.ne_empty e.symm⟩
  have hFm : ∀ x ∈ (F : Set E), x ∈ X ∧ ∀ x' ∈ X, ψ x' ≤ ψ x := fun x hx ↦ by
    rw [hψ] at hx
    exact hx
  have hHψ : (F : Set E) ∩ Y = {y ∈ Y | ∀ y' ∈ Y, ψ y' ≤ ψ y} := by
    ext y
    constructor
    · rintro ⟨hyF, hyY⟩
      exact ⟨hyY, fun y' hy' ↦ (hFm y hyF).2 y' (h.subset hy')⟩
    · rintro ⟨hyY, hymax⟩
      refine ⟨?_, hyY⟩
      rw [hψ]
      exact ⟨h.subset hyY, fun x hx ↦ ((hFm h₀ hh₀F).2 x hx).trans (hymax h₀ hh₀Y)⟩
  have hHY : (F : Set E) ∩ Y ≠ Y := by
    intro e
    have hYF : Y ⊆ F := fun y hy ↦ by
      rw [← e] at hy
      exact hy.1
    apply hF
    exact Subset.antisymm F.isFaceOf.isExtreme.subset (h.eq_convexHull.trans_subset
      (convexHull_min (insert_subset hw hYF) F.isFaceOf.convex))
  have hsub : (F : Set E) ∩ Y ⊆ G := by
    by_contra hnot
    obtain ⟨y, hyY, hy⟩ := h.polytopeSet.exists_lt_of_forall_facet_supset (ψ := ψ)
      (by rw [← hHψ]; exact hHY) h.mem_affineSpan fun K' hK' hsub' φ' hφ' ↦
        h.beneath K' hK' (fun hK'G ↦ hnot (by rw [hHψ, ← hK'G]; exact hsub')) φ' hφ'
    exact absurd ((hFm w hw).2 y (h.subset hyY)) (not_le.2 hy)
  refine ⟨hsub, fun hHG ↦ ?_⟩
  have hKψ : (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, ψ y' ≤ ψ y} := by
    rw [hK, ← hHG]
    exact hHψ
  obtain ⟨t, ht, hrel⟩ :=
    h.polytopeSet.exists_pos_sub_eq_mul_sub_of_facet K hrk (hK.trans hφ) hKψ
  have hh₀K : h₀ ∈ (K : Set E) := by
    rw [hK, ← hHG]
    exact ⟨hh₀F, hh₀Y⟩
  have e := hrel h₀ hh₀K w h.mem_affineSpan
  have h1 : 0 < φ w - φ h₀ := sub_pos.2 (hlt h₀ hh₀Y)
  have h2 : ψ w ≤ ψ h₀ := (hFm h₀ hh₀F).2 w h.mem_self
  nlinarith [mul_pos ht h1]

/-! ### The faces of a stacking -/

/-- The faces of a stacking: the faces of `X` are exactly
(i) the faces of `Y` other than `G` and `Y`, (ii) the joins `conv (H ∪ {w})` of the faces `H ≠ G`
of `G` (`H = ∅` gives `{w}`), and (iii) `X` itself. The list is complete by step (6): a face
avoiding `w` is a face of `Y` (`isFaceOf_of_notMem`), and a face `F ≠ X` through `w` is the join of
`F ∩ Y` (`eq_convexHull_insert_inter`, `inter_subset_facet`). The hypothesis `d ≥ 2` is not needed.
-/
theorem isFaceOf_iff (h : IsStacking X Y G w) {F : Set E} :
    IsFaceOf F X ↔ (IsFaceOf F Y ∧ F ≠ G ∧ F ≠ Y) ∨
      (∃ H, IsFaceOf H G ∧ H ≠ G ∧ F = convexHull ℝ (insert w H)) ∨ F = X := by
  constructor
  · intro hF
    by_cases hwF : w ∈ F
    · by_cases hFX : F = X
      · exact Or.inr (Or.inr hFX)
      obtain ⟨hsub, hne⟩ := h.inter_subset_facet ⟨F, hF⟩ hwF hFX
      refine Or.inr (Or.inl ⟨F ∩ Y, ?_, hne, h.eq_convexHull_insert_inter hF hwF⟩)
      exact (hF.inter_of_subset h.polytopeSet.convex h.subset).of_subset h.isFaceOf_facet hsub
    · refine Or.inl ⟨h.isFaceOf_of_notMem hF hwF, ?_, ?_⟩
      · rintro rfl
        exact h.not_isFaceOf_facet hF
      · rintro rfl
        exact h.not_isFaceOf_self hF
  · rintro (⟨hFY, hFG, hFY'⟩ | ⟨H, hH, hHG, rfl⟩ | rfl)
    · exact h.isFaceOf_of_ne ⟨F, hFY⟩ hFG hFY'
    · exact h.isFaceOf_convexHull_insert hH hHG
    · exact IsFaceOf.self h.polytopeSet_self.convex

end IsStacking

end KalaiD5
