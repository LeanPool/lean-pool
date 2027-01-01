/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.HyperplaneSection.Count
public import LeanPool.KalaiD5.Geometry.Central
public import LeanPool.KalaiD5.Geometry.VertexCut
public import LeanPool.KalaiD5.Geometry.Edge
public import LeanPool.KalaiD5.Geometry.FaceInputs

/-!
# The central-section facet bound

* `PolytopeSet.faceCount_add_two_mul_le_natCard_pos`: if `g > 0` on a nonempty face
  `F` of a polytope `X`, there are at least `s(F) + 2k` nonempty faces of `X` on which `g > 0`,
  where `k` is the number of positive vertices outside `F`. They are the nonempty faces of `F`, the
  `k` positive vertices outside `F`, and `k` edges not in `F`: each positive vertex outside `F` is
  sent to its first edge on a path to `V(F)` of the positive vertex graph, the path being chosen by
  a distance function that drops along it (`exists_nat_next`).
* `CentralAt.two_mul_ncard_extremePoints_le_of_isFaceOf`: `2 f₀(F) ≤ f₀(P)` for a proper face `F`
  of a centred polytope, since `F` and `-F` are disjoint (`CentralAt.inter_neg_eq_empty`). The
  pieces are public for reuse: `V(F) ∪ -V(F) ⊆ V(P)`
  (`CentralAt.extremePoints_union_neg_subset_of_isFaceOf`), disjointness
  (`CentralAt.disjoint_extremePoints_neg_of_isFaceOf`) and the count `2 f₀(F)`
  (`CentralAt.ncard_extremePoints_union_neg_of_isFaceOf`).
* `CentralAt.exists_section_facet_bound`: a functional `g` that is
  nonzero on every vertex and positive on `F` (a small perturbation of a supporting functional
  of `F`, made injective on the vertices) satisfies the bound the bound.

Every count involving a subtraction is in `ℤ`. Everything here is general: no dimension is fixed.
-/

@[expose] public section

open Set

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### A distance function toward a target set -/

/-- The sets of points at relation-distance at most `n` from `T`. -/
private def layer {α : Type*} (R : α → α → Prop) (T : Set α) : ℕ → Set α
  | 0 => T
  | n + 1 => layer R T n ∪ {u | ∃ w ∈ layer R T n, R u w}

/-- If every point of `S` reaches `T` along `R`, there is a `ℕ`-valued function such that every
point of `S` outside `T` has an `R`-successor with a strictly smaller value. -/
private theorem exists_nat_next {α : Type*} (R : α → α → Prop) (T S : Set α)
    (h : ∀ u ∈ S, ∃ v ∈ T, Relation.ReflTransGen R u v) :
    ∃ d : α → ℕ, ∀ u ∈ S, u ∉ T → ∃ w, R u w ∧ d w < d u := by
  classical
  have hreach : ∀ u, (∃ v ∈ T, Relation.ReflTransGen R u v) → ∃ n, u ∈ layer R T n := by
    rintro u ⟨v, hv, huv⟩
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hv⟩
    | head hab _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, hn, hab⟩⟩
  refine ⟨fun u ↦ if h : ∃ n, u ∈ layer R T n then Nat.find h else 0, fun u hu huT ↦ ?_⟩
  have hex := hreach u (h u hu)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ huT ?_
    have := Nat.find_spec hex
    rwa [h0] at this
  have hspec : u ∈ layer R T (m + 1) := hm ▸ Nat.find_spec hex
  have hmin : u ∉ layer R T m := Nat.find_min hex (by omega)
  obtain ⟨w, hw, huw⟩ : ∃ w ∈ layer R T m, R u w := by
    rcases hspec with h' | h'
    · exact absurd h' hmin
    · exact h'
  refine ⟨w, huw, ?_⟩
  have hwex : ∃ n, w ∈ layer R T n := ⟨m, hw⟩
  change (if h : ∃ n, w ∈ layer R T n then Nat.find h else 0) <
    if h : ∃ n, u ∈ layer R T n then Nat.find h else 0
  simp only [hwex, hex, dite_true, hm]
  have := Nat.find_min' hwex hw
  omega

/-! ### The faces on which a functional is positive -/

namespace PolytopeSet

/-- Every positive vertex outside a face `F` on which `g > 0` has a *next* vertex: an edge of `X`
to a positive vertex that is strictly closer to `V(F)` for a suitable `ℕ`-valued distance `d`
(paths exist by `reflTransGen_isEdge_of_lt` with `μ = g`, `t = 0`). -/
private theorem exists_next_edge (hX : PolytopeSet X) {F : Set E} (hF : IsFaceOf F X)
    (hFne : F.Nonempty) {g : Module.Dual ℝ E} (hFg : ∀ x ∈ F, 0 < g x) :
    ∃ (nxt : E → E) (d : E → ℕ), ∀ u ∈ Set.extremePoints ℝ X, 0 < g u → u ∉ F →
      IsEdge X u (nxt u) ∧ 0 < g (nxt u) ∧ d (nxt u) < d u := by
  classical
  obtain ⟨v₀, hv₀⟩ := (hF.polytopeSet hX).extremePoints_nonempty hFne
  have hv₀' : v₀ ∈ F ∩ Set.extremePoints ℝ X := hF.extremePoints_eq ▸ hv₀
  obtain ⟨d, hd⟩ := exists_nat_next (fun a b ↦ IsEdge X a b ∧ 0 < g a ∧ 0 < g b)
    (Set.extremePoints ℝ F) {w | w ∈ Set.extremePoints ℝ X ∧ 0 < g w}
    (fun u hu ↦ ⟨v₀, hv₀, hX.reflTransGen_isEdge_of_lt g 0 hu.1 hv₀'.2 hu.2 (hFg _ hv₀'.1)⟩)
  have hex : ∀ u, ∃ w, u ∈ Set.extremePoints ℝ X → 0 < g u → u ∉ F →
      (IsEdge X u w ∧ 0 < g u ∧ 0 < g w) ∧ d w < d u := by
    intro u
    by_cases h : u ∈ Set.extremePoints ℝ X ∧ 0 < g u ∧ u ∉ F
    · obtain ⟨w, hw⟩ := hd u ⟨h.1, h.2.1⟩ fun hu ↦ h.2.2 (extremePoints_subset hu)
      exact ⟨w, fun _ _ _ ↦ hw⟩
    · exact ⟨u, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ h⟩
  choose nxt hnxt using hex
  exact ⟨nxt, d, fun u hu hgu huF ↦
    ⟨(hnxt u hu hgu huF).1.1, (hnxt u hu hgu huF).1.2.2, (hnxt u hu hgu huF).2⟩⟩

/-- **Positive faces** If `g > 0` on a nonempty face `F` of a polytope `X`, then the
number of nonempty faces of `X` on which `g > 0` is at least `s(F) + 2k`, where `k` is the number
of positive vertices of `X` outside `F`, that is `|{w ∈ V(X) | 0 < g w}| - |V(F)|`. The faces are
the nonempty faces of `F`, the `k` positive vertices outside `F`, and `k` edges not in `F`. -/
theorem faceCount_add_two_mul_le_natCard_pos (hX : PolytopeSet X) {F : Set E} (hF : IsFaceOf F X)
    (hFne : F.Nonempty) {g : Module.Dual ℝ E} (hFg : ∀ x ∈ F, 0 < g x) :
    (faceCount F : ℤ) +
        2 * (({w | w ∈ Set.extremePoints ℝ X ∧ 0 < g w}.ncard : ℤ) -
          (Set.extremePoints ℝ F).ncard) ≤
      Nat.card {K : Face X // (K : Set E).Nonempty ∧ ∀ x ∈ (K : Set E), 0 < g x} := by
  classical
  have hfin := hX.finite_face
  obtain ⟨nxt, d, hnxt⟩ := hX.exists_next_edge hF hFne hFg
  set W : Set E := {w | w ∈ Set.extremePoints ℝ X ∧ 0 < g w} with hW
  set Wo : Set E := W \ F with hWo
  have hWfin : W.Finite := hX.extremePoints_finite.subset fun w hw ↦ hw.1
  -- the number `k` of positive vertices outside `F`
  have hk : (W.ncard : ℤ) - (Set.extremePoints ℝ F).ncard = Wo.ncard := by
    have hsub : Set.extremePoints ℝ F ⊆ W := fun w hw ↦ by
      rw [hF.extremePoints_eq] at hw
      exact ⟨hw.2, hFg _ hw.1⟩
    have hdiff : Wo = W \ Set.extremePoints ℝ F := by
      ext w
      simp only [hWo, hF.extremePoints_eq, mem_sdiff, mem_inter_iff, not_and]
      exact ⟨fun h ↦ ⟨h.1, fun h' ↦ absurd h' h.2⟩, fun h ↦ ⟨h.1, fun h' ↦ h.2 h' h.1.1⟩⟩
    rw [hdiff, Set.ncard_sdiff hsub (hF.polytopeSet hX).extremePoints_finite]
    have := Set.ncard_le_ncard hsub hWfin
    omega
  have hseg : ∀ u : Wo, IsEdge X u (nxt u) := fun u ↦
    (hnxt u u.property.1.1 u.property.1.2 u.property.2).1
  have hpos_seg : ∀ u : Wo, ∀ x ∈ segment ℝ (u : E) (nxt u), 0 < g x := fun u x hx ↦
    (convex_halfSpace_gt g.isLinear 0).segment_subset (show 0 < g u from u.property.1.2)
      (hnxt u u.property.1.1 u.property.1.2 u.property.2).2.1 hx
  -- the three families of positive faces
  let f₁ : {K : Face F // (K : Set E).Nonempty} →
      {K : Face X // (K : Set E).Nonempty ∧ ∀ x ∈ (K : Set E), 0 < g x} := fun K ↦
    ⟨Face.ofFace ⟨F, hF⟩ K.val, K.property, fun x hx ↦ hFg x (K.val.isFaceOf.isExtreme.subset hx)⟩
  let f₂ : Wo → {K : Face X // (K : Set E).Nonempty ∧ ∀ x ∈ (K : Set E), 0 < g x} := fun u ↦
    ⟨⟨{(u : E)}, convex_singleton _, isExtreme_singleton.2 u.property.1.1⟩, singleton_nonempty _,
      fun x hx ↦ by rw [mem_singleton_iff.1 hx]; exact u.property.1.2⟩
  let f₃ : Wo → {K : Face X // (K : Set E).Nonempty ∧ ∀ x ∈ (K : Set E), 0 < g x} := fun u ↦
    ⟨⟨segment ℝ (u : E) (nxt u), (isEdge_iff_isFaceOf_segment.1 (hseg u)).2⟩,
      ⟨u, left_mem_segment ℝ _ _⟩, hpos_seg u⟩
  have hinj : Function.Injective (Sum.elim (Sum.elim f₁ f₂) f₃) := by
    -- a face of `F` is neither the vertex nor the edge of a positive vertex outside `F`
    have hKv : ∀ (K : {K : Face F // (K : Set E).Nonempty}) (u : Wo),
        (K.val : Set E) = {(u : E)} → False := fun K u e ↦
      u.property.2 (K.val.isFaceOf.isExtreme.subset (show (u : E) ∈ (K.val : Set E) by
        rw [e]; exact mem_singleton _))
    have hKs : ∀ (K : {K : Face F // (K : Set E).Nonempty}) (u : Wo),
        (K.val : Set E) = segment ℝ (u : E) (nxt u) → False := fun K u e ↦
      u.property.2 (K.val.isFaceOf.isExtreme.subset (show (u : E) ∈ (K.val : Set E) by
        rw [e]; exact left_mem_segment ℝ _ _))
    have hne : ∀ u : Wo, (u : E) ≠ nxt u := fun u ↦ (isEdge_iff_isFaceOf_segment.1 (hseg u)).1
    -- a vertex is not an edge, since the endpoints of an edge are distinct
    have hvs : ∀ u u' : Wo, ({(u : E)} : Set E) = segment ℝ (u' : E) (nxt u') → False := by
      intro u u' e
      have h1 : (u' : E) ∈ ({(u : E)} : Set E) := e ▸ left_mem_segment ℝ _ _
      have h2 : nxt u' ∈ ({(u : E)} : Set E) := e ▸ right_mem_segment ℝ _ _
      exact hne u' ((mem_singleton_iff.1 h1).trans (mem_singleton_iff.1 h2).symm)
    -- the chosen edges are distinct: the distance `d` drops along each of them
    have hee : ∀ u u' : Wo, segment ℝ (u : E) (nxt u) = segment ℝ (u' : E) (nxt u') → u = u' := by
      intro u u' e
      have h4 := congrArg (Set.extremePoints ℝ) e
      rw [extremePoints_segment, extremePoints_segment] at h4
      rcases Set.pair_eq_pair_iff.1 h4 with ⟨h5, -⟩ | ⟨h5, h6⟩
      · exact Subtype.ext h5
      · have a1 := (hnxt u u.property.1.1 u.property.1.2 u.property.2).2.2
        have a2 := (hnxt u' u'.property.1.1 u'.property.1.2 u'.property.2).2.2
        rw [h6, h5] at a1
        omega
    rintro ((K | u) | v) ((K' | u') | v') h <;>
      have h' := congrArg (fun z ↦ ((z.val : Face X) : Set E)) h
    · have e : (K.val : Set E) = K'.val := h'
      rw [Subtype.ext (SetLike.coe_injective e)]
    · exact (hKv K u' h').elim
    · exact (hKs K v' h').elim
    · exact (hKv K' u h'.symm).elim
    · have e : (u : E) = u' := singleton_eq_singleton_iff.1 h'
      rw [Subtype.ext e]
    · exact (hvs u v' h').elim
    · exact (hKs K' v h'.symm).elim
    · exact (hvs u' v h'.symm).elim
    · rw [hee v v' h']
  have hle := Nat.card_le_card_of_injective _ hinj
  have hWofin : Finite Wo := (hWfin.subset sdiff_subset).to_subtype
  have := (hF.polytopeSet hX).finite_face
  rw [Nat.card_sum, Nat.card_sum, Nat.card_coe_set_eq] at hle
  rw [hk]
  rw [faceCount]
  omega

end PolytopeSet

/-! ### Vertices of a face of a centred polytope -/

namespace CentralAt

variable {P F : Set E}

/-- The vertices of a face `F` of a polytope `P` centred at `0`, and their negatives, are vertices
of `P`. -/
theorem extremePoints_union_neg_subset_of_isFaceOf (hc : CentralAt 0 P) (hF : IsFaceOf F P) :
    Set.extremePoints ℝ F ∪ -Set.extremePoints ℝ F ⊆ Set.extremePoints ℝ P := by
  have hsub : Set.extremePoints ℝ F ⊆ Set.extremePoints ℝ P := by
    rw [hF.extremePoints_eq]; exact inter_subset_right
  refine union_subset hsub ?_
  rw [← hc.neg_extremePoints]
  exact neg_subset_neg.2 hsub

/-- For a proper face `F` of a polytope `P` centred at `0`, the vertices of `F` and those of `-F`
are disjoint, because `F ∩ -F = ∅` (`CentralAt.inter_neg_eq_empty`). -/
theorem disjoint_extremePoints_neg_of_isFaceOf (hc : CentralAt 0 P) (hF : IsFaceOf F P)
    (hFP : F ≠ P) : Disjoint (Set.extremePoints ℝ F) (-Set.extremePoints ℝ F) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have : x ∈ F ∩ -F :=
    ⟨hx.1.1, by simpa using (show -x ∈ Set.extremePoints ℝ F from hx.2).1⟩
  rw [hc.inter_neg_eq_empty hF hFP] at this
  exact this

/-- For a proper face `F` of a polytope `P` centred at `0`, `V(F) ∪ -V(F)` has `2 f₀(F)`
elements. -/
theorem ncard_extremePoints_union_neg_of_isFaceOf (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hF : IsFaceOf F P) (hFP : F ≠ P) :
    (Set.extremePoints ℝ F ∪ -Set.extremePoints ℝ F).ncard =
      2 * (Set.extremePoints ℝ F).ncard := by
  have hfinF : (Set.extremePoints ℝ F).Finite := hP.extremePoints_finite.subset
    (subset_union_left.trans (extremePoints_union_neg_subset_of_isFaceOf hc hF))
  rw [Set.ncard_union_eq (disjoint_extremePoints_neg_of_isFaceOf hc hF hFP) hfinF hfinF.neg,
    ← Set.image_neg_eq_neg, Set.ncard_image_of_injective _ neg_injective]
  ring

/-- **A proper face has at most half the vertices**: for a polytope `P` centred at
`0` and a proper face `F`, the vertices of `F` and of `-F` are `2 f₀(F)` distinct vertices of `P`,
because `F ∩ -F = ∅` (`CentralAt.inter_neg_eq_empty`). -/
theorem two_mul_ncard_extremePoints_le_of_isFaceOf (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hF : IsFaceOf F P) (hFP : F ≠ P) :
    2 * (Set.extremePoints ℝ F).ncard ≤ (Set.extremePoints ℝ P).ncard := by
  rw [← ncard_extremePoints_union_neg_of_isFaceOf hP hc hF hFP]
  exact Set.ncard_le_ncard (extremePoints_union_neg_subset_of_isFaceOf hc hF)
    hP.extremePoints_finite

/-- A small perturbation `ψ + ε μ` of `ψ` stays positive at the finitely many points of `T` where
`ψ` is positive, and vanishes at no point of the finite set `V` on which `μ` has no zero
("sufficiently close to a supporting functional"). -/
private theorem exists_perturb {V T : Set E} (hV : V.Finite) (hT : T ⊆ V)
    (ψ μ : Module.Dual ℝ E) (hμ : ∀ w ∈ V, μ w ≠ 0) (hψ : ∀ w ∈ T, 0 < ψ w) :
    ∃ g : Module.Dual ℝ E, (∀ w ∈ V, g w ≠ 0) ∧ ∀ w ∈ T, 0 < g w := by
  classical
  -- the parameters `ε` with `ψ w + ε μ w = 0` for some vertex `w`
  set B : Set ℝ := (fun w ↦ -ψ w / μ w) '' V with hB
  have hBfin : B.Finite := hV.image _
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ w ∈ T, 0 < ψ w + ε * μ w := by
    rw [Filter.eventually_all_finite (hV.subset hT)]
    intro w hw
    have hcont : ContinuousAt (fun ε : ℝ ↦ ψ w + ε * μ w) 0 := by fun_prop
    have := hcont.eventually (lt_mem_nhds (a := 0) (by simpa using hψ w hw))
    exact nhdsWithin_le_nhds this
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∉ B := by
    have hcl : IsClosed (B \ {0}) := (hBfin.subset sdiff_subset).isClosed
    have h0 : (0 : ℝ) ∈ (B \ {0})ᶜ := fun h ↦ h.2 rfl
    have := nhdsWithin_le_nhds (s := Set.Ioi 0) (hcl.isOpen_compl.mem_nhds h0)
    filter_upwards [this, self_mem_nhdsWithin] with ε hε hε0 hεB
    exact hε ⟨hεB, ne_of_gt hε0⟩
  obtain ⟨ε, hε1, hε2⟩ := (h1.and h2).exists
  refine ⟨ψ + ε • μ, fun w hw h ↦ ?_, fun w hw ↦ by simpa using hε1 w hw⟩
  refine hε2 ⟨w, hw, ?_⟩
  have h' : ψ w + ε * μ w = 0 := by simpa using h
  have := hμ w hw
  field_simp
  linarith

/-- **Central-section facet bound**: let `F` be a nonempty proper
face of a polytope `P` centred at `0`. There is a functional `g`, nonzero on every vertex of `P` and
positive on `F`, such that the central section `P ∩ ker g` satisfies
`s(P) ≥ s(P ∩ ker g) + 2 s(F) + 2 f₀(P) - 4 f₀(F)`. Here `g` is a perturbation of a functional
exposing `F`, and half of the vertices are positive by antipodality. -/
theorem exists_section_facet_bound (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hF : IsFaceOf F P) (hFne : F.Nonempty) (hFP : F ≠ P) :
    ∃ g : Module.Dual ℝ E, (∀ w ∈ Set.extremePoints ℝ P, g w ≠ 0) ∧ (∀ x ∈ F, 0 < g x) ∧
      (faceCount (P ∩ {x | g x = 0}) : ℤ) + 2 * faceCount F + 2 * (Set.extremePoints ℝ P).ncard -
        4 * (Set.extremePoints ℝ F).ncard ≤ faceCount P := by
  classical
  obtain ⟨x₀, hx₀⟩ := hFne
  have hPne : P.Nonempty := ⟨x₀, hF.isExtreme.subset hx₀⟩
  have h0F : (0 : E) ∉ F := fun h ↦ hFP (hc.eq_of_zero_mem hF h)
  have hP0 : P ≠ {0} := fun h ↦ h0F (by
    have : x₀ = 0 := by simpa [h] using hF.isExtreme.subset hx₀
    exact this ▸ hx₀)
  have hV0 : (0 : E) ∉ Set.extremePoints ℝ P := hc.zero_notMem_extremePoints hP0
  have hVfin := hP.extremePoints_finite
  -- a functional exposing `F`, positive on `F` because `0 ∈ P` is not in `F`
  obtain ⟨ψ, hψ⟩ := hF.exists_eq_argmax hP ⟨x₀, hx₀⟩
  have hψpos : ∀ x ∈ F, 0 < ψ x := by
    intro x hx
    have hx' : x ∈ {x ∈ P | ∀ y ∈ P, ψ y ≤ ψ x} := hψ ▸ hx
    have h0P : (0 : E) ∈ P := CentralAt.center_mem hP.convex hPne hc
    refine lt_of_le_of_ne (by simpa using hx'.2 0 h0P) fun h ↦ h0F ?_
    rw [hψ]
    exact ⟨h0P, fun y hy ↦ by simpa [← h] using hx'.2 y hy⟩
  -- a functional injective on the vertices and `0`, so nonzero on the vertices
  obtain ⟨μ, hμ⟩ := exists_dual_injOn_of_finite (hVfin.insert 0)
  have hμne : ∀ w ∈ Set.extremePoints ℝ P, μ w ≠ 0 := fun w hw h ↦
    hV0 ((hμ (mem_insert_of_mem _ hw) (mem_insert _ _) (h.trans (map_zero μ).symm)) ▸ hw)
  have hVF : Set.extremePoints ℝ F ⊆ Set.extremePoints ℝ P := by
    rw [hF.extremePoints_eq]; exact inter_subset_right
  obtain ⟨g, hg0, hgV⟩ := exists_perturb hVfin hVF ψ μ hμne fun w hw ↦
    hψpos w (extremePoints_subset hw)
  have hgF : ∀ x ∈ F, 0 < g x := by
    intro x hx
    have := convexHull_min (t := {x | 0 < g x}) (s := Set.extremePoints ℝ F) hgV
      (convex_halfSpace_gt g.isLinear 0)
    rw [(hF.polytopeSet hP).convexHull_extremePoints] at this
    exact this hx
  refine ⟨g, hg0, hgF, ?_⟩
  -- half of the vertices are positive
  set V := Set.extremePoints ℝ P with hV
  set W : Set E := {w | w ∈ V ∧ 0 < g w} with hW
  have hWfin : W.Finite := hVfin.subset fun w hw ↦ hw.1
  have hNeg : {w | w ∈ V ∧ g w < 0} = (fun x ↦ -x) '' W := by
    ext w
    refine ⟨fun hw ↦ ⟨-w, ⟨?_, by simpa using hw.2⟩, neg_neg w⟩, ?_⟩
    · have : w ∈ -V := by rw [hc.neg_extremePoints]; exact hw.1
      simpa using this
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, by simpa using hx.2⟩
      have : -x ∈ -V := Set.neg_mem_neg.2 hx.1
      rwa [hc.neg_extremePoints] at this
  have hVsplit : V = W ∪ {w | w ∈ V ∧ g w < 0} := by
    ext w
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
    rcases lt_or_gt_of_ne (hg0 w hw) with h | h
    · exact Or.inr ⟨hw, h⟩
    · exact Or.inl ⟨hw, h⟩
  have hdisj : Disjoint W {w | w ∈ V ∧ g w < 0} :=
    Set.disjoint_left.2 fun w hw hw' ↦ (hw.2.trans hw'.2).false
  have hhalf : 2 * W.ncard = V.ncard := by
    have h1 : V.ncard = W.ncard + ((fun x ↦ -x) '' W).ncard := by
      rw [← hNeg, ← Set.ncard_union_eq hdisj hWfin
        (hNeg ▸ hWfin.image _), ← hVsplit]
    rw [h1, Set.ncard_image_of_injective _ neg_injective]
    ring
  -- combine the count of positive faces with the section count
  have hpos := hP.faceCount_add_two_mul_le_natCard_pos hF ⟨x₀, hx₀⟩ hgF
  have hcount := CentralAt.faceCount_eq_two_mul_add_faceCount_inter_ker hP hc hg0
  have hcount' : (faceCount P : ℤ) = 2 * (Nat.card {K : Face P // (K : Set E).Nonempty ∧
      ∀ x ∈ (K : Set E), 0 < g x} : ℤ) + faceCount (P ∩ {x | g x = 0}) := by
    exact_mod_cast hcount
  have hhalf' : (2 : ℤ) * W.ncard = V.ncard := by exact_mod_cast hhalf
  linarith

end CentralAt

end KalaiD5
