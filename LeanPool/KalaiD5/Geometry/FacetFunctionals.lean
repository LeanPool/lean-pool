/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.AffineTransport
public import LeanPool.KalaiD5.Geometry.Facet
public import LeanPool.KalaiD5.Geometry.SupportFunctionals
public import LeanPool.KalaiD5.Counting.FlagTransport

/-!
# Exposing functionals of facets

Beyond/beneath conditions are stated with facet-exposing functionals, so no normal vector is
chosen.

For a polytope `Y` in a real vector space `E` (no finite-dimensionality is assumed), write
`d = finrank ℝ (vectorSpan ℝ Y)` and `Y^φ = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y}`. A facet is a `Face Y`
of rank `d`; it is exposed by `φ` when it equals `Y^φ`.
* `PolytopeSet.exists_pos_sub_eq_mul_sub_of_facet` (a): two functionals exposing the same facet
  agree up to a positive scale on `aff Y`, after recentring on the facet. The proof decomposes
  `vectorSpan ℝ Y` as `vectorSpan ℝ K ⊔ ℝ (y₀ - k₀)`.
* `PolytopeSet.mem_of_forall_facet` (b): the relative facet description. It is
  `PolytopeSet.mem_iff_forall_facet_level` transported to the full-dimensional preimage in
  `vectorSpan ℝ Y` (`PolytopeSet.exists_injective_fullDim_preimage`), recentred at a core point.
* `PolytopeSet.exists_lt_of_forall_facet_supset` (c): if a point of `aff Y` is strictly beneath
  every facet containing the face `Y^ψ`, it is strictly beneath `Y^ψ`. A barycentre `b` of the face
  and a small step `p = b + ε (x - b)` put `p` in `Y` by (b) and off the facet above the face.
-/

@[expose] public section

open Set Filter Topology

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Y : Set E}

/-! ### (a): uniqueness up to scale -/

/-- A functional that is constant on `K` vanishes on the direction `vectorSpan ℝ K`. -/
private theorem map_eq_zero_of_mem_vectorSpan {K : Set E} (φ : Module.Dual ℝ E) {c : ℝ}
    (hφ : ∀ k ∈ K, φ k = c) {u : E} (hu : u ∈ vectorSpan ℝ K) : φ u = 0 := by
  have h : vectorSpan ℝ K ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [hφ a ha, hφ b hb]
  exact h hu

/-- Uniqueness up to scale: two functionals exposing the
same facet `K` of a polytope `Y` differ on `aff Y`, relative to the values on `K`, by a positive
factor. -/
theorem PolytopeSet.exists_pos_sub_eq_mul_sub_of_facet (hY : PolytopeSet Y) (K : Face Y)
    (hK : K.rank = Module.finrank ℝ (vectorSpan ℝ Y)) {φ ψ : Module.Dual ℝ E}
    (hφ : (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y})
    (hψ : (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, ψ y' ≤ ψ y}) :
    ∃ t : ℝ, 0 < t ∧ ∀ k ∈ (K : Set E), ∀ x ∈ affineSpan ℝ Y, ψ x - ψ k = t * (φ x - φ k) := by
  rcases (K : Set E).eq_empty_or_nonempty with hKe | ⟨k₀, hk₀⟩
  · exact ⟨1, one_pos, fun k hk ↦ by simp [hKe] at hk⟩
  have hφm : ∀ k ∈ (K : Set E), k ∈ Y ∧ ∀ y' ∈ Y, φ y' ≤ φ k := fun k hk ↦ by
    rw [hφ] at hk; exact hk
  have hψm : ∀ k ∈ (K : Set E), k ∈ Y ∧ ∀ y' ∈ Y, ψ y' ≤ ψ k := fun k hk ↦ by
    rw [hψ] at hk; exact hk
  have hφc : ∀ k ∈ (K : Set E), φ k = φ k₀ := fun k hk ↦
    le_antisymm ((hφm k₀ hk₀).2 k (hφm k hk).1) ((hφm k hk).2 k₀ (hφm k₀ hk₀).1)
  have hψc : ∀ k ∈ (K : Set E), ψ k = ψ k₀ := fun k hk ↦
    le_antisymm ((hψm k₀ hk₀).2 k (hψm k hk).1) ((hψm k hk).2 k₀ (hψm k₀ hk₀).1)
  have hk₀Y : k₀ ∈ Y := (hφm k₀ hk₀).1
  have := hY.finiteDimensional_vectorSpan
  have hrk := Face.rank_eq_finrank_vectorSpan_add_one K ⟨k₀, hk₀⟩
  -- a point `y₀ ∈ Y \ K`
  obtain ⟨y₀, hy₀Y, hy₀K⟩ : ∃ y₀ ∈ Y, y₀ ∉ (K : Set E) := by
    by_contra hcon
    have hKY : (K : Set E) = Y := Subset.antisymm K.isFaceOf.isExtreme.subset fun y hy ↦
      by_contra fun h ↦ hcon ⟨y, hy, h⟩
    rw [hKY] at hrk
    omega
  have hy₀lt : ∀ {χ : Module.Dual ℝ E}, (∀ k ∈ (K : Set E), k ∈ Y ∧ ∀ y' ∈ Y, χ y' ≤ χ k) →
      (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, χ y' ≤ χ y} → χ y₀ - χ k₀ < 0 := by
    intro χ hχ hχK
    obtain ⟨y', hy', hlt⟩ : ∃ y' ∈ Y, χ y₀ < χ y' := by
      by_contra h1
      exact hy₀K (by rw [hχK]; exact ⟨hy₀Y, fun y' hy' ↦ not_lt.1 fun h ↦ h1 ⟨y', hy', h⟩⟩)
    linarith [(hχ k₀ hk₀).2 y' hy']
  -- `y₀ - k₀` is not in the direction of `K`
  have hnot : y₀ - k₀ ∉ vectorSpan ℝ (K : Set E) := by
    intro h
    apply hy₀K
    have hmem : y₀ ∈ affineSpan ℝ (K : Set E) := by
      have := AffineSubspace.vadd_mem_of_mem_direction
        (by rwa [direction_affineSpan] : y₀ - k₀ ∈ (affineSpan ℝ (K : Set E)).direction)
        (subset_affineSpan ℝ _ hk₀)
      simpa using this
    have e : (K : Set E) = Y ∩ (affineSpan ℝ (K : Set E) : Set E) :=
      K.isFaceOf.eq_inter_affineSpan hY
    rw [e]
    exact ⟨hy₀Y, hmem⟩
  have hspan : vectorSpan ℝ (K : Set E) ⊔ ℝ ∙ (y₀ - k₀) = vectorSpan ℝ Y := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le (vectorSpan_mono ℝ K.isFaceOf.isExtreme.subset)
        ((Submodule.span_singleton_le_iff_mem _ _).2 (vsub_mem_vectorSpan ℝ hy₀Y hk₀Y))
    · have hne : y₀ - k₀ ≠ 0 := fun h ↦ hnot (h ▸ zero_mem _)
      have hdisj : Disjoint (vectorSpan ℝ (K : Set E)) (ℝ ∙ (y₀ - k₀)) := by
        rw [Submodule.disjoint_span_singleton' hne]
        exact fun h ↦ absurd h hnot
      have hfin : FiniteDimensional ℝ (vectorSpan ℝ (K : Set E)) :=
        Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ K.isFaceOf.isExtreme.subset)
      have := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (K : Set E)) (ℝ ∙ (y₀ - k₀))
      rw [hdisj.eq_bot, finrank_bot, finrank_span_singleton hne] at this
      omega
  have ha := hy₀lt hφm hφ
  have hb := hy₀lt hψm hψ
  refine ⟨(ψ y₀ - ψ k₀) / (φ y₀ - φ k₀), div_pos_of_neg_of_neg hb ha, fun k hk x hx ↦ ?_⟩
  have hxk : x - k₀ ∈ vectorSpan ℝ Y := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ _ hk₀Y)
  rw [← hspan, Submodule.mem_sup] at hxk
  obtain ⟨u, hu, v, hv, huv⟩ := hxk
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have hx' : x = k₀ + (u + s • (y₀ - k₀)) := by rw [huv]; abel
  have hφu := map_eq_zero_of_mem_vectorSpan φ hφc hu
  have hψu := map_eq_zero_of_mem_vectorSpan ψ hψc hu
  have e1 : ψ x - ψ k = s * (ψ y₀ - ψ k₀) := by
    rw [hψc k hk, hx']; simp only [map_add, map_smul, map_sub, hψu, smul_eq_mul]; ring
  have e2 : φ x - φ k = s * (φ y₀ - φ k₀) := by
    rw [hφc k hk, hx']; simp only [map_add, map_smul, map_sub, hφu, smul_eq_mul]; ring
  rw [e1, e2]
  have ha' : φ y₀ - φ k₀ ≠ 0 := ha.ne
  field_simp

/-! ### (b): the facet description, relative form -/

/-- The facet description of a polytope relative to its affine span: a point `x` of `aff Y` lies in
`Y` as soon as, for every facet `K` and every functional `φ` exposing `K`, some `y ∈ Y` has
`φ x ≤ φ y`. -/
theorem PolytopeSet.mem_of_forall_facet (hY : PolytopeSet Y) {x : E} (hx : x ∈ affineSpan ℝ Y)
    (h : ∀ K : Face Y, K.rank = Module.finrank ℝ (vectorSpan ℝ Y) → ∀ φ : Module.Dual ℝ E,
      (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y} → ∃ y ∈ Y, φ x ≤ φ y) : x ∈ Y := by
  have hne : Y.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    rw [hcon, AffineSubspace.span_empty] at hx
    exact hx
  obtain ⟨p, hp⟩ := hne
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (vectorSpan ℝ Y)) with hd | hd
  · -- `d = 0`: `aff Y` is a point
    have := hY.finiteDimensional_vectorSpan
    have hbot : vectorSpan ℝ Y = ⊥ := Submodule.finrank_eq_zero.1 hd
    have hxp : x -ᵥ p ∈ vectorSpan ℝ Y := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ _ hp)
    rw [hbot, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hxp
    rwa [hxp]
  have := hY.finiteDimensional_vectorSpan
  -- the full-dimensional preimage in `vectorSpan ℝ Y`, recentred at a core point
  obtain ⟨T, hT, hTY, hYp, hfull⟩ := hY.exists_injective_fullDim_preimage ⟨p, hp⟩
  obtain ⟨c, -, hc⟩ := hYp.exists_core hfull
  let T' : vectorSpan ℝ Y →ᵃ[ℝ] E :=
    T.comp (AffineEquiv.constVAdd ℝ (vectorSpan ℝ Y) c).toAffineMap
  have hT'z : ∀ z, T' z = T (c + z) := fun z ↦ rfl
  have hinj : Function.Injective T' := fun a b hab ↦
    add_left_cancel (hT (by rw [← hT'z, ← hT'z]; exact hab))
  have hrange : Y ⊆ range T' := by
    intro y hy
    rw [← hTY] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z - c, by rw [hT'z, add_sub_cancel]⟩
  have hY'' : PolytopeSet (T' ⁻¹' Y) := hY.preimage_of_injective T' hinj hrange
  have hcore : ∀ z : vectorSpan ℝ Y, ∃ t : ℝ, 0 < t ∧ t • z ∈ T' ⁻¹' Y := by
    intro z
    obtain ⟨t, ht, hz⟩ := hc z
    refine ⟨t, ht, ?_⟩
    have : T (c + t • z) ∈ T '' (T ⁻¹' Y) := ⟨_, hz, rfl⟩
    rwa [hTY] at this
  obtain ⟨z, -, rfl⟩ : ∃ z ∈ (⊤ : AffineSubspace ℝ (vectorSpan ℝ Y)), T' z = x := by
    have : affineSpan ℝ Y ≤ AffineSubspace.map T' ⊤ :=
      affineSpan_le.2 (by simpa [AffineSubspace.coe_map] using hrange)
    exact AffineSubspace.mem_map.1 (this hx)
  change z ∈ T' ⁻¹' Y
  rw [hY''.mem_iff_forall_facet_level hcore]
  intro G φ'' hG hφ'' hGeq
  have hGne : (G : Set (vectorSpan ℝ Y)).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hG]
    exact hd.ne'
  obtain ⟨g, hg⟩ := hGne
  have hg' : g ∈ T' ⁻¹' Y ∧ φ'' g = 1 := by rwa [hGeq] at hg
  -- extend `φ''` to `E`
  have hL : Function.Injective T'.linear := T'.linear_injective_iff.2 hinj
  obtain ⟨L', hL'⟩ := LinearMap.exists_leftInverse_of_injective T'.linear
    (LinearMap.ker_eq_bot.2 hL)
  set φ : Module.Dual ℝ E := φ'' ∘ₗ L' with hφdef
  have hφT : ∀ w, φ (T' w) = φ'' w + φ (T' 0) := fun w ↦ by
    have hw : T' w = T'.linear w + T' 0 := by
      simpa using T'.map_vadd (0 : vectorSpan ℝ Y) w
    rw [hw, map_add, hφdef, LinearMap.comp_apply, ← LinearMap.comp_apply L' T'.linear w, hL']
    simp
  -- the image of `G` is a facet of `Y` exposed by `φ`
  have hGface : IsFaceOf (T' '' (G : Set (vectorSpan ℝ Y))) Y := by
    have := (isFaceOf_image_iff_of_injective T' hinj).2 G.isFaceOf
    rwa [image_preimage_eq_of_subset hrange] at this
  let K : Face Y := ⟨T' '' (G : Set (vectorSpan ℝ Y)), hGface⟩
  have hKrank : K.rank = Module.finrank ℝ (vectorSpan ℝ Y) := by
    have h1 := Face.rank_image_of_injective T' hinj G
      ((isFaceOf_image_iff_of_injective T' hinj).2 G.isFaceOf)
    exact h1.trans hG
  have hKeq : (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y} := by
    ext y
    constructor
    · rintro ⟨g₀, hg₀, rfl⟩
      have hg₀' : g₀ ∈ T' ⁻¹' Y ∧ φ'' g₀ = 1 := by rwa [hGeq] at hg₀
      refine ⟨hg₀'.1, fun y' hy' ↦ ?_⟩
      obtain ⟨z', rfl⟩ := hrange hy'
      rw [hφT z', hφT g₀, hg₀'.2]
      linarith [hφ'' z' hy']
    · rintro ⟨hyY, hy⟩
      obtain ⟨z', rfl⟩ := hrange hyY
      have h1 := hy (T' g) hg'.1
      rw [hφT g, hφT z', hg'.2] at h1
      have h2 : φ'' z' = 1 := le_antisymm (hφ'' z' hyY) (by linarith)
      refine ⟨z', ?_, rfl⟩
      rw [hGeq]
      exact ⟨hyY, h2⟩
  obtain ⟨y, hyY, hxy⟩ := h K hKrank φ hKeq
  obtain ⟨z', rfl⟩ := hrange hyY
  rw [hφT z, hφT z'] at hxy
  linarith [hφ'' z' hyY]

/-! ### (c): faces under their facets -/

/-- A nonempty polytope `H` has a point `b` (the barycentre of a presenting finite set) such that a
functional with `φ y ≤ φ b` for all `y ∈ H` is constant on `H`. -/
private theorem PolytopeSet.exists_mem_forall_le_imp_eq {H : Set E} (hH : PolytopeSet H)
    (hne : H.Nonempty) :
    ∃ b ∈ H, ∀ φ : Module.Dual ℝ E, (∀ y ∈ H, φ y ≤ φ b) → ∀ y ∈ H, φ y = φ b := by
  classical
  obtain ⟨S, rfl⟩ := hH
  have hS : S.Nonempty := by simpa using hne
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  refine ⟨∑ v ∈ S, (S.card : ℝ)⁻¹ • v, ?_, fun φ hφ y hy ↦ ?_⟩
  · refine (convex_convexHull ℝ (S : Set E)).sum_mem (fun _ _ ↦ inv_nonneg.2 hn.le) ?_
      (fun v hv ↦ subset_convexHull ℝ _ hv)
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  · set b := ∑ v ∈ S, (S.card : ℝ)⁻¹ • v
    have hφb : φ b = (S.card : ℝ)⁻¹ * ∑ v ∈ S, φ v := by
      simp [b, map_sum, Finset.mul_sum]
    have hle : ∀ v ∈ S, φ v ≤ φ b := fun v hv ↦ hφ v (subset_convexHull ℝ _ hv)
    have heq : ∀ v ∈ S, φ v = φ b := by
      by_contra hcon
      obtain ⟨v, hv, hne⟩ := not_forall₂.1 hcon
      have hlt := Finset.sum_lt_sum hle ⟨v, hv, lt_of_le_of_ne (hle v hv) hne⟩
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have : φ b < φ b := by
        calc φ b = (S.card : ℝ)⁻¹ * ∑ v ∈ S, φ v := hφb
          _ < (S.card : ℝ)⁻¹ * (S.card * φ b) := mul_lt_mul_of_pos_left hlt (inv_pos.2 hn)
          _ = φ b := by field_simp
      exact lt_irrefl _ this
    exact convexHull_min (fun v hv ↦ heq v hv)
      (convex_hyperplane (f := φ) φ.isLinear (φ b)) hy

/-- Faces under their facets: if `x ∈ aff Y` lies strictly
below the maximum of every functional exposing a facet containing `Y^ψ`, then it lies strictly
below the maximum of `ψ`. -/
theorem PolytopeSet.exists_lt_of_forall_facet_supset (hY : PolytopeSet Y) {ψ : Module.Dual ℝ E}
    (hψ : {y ∈ Y | ∀ y' ∈ Y, ψ y' ≤ ψ y} ≠ Y) {x : E} (hx : x ∈ affineSpan ℝ Y)
    (h : ∀ K : Face Y, K.rank = Module.finrank ℝ (vectorSpan ℝ Y) →
      {y ∈ Y | ∀ y' ∈ Y, ψ y' ≤ ψ y} ⊆ (K : Set E) → ∀ φ : Module.Dual ℝ E,
      (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y} → ∃ y ∈ Y, φ x < φ y) :
    ∃ y ∈ Y, ψ x < ψ y := by
  classical
  set H := {y ∈ Y | ∀ y' ∈ Y, ψ y' ≤ ψ y} with hHdef
  have hHface : IsFaceOf H Y := isFaceOf_argmax hY.convex ψ
  have hHY : H ⊆ Y := hHface.isExtreme.subset
  have hYne : Y.Nonempty := by
    by_contra hcon
    exact hψ (Subset.antisymm hHY fun y hy ↦ (hcon ⟨y, hy⟩).elim)
  have hHne : H.Nonempty := hY.argmax_nonempty hYne ψ
  obtain ⟨b, hbH, hb⟩ := (hHface.polytopeSet hY).exists_mem_forall_le_imp_eq hHne
  have hbY : b ∈ Y := hHY hbH
  have := hY.finite_face
  -- a chosen exposing functional and a point for each exposed face
  have hex : ∀ K : Face Y, ∃ (f : Module.Dual ℝ E) (k : E),
      (∃ φ : Module.Dual ℝ E, (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y}) →
      (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, f y' ≤ f y} ∧ k ∈ (K : Set E) := fun K ↦ by
    by_cases hK : ∃ φ : Module.Dual ℝ E, (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y}
    · obtain ⟨φ, hφ⟩ := hK
      obtain ⟨k, hk⟩ := hY.argmax_nonempty hYne φ
      exact ⟨φ, k, fun _ ↦ ⟨hφ, by rw [hφ]; exact hk⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hK⟩
  choose f k hfk using hex
  -- facets that are exposed
  let Fac : Face Y → Prop := fun K ↦ K.rank = Module.finrank ℝ (vectorSpan ℝ Y) ∧
    ∃ φ : Module.Dual ℝ E, (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y}
  have hKf : ∀ K, Fac K →
      (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, f K y' ≤ f K y} ∧ k K ∈ (K : Set E) :=
    fun K hK ↦ hfk K hK.2
  have hkY : ∀ K, Fac K → k K ∈ Y := fun K hK ↦ K.isFaceOf.isExtreme.subset (hKf K hK).2
  have hKmax : ∀ K, Fac K → ∀ y ∈ Y, f K y ≤ f K (k K) := fun K hK y hy ↦ by
    have h1 := (hKf K hK).2
    rw [(hKf K hK).1] at h1
    exact h1.2 y hy
  have hKmem : ∀ K, Fac K → ∀ y ∈ Y, f K (k K) ≤ f K y → y ∈ (K : Set E) :=
    fun K hK y hy hle ↦ by
      rw [(hKf K hK).1]
      exact ⟨hy, fun y' hy' ↦ (hKmax K hK y' hy').trans hle⟩
  -- the barycentre `b` is on a facet exactly when `H` is
  have hA1 : ∀ K, Fac K → H ⊆ (K : Set E) → f K (k K) ≤ f K b ∧ f K x < f K (k K) := by
    intro K hK hHK
    refine ⟨?_, ?_⟩
    · have h1 := hHK hbH
      rw [(hKf K hK).1] at h1
      exact h1.2 _ (hkY K hK)
    · obtain ⟨y, hyY, hlt⟩ := h K hK.1 hHK (f K) (hKf K hK).1
      exact lt_of_lt_of_le hlt (hKmax K hK y hyY)
  have hA2 : ∀ K, Fac K → ¬ H ⊆ (K : Set E) → f K b < f K (k K) := by
    intro K hK hHK
    by_contra hge
    rw [not_lt] at hge
    apply hHK
    have hcon := hb (f K) fun y hy ↦ (hKmax K hK y (hHY hy)).trans hge
    intro y hy
    refine hKmem K hK y (hHY hy) ?_
    rw [hcon y hy]
    exact hge
  -- a small step from `b` towards `x`
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : Face Y, Fac K ∧ ¬ H ⊆ (K : Set E) →
      ε * (f K x - f K b) < f K (k K) - f K b := by
    rw [Filter.eventually_all]
    intro K
    by_cases hK : Fac K ∧ ¬ H ⊆ (K : Set E)
    · have hpos : 0 < f K (k K) - f K b := sub_pos.2 (hA2 K hK.1 hK.2)
      have ht : Tendsto (fun ε : ℝ ↦ ε * (f K x - f K b)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun ε : ℝ ↦ ε * (f K x - f K b) := by fun_prop
        simpa using hc.tendsto 0
      exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (ht.eventually_lt_const hpos)).mono fun ε hε _ ↦ hε
    · exact Filter.Eventually.of_forall fun ε hKε ↦ absurd hKε hK
  obtain ⟨ε, ⟨hε0, hε1⟩, hε⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) hev).exists
  set p := ε • (x - b) + b with hpdef
  have hpaff : p ∈ affineSpan ℝ Y := by
    have h1 := AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ ε (AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ Y hbY)))
      (subset_affineSpan ℝ Y hbY)
    simpa using h1
  have hfp : ∀ φ : Module.Dual ℝ E, φ p = ε * (φ x - φ b) + φ b := fun φ ↦ by
    simp [hpdef]
  have hlt : ∀ K, Fac K → f K p < f K (k K) := by
    intro K hK
    rw [hfp]
    by_cases hHK : H ⊆ (K : Set E)
    · obtain ⟨h1, h2⟩ := hA1 K hK hHK
      have h3 := mul_neg_of_pos_of_neg hε0 (sub_neg.2 h2)
      have hb' : f K b = f K (k K) := le_antisymm (hKmax K hK b hbY) h1
      rw [hb']
      linarith
    · have := hε K ⟨hK, hHK⟩
      linarith
  -- `p ∈ Y` by (b), using (a) to compare functionals exposing the same facet
  have hpY : p ∈ Y := by
    refine hY.mem_of_forall_facet hpaff fun K hK φ hφ ↦ ?_
    have hKF : Fac K := ⟨hK, φ, hφ⟩
    obtain ⟨t, ht, hrel⟩ :=
      hY.exists_pos_sub_eq_mul_sub_of_facet K hK (hKf K hKF).1 hφ
    have h1 := hrel (k K) (hKf K hKF).2 p hpaff
    have h2 := mul_neg_of_pos_of_neg ht (sub_neg.2 (hlt K hKF))
    exact ⟨k K, hkY K hKF, by linarith⟩
  -- a facet `K₀` above `H` separates `p` from `H`
  obtain ⟨K₀, hHK₀, hK₀rk⟩ := Face.exists_le_rank_eq_finrank hY ⟨H, hHface⟩ hψ
  have hHK₀' : H ⊆ (K₀ : Set E) := hHK₀
  obtain ⟨φ₀, hφ₀⟩ := IsFaceOf.exists_eq_argmax hY K₀.isFaceOf (hHne.mono hHK₀')
  have hFac₀ : Fac K₀ := ⟨hK₀rk, φ₀, hφ₀⟩
  have hpK : p ∉ (K₀ : Set E) := fun hp ↦ by
    have h1 := hp
    rw [(hKf K₀ hFac₀).1] at h1
    exact absurd (h1.2 _ (hkY K₀ hFac₀)) (not_le.2 (hlt K₀ hFac₀))
  have hpH : p ∉ H := fun hp ↦ hpK (hHK₀' hp)
  obtain ⟨y', hy', hlt'⟩ : ∃ y' ∈ Y, ψ p < ψ y' := by
    by_contra hcon
    exact hpH ⟨hpY, fun y' hy' ↦ not_lt.1 fun h' ↦ hcon ⟨y', hy', h'⟩⟩
  have h5 := hbH.2 y' hy'
  have h6 : ε * (ψ x - ψ b) < 0 := by linarith [hfp ψ]
  have h7 := neg_of_mul_neg_right h6 hε0.le
  exact ⟨b, hbY, by linarith⟩

end KalaiD5
