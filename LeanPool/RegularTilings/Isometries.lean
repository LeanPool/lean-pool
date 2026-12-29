/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.RegularTilings.CellsGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The isometries of the tiling `{p, q}`: symbols with vertices

An isometry of the space *preserves the tiling* if it maps the union of the edges onto itself and
the set of the vertices onto itself. The vertices are part of the structure which is preserved. The
edges alone do not suffice for `{p, 2}`: their union is then a great circle, or a line, and the
rotations of this circle, or the translations of this line, preserve it without preserving the
vertices.

This file shows that for `q ≠ 0`, that is, when the tiling has vertices, an isometry which preserves
the tiling is given by an element of the Coxeter group. The other symbols are in
`LeanPool.RegularTilings.IsometriesIdeal`, and the final statement in
`LeanPool.RegularTilings.Symmetries`.

## Main definitions

* `Preserves`: an isometry preserves the tiling.
* `isometries`: the group of the isometries which preserve the tiling.

## Main results

* `exists_eq_act_of_vertex`: for `q ≠ 0`, an isometry which preserves the tiling is given by an
  element of the Coxeter group.

## Implementation notes

The isometry permutes the edges. After an element of the group it preserves the base edge and fixes
one of its ends, hence the other end and the middle. An isometry which fixes two points of a
geodesic is the identity or the reflection in this geodesic.
-/

@[expose] public section

namespace LeanPool.RegularTilings

open Real Topology MirrorSystem

variable {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type*} [Group W]
  (cs : CoxeterSystem (schlafliMatrix hp hq) W) {X : Type*} [MetricSpace X]
  (S : MirrorSystem (schlafliMatrix hp hq) X)

/-- An isometry `φ` of the space preserves the tiling if it maps the union of the edges onto itself
and the set of the vertices onto itself. The second condition does not follow from the first: for
`{p, 2}` the union of the edges is a great circle or a line, which has more isometries than the
set of the vertices on it. -/
def Preserves (φ : X ≃ᵢ X) : Prop :=
  φ '' edgeSet cs S = edgeSet cs S ∧ φ '' vertexSet cs S = vertexSet cs S

/-- The group of the isometries of the space which preserve the edges and the vertices of the
tiling. -/
def isometries : Subgroup (X ≃ᵢ X) where
  carrier := {φ | Preserves cs S φ}
  mul_mem' {φ ψ} h h' := by
    constructor <;> rw [IsometryEquiv.coe_mul, Set.image_comp]
    · rw [h'.1, h.1]
    · rw [h'.2, h.2]
  one_mem' := by simp [Preserves]
  inv_mem' {φ} h := by
    have hinv : ∀ T : Set X, φ '' T = T → (φ⁻¹ : X ≃ᵢ X) '' T = T := fun T hT => by
      conv_lhs => rw [← hT]
      rw [← Set.image_comp, ← IsometryEquiv.coe_mul, inv_mul_cancel, IsometryEquiv.coe_one,
        Set.image_id]
    exact ⟨hinv _ h.1, hinv _ h.2⟩

theorem mem_isometries {φ : X ≃ᵢ X} : φ ∈ isometries cs S ↔ Preserves cs S φ := Iff.rfl

theorem act_mem_isometries (g : W) : S.act cs g ∈ isometries cs S :=
  let ⟨h1, h2, _⟩ := image_vertexSet_edgeSet_centreSet cs g
  ⟨h2, h1⟩

/-- An isometry given by the group up to an element of the group is given by the group. -/
theorem exists_eq_act_of_inv_mul {g : W} {ψ : X ≃ᵢ X}
    (h : ∃ k : W, S.act cs g⁻¹ * ψ = S.act cs k) : ∃ k : W, ψ = S.act cs k := by
  obtain ⟨k, hk⟩ := h
  refine ⟨g * k, ?_⟩
  rw [map_mul, ← hk, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

variable {S}

/-- A reflection is an involution. -/
theorem r_r (i : Fin 3) (x : X) : S.r i (S.r i x) = x := by
  rw [← S.act_simple (schlafliMatrix hp hq).toCoxeterSystem, ← S.act_mul_apply,
    CoxeterSystem.simple_mul_simple_self, map_one, IsometryEquiv.coe_one, id]

variable (S) in
/-- Two points at the same distances from the vertex and from the middle of the base edge are equal,
or are exchanged by the reflection in the line of this edge. -/
def IsRigid : Prop := ∀ v ∈ S.chamber, S.f 1 v = 0 → S.f 2 v = 0 → ∀ m ∈ S.chamber, S.f 0 m = 0 →
  S.f 2 m = 0 → ∀ x y, dist x v = dist y v → dist x m = dist y m → y = x ∨ y = S.r 2 x

section Abstract

variable (hS : S.IsTame)
include hS

/-- A point at the same distance of a point off the mirror `i` and of its image by the reflection is
on the mirror. -/
theorem f_eq_zero_of_dist {i : Fin 3} {x v : X} (hv : 0 < S.f i v)
    (h : dist (S.r i x) v = dist x v) : S.f i x = 0 := by
  rcases lt_trichotomy (S.f i x) 0 with h1 | h1 | h1
  · exact absurd h (hS.nearer i x v h1 hv).ne
  · exact h1
  · have h2 : S.f i (S.r i x) < 0 := by
      rw [S.f_r, (schlafliMatrix hp hq).diagonal, Nat.cast_one, div_one, cos_pi]
      linarith
    have h3 := hS.nearer i _ v h2 hv
    rw [r_r] at h3
    exact absurd h h3.ne'

/-- An isometry which sends every point to itself or to its image by the reflection `sᵢ` is the
identity or `sᵢ`. -/
theorem eq_one_or_eq_r {i : Fin 3} {φ : X ≃ᵢ X} (h : ∀ x, φ x = x ∨ φ x = S.r i x) :
    φ = 1 ∨ φ = S.r i := by
  obtain ⟨c, hc⟩ := hS.nonempty
  have key : ∀ ψ : X ≃ᵢ X, (∀ x, ψ x = x ∨ ψ x = S.r i x) → ψ c = c → ψ = 1 := by
    intro ψ hψ hc'
    refine IsometryEquiv.ext fun x => ?_
    rcases hψ x with h1 | h1
    · exact h1
    · have h2 : S.f i x = 0 := f_eq_zero_of_dist hS (hc i) (by
        nth_rewrite 1 [← h1, ← hc']
        exact ψ.dist_eq x c)
      rw [h1, S.r_eq_self_iff.2 h2]
      rfl
  rcases h c with h1 | h1
  · exact Or.inl (key φ h h1)
  · right
    have h2 := key (S.r i * φ) (fun x => ?_) (by rw [IsometryEquiv.mul_apply, h1, r_r])
    · refine IsometryEquiv.ext fun x => ?_
      have h3 : S.r i (φ x) = x := by
        rw [← IsometryEquiv.mul_apply, h2, IsometryEquiv.coe_one, id]
      rw [← r_r (S := S) i (φ x), h3]
    · rw [IsometryEquiv.mul_apply]
      rcases h x with h3 | h3
      · right; rw [h3]
      · left; rw [h3, r_r]

variable [ProperSpace X]

/-- The vertices in the closure of the base edge are its two ends. -/
theorem eq_or_eq_of_mem_closure {v x : X} (hv : v ∈ S.chamber) (h1 : S.f 1 v = 0)
    (h2 : S.f 2 v = 0) (hx : x ∈ vertexSet cs S) (hx' : x ∈ closure (baseEdge cs S)) :
    x = v ∨ x = S.r 0 v := by
  obtain ⟨g, hg, y, hy, -, rfl⟩ := hS.closure_baseEdge cs hx'
  rw [act_mem_vertexSet, mem_vertexSet_iff cs hy] at hx
  obtain rfl := hS.unique 1 2 y v (by decide) hy hv hx.1 hx.2 h1 h2
  have hy2 : S.r 2 y = y := S.r_eq_self_iff.2 h2
  rcases mem_parabolic_zero_two cs hg with rfl | rfl | rfl | rfl <;>
    simp [hy2]

theorem baseEdge_eq_component (hc : HasCells cs S) {x : X} (hx : x ∈ baseEdge cs S) :
    connectedComponentIn (edgeSet cs S \ vertexSet cs S) x = baseEdge cs S := by
  have h1 : S.act cs 1 '' baseEdge cs S = baseEdge cs S := image_baseEdge cs S (one_mem _)
  exact (hS.edge_eq cs hc.isPreconnected_baseEdge 1 (h1.symm ▸ hx)).trans h1

/-- An isometry which preserves the tiling sends the base edge to an edge. -/
theorem exists_image_baseEdge (hc : HasCells cs S) {φ : X ≃ᵢ X} (hφ : φ ∈ isometries cs S) :
    ∃ g, φ '' baseEdge cs S = S.act cs g '' baseEdge cs S := by
  obtain ⟨m, hm⟩ := hS.baseEdge_nonempty cs
  have hF : φ '' (edgeSet cs S \ vertexSet cs S) = edgeSet cs S \ vertexSet cs S := by
    rw [Set.image_sdiff φ.injective, hφ.1, hφ.2]
  have hmF : m ∈ edgeSet cs S \ vertexSet cs S := by
    rw [hS.edgeSet_diff]
    exact Set.mem_iUnion.2 ⟨1, m, hm, by simp⟩
  have h2 : φ m ∈ edgeSet cs S \ vertexSet cs S := hF ▸ Set.mem_image_of_mem φ hmF
  rw [hS.edgeSet_diff] at h2
  obtain ⟨g, hg⟩ := Set.mem_iUnion.1 h2
  refine ⟨g, ?_⟩
  rw [← hS.edge_eq cs hc.isPreconnected_baseEdge g hg, ← baseEdge_eq_component cs hS hc hm]
  exact (φ.toHomeomorph.image_connectedComponentIn hmF).trans (by
    change connectedComponentIn (φ '' _) (φ m) = _
    rw [hF])

/-- An isometry which preserves the tiling preserves the base edge, up to an element of the
group. -/
theorem exists_image_baseEdge_eq (hc : HasCells cs S) {φ : X ≃ᵢ X} (hφ : φ ∈ isometries cs S) :
    ∃ g : W, S.act cs g⁻¹ * φ ∈ isometries cs S ∧
      (S.act cs g⁻¹ * φ) '' baseEdge cs S = baseEdge cs S := by
  obtain ⟨g, hg⟩ := exists_image_baseEdge cs hS hc hφ
  refine ⟨g, mul_mem (act_mem_isometries cs S _) hφ, ?_⟩
  rw [IsometryEquiv.coe_mul, Set.image_comp, hg, image_image_act, inv_mul_cancel, map_one,
    IsometryEquiv.coe_one, Set.image_id]

/-- **The isometries of the tiling, for `q ≠ 0`.** An isometry which preserves the edges and the
vertices is given by an element of the Coxeter group. -/
theorem exists_eq_act_of_vertex (hc : HasCells cs S) (hr : IsRigid S) (hq0 : q ≠ 0)
    {φ : X ≃ᵢ X} (hφ : φ ∈ isometries cs S) : ∃ g, φ = S.act cs g := by
  obtain ⟨v, h1, h2, h0⟩ := hS.vertex 1 2 (by decide) hq0
  replace h0 := h0 0 (by decide) (by decide)
  have hv : v ∈ S.chamber := fun k => by fin_cases k; exacts [h0.le, h1.ge, h2.ge]
  obtain ⟨m, hm, hm0, hm2, hm1⟩ := hS.exists_middle
  have hmE : m ∈ baseEdge cs S := mem_baseEdge cs hm hm2 hm1
  have hvE : v ∈ closure (baseEdge cs S) := hS.vertex_mem_closure cs hc.join hv h1 h2
  have hvS : v ∈ vertexSet cs S := (mem_vertexSet_iff cs hv).2 ⟨h1, h2⟩
  have hne : S.r 0 v ≠ v := fun h => h0.ne' (S.r_eq_self_iff.1 h)
  have hvS' : S.r 0 v ∈ vertexSet cs S := by rwa [← S.act_simple cs, act_mem_vertexSet]
  have hE0 : S.r 0 '' baseEdge cs S = baseEdge cs S := by
    rw [← S.act_simple cs]
    exact image_baseEdge cs S (cs.simple_mem_parabolic (by simp))
  have hvE' : S.r 0 v ∈ closure (baseEdge cs S) := by
    rw [← hE0]
    exact (S.r 0).continuous.continuousOn.image_closure ⟨v, hvE, rfl⟩
  -- the case where the base edge and its end are preserved
  have key : ∀ ψ ∈ isometries cs S, ψ '' baseEdge cs S = baseEdge cs S → ψ v = v →
      ∃ g, ψ = S.act cs g := by
    intro ψ hψ hE hψv
    have hv' : ψ (S.r 0 v) = S.r 0 v := by
      refine (eq_or_eq_of_mem_closure cs hS hv h1 h2 (hψ.2.le ⟨_, hvS', rfl⟩) ?_).resolve_left
        fun h => hne (ψ.injective (h.trans hψv.symm))
      rw [← hE]
      exact ψ.continuous.continuousOn.image_closure ⟨_, hvE', rfl⟩
    have hmψ : ψ m ∈ baseEdge cs S := hE.le ⟨m, hmE, rfl⟩
    have hf0 : S.f 0 (ψ m) = 0 := by
      refine f_eq_zero_of_dist hS h0 ?_
      calc dist (S.r 0 (ψ m)) v = dist (ψ m) (S.r 0 v) := by
            rw [← (S.r 0).dist_eq, r_r]
        _ = dist m (S.r 0 v) := by rw [← hv', ψ.dist_eq, hv']
        _ = dist m v := by
            rw [← (S.r 0).dist_eq, r_r, S.r_eq_self_iff.2 hm0]
        _ = dist (ψ m) v := by rw [← ψ.dist_eq, hψv]
    have hf1 : 0 < S.f 1 (ψ m) := by
      have := hmψ.2 1 (one_mem _) 1 (by decide)
      rwa [map_one, IsometryEquiv.coe_one, id] at this
    have hf2 : S.f 2 (ψ m) = 0 := hmψ.1
    have hmm : ψ m = m := hS.unique 0 2 _ _ (by decide)
      (fun k => by fin_cases k; exacts [hf0.ge, hf1.le, hf2.ge]) hm hf0 hf2 hm0 hm2
    have h3 : ∀ x, ψ x = x ∨ ψ x = S.r 2 x := fun x =>
      hr v hv h1 h2 m hm hm0 hm2 x (ψ x) (by rw [← ψ.dist_eq x v, hψv])
        (by rw [← ψ.dist_eq x m, hmm])
    rcases eq_one_or_eq_r hS h3 with h | h
    · exact ⟨1, by rw [h, map_one]⟩
    · exact ⟨cs.simple 2, by rw [h, S.act_simple]⟩
  -- reduction to this case
  obtain ⟨g, hψ, hψE⟩ := exists_image_baseEdge_eq cs hS hc hφ
  refine exists_eq_act_of_inv_mul cs S (g := g) ?_
  generalize S.act cs g⁻¹ * φ = ψ at hψ hψE
  have hψv : ψ v = v ∨ ψ v = S.r 0 v := by
    refine eq_or_eq_of_mem_closure cs hS hv h1 h2 (hψ.2.le ⟨v, hvS, rfl⟩) ?_
    rw [← hψE]
    exact ψ.continuous.continuousOn.image_closure ⟨v, hvE, rfl⟩
  rcases hψv with h | h
  · exact key ψ hψ hψE h
  · refine exists_eq_act_of_inv_mul cs S (g := cs.simple 0)
      (key _ (mul_mem (act_mem_isometries cs S _) hψ) ?_ ?_)
    · rw [cs.inv_simple, S.act_simple, IsometryEquiv.coe_mul, Set.image_comp, hψE, hE0]
    · rw [cs.inv_simple, S.act_simple, IsometryEquiv.mul_apply, h, r_r]

end Abstract

/-! ### The three geometries -/

/-- To prove that `y` is the image of `x` by the reflection `s₂`, it is enough to compare the three
equations. -/
theorem eq_r_two (S : MirrorSystem (schlafliMatrix hp hq) X) {x y : X} (h0 : S.f 0 y = S.f 0 x)
    (h1 : S.f 1 y = S.f 1 x + coeff q * S.f 2 x) (h2 : S.f 2 y = -S.f 2 x) : y = S.r 2 x := by
  refine S.ext _ _ fun i => ?_
  rw [S.f_r, two_mul_cos hp hq]
  fin_cases i
  · simpa using h0
  · simpa using h1
  · refine h2.trans ?_
    change -S.f 2 x = S.f 2 x + -2 * S.f 2 x
    ring

variable (hp hq) in
theorem plane_isRigid (h : coeff p ^ 2 + coeff q ^ 2 = 4) : IsRigid (planeMirrors hp hq h) := by
  have hf : ∀ j z, (planeMirrors hp hq h).f j z = Plane.eqn (coeff p / 2) (coeff q / 2) j z :=
    fun _ _ => rfl
  intro v _ h1 h2 m _ h0 h2' x y hv hm
  rw [hf, Plane.eqn_two] at h2 h2'
  rw [hf, Plane.eqn_zero] at h0
  rw [hf, Plane.eqn_one, h2] at h1
  have hv0 : v.im ≠ 0 := fun h0 => by rw [h0] at h1; norm_num at h1
  replace hv := congrArg (· ^ 2) hv
  replace hm := congrArg (· ^ 2) hm
  simp only [Plane.dist_sq, h2, h2', h0] at hv hm
  have h3 : x.im = y.im := mul_left_cancel₀ hv0 (by linarith)
  rw [h3] at hm
  have h4 : y.re ^ 2 = x.re ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
  · exact Or.inl (Complex.ext h5 h3.symm)
  · right
    apply eq_r_two <;> simp only [hf, Plane.eqn_zero, Plane.eqn_one, Plane.eqn_two, h3, h5]
    ring

variable (hp hq) in
theorem hyp_isRigid (h : 4 < coeff p ^ 2 + coeff q ^ 2) : IsRigid (hypMirrors hp hq h) := by
  have hf : ∀ j z, (hypMirrors hp hq h).f j z =
      HalfPlane.eqn (coeff p / 2) (coeff q / 2) (hypT p q) j z := fun _ _ => rfl
  have ht := hypT_pos h
  have hre : ∀ z : UpperHalfPlane, (hypMirrors hp hq h).f 2 z = 0 → z.re = 0 := fun z hz => by
    rw [hf, HalfPlane.eqn_two, div_eq_zero_iff, or_iff_left z.im_pos.ne'] at hz
    linarith
  have him : ∀ z : UpperHalfPlane, (hypMirrors hp hq h).f 0 z = 0 → z.re = 0 → z.im = 1 := by
    intro z hz h0
    rw [hf, HalfPlane.eqn_zero, div_eq_zero_iff, or_iff_left z.im_pos.ne', h0] at hz
    exact (pow_left_inj₀ z.im_pos.le zero_le_one two_ne_zero).1 (by linarith)
  have hv1 : ∀ z : UpperHalfPlane, (hypMirrors hp hq h).f 1 z = 0 → z.re = 0 →
      (hypT p q - coeff p / 2) * z.im ^ 2 + coeff p / 2 + hypT p q = 0 := fun z hz h0 => by
    rw [hf, HalfPlane.eqn_one, div_eq_zero_iff, or_iff_left z.im_pos.ne', h0] at hz
    linarith
  intro v _ h1 h2 m _ h0 h2' x y hv hm
  replace h2 := hre v h2
  replace h2' := hre m h2'
  replace h0 := him m h0 h2'
  replace h1 := hv1 v h1 h2
  have hv0 := v.im_pos
  have hx := x.im_pos
  have hy := y.im_pos
  have hne : v.im ^ 2 ≠ 1 := fun h0 => by rw [h0] at h1; linarith
  replace hv := congrArg cosh hv
  replace hm := congrArg cosh hm
  rw [HalfPlane.cosh_dist_eq, HalfPlane.cosh_dist_eq, div_eq_div_iff (by positivity)
    (by positivity), h2] at hv
  rw [HalfPlane.cosh_dist_eq, HalfPlane.cosh_dist_eq, h2', h0, div_eq_div_iff (by positivity)
    (by positivity)] at hm
  have hv' := mul_left_cancel₀ hv0.ne' (show v.im * ((x.re ^ 2 + x.im ^ 2 + v.im ^ 2) * y.im) =
    v.im * ((y.re ^ 2 + y.im ^ 2 + v.im ^ 2) * x.im) by linear_combination hv / 2)
  have h3 : x.im = y.im :=
    mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination hm / 2 - hv')
  rw [h3] at hv'
  have h4 : y.re ^ 2 = x.re ^ 2 := by linarith [mul_right_cancel₀ hy.ne' hv']
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
  · exact Or.inl (UpperHalfPlane.ext (Complex.ext h5 h3.symm))
  · right
    apply eq_r_two <;> simp only [hf, HalfPlane.eqn_zero, HalfPlane.eqn_one, HalfPlane.eqn_two,
      h3, h5] <;> ring

variable (hp hq) in
theorem sph_isRigid (h : coeff p ^ 2 + coeff q ^ 2 < 4) : IsRigid (sphMirrors hp hq h) := by
  have ht := sphT_pos h
  have hS := sphMirrors_isTame hp hq h
  have hf : ∀ j z, (sphMirrors hp hq h).f j z =
      Sphere.eqn (coeff p / 2) (coeff q / 2) (sphT p q) j z := fun _ _ => rfl
  have hm1 : ∀ y ∈ (sphMirrors hp hq h).chamber, (sphMirrors hp hq h).f 0 y = 0 →
      (sphMirrors hp hq h).f 2 y = 0 → y.val 0 = 0 ∧ y.val 1 = 0 ∧ y.val 2 = 1 := by
    intro y hy h0 h2
    have h1 := hy 1
    rw [hf, Sphere.eqn_zero] at h0
    rw [hf, Sphere.eqn_two] at h2
    rw [hf, Sphere.eqn_one, h0, h2] at h1
    have h3 := Sphere.sum_sq y
    rw [h0, h2] at h3
    have h4 : 0 ≤ y.val 2 := nonneg_of_mul_nonneg_right (by linarith) ht
    exact ⟨h2, h0, (pow_left_inj₀ h4 zero_le_one two_ne_zero).1 (by linarith)⟩
  have hS2 : ∀ x y : Sphere.S2, (∀ i, x.val i = y.val i) → x = y := fun x y h =>
    Subtype.ext (PiLp.ext h)
  have hv1 : ∀ v ∈ (sphMirrors hp hq h).chamber, (sphMirrors hp hq h).f 1 v = 0 →
      (sphMirrors hp hq h).f 2 v = 0 → v.val 0 = 0 ∧ sphT p q * v.val 2 = coeff p / 2 * v.val 1 ∧
        0 < v.val 1 := by
    intro v hv h1 h2
    have h0 := hv 0
    rw [hf, Sphere.eqn_zero] at h0
    rw [hf, Sphere.eqn_two] at h2
    rw [hf, Sphere.eqn_one, h2] at h1
    refine ⟨h2, by linarith, h0.lt_of_ne' fun h3 => ?_⟩
    rw [h3] at h1
    have h4 : v.val 2 = 0 := mul_left_cancel₀ ht.ne' (by linarith)
    have h5 := Sphere.sum_sq v
    rw [h2, h3, h4] at h5
    norm_num at h5
  intro v hvc h1 h2 m hmc h0 h2' x y hv hm
  obtain ⟨a0, a1, a2⟩ := hm1 m hmc h0 h2'
  obtain ⟨b0, b1, b2⟩ := hv1 v hvc h1 h2
  replace hv := congrArg (· ^ 2) hv
  replace hm := congrArg (· ^ 2) hm
  simp only [Sphere.dist_sq, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial, a0, a1, a2, b0] at hv hm
  have h3 : x.val 2 = y.val 2 := by linarith
  have h4 : x.val 1 = y.val 1 := mul_left_cancel₀ b2.ne' (by rw [h3] at hv; linarith)
  have h5 := Sphere.sum_sq x
  have h6 := Sphere.sum_sq y
  rw [h3, h4] at h5
  have h7 : y.val 0 ^ 2 = x.val 0 ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h7 with h8 | h8
  · refine Or.inl (hS2 _ _ fun i => ?_)
    fin_cases i
    exacts [h8, h4.symm, h3.symm]
  · right
    apply eq_r_two <;> simp only [hf, Sphere.eqn_zero, Sphere.eqn_one, Sphere.eqn_two, h3, h4, h8]
    ring


end LeanPool.RegularTilings
