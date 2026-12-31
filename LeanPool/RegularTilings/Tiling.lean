/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.RegularTilings.Mirrors
import TauCeti.GroupTheory.Coxeter.Length
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# The regular tiling `{p, q}`

Let `S` be one of the systems of mirrors of `LeanPool.RegularTilings.Mirrors`: the sides of a
triangle with the angles `π / p`, `π / 2`, `π / q` on the sphere, in the plane or in the upper
half-plane. The translates of the triangle by the Coxeter group `W` of `{p, q}` are the triangles of
the barycentric subdivision of a regular tiling. The vertices of the triangle are

* the centre of a face, on the sides `0` and `1`, with the angle `π / p`;
* a vertex of the tiling, on the sides `1` and `2`, with the angle `π / q`;
* the middle of an edge, on the sides `0` and `2`, with a right angle.

The side `2`, from the vertex to the middle of the edge, is half an edge. If `p = 0` (an infinite
order) the faces have no centre, and if `q = 0` the vertices of the tiling are not points of the
space.

## Main results

* `exists_tiling`: for every symbol `{p, q}` with `p, q ≠ 1`, the group `W` acts faithfully and
  properly, by isometries, on the sphere, the plane or the upper half-plane; a triangle is a strict
  fundamental domain, its translates are locally finite, and `W` is simply transitive on the open
  ones.
* `stabiliser_cases`: the stabilisers of the points.
* `free_iff`: the subgroups which act freely.

The faces and the edges as cells are studied in `LeanPool.RegularTilings.Cells`.

## References

* H. S. M. Coxeter, W. O. J. Moser, *Generators and relations for discrete groups*, Springer
* N. Bourbaki, *Groupes et algèbres de Lie*, chapitres IV à VI, chapter V, § 4
-/

@[expose] public section

namespace LeanPool.RegularTilings

/-- A group `W` acting on a metric space `X` by isometries, through `ρ`, with a strict fundamental
domain `C` whose translates are locally finite, and which is simply transitive on the translates of
the interior `U` of `C`. -/
structure IsChamberAction {W X : Type*} [Group W] [MetricSpace X] (ρ : W →* X ≃ᵢ X) (C U : Set X) :
    Prop where
  /-- The action is faithful. -/
  injective : Function.Injective ρ
  /-- The action is proper. -/
  proper : ∀ K L : Set X, Bornology.IsBounded K → Bornology.IsBounded L →
    {w : W | (ρ w '' K ∩ L).Nonempty}.Finite
  /-- Every orbit meets `C` in exactly one point. -/
  existsUnique_mem : ∀ x, ∃! y, y ∈ C ∧ ∃ w : W, ρ w x = y
  /-- A bounded set meets finitely many translates of `C`. -/
  locallyFinite : ∀ K : Set X, Bornology.IsBounded K → {w : W | (ρ w '' C ∩ K).Nonempty}.Finite
  /-- `U` is a nonempty open subset of `C`. -/
  isOpen : IsOpen U ∧ U.Nonempty ∧ U ⊆ C
  /-- Different translates of `U` are disjoint. -/
  disjoint : ∀ w w' : W, w ≠ w' → Disjoint (ρ w '' U) (ρ w' '' U)
  /-- The group is simply transitive on the translates of `U`. -/
  existsUnique_image : ∀ w w' : W, ∃! g : W, ρ g '' (ρ w '' U) = ρ w' '' U

theorem MirrorSystem.IsTame.isChamberAction {B W X : Type*} [Finite B] [Group W] [MetricSpace X]
    [ProperSpace X] {M : CoxeterMatrix B} {S : MirrorSystem M X} (hS : S.IsTame)
    (cs : CoxeterSystem M W) : IsChamberAction (S.act cs) S.chamber S.interior where
  injective := hS.injective cs
  proper _ _ := hS.finite_inter cs
  existsUnique_mem := hS.existsUnique_mem_chamber cs
  locallyFinite _ := hS.finite_chamber_inter cs
  isOpen := ⟨S.isOpen_interior hS.cont, hS.nonempty, S.interior_subset⟩
  disjoint _ _ := S.disjoint_image_interior cs
  existsUnique_image := S.existsUnique_image_interior cs hS.nonempty

variable {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type*} [Group W]
  (cs : CoxeterSystem (schlafliMatrix hp hq) W)

/-- **The regular tilings `{p, q}`**, for `p, q ≠ 1`, an infinite order being written `0`. The
Coxeter group `W` with `m₀₁ = p`, `m₁₂ = q`, `m₀₂ = 2` acts on the sphere if `1 / p + 1 / q` is
greater than `1 / 2`, on the Euclidean plane if it is equal to `1 / 2`, and on the upper half-plane
if it is less than `1 / 2`. The generators act as the reflections in the sides of a triangle
`S.chamber` with the angles `π / p`, `π / 2`, `π / q`, which is a strict fundamental domain. The
three systems `S` are `sphMirrors`, `planeMirrors` and `hypMirrors`. -/
theorem exists_tiling :
    (IsSpherical p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) Sphere.S2,
      IsChamberAction (S.act cs) S.chamber S.interior ∧ ∀ i, S.act cs (cs.simple i) = S.r i) ∧
    (IsEuclidean p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) ℂ,
      IsChamberAction (S.act cs) S.chamber S.interior ∧ ∀ i, S.act cs (cs.simple i) = S.r i) ∧
    (IsHyperbolic p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) UpperHalfPlane,
      IsChamberAction (S.act cs) S.chamber S.interior ∧
        ∀ i, S.act cs (cs.simple i) = S.r i) := by
  obtain ⟨h1, h2, h3⟩ := exists_mirrors hp hq
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, hS⟩ := h1 h
    exact ⟨S, hS.isChamberAction cs, S.act_simple cs⟩
  · obtain ⟨S, hS⟩ := h2 h
    exact ⟨S, hS.isChamberAction cs, S.act_simple cs⟩
  · obtain ⟨S, hS⟩ := h3 h
    exact ⟨S, hS.isChamberAction cs, S.act_simple cs⟩

variable {X : Type*} [MetricSpace X] {S : MirrorSystem (schlafliMatrix hp hq) X}

variable (S) in
/-- The union of the edges of the tiling: the translates of the side `2` of the triangle. -/
def edgeSet : Set X := S.cells cs {2}

variable (S) in
/-- The vertices of the tiling: the translates of the vertex of the triangle on the sides `1` and
`2`. There are none if `q` is infinite. -/
def vertexSet : Set X := S.cells cs {1, 2}

variable (S) in
/-- The centres of the faces of the tiling: the translates of the vertex of the triangle on the
sides `0` and `1`. There are none if `p` is infinite. -/
def centreSet : Set X := S.cells cs {0, 1}

theorem vertexSet_subset_edgeSet : vertexSet cs S ⊆ edgeSet cs S :=
  S.cells_anti cs (by simp)

/-- The group preserves the vertices, the edges and the centres of the faces. -/
theorem image_vertexSet_edgeSet_centreSet (g : W) :
    S.act cs g '' vertexSet cs S = vertexSet cs S ∧ S.act cs g '' edgeSet cs S = edgeSet cs S ∧
      S.act cs g '' centreSet cs S = centreSet cs S :=
  ⟨S.image_cells cs _ g, S.image_cells cs _ g, S.image_cells cs _ g⟩

namespace MirrorSystem.IsTame

variable (hS : S.IsTame)
include hS

/-- The group is transitive on the vertices of the tiling, and on the centres of its faces. -/
theorem exists_act_eq_of_mem_vertexSet {x y : X} :
    (x ∈ vertexSet cs S → y ∈ vertexSet cs S → ∃ g : W, S.act cs g x = y) ∧
      (x ∈ centreSet cs S → y ∈ centreSet cs S → ∃ g : W, S.act cs g x = y) := by
  have key : ∀ i j, i ≠ j → x ∈ S.cells cs {i, j} → y ∈ S.cells cs {i, j} →
      ∃ g : W, S.act cs g x = y := by
    rintro i j hij ⟨w, x, hx, hx0, rfl⟩ ⟨w', y, hy, hy0, rfl⟩
    obtain rfl := hS.unique i j x y hij hx hy (hx0 i (by simp)) (hx0 j (by simp))
      (hy0 i (by simp)) (hy0 j (by simp))
    exact ⟨w' * w⁻¹, by rw [← S.act_mul_apply, inv_mul_cancel_right]⟩
  exact ⟨key 1 2 (by decide), key 0 1 (by decide)⟩

variable [ProperSpace X]

theorem vertexSet_nonempty_iff : (vertexSet cs S).Nonempty ↔ q ≠ 0 := by
  constructor
  · rintro ⟨_, w, y, -, h, -⟩
    exact hS.order_ne_zero (h 1 (by simp)) (h 2 (by simp))
  · intro h
    obtain ⟨y, h1, h2, h3⟩ := hS.vertex 1 2 (by decide) h
    refine ⟨S.act cs 1 y, 1, y, fun k => ?_, by simp [h1, h2], rfl⟩
    by_cases hk1 : k = 1
    · rw [hk1, h1]
    by_cases hk2 : k = 2
    · rw [hk2, h2]
    exact (h3 k hk1 hk2).le

theorem centreSet_nonempty_iff : (centreSet cs S).Nonempty ↔ p ≠ 0 := by
  constructor
  · rintro ⟨_, w, y, -, h, -⟩
    exact hS.order_ne_zero (h 0 (by simp)) (h 1 (by simp))
  · intro h
    obtain ⟨y, h1, h2, h3⟩ := hS.vertex 0 1 (by decide) h
    refine ⟨S.act cs 1 y, 1, y, fun k => ?_, by simp [h1, h2], rfl⟩
    by_cases hk1 : k = 0
    · rw [hk1, h1]
    by_cases hk2 : k = 1
    · rw [hk2, h2]
    exact (h3 k hk1 hk2).le

omit [ProperSpace X] in
private theorem mirrors_cases (y : X) :
    {i | S.f i y = 0} = ∅ ∨ (∃ i, {i | S.f i y = 0} = {i}) ∨
      ∃ i j, i < j ∧ {i | S.f i y = 0} = {i, j} := by
  obtain ⟨k, hk⟩ := hS.ne_zero y
  have hall : ¬(S.f 0 y = 0 ∧ S.f 1 y = 0 ∧ S.f 2 y = 0) := by
    rintro ⟨h0, h1, h2⟩
    fin_cases k
    exacts [hk h0, hk h1, hk h2]
  have key : ∀ J : Set (Fin 3), (S.f 0 y = 0 ↔ 0 ∈ J) → (S.f 1 y = 0 ↔ 1 ∈ J) →
      (S.f 2 y = 0 ↔ 2 ∈ J) → {i | S.f i y = 0} = J := fun J h0 h1 h2 => by
    ext i
    fin_cases i
    exacts [h0, h1, h2]
  by_cases h0 : S.f 0 y = 0 <;> by_cases h1 : S.f 1 y = 0 <;> by_cases h2 : S.f 2 y = 0
  · exact absurd ⟨h0, h1, h2⟩ hall
  · exact Or.inr (Or.inr ⟨0, 1, by decide, key _ (by simp [h0]) (by simp [h1]) (by simp [h2])⟩)
  · exact Or.inr (Or.inr ⟨0, 2, by decide, key _ (by simp [h0]) (by simp [h1]) (by simp [h2])⟩)
  · exact Or.inr (Or.inl ⟨0, key _ (by simp [h0]) (by simp [h1]) (by simp [h2])⟩)
  · exact Or.inr (Or.inr ⟨1, 2, by decide, key _ (by simp [h0]) (by simp [h1]) (by simp [h2])⟩)
  · exact Or.inr (Or.inl ⟨1, key _ (by simp [h0]) (by simp [h1]) (by simp [h2])⟩)
  · exact Or.inr (Or.inl ⟨2, key _ (by simp [h0]) (by simp [h1]) (by simp [h2])⟩)
  · exact Or.inl (key _ (by simp [h0]) (by simp [h1]) (by simp [h2]))

/-- **The stabilisers.** The stabiliser of a point of the space is conjugate to the parabolic
subgroup of a set `J` of generators, where `J` is empty (the points inside the triangles), has one
element (the points of the sides), or is one of `{0, 1}`, `{1, 2}`, `{0, 2}` (the centre of a face,
a vertex, the middle of an edge), the order of `sᵢ sⱼ` being then finite. -/
theorem stabiliser_cases (x : X) : ∃ (w : W) (J : Set (Fin 3)),
    (∀ g, S.act cs g x = x ↔ w⁻¹ * g * w ∈ cs.parabolic J) ∧
      (J = ∅ ∨ (∃ i, J = {i}) ∨ (J = {0, 1} ∧ p ≠ 0) ∨ (J = {1, 2} ∧ q ≠ 0) ∨ J = {0, 2}) := by
  obtain ⟨w, y, hy, rfl⟩ := hS.exists_eq_act cs x
  refine ⟨w, {i | S.f i y = 0}, fun g => S.act_act_eq_iff cs hy, ?_⟩
  rcases hS.mirrors_cases y with h | h | ⟨i, j, hij, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have hi : S.f i y = 0 := h.ge (Or.inl rfl)
    have hj : S.f j y = 0 := h.ge (Or.inr rfl)
    have h0 := hS.order_ne_zero hi hj
    rw [h]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) := by omega
    exacts [Or.inr (Or.inr (Or.inl ⟨rfl, h0⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h0⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr rfl)))]

/-- **The subgroups acting freely.** A subgroup `P` of `W` acts freely on the space if and only if
it contains no conjugate of a generator, and meets the conjugates of the parabolic subgroups
`⟨sᵢ, sⱼ⟩` with `sᵢ sⱼ` of finite order only in `1`. -/
theorem free_iff (P : Subgroup W) :
    (∀ g ∈ P, ∀ x, S.act cs g x = x → g = 1) ↔
      (∀ i, ∀ w : W, w⁻¹ * cs.simple i * w ∉ P) ∧
        ∀ i j, i ≠ j → schlafliMatrix hp hq i j ≠ 0 → ∀ w : W, ∀ h ∈ cs.parabolic {i, j},
          w⁻¹ * h * w ∈ P → h = 1 := by
  have hconj : ∀ (w h : W) (y : X), S.act cs h y = y →
      S.act cs (w⁻¹ * h * w) (S.act cs w⁻¹ y) = S.act cs w⁻¹ y := fun w h y hy => by
    rw [← S.act_mul_apply, mul_inv_cancel_right, S.act_mul_apply, hy]
  have hone : ∀ w h : W, w⁻¹ * h * w = 1 → h = 1 := fun w h h1 => by
    rwa [mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul, mul_inv_cancel] at h1
  constructor
  · intro hP
    refine ⟨fun i w hw => ?_, fun i j hij hM w h hh hw => ?_⟩
    · obtain ⟨y, h1⟩ := hS.exists_eq_zero i
      refine cs.simple_ne_one i (hone w _ (hP _ hw _ (hconj w _ y ?_)))
      rw [S.act_simple, S.r_eq_self_iff, h1]
    · obtain ⟨y, h1, h2, -⟩ := hS.vertex i j hij hM
      refine hone w h (hP _ hw _ (hconj w h y (S.act_eq_self_of_mem_parabolic cs ?_)))
      refine cs.parabolic_mono ?_ hh
      rintro _ (rfl | rfl)
      exacts [h1, h2]
  · rintro ⟨h1, h2⟩ g hg x hx
    obtain ⟨w, y, hy, rfl⟩ := hS.exists_eq_act cs x
    have h3 := (S.act_act_eq_iff cs hy).1 hx
    have h4 : w⁻¹⁻¹ * (w⁻¹ * g * w) * w⁻¹ = g := by group
    suffices h5 : w⁻¹ * g * w = 1 from hone w g h5
    rcases hS.mirrors_cases y with h | ⟨i, h⟩ | ⟨i, j, hij, h⟩
    · rwa [h, cs.parabolic_empty, Subgroup.mem_bot] at h3
    · rw [h] at h3
      have h5 : w⁻¹ * g * w ∈ Subgroup.zpowers (cs.simple i) :=
        cs.parabolic_le_iff.2 (by rintro _ rfl; exact Subgroup.mem_zpowers _) h3
      obtain ⟨n, hn⟩ := h5
      change cs.simple i ^ n = _ at hn
      have h6 : cs.simple i ^ (2 : ℤ) = 1 := by exact_mod_cast cs.simple_sq i
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
      · rw [← hn, zpow_mul, h6, one_zpow]
      · refine absurd ?_ (h1 i w⁻¹)
        rw [zpow_add_one, zpow_mul, h6, one_zpow, one_mul] at hn
        rw [hn, h4]
        exact hg
    · rw [h] at h3
      exact h2 i j hij.ne (hS.order_ne_zero (h.ge (Or.inl rfl)) (h.ge (Or.inr rfl))) w⁻¹ _ h3
        (h4.symm ▸ hg)

end MirrorSystem.IsTame

end LeanPool.RegularTilings
