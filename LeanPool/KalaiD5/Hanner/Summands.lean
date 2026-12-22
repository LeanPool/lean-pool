/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Hanner.EdgeMaps
public import LeanPool.KalaiD5.LocalGeometry.DifferenceVertices

/-!
# Difference bodies that are Hanner polytopes

If `F` is a polytope and `F - F` is a Hanner polytope (`HannerIn V (F - F)`), then
`F = c + ½ (F - F)` for some `c` (`PolytopeSet.exists_eq_vadd_of_hannerIn_sub_self`); consequently
`c ∈ F`, `F` is centrally symmetric about `c`, and `F - F = 2 (F - c)`
(`PolytopeSet.exists_centralAt_of_hannerIn_sub_self`).

Proof. Let `τ x` be a first term `a ∈ F` of a decomposition `x = a - b` of a point `x ∈ F - F`
(chosen arbitrarily; on vertices it is unique by
`PolytopeSet.eq_and_eq_of_mem_extremePoints_sub_self`). The map `h z = τ z - ½ z` is even on the
vertices of `F - F` (because `-x = b - a`) and satisfies `h x - h y ∈ ℝ (x - y)` along edges
(`PolytopeSet.exists_sub_eq_smul_of_isEdge_sub_self`), so it is constant, equal to `c`, on the
vertices (`HannerIn.apply_eq_apply_of_isEdge`). Hence `V(F) = c + ½ V(F - F)`
(`PolytopeSet.mem_extremePoints_of_sub_eq_of_mem_extremePoints_sub_self`,
`PolytopeSet.exists_mem_extremePoints_sub_self_of_mem_extremePoints`) and
`F = conv V(F) = c + ½ (F - F)`.

No finite dimensionality, no nonemptiness and no other hypothesis is assumed.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E}

/-- A chosen first term of a decomposition `z = a - b` with `a, b ∈ F` (`0` if `z ∉ F - F`). -/
private noncomputable def tau (F : Set E) (z : E) : E :=
  open scoped Classical in
  if hz : z ∈ F - F then Classical.choose (mem_sub.1 hz) else 0

omit [Module ℝ E] in
private theorem tau_spec {z : E} (hz : z ∈ F - F) : tau F z ∈ F ∧ ∃ b ∈ F, tau F z - b = z := by
  simp only [tau, hz, ↓reduceDIte]
  exact Classical.choose_spec (mem_sub.1 hz)

/-- On a vertex `x` of `F - F` the chosen term is the unique first term of a decomposition. -/
private theorem tau_eq (hF : PolytopeSet F) {x a b : E} (hx : x ∈ extremePoints ℝ (F - F))
    (ha : a ∈ F) (hb : b ∈ F) (h : a - b = x) : tau F x = a := by
  obtain ⟨h1, b', hb', h2⟩ := tau_spec (extremePoints_subset hx)
  exact (hF.eq_and_eq_of_mem_extremePoints_sub_self hx h1 hb' ha hb h2 h).1

/-- The map `τ - ½ id` is constant on the vertices of `F - F`, when `F - F` is Hanner. -/
private theorem exists_tau_eq_of_hannerIn {V : Submodule ℝ E} (hF : PolytopeSet F)
    (hD : HannerIn V (F - F)) :
    ∃ c : E, ∀ x ∈ extremePoints ℝ (F - F), tau F x = c + (1 / 2 : ℝ) • x := by
  obtain ⟨x₀, hx₀⟩ := hD.polytopeSet.extremePoints_nonempty hD.nonempty
  have hneg : ∀ x ∈ extremePoints ℝ (F - F),
      (fun z ↦ tau F z - (1 / 2 : ℝ) • z) (-x) = (fun z ↦ tau F z - (1 / 2 : ℝ) • z) x := by
    intro x hx
    have hx' : -x ∈ extremePoints ℝ (F - F) := by
      have h := (centralAt_zero_sub_self F).neg_extremePoints
      exact (Set.ext_iff.1 h (-x)).1 (Set.mem_neg.2 (by simpa using hx))
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.1 (extremePoints_subset hx)
    have h1 : tau F x = a := tau_eq hF hx ha hb hab
    have h2 : tau F (-x) = b := tau_eq hF hx' hb ha (by rw [← hab]; abel)
    simp only [h1, h2, smul_neg]
    rw [← hab]
    module
  have hedge : ∀ x y, IsEdge (F - F) x y →
      ∃ t : ℝ, (fun z ↦ tau F z - (1 / 2 : ℝ) • z) x - (fun z ↦ tau F z - (1 / 2 : ℝ) • z) y =
        t • (x - y) := by
    intro x y hxy
    have hx := hxy.symm.mem_extremePoints_right
    have hy := hxy.mem_extremePoints_right
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.1 (extremePoints_subset hx)
    obtain ⟨a', ha', b', hb', hab'⟩ := mem_sub.1 (extremePoints_subset hy)
    obtain ⟨t, -, ht⟩ := hF.exists_sub_eq_smul_of_isEdge_sub_self hxy ha hb ha' hb' hab hab'
    refine ⟨t - 1 / 2, ?_⟩
    simp only [tau_eq hF hx ha hb hab, tau_eq hF hy ha' hb' hab']
    rw [show a - (1 / 2 : ℝ) • x - (a' - (1 / 2 : ℝ) • y) = (a - a') - (1 / 2 : ℝ) • (x - y) by
      module, ht]
    module
  refine ⟨tau F x₀ - (1 / 2 : ℝ) • x₀, fun x hx ↦ ?_⟩
  have := hD.apply_eq_apply_of_isEdge _ hneg hedge hx hx₀
  linear_combination (norm := module) this

/-- The vertices of `F` are `c + ½ x` for the vertices `x` of `F - F`, when `τ x = c + ½ x`. -/
private theorem extremePoints_eq_of_tau_eq (hF : PolytopeSet F) {c : E}
    (hc : ∀ x ∈ extremePoints ℝ (F - F), tau F x = c + (1 / 2 : ℝ) • x) :
    extremePoints ℝ F = c +ᵥ (1 / 2 : ℝ) • extremePoints ℝ (F - F) := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, b, hb, hvb⟩ := hF.exists_mem_extremePoints_sub_self_of_mem_extremePoints hv
    refine ⟨(1 / 2 : ℝ) • x, ⟨x, hx, rfl⟩, ?_⟩
    change c +ᵥ (1 / 2 : ℝ) • x = v
    rw [vadd_eq_add, ← hc x hx, tau_eq hF hx hv.1 hb hvb]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨h1, b, hb, hb'⟩ := tau_spec (extremePoints_subset hx)
    have := (hF.mem_extremePoints_of_sub_eq_of_mem_extremePoints_sub_self hx h1 hb hb').1
    rwa [hc x hx] at this

/-- If `F - F` is a
Hanner polytope then `F = c + ½ (F - F)` for some `c`. No finite-dimensionality or nonemptiness
hypothesis is needed. -/
theorem PolytopeSet.exists_eq_vadd_of_hannerIn_sub_self (hF : PolytopeSet F) {V : Submodule ℝ E}
    (hD : HannerIn V (F - F)) : ∃ c : E, F = c +ᵥ ((1 / 2 : ℝ) • (F - F)) := by
  obtain ⟨c, hc⟩ := exists_tau_eq_of_hannerIn hF hD
  refine ⟨c, ?_⟩
  rw [← hD.polytopeSet.convexHull_extremePoints, ← convexHull_smul, ← convexHull_vadd,
    ← extremePoints_eq_of_tau_eq hF hc, hF.convexHull_extremePoints]

/-- Consequences: if
`F - F` is a Hanner polytope then `F` has a centre `c ∈ F`, it is centrally symmetric about `c`, and
`F - F = 2 (F - c)`. -/
theorem PolytopeSet.exists_centralAt_of_hannerIn_sub_self (hF : PolytopeSet F)
    {V : Submodule ℝ E} (hD : HannerIn V (F - F)) :
    ∃ c ∈ F, CentralAt c F ∧ F - F = (2 : ℝ) • (-c +ᵥ F) := by
  obtain ⟨c, hc⟩ := hF.exists_eq_vadd_of_hannerIn_sub_self hD
  have hcF : -c +ᵥ F = (1 / 2 : ℝ) • (F - F) := by
    conv_lhs => rw [hc]
    rw [vadd_vadd, neg_add_cancel, zero_vadd]
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [hc]
    exact ⟨(1 / 2 : ℝ) • 0, ⟨0, hD.zero_mem, rfl⟩, by simp⟩
  · intro x hx
    rw [hc] at hx ⊢
    obtain ⟨_, ⟨d, hd, rfl⟩, rfl⟩ := hx
    refine ⟨(1 / 2 : ℝ) • (-d), ⟨-d, (centralAt_zero_sub_self F).neg_mem hd, rfl⟩, ?_⟩
    simp only [AffineEquiv.pointReflection_apply, vadd_eq_add, vsub_eq_sub, smul_neg]
    module
  · rw [hcF, smul_smul]
    norm_num

end KalaiD5
