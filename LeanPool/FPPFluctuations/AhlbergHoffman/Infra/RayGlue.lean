/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Statements.Rays
public import LeanPool.FPPFluctuations.AhlbergHoffman.Statements.IsBigeodesic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.TreeOrder

/-!
# Glue between the geodesic rays and the planar layer

The graph `grid` is the planar `squareLattice`. With positive edge weights, geodesic walks
are paths, so rays and bigeodesics are `Planar.IsRay` and `Planar.IsLine`; with unique
finite geodesics, two rays from a common root are `Planar.TreeLike`.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.Glue

open AhlbergHoffman

theorem grid_eq_squareLattice : AhlbergHoffman.grid = Planar.squareLattice :=
  Planar.squareLattice_eq_fromRel.symm

theorem walkCost_cons (ω : Config) {u v w : ℤ × ℤ} (h : grid.Adj u v) (p : grid.Walk v w) :
    walkCost ω (SimpleGraph.Walk.cons h p) =
      ω ⟨s(u, v), h⟩ + walkCost ω p := by
  simp [walkCost]

theorem walkCost_append (ω : Config) {u v w : ℤ × ℤ} (p : grid.Walk u v) (q : grid.Walk v w) :
    walkCost ω (p.append q) = walkCost ω p + walkCost ω q := by
  simp [walkCost, SimpleGraph.Walk.darts_append]

theorem walkCost_copy (ω : Config) {u v u' v' : ℤ × ℤ} (p : grid.Walk u v) (hu : u = u')
    (hv : v = v') : walkCost ω (p.copy hu hv) = walkCost ω p := by
  subst hu hv; rfl

theorem passageTime_le (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    passageTime ω u v ≤ walkCost ω p :=
  ciInf_le (OrderBot.bddBelow _) p

/-- With positive weights, a non-path walk can be strictly shortened. -/
theorem exists_walkCost_lt (ω : Config) (hpos : ∀ e : Edge, 0 < ω e) :
    ∀ {u v : ℤ × ℤ} (p : grid.Walk u v), ¬ p.IsPath → ∃ q : grid.Walk u v, walkCost ω q < walkCost
      ω p
  | _, _, .nil, h => absurd SimpleGraph.Walk.IsPath.nil h
  | u, v, .cons (v := w) h p, hn => by
    by_cases hp : p.IsPath
    · have hu : u ∈ p.support := by
        by_contra hu
        exact hn (hp.cons hu)
      have hs := p.take_spec hu
      have hc : walkCost ω (SimpleGraph.Walk.cons h p) =
          (ω ⟨s(u, w), h⟩ + walkCost ω (p.takeUntil u hu)) + walkCost ω (p.dropUntil u hu) := by
        have hp' : walkCost ω p =
            walkCost ω (p.takeUntil u hu) + walkCost ω (p.dropUntil u hu) := by
          conv_lhs => rw [← hs]
          rw [walkCost_append]
        rw [walkCost_cons, hp', add_assoc]
      refine ⟨p.dropUntil u hu, ?_⟩
      rw [hc]
      have := hpos ⟨s(u, w), h⟩
      exact lt_add_of_pos_left _ (add_pos_of_pos_of_nonneg this (by positivity))
    · obtain ⟨q, hq⟩ := exists_walkCost_lt ω hpos p hp
      refine ⟨.cons h q, ?_⟩
      rw [walkCost_cons, walkCost_cons]
      exact add_lt_add_right hq _

theorem isPath_of_isGeodesic {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {u v : ℤ × ℤ}
    {p : grid.Walk u v} (hp : IsGeodesic ω p) : p.IsPath := by
  by_contra hn
  obtain ⟨q, hq⟩ := exists_walkCost_lt ω hpos p hn
  exact absurd (hp ▸ passageTime_le ω q) (not_le.2 hq)

theorem support_raySegment (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i n : ℕ) :
    (raySegment g hg i n).support = (List.range (n + 1)).map fun j => g (i + j) := by
  induction n with
  | zero => simp [raySegment]
  | succ n ih =>
    rw [raySegment, SimpleGraph.Walk.support_concat, ih, List.range_succ (n := n + 1),
      List.map_append]
    simp

theorem length_raySegment (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i n : ℕ) :
    (raySegment g hg i n).length = n := by
  induction n with
  | zero => simp [raySegment]
  | succ n ih => simp [raySegment, ih]

/-- The segments of a ray with positive weights are paths. -/
theorem isPath_raySegment {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {g : ℕ → ℤ × ℤ}
    (hr : IsRay ω g) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i n : ℕ) :
    (raySegment g hg i n).IsPath := by
  obtain ⟨hg', h⟩ := hr
  exact isPath_of_isGeodesic hpos (h i n)

/-- A ray with positive weights is a planar ray. -/
theorem isRay_planar {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {g : ℕ → ℤ × ℤ}
    (hr : IsRay ω g) : Planar.IsRay Planar.squareLattice g := by
  obtain ⟨hg, h⟩ := hr
  refine ⟨fun n => grid_eq_squareLattice ▸ hg n, ?_⟩
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hnd := (isPath_of_isGeodesic hpos (h 0 b)).support_nodup
  rw [support_raySegment, List.nodup_map_iff_inj_on (List.nodup_range)] at hnd
  have := hnd a (by simp; omega) b (by simp) (by simpa using hab)
  exact hne this

theorem isLine_planar {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {g : ℤ → ℤ × ℤ}
    (hb : IsBigeodesic ω g) : Planar.IsLine Planar.squareLattice g := by
  have hr := fun i => isRay_planar hpos (hb i)
  refine ⟨fun n => ?_, ?_⟩
  · have := (hr n).adj 0
    simpa [add_assoc] using this
  · intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have := (hr a).injective (a₁ := 0) (a₂ := (b - a).toNat) (by simp [Int.toNat_of_nonneg (by
      omega : 0 ≤ b - a), hab])
    omega

/-- The segment of `g` from its root `g 0` to `g i`, with the endpoint `g (0 + i)` rewritten. -/
def rayPrefix (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    grid.Walk (g 0) (g i) :=
  (raySegment g hg 0 i).copy rfl (congrArg g (Nat.zero_add i))

theorem support_rayPrefix (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    (rayPrefix g hg i).support = (List.range (i + 1)).map g := by
  simp [rayPrefix, support_raySegment]

theorem length_rayPrefix (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    (rayPrefix g hg i).length = i := by
  simp [rayPrefix, length_raySegment]

theorem isGeodesic_rayPrefix {ω : Config} {g : ℕ → ℤ × ℤ} (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (h : ∀ i n, IsGeodesic ω (raySegment g hg i n)) (i : ℕ) : IsGeodesic ω (rayPrefix g hg i) := by
  have key : ∀ m (e : 0 + i = m),
      IsGeodesic ω ((raySegment g hg 0 i).copy rfl (congrArg g e)) := by
    intro m e
    subst e
    simpa [IsGeodesic] using h 0 i
  exact key i (Nat.zero_add i)

/-- With unique finite geodesics, the segment of a ray from its root to any of its vertices is
the unique geodesic. -/
theorem eq_rayPrefix_of_isGeodesic {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (h : ∀ i n, IsGeodesic ω (raySegment g hg i n))
    (i : ℕ) (q : grid.Walk (g 0) (g i)) (hq : IsGeodesic ω q) : q = rayPrefix g hg i :=
  (hu _ _).unique hq (isGeodesic_rayPrefix hg h i)

/-- With unique finite geodesics, two rays from a common root are
tree-like (no positivity needed). -/
theorem treeLike_of_mem_rays {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x : ℤ × ℤ}
    {g h : ℕ → ℤ × ℤ} (hgx : g ∈ rays ω x) (hhx : h ∈ rays ω x) : Planar.TreeLike g h := by
  obtain ⟨hg0, hg, hgg⟩ := hgx
  obtain ⟨hh0, hh, hhh⟩ := hhx
  intro i j hij
  have e0 : g 0 = h 0 := hg0.trans hh0.symm
  have hq : IsGeodesic ω ((rayPrefix h hh j).copy e0.symm hij.symm) := by
    have := isGeodesic_rayPrefix hh hhh j
    unfold IsGeodesic at this ⊢
    rw [walkCost_copy]
    rw [this]
    rw [← hij, ← e0]
  have heq := eq_rayPrefix_of_isGeodesic hu hg hgg i _ hq
  have hs := congrArg SimpleGraph.Walk.support heq
  have hl := congrArg SimpleGraph.Walk.length heq
  rw [SimpleGraph.Walk.length_copy, length_rayPrefix, length_rayPrefix] at hl
  subst hl
  refine ⟨rfl, fun k hk => ?_⟩
  rw [SimpleGraph.Walk.support_copy, support_rayPrefix, support_rayPrefix] at hs
  have := congrArg (fun l => l[k]?) hs
  simpa [List.getElem?_range, Nat.lt_succ_of_le hk] using this.symm

end AhlbergHoffman.Glue
