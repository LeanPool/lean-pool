/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Keep
public import LeanPool.VertexGuards.Plane.Quad

/-! # A complex that lies in the plane, and the rule for its flips

`Placed pt S Q`: if every vertex `v` stands at the point `pt v`, the triangles of `S` are
counterclockwise triangles in the plane with the angles of `S`, and together they fill `Q`. The
`Rule` that decides the new angles in a flip is chosen so that a flip keeps this (`trueRule`,
`Placed.turn`): this is the last statement of Lemma 3.2. -/

@[expose] public section

open Real

namespace VertexGuards

namespace Room

/-! ### The four angles that a flip changes -/

section
variable {x y z w : Pt} (h1 : 0 < ccw x y z) (h2 : 0 < ccw y x w) (h3 : 0 < ccw x w z) (h4 : 0 <
  ccw y z w)
include h1 h2 h3 h4

omit h4 in
theorem split_x : angl x w z = angl x w y + angl x y z :=
  angl_add (by simp only [ccw] at *; linarith) h1 h3

omit h3 in
theorem split_y : angl y z w = angl y z x + angl y x w :=
  angl_add (by simp only [ccw] at *; linarith) h2 h4

omit h2 in
theorem split_z : angl z x y = angl z x w + angl z w y :=
  angl_add (by simp only [ccw] at *; linarith) (by simp only [ccw] at *; linarith)
    (by simp only [ccw] at *; linarith)

omit h1 in
theorem split_w : angl w y x = angl w y z + angl w z x :=
  angl_add (by simp only [ccw] at *; linarith) (by simp only [ccw] at *; linarith)
    (by simp only [ccw] at *; linarith)
end

variable {D V : Type}

/-- a new angle that satisfies all conditions of a `Rule` -/
noncomputable def middle (x₁ y₁ x₂ y₂ : ℝ) : ℝ := (max 0 (y₂ - x₁) + min (1 - x₁ - y₁) (1 - x₁ -
  x₂)) / 2

/-- `x w y z` is a convex quadrilateral in the plane, and the given numbers are the angles beside
its diagonal `x y` -/
def Fits (pt : V → Pt) (x y z w : V) (x₁ y₁ x₂ y₂ : ℝ) : Prop :=
  (0 < ccw (pt x) (pt y) (pt z) ∧ 0 < ccw (pt y) (pt x) (pt w) ∧ 0 < ccw (pt x) (pt w) (pt z) ∧
    0 < ccw (pt y) (pt z) (pt w)) ∧
  x₁ = angl (pt x) (pt y) (pt z) / π ∧ y₁ = angl (pt y) (pt z) (pt x) / π ∧
  x₂ = angl (pt x) (pt w) (pt y) / π ∧ y₂ = angl (pt y) (pt x) (pt w) / π

open Classical in
/-- **The rule for flips in the plane**: if the four vertices form a convex quadrilateral with these
angles, the new angle is the one in the plane; otherwise it is some number that a `Rule` allows. -/
noncomputable def trueRule (pt : V → Pt) : Rule V where
  cut x y z w x₁ y₁ x₂ y₂ :=
    if Fits pt x y z w x₁ y₁ x₂ y₂ then angl (pt z) (pt x) (pt w) / π else middle x₁ y₁ x₂ y₂
  sw _ _ _ _ _ _ _ _ := false
  good x y z w x₁ y₁ x₂ y₂ a1 a2 a3 a4 a5 a6 a7 a8 := by
    split_ifs with h
    · obtain ⟨⟨h1, h2, h3, h4⟩, rfl, rfl, rfl, rfl⟩ := h
      have s1 := angl_sum h1
      have s2 := angl_sum h2
      have s3 := angl_sum h3
      have k1 := split_x h1 h2 h3
      have k3 := split_z h1 h3 h4
      have k4 := split_w h2 h3 h4
      have p1 := (angl_mem (show 0 < ccw (pt z) (pt x) (pt w) by simp only [ccw] at *; linarith)).1
      have p2 := (angl_mem (show 0 < ccw (pt z) (pt w) (pt y) by simp only [ccw] at *; linarith)).1
      have p3 := (angl_mem (show 0 < ccw (pt w) (pt z) (pt x) by simp only [ccw] at *; linarith)).1
      have p4 := (angl_mem (show 0 < ccw (pt w) (pt y) (pt z) by simp only [ccw] at *; linarith)).1
      have hp := pi_pos
      have e1 : 1 - angl (pt x) (pt y) (pt z) / π - angl (pt y) (pt z) (pt x) / π =
          angl (pt z) (pt x) (pt y) / π := by field_simp; linarith
      have e2 : 1 - (angl (pt x) (pt y) (pt z) / π + angl (pt x) (pt w) (pt y) / π) -
          angl (pt z) (pt x) (pt w) / π = angl (pt w) (pt z) (pt x) / π := by field_simp; linarith
      have e3 : 1 - angl (pt x) (pt w) (pt y) / π - angl (pt y) (pt x) (pt w) / π =
          angl (pt w) (pt y) (pt x) / π := by field_simp; linarith
      rw [e1, e2, e3]
      refine ⟨div_pos p1 hp, div_lt_div_of_pos_right (by linarith) hp, div_pos p3 hp,
        div_lt_div_of_pos_right (by linarith) hp⟩
    · simp only [middle]
      have m1 := le_max_left 0 (y₂ - x₁)
      have m2 := le_max_right 0 (y₂ - x₁)
      have n1 := min_le_left (1 - x₁ - y₁) (1 - x₁ - x₂)
      have n2 := min_le_right (1 - x₁ - y₁) (1 - x₁ - x₂)
      have lt : max 0 (y₂ - x₁) < min (1 - x₁ - y₁) (1 - x₁ - x₂) :=
        max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩

variable [DecidableEq D] {S : Reg D V}

omit [DecidableEq D] in
theorem swb_true (pt : V → Pt) (S : Reg D V) (s : D) : S.swb (trueRule pt) s = false := rfl

/-- the triangle of a side, in the plane -/
def tr (pt : V → Pt) (S : Reg D V) (x : D) : Set Pt := CTri (pt (S.org x)) (pt (S.dst x)) (pt
  (S.org (S.pv x)))

/-- the triangles of `S` lie in the plane and fill `Q` -/
structure Placed (pt : V → Pt) (S : Reg D V) (Q : Set Pt) : Prop where
  pos : ∀ x ∈ S.A, 0 < ccw (pt (S.org x)) (pt (S.dst x)) (pt (S.org (S.pv x)))
  angle : ∀ x ∈ S.A, S.ang x = angl (pt (S.org x)) (pt (S.dst x)) (pt (S.org (S.pv x))) / π
  fill : ⋃ x ∈ S.A, tr pt S x = Q

variable {pt : V → Pt} {Q : Set Pt} {s : D}

omit [DecidableEq D] in
theorem tr_nx (hG : S.Glued) {x : D} (hx : x ∈ S.A) : tr pt S (S.nx x) = tr pt S x := by
  have e : S.pv (S.nx x) = x := hG.nx3 x hx
  rw [tr, tr, e]; exact cTri_rot

omit [DecidableEq D] in
theorem tr_pv (hG : S.Glued) {x : D} (hx : x ∈ S.A) : tr pt S (S.pv x) = tr pt S x := by
  rw [show S.pv x = S.nx (S.nx x) from rfl, tr_nx hG (hG.nxA x hx), tr_nx hG hx]

omit [DecidableEq D] in
/-- the two triangles beside a link are different -/
theorem Placed.not_tri [DecidableEq D] (h : Placed pt S Q) (hG : S.Glued) (hs : S.Link s) : S.lk s
  ∉ S.tri s := by
  have h1 := h.pos s hs.1
  have e := hG.ends s hs
  rw [Reg.mem_tri]
  rintro (k | k | k)
  · exact hs.2.2 k
  · -- `lk s = nx s`: then `pv s` starts where `s` starts
    have hl : S.Link (S.lk s) :=
      ⟨hs.2.1, by simpa only [hG.lk2 s hs.1] using hs.1,
        by simpa only [hG.lk2 s hs.1] using hs.2.2.symm⟩
    have h2 := hG.ends (S.lk s) hl
    rw [hG.lk2 s hs.1] at h2
    have h3 : S.org (S.pv s) = S.org s := by rw [h2, Reg.dst, k]; rfl
    rw [h3] at h1; simp at h1
  · rw [k] at e
    rw [e] at h1; simp at h1

omit [DecidableEq D] in
/-- the two triangles beside a flippable link form a convex quadrilateral -/
theorem Placed.quad (h : Placed pt S Q) (hG : S.Glued) (hs : S.Flp s) :
    Fits pt (S.org s) (S.dst s) (S.org (S.pv s)) (S.org (S.pv (S.lk s)))
      (S.ang s) (S.ang (S.nx s)) (S.ang (S.nx (S.lk s))) (S.ang (S.lk s)) := by
  classical
  obtain ⟨hl, m1, m2⟩ := hs
  have H := turned (r := trueRule pt) hG hl (h.not_tri hG hl) (swb_true pt S s)
  have hts : S.lk (S.lk s) = s := hG.lk2 s hl.1
  have d1 : S.dst (S.lk s) = S.org s := H.oc
  have a1 := h.angle s H.ms
  have a2 : S.ang (S.nx s) = angl (pt (S.dst s)) (pt (S.org (S.pv s))) (pt (S.org s)) / π := by
    have := h.angle _ H.ma
    rw [show S.pv (S.nx s) = s from H.nb] at this; exact this
  have a3 : S.ang (S.nx (S.lk s)) = angl (pt (S.org s)) (pt (S.org (S.pv (S.lk s)))) (pt (S.dst
    s)) / π := by
    have := h.angle _ H.mc
    rw [show S.pv (S.nx (S.lk s)) = S.lk s from H.ne, H.oc, H.ot] at this; exact this
  have a4 : S.ang (S.lk s) = angl (pt (S.dst s)) (pt (S.org s)) (pt (S.org (S.pv (S.lk s)))) / π
    := by
    have := h.angle _ H.mt
    rw [d1, H.ot] at this; exact this
  have c1 := h.pos s H.ms
  have c2 : 0 < ccw (pt (S.dst s)) (pt (S.org s)) (pt (S.org (S.pv (S.lk s)))) := by
    have := h.pos _ H.mt
    rw [d1, H.ot] at this; exact this
  have ht : S.Link (S.lk s) := ⟨H.mt, by rw [hts]; exact H.ms, by rw [hts]; exact H.nst⟩
  have hp := pi_pos
  have k1 : S.ang s + S.ang (S.nx (S.lk s)) < 1 := by
    by_contra k; exact m1 ⟨hl, not_lt.1 k⟩
  have k2 : S.ang (S.lk s) + S.ang (S.nx s) < 1 := by
    by_contra k; exact m2 ⟨ht, by rw [hts]; exact not_lt.1 k⟩
  refine ⟨⟨c1, c2, ?_, ?_⟩, a1, a2, a3, a4⟩
  · refine (angl_lt (by simp only [ccw] at *; linarith) c1).1 ?_
    rw [a1, a3, ← add_div, div_lt_one hp] at k1; linarith
  · refine (angl_lt (by simp only [ccw] at *; linarith) c2).1 ?_
    rw [a4, a2, ← add_div, div_lt_one hp] at k2; linarith

/-- **A flip by `trueRule` stays in the plane**, and the triangles fill the same set. -/
theorem Placed.turn (h : Placed pt S Q) (hG : S.Glued) (hs : S.Flp s) :
    Placed pt (S.flip (trueRule pt) s) Q := by
  have hF := h.quad hG hs
  have H := turned (r := trueRule pt) hG hs.1 (h.not_tri hG hs.1) (swb_true pt S s)
  have hg : S.gz (trueRule pt) s = angl (pt (S.org (S.pv s))) (pt (S.org s)) (pt (S.org (S.pv
    (S.lk s)))) / π :=
    ite_eq_left hF
  obtain ⟨⟨h1, h2, h3, h4⟩, a1, a2, a3, a4⟩ := hF
  have hp := pi_pos
  have s1 := angl_sum h1
  have s2 := angl_sum h2
  have s3 := angl_sum h3
  have k1 := split_x h1 h2 h3
  have k2 := split_y h1 h2 h4
  have k3 := split_z h1 h3 h4
  have k4 := split_w h2 h3 h4
  have a5 : S.ang (S.pv s) = angl (pt (S.org (S.pv s))) (pt (S.org s)) (pt (S.dst s)) / π := by
    have := h.angle _ H.mb
    have e : S.pv (S.pv s) = S.nx s := by change S.nx (S.nx (S.pv s)) = _; rw [H.nb]
    rw [e, Reg.dst, H.nb] at this; exact this
  have a6 : S.ang (S.pv (S.lk s)) = angl (pt (S.org (S.pv (S.lk s)))) (pt (S.dst s)) (pt (S.org
    s)) / π := by
    have := h.angle _ H.me
    have e : S.pv (S.pv (S.lk s)) = S.nx (S.lk s) := by change S.nx (S.nx (S.pv (S.lk s))) = _; rw
      [H.ne]
    rw [e, Reg.dst, H.ne, H.ot, H.oc] at this; exact this
  -- the corners of the triangles of the six sides after the flip
  let S' := S.flip (trueRule pt) s
  have t : ∀ x p q, S'.nx x = p → S'.nx p = q → S'.dst x = S'.org p ∧ S'.org (S'.pv x) = S'.org q
    := by
    intro x p q e1 e2
    exact ⟨by rw [Reg.dst, e1], by rw [Reg.pv, e1, e2]⟩
  obtain ⟨xs1, xs2⟩ := t _ _ _ H.xs H.xb
  obtain ⟨xa1, xa2⟩ := t _ _ _ H.xa H.xt
  obtain ⟨xb1, xb2⟩ := t _ _ _ H.xb H.xc
  obtain ⟨xt1, xt2⟩ := t _ _ _ H.xt H.xe
  obtain ⟨xc1, xc2⟩ := t _ _ _ H.xc H.xs
  obtain ⟨xe1, xe2⟩ := t _ _ _ H.xe H.xa
  rw [show S'.org _ = _ from H.ob'] at xs1 xc2
  rw [show S'.org _ = _ from H.oc'] at xs2 xb1
  rw [show S'.org _ = _ from H.ot'] at xa1 xe2
  rw [show S'.org _ = _ from H.oe'] at xa2 xt1
  rw [show S'.org _ = _ from H.os'] at xb2 xc1
  rw [show S'.org _ = _ from H.oa'] at xt2 xe1
  have os' : S'.org s = _ := H.os'
  have oa' : S'.org (S.nx s) = _ := H.oa'
  have ob' : S'.org (S.pv s) = _ := H.ob'
  have ot' : S'.org (S.lk s) = _ := H.ot'
  have oc' : S'.org (S.nx (S.lk s)) = _ := H.oc'
  have oe' : S'.org (S.pv (S.lk s)) = _ := H.oe'
  have hoth : ∀ x ∈ S.A, x ≠ s → x ≠ S.nx s → x ≠ S.pv s → x ≠ S.lk s → x ≠ S.nx (S.lk s) →
      x ≠ S.pv (S.lk s) → S'.org x = S.org x ∧ S'.dst x = S.dst x ∧ S'.org (S'.pv x) = S.org (S.pv
        x) := by
    intro x hx k1 k2 k3 k4 k5 k6
    obtain ⟨_, b2, b3, b4, b5⟩ := H.other3 hx k1 k2 k3 k4 k5 k6 hG
    exact ⟨b3, b4, by rw [show S'.pv x = _ from b2]; exact b5⟩
  refine ⟨?_, ?_, ?_⟩
  · refine H.cases ?_ ?_ ?_ ?_ ?_ ?_ fun x hx k1 k2 k3 k4 k5 k6 => ?_
    · rw [os', xs1, xs2]; simp only [ccw] at *; linarith
    · rw [oa', xa1, xa2]; simp only [ccw, Reg.dst] at *; linarith
    · rw [ob', xb1, xb2]; simp only [ccw] at *; linarith
    · rw [ot', xt1, xt2]; simp only [ccw, Reg.dst] at *; linarith
    · rw [oc', xc1, xc2]; exact h3
    · rw [oe', xe1, xe2]; simp only [ccw, Reg.dst] at *; linarith
    · obtain ⟨b1, b2, b3⟩ := hoth x hx k1 k2 k3 k4 k5 k6
      rw [b1, b2, b3]; exact h.pos x hx
  · refine H.cases ?_ ?_ ?_ ?_ ?_ ?_ fun x hx k1 k2 k3 k4 k5 k6 => ?_
    · rw [os', xs1, xs2, H.gs, hg, a1, a3]; field_simp; linarith
    · rw [oa', xa1, xa2, H.ga, a2, a4, ← add_div]; congr 1; exact k2.symm
    · rw [ob', xb1, xb2, H.gb, hg]
    · rw [ot', xt1, xt2, H.gt, hg, a5, ← sub_div]; congr 1
      change _ = angl _ _ (pt (S.dst s)); linarith
    · rw [oc', xc1, xc2, H.gc, a1, a3, ← add_div]; congr 1; linarith
    · rw [oe', xe1, xe2, H.ge, hg, a1, a3, a6]; field_simp
      change _ = angl _ (pt (S.dst s)) _; linarith
    · obtain ⟨b1, b2, b3⟩ := hoth x hx k1 k2 k3 k4 k5 k6
      obtain ⟨_, _, _, b4⟩ := H.other x hx k1 k2 k3 k4 k5 k6
      rw [b1, b2, b3, show S'.ang x = S.ang x from b4]; exact h.angle x hx
  · have hG' : S'.Glued := glued_turn hG H
    have hq := quad_two h1 h2 h3 h4
    have m1 : tr pt S s = CTri (pt (S.org s)) (pt (S.dst s)) (pt (S.org (S.pv s))) := rfl
    have m2 : tr pt S (S.lk s) = CTri (pt (S.dst s)) (pt (S.org s)) (pt (S.org (S.pv (S.lk s))))
      := by
      rw [tr, H.ot, show S.dst (S.lk s) = S.org s from H.oc]; rfl
    have n1 : tr pt S' (S.nx (S.lk s)) = CTri (pt (S.org s)) (pt (S.org (S.pv (S.lk s)))) (pt
      (S.org (S.pv s))) := by
      rw [tr, oc', xc1, xc2]
    have n2 : tr pt S' (S.nx s) = CTri (pt (S.dst s)) (pt (S.org (S.pv s))) (pt (S.org (S.pv (S.lk
      s)))) := by
      rw [tr, oa', xa1, xa2]; rfl
    rw [← m1, ← m2, ← n1, ← n2] at hq
    -- the other new triangles are these two
    have r1 : tr pt S' s = tr pt S' (S.nx (S.lk s)) := by
      have := tr_nx (pt := pt) hG' (x := S.nx (S.lk s)) H.mc; rwa [show S'.nx _ = _ from H.xc] at
        this
    have r2 : tr pt S' (S.pv s) = tr pt S' (S.nx (S.lk s)) := by
      have := tr_nx (pt := pt) hG' (x := s) H.ms; rw [show S'.nx _ = _ from H.xs] at this; rw
        [this, r1]
    have r3 : tr pt S' (S.lk s) = tr pt S' (S.nx s) := by
      have := tr_nx (pt := pt) hG' (x := S.nx s) H.ma; rwa [show S'.nx _ = _ from H.xa] at this
    have r4 : tr pt S' (S.pv (S.lk s)) = tr pt S' (S.nx s) := by
      have := tr_nx (pt := pt) hG' (x := S.lk s) H.mt; rw [show S'.nx _ = _ from H.xt] at this; rw
        [this, r3]
    have old : ∀ x ∈ S.A, tr pt S x ⊆ ⋃ x ∈ S.A, tr pt S x := fun x hx => Set.subset_iUnion₂ (s :=
      fun x _ => tr pt S x) x hx
    have new : ∀ x ∈ S.A, tr pt S' x ⊆ ⋃ x ∈ S.A, tr pt S' x := fun x hx => Set.subset_iUnion₂ (s
      := fun x _ => tr pt S' x) x hx
    have o1 : tr pt S' (S.nx (S.lk s)) ∪ tr pt S' (S.nx s) ⊆ ⋃ x ∈ S.A, tr pt S x := by
      rw [← hq]; exact Set.union_subset (old _ H.ms) (old _ H.mt)
    have o2 : tr pt S s ∪ tr pt S (S.lk s) ⊆ ⋃ x ∈ S.A, tr pt S' x := by
      rw [hq]; exact Set.union_subset (new _ H.mc) (new _ H.ma)
    have w1 := Set.subset_union_left.trans o1
    have w2 := Set.subset_union_right.trans o1
    have v1 := Set.subset_union_left.trans o2
    have v2 := Set.subset_union_right.trans o2
    have same : ∀ x ∈ S.A, x ≠ s → x ≠ S.nx s → x ≠ S.pv s → x ≠ S.lk s → x ≠ S.nx (S.lk s) →
        x ≠ S.pv (S.lk s) → tr pt S' x = tr pt S x := by
      intro x hx k1 k2 k3 k4 k5 k6
      obtain ⟨b1, b2, b3⟩ := hoth x hx k1 k2 k3 k4 k5 k6
      rw [tr, tr, b1, b2, b3]
    rw [← h.fill]
    refine Set.Subset.antisymm (Set.iUnion₂_subset ?_) (Set.iUnion₂_subset ?_)
    · refine H.cases ?_ w2 ?_ ?_ w1 ?_ fun x hx k1 k2 k3 k4 k5 k6 => ?_
      · rw [r1]; exact w1
      · rw [r2]; exact w1
      · rw [r3]; exact w2
      · rw [r4]; exact w2
      · rw [same x hx k1 k2 k3 k4 k5 k6]; exact old x hx
    · refine H.cases v1 ?_ ?_ v2 ?_ ?_ fun x hx k1 k2 k3 k4 k5 k6 => ?_
      · rw [tr_nx hG H.ms]; exact v1
      · rw [tr_pv hG H.ms]; exact v1
      · rw [tr_nx hG H.mt]; exact v2
      · rw [tr_pv hG H.mt]; exact v2
      · rw [← same x hx k1 k2 k3 k4 k5 k6]; exact new x hx

end Room

end VertexGuards
