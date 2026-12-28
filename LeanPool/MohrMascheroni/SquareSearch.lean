/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.States
import Mathlib.Tactic.LinearCombination

/-!
# The search for an inscribed square

After the given circle and three others, no two of the points are neighbouring vertices of an
inscribed square. If two of them are opposite vertices, the other two vertices are not constructed,
and no circle that can be drawn goes through both, except the given one. As a fourth circle meets
the given one in two points at most, four circles are not enough.
-/

@[expose] public section

open Complex

namespace MohrMascheroni

namespace Box

/-- The quarter turn about `0`. -/
def turn (b : Box) : Box := (b.snd.neg, b.fst)

/-- The half turn about `0`. -/
def opp (b : Box) : Box := (b.fst.neg, b.snd.neg)

/-- The boxes have no common point. -/
def apart (a b : Box) : Bool := a.fst.disjoint b.fst || a.snd.disjoint b.snd

variable {z w : ℂ} {a b : Box}

theorem mem_turn (h : a.Mem z) : a.turn.Mem (I * z) := by
  constructor
  · simpa [turn] using Enclosure.mem_neg h.right
  · simpa [turn] using h.left

theorem mem_opp (h : a.Mem z) : a.opp.Mem (-z) :=
  ⟨Enclosure.mem_neg h.left, Enclosure.mem_neg h.right⟩

theorem ne_of_apart (hz : a.Mem z) (hw : b.Mem w) (h : a.apart b = true) : z ≠ w := by
  rintro rfl
  rw [apart, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Enclosure.ne_of_disjoint hz.left hw.left h rfl
  · exact Enclosure.ne_of_disjoint hz.right hw.right h rfl

end Box

/-- The point `0`. -/
def origin : Point := (⟨0, 0⟩, ⟨0, 0⟩)

theorem val_origin : origin.val = 0 := by
  apply Complex.ext <;> simp [origin, Point.val, Quad.val]

/-- The boxes of the points other than `0`. -/
def otherBoxes (s : State) (c : Disc) : List Box :=
  (s.fst.filter fun p ↦ decide (p ≠ origin)).map boxOf ++ newBoxes s c

/-- The other two vertices are not among the points, and no circle goes through both. -/
def oppositeOK (s : State) (c : Disc) (a : Box) : Bool :=
  ((allBoxes s c).all fun x ↦ x.apart a.turn && x.apart a.turn.opp) &&
    (otherBoxes s c).all fun q ↦ (q.sqDist a.turn).disjoint (q.sqDist a.turn.opp) ||
      (radii (allBoxes s c)).all fun r ↦
        r.disjoint (q.sqDist a.turn) || r.disjoint (q.sqDist a.turn.opp)

/-- The check for a state, and for the square of the radius of the given circle. -/
def noSquare (ρ : Quad) (s : State) : Bool :=
  (nextDiscs s).all fun c ↦ goodInverses s c &&
    (allBoxes s c).all fun a ↦ (a.sqDist (boxOf origin)).disjoint (Enclosure.ofQuad ρ) ||
      (((allBoxes s c).all fun b ↦ b.apart a.turn) &&
        (((allBoxes s c).all fun b ↦ b.apart a.opp) || oppositeOK s c a))

/-- What the check gives for the points `P` constructed before the last circle. -/
structure SquareFree (P : Set ℂ) (r : ℝ) : Prop where
  /-- No two neighbouring vertices. -/
  turn : ∀ u ∈ P, ‖u‖ = r → I * u ∉ P
  /-- With two opposite vertices, no circle through the other two. -/
  opposite : ∀ u ∈ P, ‖u‖ = r → -u ∈ P → ∀ p ∈ P, p ≠ 0 → ∀ d ∈ P, ∀ e ∈ P,
    dist (I * u) p = dist d e → dist (-(I * u)) p ≠ dist d e

theorem State.Covers.squareFree {ρ : Quad} {s : State} (ht : noSquare ρ s = true) {S : Set ℂ}
    {L : List Circle} (h : s.Covers S L) {c : Disc} (hc : c ∈ nextDiscs s) {C : Circle}
    (hcC : c.Is C) {r : ℝ} (hr : r * r = ρ.val) : SquareFree (points S (C :: L)) r := by
  have h1 := List.all_eq_true.1 ht c hc
  rw [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨hg, h1⟩ := h1
  have key {u : ℂ} (hu : u ∈ points S (C :: L)) (hur : ‖u‖ = r) : ∃ a ∈ allBoxes s c,
      a.Mem u ∧ ((∀ b ∈ allBoxes s c, b.apart a.turn = true) ∧
        ((∀ b ∈ allBoxes s c, b.apart a.opp = true) ∨ oppositeOK s c a = true)) := by
    obtain ⟨a, ha, hau⟩ := h.exists_box hcC hg hu
    refine ⟨a, ha, hau, ?_⟩
    have h2 := h1 a ha
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h2
    refine h2.resolve_left fun h0 ↦ ?_
    refine Enclosure.ne_of_disjoint (Box.mem_sqDist hau (mem_boxOf origin))
      (Enclosure.mem_ofQuad ρ) h0 ?_
    rw [val_origin, dist_zero_right, hur, hr]
  constructor
  · intro u hu hur hu'
    obtain ⟨a, -, hau, h2, -⟩ := key hu hur
    obtain ⟨b, hb, hbu⟩ := h.exists_box hcC hg hu'
    exact Box.ne_of_apart hbu (Box.mem_turn hau) (h2 b hb) rfl
  · intro u hu hur hu' p hp hp0 d hd e he h3 h4
    obtain ⟨a, -, hau, -, h2⟩ := key hu hur
    obtain ⟨b, hb, hbu⟩ := h.exists_box hcC hg hu'
    have h5 := h2.resolve_left fun h0 ↦ Box.ne_of_apart hbu (Box.mem_opp hau) (h0 b hb) rfl
    rw [oppositeOK, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h5
    obtain ⟨q, hq, hpq⟩ : ∃ q ∈ otherBoxes s c, q.Mem p := by
      rcases h.mem_or hcC hg hp with ⟨w, hw, rfl⟩ | ⟨q, hq, h6⟩
      · refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hw, ?_⟩)),
          mem_boxOf w⟩
        rw [decide_eq_true_eq]
        rintro rfl
        exact hp0 val_origin
      · exact ⟨q, List.mem_append_right _ hq, h6⟩
    obtain ⟨x, hx, hdx⟩ := exists_radius (h.exists_box hcC hg hd) (h.exists_box hcC hg he)
    have h6 := h5.right q hq
    simp only [Bool.or_eq_true, List.all_eq_true] at h6
    have h7 := Box.mem_sqDist hpq (Box.mem_turn hau)
    have h8 := Box.mem_sqDist hpq (Box.mem_opp (Box.mem_turn hau))
    rw [dist_comm, h3] at h7
    rw [dist_comm, h4] at h8
    rcases h6 with h6 | h6
    · exact Enclosure.ne_of_disjoint h7 h8 h6 rfl
    · rcases h6 x hx with h6 | h6
      · exact Enclosure.ne_of_disjoint hdx h7 h6 rfl
      · exact Enclosure.ne_of_disjoint hdx h8 h6 rfl

/-- The vertices of a square inscribed in the circle of radius `r` about `0` are among the
points. -/
def HasSquare (P : Set ℂ) (r : ℝ) : Prop :=
  ∃ v : ℂ, ‖v‖ = r ∧ v ∈ P ∧ I * v ∈ P ∧ -v ∈ P ∧ -(I * v) ∈ P

/-- **Four circles are not enough** for the inscribed square. -/
theorem not_hasSquare_four {ρ : Quad} {N : List State} (hN : N.all (noSquare ρ) = true)
    {S : Set ℂ} {r : ℝ} (hr0 : 0 < r) (hr : r * r = ρ.val)
    (h2 : ∀ L, Drawn S [⟨0, r⟩] 2 L → ∃ s ∈ N, State.Covers s S L) {L : List Circle}
    (h : Drawn S [⟨0, r⟩] 4 L) : ¬ HasSquare (points S L) r := by
  cases h with | @draw _ L3 p d e h3 hp hd he _ =>
  have hP : SquareFree (points S L3) r := by
    cases h3 with | draw h2' hp' hd' he' _ =>
    obtain ⟨s, hs, hsL⟩ := h2 _ h2'
    obtain ⟨c, hc, hcC⟩ := exists_nextDisc hsL hp' hd' he'
    exact hsL.squareFree (List.all_eq_true.1 hN s hs) hc hcC hr
  have hΓ : (⟨0, r⟩ : Circle) ∈ L3 := h3.subset _ (List.mem_singleton_self _)
  -- a vertex is an older point, or it is on the last circle and this circle has another centre
  have split {u : ℂ} (hu : ‖u‖ = r) (h0 : u ∈ points S (⟨p, dist d e⟩ :: L3)) :
      u ∈ points S L3 ∨ p ≠ 0 ∧ dist u p = dist d e := by
    rcases mem_points_cons h0 with h0 | ⟨D, hD, hne, h1, h2⟩
    · exact Or.inl h0
    by_cases hp0 : p = 0
    · refine Or.inl (Or.inr ⟨D, hD, _, hΓ, ?_, h1, ?_⟩)
      · exact hp0 ▸ hne
      · exact (dist_zero_right u).trans hu
    · exact Or.inr ⟨hp0, h2⟩
  have three {u : ℂ} (hu : ‖u‖ = r) (hp0 : p ≠ 0) (h1 : dist (I * u) p = dist d e)
      (h2 : dist (-(I * u)) p = dist d e) (h3 : dist (-u) p = dist d e) : False := by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ hr0.ne')
    have h4 := eq_or_eq_of_dist_eq (c := 0) (c' := p) (p := I * u) (q := -(I * u)) (z := -u)
      hp0.symm (fun h ↦ mul_ne_zero I_ne_zero hu0 (self_eq_neg.1 h)) (by simp) (h1.trans h2.symm)
      (by simp) (h3.trans h2.symm)
    have h5 : u * u = 0 := by
      have h6 : (-u) * (-u) = (I * u) * (I * u) := by
        rcases h4 with h4 | h4 <;> rw [h4]
        ring
      linear_combination h6 / 2 + u * u / 2 * I_mul_I
    exact hu0 (mul_self_eq_zero.1 h5)
  have main {u : ℂ} (hu : ‖u‖ = r) (h0 : u ∈ points S L3)
      (h1 : I * u ∈ points S (⟨p, dist d e⟩ :: L3)) (h2 : -u ∈ points S (⟨p, dist d e⟩ :: L3))
      (h3 : -(I * u) ∈ points S (⟨p, dist d e⟩ :: L3)) : False := by
    have hi : ‖I * u‖ = r := by rw [norm_mul, norm_I, one_mul, hu]
    obtain ⟨hp0, h4⟩ := (split hi h1).resolve_left (hP.turn u h0 hu)
    obtain ⟨-, h5⟩ := (split (by rw [norm_neg, hi]) h3).resolve_left fun h6 ↦ by
      refine hP.turn _ h6 (by rw [norm_neg, hi]) ?_
      convert h0 using 1
      linear_combination -u * I_mul_I
    rcases split (by rw [norm_neg, hu]) h2 with h6 | ⟨-, h6⟩
    · exact hP.opposite u h0 hu h6 p hp hp0 d hd e he h4 h5
    · exact three hu hp0 h4 h5 h6
  rintro ⟨v, hv, h1, h2, h3, h4⟩
  have e1 : I * (I * v) = -v := by linear_combination v * I_mul_I
  have e2 : I * -v = -(I * v) := mul_neg I v
  rcases split hv h1 with h5 | ⟨hp0, h5⟩
  · exact main hv h5 h2 h3 h4
  have hi : ‖I * v‖ = r := by rw [norm_mul, norm_I, one_mul, hv]
  rcases split hi h2 with h6 | ⟨-, h6⟩
  · exact main hi h6 (e1 ▸ h3) h4 (by rwa [e1, neg_neg])
  rcases split (by rw [norm_neg, hv]) h3 with h7 | ⟨-, h7⟩
  · exact main (by rw [norm_neg, hv]) h7 (e2 ▸ h4) (by rwa [neg_neg]) (by rwa [e2, neg_neg])
  · exact three hi hp0 (by rw [e1, h7]) (by rw [e1, neg_neg, h5]) (by
      rcases split (by rw [norm_neg, hi]) h4 with h8 | ⟨-, h8⟩
      · exact (main (by rw [norm_neg, hi]) h8 (by rwa [mul_neg, e1, neg_neg]) (by rwa [neg_neg])
          (by rwa [mul_neg, e1, neg_neg])).elim
      · exact h8)

end MohrMascheroni
