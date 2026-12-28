/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.Count
public import LeanPool.MohrMascheroni.Interval
import Mathlib.Tactic.LinearCombination

/-!
# A certified search

A `State` is a list of points and a list of circles, with coordinates and squares of radii of the
form `a + b √3`. It covers a construction when it has all its points and all its circles. The checks
below are computed; the theorems say what follows from them for the constructions that a state
covers.

* `stepOK`: whatever the next circle, the construction is covered by one of the given states.
* `enclosures`: after one more circle, intervals that contain the coordinates of the new points.
-/

@[expose] public section

open Complex

namespace MohrMascheroni

/-- A point with exact coordinates. -/
abbrev Point := Quad × Quad

/-- A circle: its centre and the square of its radius. -/
abbrev Disc := Point × Quad

/-- Points and circles. -/
abbrev State := List Point × List Disc

namespace Point

/-- The point of the plane. -/
noncomputable def val (p : Point) : ℂ := ⟨p.fst.val, p.snd.val⟩

/-- The square of the distance. -/
def sqDist (p q : Point) : Quad :=
  let x := p.fst.sub q.fst
  let y := p.snd.sub q.snd
  (x.mul x).add (y.mul y)

end Point

theorem dist_mul_self (z w : ℂ) :
    dist z w * dist z w = (z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im) := by
  rw [dist_eq, Complex.norm_mul_self_eq_normSq, normSq_apply, sub_re, sub_im]

theorem Point.val_sqDist (p q : Point) :
    (p.sqDist q).val = dist p.val q.val * dist p.val q.val := by
  rw [dist_mul_self]
  simp only [sqDist, Quad.val_add, Quad.val_mul, Quad.val_sub, val]

/-- The point `0`. -/
def origin : Point := (⟨0, 0⟩, ⟨0, 0⟩)

theorem val_origin : origin.val = 0 := by
  apply Complex.ext <;> simp [origin, Point.val, Quad.val]

/-- The circle is the one of the exact data. -/
def Disc.Is (d : Disc) (c : Circle) : Prop :=
  c.center = Point.val d.fst ∧ c.radius * c.radius = d.snd.val

theorem Disc.Is.through {d : Disc} {c : Circle} {z : ℂ} (h : d.Is c) (hz : c.Through z) :
    (z.re - d.fst.fst.val) * (z.re - d.fst.fst.val) +
      (z.im - d.fst.snd.val) * (z.im - d.fst.snd.val) = d.snd.val := by
  rw [← h.right, ← hz, dist_mul_self, h.left]
  rfl

/-- The state has all the points and all the circles of the construction. -/
def State.Covers (s : State) (S : Set ℂ) (L : List Circle) : Prop :=
  (∀ z ∈ points S L, ∃ p ∈ s.fst, z = Point.val p) ∧ ∀ c ∈ L, ∃ d ∈ s.snd, Disc.Is d c

/-! ### The intersections of two circles -/

/-- The square of the distance of the centres. -/
def centerDist (d c : Disc) : Quad := c.fst.sqDist d.fst

/-- Twice the scalar product of the vector of the centres with the vector from the first centre to
an intersection. -/
def scalar (d c : Disc) : Quad := ((centerDist d c).add d.snd).sub c.snd

/-- The square of twice the cross product of the same vectors. -/
def crossSq (d c : Disc) : Quad :=
  (((centerDist d c).mul d.snd).smul 4).sub ((scalar d c).mul (scalar d c))

/-- Twice the cross product for an exact point. -/
def cross (d c : Disc) (w : Point) : Quad :=
  (((c.fst.fst.sub d.fst.fst).mul (w.snd.sub d.fst.snd)).sub
    ((c.fst.snd.sub d.fst.snd).mul (w.fst.sub d.fst.fst))).smul 2

/-- Twice the cross product for any point. -/
noncomputable def crossReal (d c : Disc) (z : ℂ) : ℝ :=
  2 * ((c.fst.fst.val - d.fst.fst.val) * (z.im - d.fst.snd.val) -
    (c.fst.snd.val - d.fst.snd.val) * (z.re - d.fst.fst.val))

theorem val_cross (d c : Disc) (w : Point) : (cross d c w).val = crossReal d c w.val := by
  simp only [cross, crossReal, Quad.val_smul, Quad.val_sub, Quad.val_mul, Point.val]
  push_cast
  ring

/-- The point is on both circles. -/
def OnBoth (d c : Disc) (z : ℂ) : Prop :=
  (z.re - d.fst.fst.val) * (z.re - d.fst.fst.val) +
      (z.im - d.fst.snd.val) * (z.im - d.fst.snd.val) = d.snd.val ∧
    (z.re - c.fst.fst.val) * (z.re - c.fst.fst.val) +
      (z.im - c.fst.snd.val) * (z.im - c.fst.snd.val) = c.snd.val

theorem val_centerDist (d c : Disc) : (centerDist d c).val =
    (c.fst.fst.val - d.fst.fst.val) * (c.fst.fst.val - d.fst.fst.val) +
      (c.fst.snd.val - d.fst.snd.val) * (c.fst.snd.val - d.fst.snd.val) := by
  simp only [centerDist, Point.sqDist, Quad.val_add, Quad.val_mul, Quad.val_sub]

theorem OnBoth.crossReal_sq {d c : Disc} {z : ℂ} (h : OnBoth d c z) :
    crossReal d c z * crossReal d c z = (crossSq d c).val := by
  obtain ⟨h1, h2⟩ := h
  simp only [crossReal, crossSq, scalar, Quad.val_sub, Quad.val_smul, Quad.val_mul, Quad.val_add,
    val_centerDist]
  rw [← h1, ← h2]
  push_cast
  ring

theorem OnBoth.re_eq {d c : Disc} {z : ℂ} (h : OnBoth d c z) :
    ((centerDist d c).smul 2).val * (z.re - d.fst.fst.val) =
      ((scalar d c).mul (c.fst.fst.sub d.fst.fst)).val +
        crossReal d c z * (-(c.fst.snd.sub d.fst.snd).val) := by
  obtain ⟨h1, h2⟩ := h
  simp only [crossReal, scalar, Quad.val_sub, Quad.val_smul, Quad.val_mul, Quad.val_add,
    val_centerDist]
  rw [← h1, ← h2]
  push_cast
  ring

theorem OnBoth.im_eq {d c : Disc} {z : ℂ} (h : OnBoth d c z) :
    ((centerDist d c).smul 2).val * (z.im - d.fst.snd.val) =
      ((scalar d c).mul (c.fst.snd.sub d.fst.snd)).val +
        crossReal d c z * (c.fst.fst.sub d.fst.fst).val := by
  obtain ⟨h1, h2⟩ := h
  simp only [crossReal, scalar, Quad.val_sub, Quad.val_smul, Quad.val_mul, Quad.val_add,
    val_centerDist]
  rw [← h1, ← h2]
  push_cast
  ring

/-- The number, or its opposite. -/
def Quad.signed (s : Bool) (q : Quad) : Quad := if s then q else q.neg

/-- The same for a real number. -/
def signedReal (s : Bool) (x : ℝ) : ℝ := if s then x else -x

theorem Quad.val_signed (s : Bool) (q : Quad) : (q.signed s).val = signedReal s q.val := by
  cases s
  · exact Quad.val_neg q
  · rfl

/-- The exact point is on the circle. -/
def onDisc (d : Disc) (w : Point) : Bool := decide (w.sqDist d.fst = d.snd)

theorem onBoth_of_onDisc {d c : Disc} {w : Point} (h1 : onDisc d w = true)
    (h2 : onDisc c w = true) : OnBoth d c w.val := by
  have key {e : Disc} (h : onDisc e w = true) : (w.sqDist e.fst).val = e.snd.val :=
    congrArg Quad.val (of_decide_eq_true h)
  have h3 := key h1
  have h4 := key h2
  simp only [Point.sqDist, Quad.val_add, Quad.val_mul, Quad.val_sub] at h3 h4
  exact ⟨h3, h4⟩

/-- The circles do not meet, or their intersection on the side `s` of the line of the centres is in
the list `P`. -/
def covered (P : List Point) (d c : Disc) (s : Bool) : Bool :=
  decide ((crossSq d c).sign < 0) ||
    P.any fun w ↦ onDisc d w && (onDisc c w && decide (0 ≤ ((cross d c w).signed s).sign))

theorem exists_of_covered {P : List Point} {d c : Disc} {s : Bool} {z : ℂ}
    (hD : 0 < (centerDist d c).val) (h : covered P d c s = true) (hz : OnBoth d c z)
    (hs : 0 ≤ signedReal s (crossReal d c z)) : ∃ p ∈ P, z = p.val := by
  rw [covered, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with h | ⟨w, hw, h⟩
  · have h1 := Quad.val_neg_of_sign h
    rw [← hz.crossReal_sq] at h1
    exact absurd h1 (not_lt.2 (mul_self_nonneg _))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := onBoth_of_onDisc h1 h2
  have h5 := Quad.val_nonneg h3
  rw [Quad.val_signed, val_cross] at h5
  have h6 : crossReal d c z = crossReal d c w.val := by
    have h7 := hz.crossReal_sq.trans h4.crossReal_sq.symm
    cases s <;> simp only [signedReal, Bool.false_eq_true, ite_true, ite_false] at hs h5 <;>
      nlinarith
  have hD' : ((centerDist d c).smul 2).val ≠ 0 := by
    rw [Quad.val_smul]
    push_cast
    positivity
  refine ⟨w, hw, Complex.ext ?_ ?_⟩
  · have h7 := hz.re_eq
    rw [h6, ← h4.re_eq] at h7
    linarith [mul_left_cancel₀ hD' h7]
  · have h7 := hz.im_eq
    rw [h6, ← h4.im_eq] at h7
    linarith [mul_left_cancel₀ hD' h7]

theorem centerDist_pos {d c : Disc} (h : d.fst.val ≠ c.fst.val) : 0 < (centerDist d c).val := by
  rw [centerDist, Point.val_sqDist]
  have := dist_pos.2 h.symm
  positivity

/-! ### The steps between exact states -/

/-- The state `t` has what the state `s` has, the circle `c`, and its intersections with the circles
of `s`. -/
def extends_ (s : State) (c : Disc) (t : State) : Bool :=
  (s.fst.all fun p ↦ decide (p ∈ t.fst)) && ((s.snd.all fun d ↦ decide (d ∈ t.snd)) &&
    (decide (c ∈ t.snd) && s.snd.all fun d ↦ decide (d.fst = c.fst) ||
      (covered t.fst d c true && covered t.fst d c false)))

theorem State.Covers.of_extends {s t : State} {c : Disc} {S : Set ℂ} {L : List Circle} {C : Circle}
    (h : s.Covers S L) (hc : c.Is C) (ht : extends_ s c t = true) : t.Covers S (C :: L) := by
  simp only [extends_, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at ht
  obtain ⟨h1, h2, h3, h4⟩ := ht
  constructor
  · intro z hz
    rcases mem_points_cons hz with hz | ⟨D, hD, hne, hz1, hz2⟩
    · obtain ⟨p, hp, rfl⟩ := h.left z hz
      exact ⟨p, h1 p hp, rfl⟩
    · obtain ⟨d, hd, hdD⟩ := h.right D hD
      have hne' : d.fst.val ≠ c.fst.val := by rwa [← hdD.left, ← hc.left]
      have hz' : OnBoth d c z := ⟨hdD.through hz1, hc.through hz2⟩
      obtain ⟨h5, h6⟩ := (h4 d hd).resolve_left fun h0 ↦ hne' (congrArg Point.val h0)
      rcases le_total 0 (crossReal d c z) with h0 | h0
      · exact exists_of_covered (centerDist_pos hne') h5 hz' h0
      · exact exists_of_covered (centerDist_pos hne') h6 hz' (neg_nonneg.2 h0)
  · intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · exact ⟨c, h3, hc⟩
    · obtain ⟨d, hd, hdD⟩ := h.right D hD
      exact ⟨d, h2 d hd, hdD⟩

/-- The circle about `p` whose radius is the distance of `q` and `r`. -/
def discOf (p q r : Point) : Disc := (p, q.sqDist r)

theorem discOf_is (p q r : Point) : (discOf p q r).Is ⟨p.val, dist q.val r.val⟩ :=
  ⟨rfl, (Point.val_sqDist q r).symm⟩

/-- Whatever circle is drawn from the points of `s`, one of the states of `N` extends `s` by it. -/
def stepOK (s : State) (N : List State) : Bool :=
  s.fst.all fun p ↦ s.fst.all fun q ↦ s.fst.all fun r ↦
    decide (q = r) || N.any fun t ↦ extends_ s (discOf p q r) t

theorem exists_covers_of_stepOK {M N : List State} (h : (M.all fun s ↦ stepOK s N) = true)
    {S : Set ℂ} {Γ : List Circle} {n : ℕ}
    (hM : ∀ L, Drawn S Γ n L → ∃ s ∈ M, State.Covers s S L) :
    ∀ L, Drawn S Γ (n + 1) L → ∃ t ∈ N, State.Covers t S L := by
  intro L hL
  cases hL with
  | draw hL hp hd he hde =>
    obtain ⟨s, hs, hsL⟩ := hM _ hL
    obtain ⟨p, hp', rfl⟩ := hsL.left _ hp
    obtain ⟨q, hq', rfl⟩ := hsL.left _ hd
    obtain ⟨r, hr', rfl⟩ := hsL.left _ he
    have h1 := List.all_eq_true.1 h s hs
    simp only [stepOK, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
    obtain ⟨t, ht, h2⟩ := (h1 p hp' q hq' r hr').resolve_left fun h0 ↦ hde (congrArg Point.val h0)
    exact ⟨t, ht, hsL.of_extends (discOf_is p q r) h2⟩

/-! ### One more circle, with intervals -/

/-- Enclosures of the two coordinates of a point. -/
abbrev Box := Enclosure × Enclosure

/-- The point is in the box. -/
def Box.Mem (z : ℂ) (b : Box) : Prop := Enclosure.Mem z.re b.fst ∧ Enclosure.Mem z.im b.snd

/-- The box of an exact point. -/
def boxOf (p : Point) : Box := (Enclosure.ofQuad p.fst, Enclosure.ofQuad p.snd)

theorem mem_boxOf (p : Point) : Box.Mem p.val (boxOf p) :=
  ⟨Enclosure.mem_ofQuad _, Enclosure.mem_ofQuad _⟩

/-- A box around the intersection of two circles on the side `s` of the line of the centres. -/
def meetBox (d c : Disc) (s : Bool) : Box :=
  let g := (Enclosure.ofQuad (crossSq d c)).sqrt
  let i := (Enclosure.ofQuad ((centerDist d c).smul 2)).inv
  let x := c.fst.fst.sub d.fst.fst
  let y := c.fst.snd.sub d.fst.snd
  let t := scalar d c
  ((Enclosure.ofQuad d.fst.fst).add (i.mulNonneg ((Enclosure.ofQuad (t.mul x)).add
      (g.mulNonneg (Enclosure.ofQuad (y.signed (!s)))))),
    (Enclosure.ofQuad d.fst.snd).add (i.mulNonneg ((Enclosure.ofQuad (t.mul y)).add
      (g.mulNonneg (Enclosure.ofQuad (x.signed s))))))

/-- The lower end of the enclosure to invert is positive. -/
def goodInverse (d c : Disc) : Bool :=
  decide (0 < (Enclosure.ofQuad ((centerDist d c).smul 2)).lo)

theorem mem_meetBox {d c : Disc} {s : Bool} {z : ℂ} (hD : 0 < (centerDist d c).val)
    (hg : goodInverse d c = true) (hz : OnBoth d c z) (hs : 0 ≤ signedReal s (crossReal d c z)) :
    Box.Mem z (meetBox d c s) := by
  have h1 := Enclosure.mem_inv (Enclosure.mem_ofQuad ((centerDist d c).smul 2))
    (of_decide_eq_true hg)
  have hD' : 0 < ((centerDist d c).smul 2).val := by
    rw [Quad.val_smul]
    push_cast
    positivity
  have h2 : signedReal s (crossReal d c z) * signedReal s (crossReal d c z) =
      (crossSq d c).val := by
    rw [← hz.crossReal_sq]
    cases s <;> simp [signedReal]
  have h3 : Enclosure.Mem (signedReal s (crossReal d c z))
      (Enclosure.ofQuad (crossSq d c)).sqrt := by
    refine Enclosure.mem_sqrt ?_ hs
    rw [h2]
    exact Enclosure.mem_ofQuad _
  have h4 := Enclosure.mem_add (Enclosure.mem_ofQuad d.fst.fst) (Enclosure.mem_mulNonneg h1
    (Enclosure.mem_add (Enclosure.mem_ofQuad ((scalar d c).mul (c.fst.fst.sub d.fst.fst)))
      (Enclosure.mem_mulNonneg h3
        (Enclosure.mem_ofQuad ((c.fst.snd.sub d.fst.snd).signed (!s))) hs)) (inv_nonneg.2 hD'.le))
  have h5 := Enclosure.mem_add (Enclosure.mem_ofQuad d.fst.snd) (Enclosure.mem_mulNonneg h1
    (Enclosure.mem_add (Enclosure.mem_ofQuad ((scalar d c).mul (c.fst.snd.sub d.fst.snd)))
      (Enclosure.mem_mulNonneg h3
        (Enclosure.mem_ofQuad ((c.fst.fst.sub d.fst.fst).signed s)) hs)) (inv_nonneg.2 hD'.le))
  have key (x p r : ℝ) (h : ((centerDist d c).smul 2).val * (x - p) = r) :
      p + (((centerDist d c).smul 2).val)⁻¹ * r = x := by
    rw [← h, inv_mul_cancel_left₀ hD'.ne']
    ring
  constructor
  · refine Eq.subst (motive := fun x ↦ Enclosure.Mem x _) (key _ _ _ ?_) h4
    rw [hz.re_eq, Quad.val_signed]
    cases s <;> simp [signedReal]
  · refine Eq.subst (motive := fun x ↦ Enclosure.Mem x _) (key _ _ _ ?_) h5
    rw [hz.im_eq, Quad.val_signed]
    cases s <;> simp [signedReal]

/-- Boxes for the points added to the state `s` by the circle `c`. -/
def newBoxes (s : State) (c : Disc) : List Box :=
  s.snd.flatMap fun d ↦ if d.fst = c.fst then [] else
    [true, false].flatMap fun e ↦ if covered s.fst d c e then [] else [meetBox d c e]

/-- The inverses needed for the boxes are good. -/
def goodInverses (s : State) (c : Disc) : Bool :=
  s.snd.all fun d ↦ decide (d.fst = c.fst) || goodInverse d c

theorem State.Covers.mem_or {s : State} {c : Disc} {S : Set ℂ} {L : List Circle} {C : Circle}
    (h : s.Covers S L) (hc : c.Is C) (hg : goodInverses s c = true) {z : ℂ}
    (hz : z ∈ points S (C :: L)) :
    (∃ p ∈ s.fst, z = Point.val p) ∨ ∃ b ∈ newBoxes s c, Box.Mem z b := by
  rcases mem_points_cons hz with hz | ⟨D, hD, hne, hz1, hz2⟩
  · exact Or.inl (h.left z hz)
  obtain ⟨d, hd, hdD⟩ := h.right D hD
  have hne' : d.fst.val ≠ c.fst.val := by rwa [← hdD.left, ← hc.left]
  have hne'' : d.fst ≠ c.fst := fun h0 ↦ hne' (congrArg Point.val h0)
  have hz' : OnBoth d c z := ⟨hdD.through hz1, hc.through hz2⟩
  have hg' : goodInverse d c = true := by
    have h1 := List.all_eq_true.1 hg d hd
    rw [Bool.or_eq_true, decide_eq_true_eq] at h1
    exact h1.resolve_left hne''
  obtain ⟨e, he⟩ : ∃ e, 0 ≤ signedReal e (crossReal d c z) := by
    rcases le_total 0 (crossReal d c z) with h0 | h0
    · exact ⟨true, h0⟩
    · exact ⟨false, neg_nonneg.2 h0⟩
  by_cases h1 : covered s.fst d c e = true
  · exact Or.inl (exists_of_covered (centerDist_pos hne') h1 hz' he)
  · refine Or.inr ⟨meetBox d c e, List.mem_flatMap.2 ⟨d, hd, ?_⟩,
      mem_meetBox (centerDist_pos hne') hg' hz' he⟩
    rw [ite_eq_right hne'']
    refine List.mem_flatMap.2 ⟨e, by cases e <;> simp, ?_⟩
    rw [ite_eq_right h1]
    exact List.mem_singleton_self _

/-- An enclosure of the square of the distance of the points of two boxes. -/
def Box.sqDist (a b : Box) : Enclosure :=
  ((a.fst.sub b.fst).sq).add ((a.snd.sub b.snd).sq)

theorem Box.mem_sqDist {z w : ℂ} {a b : Box} (hz : a.Mem z) (hw : b.Mem w) :
    Enclosure.Mem (dist z w * dist z w) (a.sqDist b) := by
  rw [dist_mul_self]
  exact Enclosure.mem_add (Enclosure.mem_sq (Enclosure.mem_sub hz.left hw.left))
    (Enclosure.mem_sq (Enclosure.mem_sub hz.right hw.right))

/-- The boxes of all the points after the circle `c`. -/
def allBoxes (s : State) (c : Disc) : List Box := s.fst.map boxOf ++ newBoxes s c

theorem State.Covers.exists_box {s : State} {c : Disc} {S : Set ℂ} {L : List Circle} {C : Circle}
    (h : s.Covers S L) (hc : c.Is C) (hg : goodInverses s c = true) {z : ℂ}
    (hz : z ∈ points S (C :: L)) : ∃ b ∈ allBoxes s c, Box.Mem z b := by
  rcases h.mem_or hc hg hz with ⟨p, hp, rfl⟩ | ⟨b, hb, h1⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hp), mem_boxOf p⟩
  · exact ⟨b, List.mem_append_right _ hb, h1⟩

/-- The pairs of elements of a list, each counted once, and an element with itself. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => ((a :: l).map fun b ↦ (a, b)) ++ pairs l

theorem mem_pairs {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    (a, b) ∈ pairs l ∨ (b, a) ∈ pairs l := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [pairs, List.mem_append, List.mem_append]
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact Or.inl (Or.inl (List.mem_map_of_mem hb))
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact Or.inr (Or.inl (List.mem_map_of_mem ha))
      · exact (ih ha' hb').imp Or.inr Or.inr

/-- Enclosures of the squares of the radii that the compass can take. -/
def radii (l : List Box) : List Enclosure := (pairs l).map fun p ↦ p.fst.sqDist p.snd

theorem exists_radius {l : List Box} {z w : ℂ} (hz : ∃ b ∈ l, Box.Mem z b)
    (hw : ∃ b ∈ l, Box.Mem w b) : ∃ r ∈ radii l, Enclosure.Mem (dist z w * dist z w) r := by
  obtain ⟨a, ha, hza⟩ := hz
  obtain ⟨b, hb, hwb⟩ := hw
  rcases mem_pairs ha hb with h | h
  · exact ⟨_, List.mem_map_of_mem h, Box.mem_sqDist hza hwb⟩
  · rw [dist_comm]
    exact ⟨_, List.mem_map_of_mem h, Box.mem_sqDist hwb hza⟩

/-- The circles that can be drawn from the points of a state, the radii without repetition. -/
def nextDiscs (s : State) : List Disc :=
  let r := ((pairs s.fst).map fun p ↦ p.fst.sqDist p.snd).dedup
  s.fst.flatMap fun p ↦ r.map fun x ↦ (p, x)

theorem exists_nextDisc {s : State} {S : Set ℂ} {L : List Circle} (h : s.Covers S L) {p d e : ℂ}
    (hp : p ∈ points S L) (hd : d ∈ points S L) (he : e ∈ points S L) :
    ∃ c ∈ nextDiscs s, Disc.Is c ⟨p, dist d e⟩ := by
  obtain ⟨p, hp', rfl⟩ := h.left _ hp
  obtain ⟨q, hq, rfl⟩ := h.left _ hd
  obtain ⟨r, hr, rfl⟩ := h.left _ he
  have key {x y : Point} (hxy : (x, y) ∈ pairs s.fst) : (p, x.sqDist y) ∈ nextDiscs s :=
    List.mem_flatMap.2 ⟨p, hp', List.mem_map_of_mem
      (List.mem_dedup.2 (List.mem_map.2 ⟨(x, y), hxy, rfl⟩))⟩
  rcases mem_pairs hq hr with h1 | h1
  · exact ⟨_, key h1, rfl, (Point.val_sqDist q r).symm⟩
  · refine ⟨_, key h1, rfl, ?_⟩
    rw [dist_comm]
    exact (Point.val_sqDist r q).symm

/-! ### The start, and the circles through a point -/

/-- A state covers the data when it has the given points and circles, and the latter have the same
centre. -/
theorem covers_start {s : State} {S : Set ℂ} {Γ : List Circle}
    (hS : ∀ z ∈ S, ∃ p ∈ s.fst, z = Point.val p) (hΓ : ∀ c ∈ Γ, ∃ d ∈ s.snd, Disc.Is d c)
    (h : ∀ c ∈ Γ, ∀ d ∈ Γ, c.center = d.center) :
    ∀ L, Drawn S Γ 0 L → ∃ t ∈ [s], State.Covers t S L := by
  rintro L ⟨⟩
  refine ⟨s, List.mem_singleton_self s, ?_, hΓ⟩
  rintro z (hz | ⟨c, hc, d, hd, hne, -⟩)
  · exact hS z hz
  · exact absurd (h c hc d hd) hne

/-- Every circle is given, or is drawn from points of the construction. -/
theorem Drawn.exists_points {S : Set ℂ} {Γ L : List Circle} {n : ℕ} (h : Drawn S Γ n L) :
    ∀ c ∈ L, c ∈ Γ ∨ ∃ p ∈ points S L, ∃ d ∈ points S L, ∃ e ∈ points S L,
      c = ⟨p, dist d e⟩ := by
  induction h with
  | start => exact fun c hc ↦ Or.inl hc
  | @draw _ L p d e _ hp hd he _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inr ⟨p, points_subset_cons _ hp, d, points_subset_cons _ hd, e,
        points_subset_cons _ he, rfl⟩
    · refine (ih c hc).imp id ?_
      rintro ⟨p, hp, d, hd, e, he, rfl⟩
      exact ⟨p, points_subset_cons _ hp, d, points_subset_cons _ hd, e,
        points_subset_cons _ he, rfl⟩

/-- After any circle added to the state `s`, no circle that can be drawn goes through `t`. -/
def avoids (t : Point) (s : State) : Bool :=
  (nextDiscs s).all fun c ↦ goodInverses s c &&
    (allBoxes s c).all fun q ↦ (radii (allBoxes s c)).all fun r ↦
      Enclosure.disjoint r (q.sqDist (boxOf t))

theorem State.Covers.dist_ne {t : Point} {s : State} (ht : avoids t s = true) {S : Set ℂ}
    {L : List Circle} (h : s.Covers S L) {c : Disc} (hc : c ∈ nextDiscs s) {C : Circle}
    (hcC : c.Is C) {p d e : ℂ} (hp : p ∈ points S (C :: L)) (hd : d ∈ points S (C :: L))
    (he : e ∈ points S (C :: L)) : dist t.val p ≠ dist d e := by
  have h1 := List.all_eq_true.1 ht c hc
  rw [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨hg, h1⟩ := h1
  obtain ⟨q, hq, hpq⟩ := h.exists_box hcC hg hp
  obtain ⟨r, hr, hder⟩ := exists_radius (h.exists_box hcC hg hd) (h.exists_box hcC hg he)
  intro h0
  refine Enclosure.ne_of_disjoint hder (Box.mem_sqDist hpq (mem_boxOf t))
    (List.all_eq_true.1 (h1 q hq) r hr) ?_
  rw [dist_comm p, h0]

/-- **Five circles are not enough.** A new point lies on two circles, so `t` needs a circle through
it before the last one, and there is none. -/
theorem not_mem_points_five {t : Point} {N : List State} (hN : N.all (avoids t) = true)
    {S : Set ℂ} {Γ : List Circle} (hS : t.val ∉ S) (hΓ : ∀ c ∈ Γ, ¬ c.Through t.val)
    (h2 : ∀ L, Drawn S Γ 2 L → ∃ s ∈ N, State.Covers s S L) {L : List Circle}
    (h : Drawn S Γ 5 L) : t.val ∉ points S L := by
  cases h with | @draw _ L4 _ _ _ h4 _ _ _ _ =>
  have key : ∀ c ∈ L4, ¬ c.Through t.val := by
    cases h4 with | @draw _ L3 p d e h3 hp hd he _ =>
    have h5 : ∀ p ∈ points S L3, ∀ d ∈ points S L3, ∀ e ∈ points S L3,
        dist t.val p ≠ dist d e := by
      cases h3 with | draw h2' hp' hd' he' _ =>
      obtain ⟨s, hs, hsL⟩ := h2 _ h2'
      obtain ⟨c, hc, hcC⟩ := exists_nextDisc hsL hp' hd' he'
      intro p hp d hd e he
      exact hsL.dist_ne (List.all_eq_true.1 hN s hs) hc hcC hp hd he
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h5 p hp d hd e he
    · rcases h3.exists_points c hc with hc | ⟨p, hp, d, hd, e, he, rfl⟩
      · exact hΓ c hc
      · exact h5 p hp d hd e he
  intro h0
  rcases mem_points_cons h0 with (h0 | ⟨c, hc, d, hd, -, h1, -⟩) | ⟨d, hd, -, h1, -⟩
  · exact hS h0
  · exact key c hc h1
  · exact key d hd h1

end MohrMascheroni
