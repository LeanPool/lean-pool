/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.Checks
public import LeanPool.MohrMascheroni.SquareChecks
import Mathlib.Tactic.LinearCombination

/-!
# The least number of circles

* `isLeast_double`: three circles to double a segment.
* `isLeast_midpoint`: six circles for the midpoint of two points.
* `isLeast_center`: six circles for the centre of a given circle, from two of its points.
* `isLeast_square`: five circles for the square inscribed in a given circle, from its centre and a
  point.

The compass keeps its opening in these statements. The circles of the constructions that reach the
bounds go through a constructed point, except the last one for the square.

For the centre, the least number is that of the constructions that succeed for all the positions of
the two points for which the circles of `exists_napoleon` meet: a position is given for which five
circles always fail. The constructions may use only the points given and those obtained from them,
not points chosen at will.
-/

@[expose] public section

open Complex

namespace MohrMascheroni

/-! ### Drawing circles -/

variable {S : Set ℂ} {Γ L : List Circle} {n : ℕ}

/-- An intersection of two circles of the list. -/
theorem mem_points_of_through {z : ℂ} {c d : Circle} (hc : c ∈ L) (hd : d ∈ L)
    (hne : c.center ≠ d.center) (h1 : c.Through z) (h2 : d.Through z) : z ∈ points S L :=
  Or.inr ⟨c, hc, d, hd, hne, h1, h2⟩

theorem dist_ne_of_re {z w : ℂ} (h : z.re ≠ w.re) : z ≠ w := fun h0 ↦ h (congrArg Complex.re h0)

theorem dist_ne_of_im {z w : ℂ} (h : z.im ≠ w.im) : z ≠ w := fun h0 ↦ h (congrArg Complex.im h0)

/-! ### The similarity to the standard position -/

/-- The similarity that carries `a` to `0` and `b` to `t`, applied to a construction from `a` and
`b`. -/
theorem ConstructibleIn.standard {a b : ℂ} (hab : a ≠ b) {t : ℂ} (ht : t ≠ 0) {w : ℂ}
    (h : ConstructibleIn {a, b} [] n (a + (b - a) * w)) : ConstructibleIn {0, t} [] n (t * w) := by
  have hu : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h1 := h.map (u := -(t / (b - a) * a)) (div_ne_zero ht hu)
  convert h1 using 1
  · rw [Set.image_pair]
    congr 1
    · ring
    · congr 1
      field_simp
      ring
  · rfl
  · field_simp
    ring

theorem ConstructibleIn.general {a b w : ℂ} (hab : a ≠ b)
    (h : ConstructibleIn {0, 1} [] n w) : ConstructibleIn {a, b} [] n (a + (b - a) * w) := by
  have h1 := h.map (u := a) (sub_ne_zero.2 hab.symm)
  have h2 : (fun z ↦ a + (b - a) * z) '' {0, 1} = {a, b} := by
    rw [Set.image_pair]
    simp
  rwa [h2] at h1

/-! ### The segment -/

theorem midpoint_start : ∀ L, Drawn {0, 2} [] 0 L →
    ∃ t ∈ midpointStart, State.Covers t {0, 2} L := by
  refine covers_start ?_ (by simp) (by simp)
  rintro z (rfl | rfl)
  · exact ⟨(⟨0, 0⟩, ⟨0, 0⟩), by simp, by apply Complex.ext <;> simp [Point.val, Quad.val]⟩
  · exact ⟨(⟨2, 0⟩, ⟨0, 0⟩), by simp, by apply Complex.ext <;> simp [Point.val, Quad.val]⟩

theorem midpoint_two : ∀ L, Drawn {0, 2} [] 2 L →
    ∃ t ∈ midpointTwo, State.Covers t {0, 2} L :=
  exists_covers_of_stepOK midpoint_steps.right
    (exists_covers_of_stepOK midpoint_steps.left midpoint_start)

theorem lower_midpoint (h : ConstructibleIn {0, 2} [] n 1) : 6 ≤ n := by
  by_contra! hn
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨L', h3, h4⟩ := h1.extend_to (a := 0) (b := 2) (by simp) (by simp) two_ne_zero.symm
    (show n ≤ 5 by omega)
  have ht : Point.val (⟨1, 0⟩, ⟨0, 0⟩) = 1 := by
    apply Complex.ext <;> simp [Point.val, Quad.val]
  refine not_mem_points_five midpoint_avoids ?_ (by simp) midpoint_two h3 (ht ▸ h4 h2)
  rw [ht]
  rintro (h | h)
  · exact one_ne_zero h
  · norm_num at h

theorem lower_double (h : ConstructibleIn {0, 2} [] n 4) : 3 ≤ n := by
  by_contra! hn
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨L', h3, h4⟩ := h1.extend_to (a := 0) (b := 2) (by simp) (by simp) two_ne_zero.symm
    (show n ≤ 2 by omega)
  obtain ⟨s, hs, h5⟩ := midpoint_two L' h3
  obtain ⟨p, hp, h6⟩ := h5.left 4 (h4 h2)
  have ht : Point.val (⟨4, 0⟩, ⟨0, 0⟩) = 4 := by
    apply Complex.ext <;> simp [Point.val, Quad.val]
  have h7 : (midpointTwo.all fun s ↦ s.fst.all fun p ↦
      (boxOf p).apart (boxOf (⟨4, 0⟩, ⟨0, 0⟩))) = true := by decide +kernel
  exact Box.ne_of_apart (mem_boxOf p) (mem_boxOf _)
    (List.all_eq_true.1 (List.all_eq_true.1 h7 s hs) p hp) (h6.symm.trans ht.symm)

/-- The third circle doubles the segment from `0` to `1`. -/
theorem drawn_double : ∃ L, Drawn {0, 1} [] 3 L ∧ 2 ∈ points {0, 1} L ∧ -1 ∈ points {0, 1} L ∧
    (⟨1, 1⟩ : Circle) ∈ L := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have m0 (L : List Circle) : (0 : ℂ) ∈ points {0, 1} L := Or.inl (by simp)
  have m1 (L : List Circle) : (1 : ℂ) ∈ points {0, 1} L := Or.inl (by simp)
  have c1 : Drawn {0, 1} [] 1 [⟨0, dist (1 : ℂ) 0⟩] :=
    .draw .start (m0 _) (m1 _) (m0 _) one_ne_zero
  have c2 := Drawn.draw c1 (m1 _) (m1 _) (m0 _) one_ne_zero
  have key (y : ℝ) (hy : y * y = 3 / 4) :
      (⟨1 / 2, y⟩ : ℂ) ∈ points {0, 1} [⟨1, dist (1 : ℂ) 0⟩, ⟨0, dist (1 : ℂ) 0⟩] := by
    refine mem_points_of_through List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      one_ne_zero ?_ ?_ <;>
      (refine (dist_eq_dist_iff _ _ _ _).2 ?_; simp; linear_combination hy)
  have h1 := key (√3 / 2) (by linear_combination h3 / 4)
  have h2 := key (-(√3 / 2)) (by linear_combination h3 / 4)
  have c3 := Drawn.draw c2 h2 h1 h2 (dist_ne_of_im (by simp only; linarith))
  refine ⟨_, c3, ?_, ?_, by simp⟩
  · refine mem_points_of_through (c := ⟨1, dist (1 : ℂ) 0⟩) (d := ⟨⟨1 / 2, -(√3 / 2)⟩, _⟩)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (dist_ne_of_re (by norm_num)) ?_ ?_ <;>
      refine (dist_eq_dist_iff _ _ _ _).2 ?_ <;> simp
    · norm_num
    · linear_combination h3 / 4
  · refine mem_points_of_through (c := ⟨0, dist (1 : ℂ) 0⟩) (d := ⟨⟨1 / 2, -(√3 / 2)⟩, _⟩)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
      (dist_ne_of_re (by norm_num)) ?_ ?_ <;>
      refine (dist_eq_dist_iff _ _ _ _).2 ?_ <;> simp
    linear_combination h3 / 4

theorem upper_midpoint : ConstructibleIn {0, 1} [] 6 (1 / 2) := by
  obtain ⟨L, h1, -, h2, h3⟩ := drawn_double
  have h15 : √15 * √15 = 15 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 < √15 := Real.sqrt_pos.2 (by norm_num)
  have m1 : (1 : ℂ) ∈ points {0, 1} L := Or.inl (by simp)
  have m0 : (0 : ℂ) ∈ points {0, 1} L := Or.inl (by simp)
  have c4 := Drawn.draw h1 h2 m1 h2 (dist_ne_of_re (by norm_num))
  have key (y : ℝ) (hy : y * y = 15 / 16) :
      (⟨3 / 4, y⟩ : ℂ) ∈ points {0, 1} (⟨-1, dist (1 : ℂ) (-1)⟩ :: L) := by
    refine mem_points_of_through (c := ⟨-1, dist (1 : ℂ) (-1)⟩) (d := ⟨1, 1⟩) (by simp)
      (by simp [h3])
      (dist_ne_of_re (by norm_num)) ?_ ?_
    · refine (dist_eq_dist_iff _ _ _ _).2 ?_
      simp
      linear_combination hy
    · refine Eq.trans ?_ (show dist (1 : ℂ) 0 = 1 by simp)
      refine (dist_eq_dist_iff _ _ _ _).2 ?_
      simp
      linear_combination hy
  have k1 := key (√15 / 4) (by linear_combination h15 / 16)
  have k2 := key (-(√15 / 4)) (by linear_combination h15 / 16)
  have c5 := Drawn.draw c4 k1 (points_subset_cons _ m1) (points_subset_cons _ m0) one_ne_zero
  have c6 := Drawn.draw c5 (points_subset_cons _ k2)
    (points_subset_cons _ (points_subset_cons _ m1))
    (points_subset_cons _ (points_subset_cons _ m0)) one_ne_zero
  refine ⟨_, c6, mem_points_of_through (c := ⟨⟨3 / 4, √15 / 4⟩, _⟩)
    (d := ⟨⟨3 / 4, -(√15 / 4)⟩, _⟩)
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (dist_ne_of_im (by simp only; linarith)) ?_ ?_⟩ <;>
    (refine (dist_eq_dist_iff _ _ _ _).2 ?_; simp; linear_combination h15 / 16)

/-- **Three circles double a segment, and two do not.** -/
theorem isLeast_double {a b : ℂ} (hab : a ≠ b) :
    IsLeast {n | ConstructibleIn {a, b} [] n (a + (b - a) * 2)} 3 := by
  constructor
  · obtain ⟨L, h1, h2, -⟩ := drawn_double
    exact ConstructibleIn.general hab ⟨L, h1, h2⟩
  · intro n hn
    refine lower_double ?_
    convert ConstructibleIn.standard hab two_ne_zero hn using 1
    norm_num

/-- **Six circles give the midpoint of two points, and five do not.** -/
theorem isLeast_midpoint {a b : ℂ} (hab : a ≠ b) :
    IsLeast {n | ConstructibleIn {a, b} [] n (midpoint ℝ a b)} 6 := by
  have h : midpoint ℝ a b = a + (b - a) * (1 / 2) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, real_smul]
    push_cast
    ring
  rw [h]
  constructor
  · exact ConstructibleIn.general hab upper_midpoint
  · intro n hn
    refine lower_midpoint ?_
    convert ConstructibleIn.standard hab two_ne_zero hn using 1
    norm_num

/-! ### The centre -/

theorem NapoleonConstruction.swap {O A B B' C D D' P : ℂ}
    (h : NapoleonConstruction O A B B' C D D' P) : NapoleonConstruction O A B' B C D D' P where
  dist_B := h.dist_B'
  dist_B' := h.dist_B
  dist_B'_A := h.dist_B'_A.symm
  B_ne := h.B_ne.symm
  dist_C_B := h.dist_C_B'
  dist_C_B' := h.dist_C_B
  C_ne := h.C_ne
  dist_D_C := h.dist_D_C
  dist_D_A := h.dist_D_A.trans h.dist_B'_A.symm
  dist_D'_C := h.dist_D'_C
  dist_D'_A := h.dist_D'_A.trans h.dist_B'_A.symm
  D_ne := h.D_ne
  dist_P_D := h.dist_P_D
  dist_P_D' := h.dist_P_D'
  P_ne := h.P_ne

/-- The six circles of the construction of the centre, drawn from `A` and `B`. -/
theorem NapoleonConstruction.constructibleIn {O A B B' C D D' P : ℂ}
    (h : NapoleonConstruction O A B B' C D D' P) :
    ConstructibleIn {A, B} [⟨O, dist A O⟩] 6 O := by
  have hO := h.center_ne
  have hBA : B ≠ A := by
    rintro rfl
    have h1 := h.dist_B'_A
    rw [dist_self, dist_eq_zero] at h1
    exact h.B_ne h1.symm
  have hB'A : B' ≠ A := by
    rintro rfl
    have h1 := h.dist_B'_A
    rw [dist_self] at h1
    exact hBA (dist_eq_zero.1 h1.symm)
  have hDA : D ≠ A := by
    rintro rfl
    have h1 := h.dist_D_A
    rw [dist_self] at h1
    exact hBA (dist_eq_zero.1 h1.symm)
  have hD'A : D' ≠ A := by
    rintro rfl
    have h1 := h.dist_D'_A
    rw [dist_self] at h1
    exact hBA (dist_eq_zero.1 h1.symm)
  have mA (L : List Circle) : A ∈ points {A, B} L := Or.inl (by simp)
  have mB (L : List Circle) : B ∈ points {A, B} L := Or.inl (by simp)
  have c1 : Drawn {A, B} [⟨O, dist A O⟩] 1 _ := .draw .start (mA _) (mB _) (mA _) hBA
  have mB' : B' ∈ points {A, B} [⟨A, dist B A⟩, ⟨O, dist A O⟩] :=
    mem_points_of_through (c := ⟨A, dist B A⟩) (d := ⟨O, dist A O⟩) (by simp) (by simp) hO.symm
      h.dist_B'_A h.dist_B'
  have c2 := Drawn.draw c1 (mB _) (mA _) (mB _) hBA.symm
  have c3 := Drawn.draw c2 (points_subset_cons _ mB') (mA _) (points_subset_cons _ mB') hB'A.symm
  have mC : C ∈ points {A, B}
      [⟨B', dist A B'⟩, ⟨B, dist A B⟩, ⟨A, dist B A⟩, ⟨O, dist A O⟩] :=
    mem_points_of_through (c := ⟨B, dist A B⟩) (d := ⟨B', dist A B'⟩) (by simp) (by simp) h.B_ne
      h.dist_C_B h.dist_C_B'
  have c4 := Drawn.draw c3 mC (mA _) mC h.C_ne.symm
  have mD : D ∈ points {A, B} [⟨C, dist A C⟩, ⟨B', dist A B'⟩, ⟨B, dist A B⟩, ⟨A, dist B A⟩,
      ⟨O, dist A O⟩] :=
    mem_points_of_through (c := ⟨C, dist A C⟩) (d := ⟨A, dist B A⟩) (by simp) (by simp) h.C_ne
      h.dist_D_C h.dist_D_A
  have mD' : D' ∈ points {A, B} [⟨C, dist A C⟩, ⟨B', dist A B'⟩, ⟨B, dist A B⟩, ⟨A, dist B A⟩,
      ⟨O, dist A O⟩] :=
    mem_points_of_through (c := ⟨C, dist A C⟩) (d := ⟨A, dist B A⟩) (by simp) (by simp) h.C_ne
      h.dist_D'_C h.dist_D'_A
  have c5 := Drawn.draw c4 mD (mA _) mD hDA.symm
  have c6 := Drawn.draw c5 (points_subset_cons _ mD') (mA _) (points_subset_cons _ mD') hD'A.symm
  refine ⟨_, c6, h.eq_center.subst (motive := fun x ↦ x ∈ points _ _) ?_⟩
  exact mem_points_of_through (c := ⟨D, dist A D⟩) (d := ⟨D', dist A D'⟩)
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self h.D_ne h.dist_P_D h.dist_P_D'

theorem upper_center {O A B : ℂ} (h : dist B O = dist A O) (h1 : dist O A < 2 * dist B A)
    (h2 : dist B A < 2 * dist O A) : ConstructibleIn {A, B} [⟨O, dist A O⟩] 6 O := by
  obtain ⟨B₁, B₂, C, D, D', P, hB, hN⟩ := exists_napoleon h1 h2
  have h3 : B = B₁ ∨ B = B₂ := eq_or_eq_of_dist_eq hN.center_ne hN.B_ne
    (hN.dist_B.trans hN.dist_B'.symm) hN.dist_B'_A.symm (h.trans hN.dist_B'.symm)
    (hB.symm.trans hN.dist_B'_A.symm)
  rcases h3 with rfl | rfl
  · exact hN.constructibleIn
  · exact hN.swap.constructibleIn

/-- The position of the second point for which five circles fail. The first one is `625`. -/
def secondPoint : ℂ := ⟨-375, 500⟩

theorem center_start : ∀ L, Drawn {625, secondPoint} [⟨0, 625⟩] 0 L →
    ∃ t ∈ centerStart, State.Covers t {625, secondPoint} L := by
  refine covers_start ?_ ?_ (by simp)
  · rintro z (rfl | rfl)
    · exact ⟨(⟨625, 0⟩, ⟨0, 0⟩), by simp, by apply Complex.ext <;> simp [Point.val, Quad.val]⟩
    · exact ⟨(⟨-375, 0⟩, ⟨500, 0⟩), by simp, by
        apply Complex.ext <;> simp [secondPoint, Point.val, Quad.val]⟩
  · intro c hc
    rw [List.mem_singleton.1 hc]
    exact ⟨((⟨0, 0⟩, ⟨0, 0⟩), ⟨390625, 0⟩), by simp, val_origin.symm, by norm_num [Quad.val]⟩

theorem lower_center (h : ConstructibleIn {625, secondPoint} [⟨0, 625⟩] n 0) : 6 ≤ n := by
  by_contra! hn
  obtain ⟨L, h1, h2⟩ := h
  have hne : (625 : ℂ) ≠ secondPoint := dist_ne_of_im (by norm_num [secondPoint])
  obtain ⟨L', h3, h4⟩ := h1.extend_to (a := 625) (b := secondPoint) (by simp) (by simp) hne
    (show n ≤ 5 by omega)
  refine not_mem_points_five center_avoids ?_ ?_ (exists_covers_of_stepOK center_steps.right
    (exists_covers_of_stepOK center_steps.left center_start)) h3 (val_origin ▸ h4 h2)
  · rw [val_origin]
    rintro (h | h)
    · norm_num at h
    · have := congrArg Complex.im h
      norm_num [secondPoint] at this
  · intro c hc
    rw [List.mem_singleton.1 hc, val_origin, Circle.Through, dist_self]
    norm_num

/-- **Six circles give the centre of a circle from two of its points, and five do not.** Six is the
least number of circles that is enough for all the circles and all the pairs of points whose
distance is between a half and twice the radius. -/
theorem isLeast_center : IsLeast {n | ∀ O A B : ℂ, dist B O = dist A O →
    dist O A < 2 * dist B A → dist B A < 2 * dist O A →
      ConstructibleIn {A, B} [⟨O, dist A O⟩] n O} 6 := by
  constructor
  · exact fun O A B ↦ upper_center
  · intro n hn
    have hA : dist (625 : ℂ) 0 = 625 := by rw [dist_zero_right]; norm_num
    have hB : dist secondPoint 0 = dist (625 : ℂ) 0 := by
      rw [dist_eq_dist_iff]
      norm_num [secondPoint]
    have hAB : dist secondPoint 625 * dist secondPoint 625 = 1250000 := by
      rw [dist_mul_self]
      norm_num [secondPoint]
    have h0 := dist_nonneg (x := secondPoint) (y := 625)
    have h1 := hn 0 625 secondPoint hB (by rw [dist_comm, hA]; nlinarith)
      (by rw [dist_comm 0, hA]; nlinarith)
    rw [hA] at h1
    exact lower_center h1

/-! ### The inscribed square -/

/-- With `n` circles more than the one about `O` through `A`, the vertices of a square inscribed in
this circle can be constructed from `O` and `A`. -/
def SquareIn (O A : ℂ) (n : ℕ) : Prop :=
  ∃ L, Drawn {O, A} [⟨O, dist A O⟩] n L ∧ ∃ v : ℂ, ‖v‖ = dist A O ∧ O + v ∈ points {O, A} L ∧
    O + I * v ∈ points {O, A} L ∧ O + -v ∈ points {O, A} L ∧ O + -(I * v) ∈ points {O, A} L

theorem square_start : ∀ L, Drawn {0, 2} [⟨0, 2⟩] 0 L →
    ∃ t ∈ squareStart, State.Covers t {0, 2} L := by
  refine covers_start ?_ ?_ (by simp)
  · rintro z (rfl | rfl)
    · exact ⟨(⟨0, 0⟩, ⟨0, 0⟩), by simp, by apply Complex.ext <;> simp [Point.val, Quad.val]⟩
    · exact ⟨(⟨2, 0⟩, ⟨0, 0⟩), by simp, by apply Complex.ext <;> simp [Point.val, Quad.val]⟩
  · intro c hc
    rw [List.mem_singleton.1 hc]
    exact ⟨((⟨0, 0⟩, ⟨0, 0⟩), ⟨4, 0⟩), by simp, val_origin.symm, by norm_num [Quad.val]⟩

theorem lower_square {O A : ℂ} (hA : A ≠ O) (h : SquareIn O A n) : 5 ≤ n := by
  by_contra! hn
  obtain ⟨L, h1, v, hv, m1, m2, m3, m4⟩ := h
  have hu : A - O ≠ 0 := sub_ne_zero.2 hA
  have hk : (2 : ℂ) / (A - O) ≠ 0 := div_ne_zero two_ne_zero hu
  have hn2 : ‖(2 : ℂ) / (A - O)‖ * dist A O = 2 := by
    rw [dist_eq, ← norm_mul, div_mul_cancel₀ _ hu]
    simp
  have hS : (fun z ↦ -(2 / (A - O) * O) + 2 / (A - O) * z) '' {O, A} = {0, 2} := by
    rw [Set.image_pair]
    congr 1
    · ring
    · congr 1
      field_simp
      ring
  have hΓ : ([⟨O, dist A O⟩] : List Circle).map (Circle.map (-(2 / (A - O) * O)) (2 / (A - O))) =
      [⟨0, 2⟩] := by
    simp only [List.map_cons, List.map_nil, Circle.map, hn2]
    congr 2
    ring
  have h2 := h1.map (u := -(2 / (A - O) * O)) hk
  rw [hS, hΓ] at h2
  have key {w : ℂ} (hw : O + w ∈ points {O, A} L) : 2 / (A - O) * w ∈ points {0, 2}
      (L.map (Circle.map (-(2 / (A - O) * O)) (2 / (A - O)))) := by
    have h3 := mem_points_map (u := -(2 / (A - O) * O)) hk hw
    rw [hS] at h3
    convert h3 using 1
    ring
  obtain ⟨L', h3, h4⟩ := h2.extend_to (a := 0) (b := 2) (by simp) (by simp) two_ne_zero.symm
    (show n ≤ 4 by omega)
  refine not_hasSquare_four square_avoids two_pos (by norm_num [Quad.val])
    (exists_covers_of_stepOK square_steps.right
      (exists_covers_of_stepOK square_steps.left square_start)) h3
    ⟨2 / (A - O) * v, by rw [norm_mul, hv, hn2], h4 (key m1), ?_, ?_, ?_⟩
  · convert h4 (key m2) using 1; ring
  · convert h4 (key m3) using 1; ring
  · convert h4 (key m4) using 1; ring

/-- The five circles, in the standard position. -/
theorem upper_square_standard : SquareIn 0 1 5 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have p3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have p2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have m0 (L : List Circle) : (0 : ℂ) ∈ points {0, 1} L := Or.inl (by simp)
  have m1 (L : List Circle) : (1 : ℂ) ∈ points {0, 1} L := Or.inl (by simp)
  have c1 : Drawn {0, 1} [⟨0, dist (1 : ℂ) 0⟩] 1 _ := .draw .start (m1 _) (m0 _) (m1 _) zero_ne_one
  have k1 (y : ℝ) (hy : y * y = 3 / 4) :
      (⟨1 / 2, y⟩ : ℂ) ∈ points {0, 1} [⟨1, dist (0 : ℂ) 1⟩, ⟨0, dist (1 : ℂ) 0⟩] := by
    refine mem_points_of_through List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      one_ne_zero ?_ ?_ <;>
      (refine (dist_eq_dist_iff _ _ _ _).2 ?_; simp; linear_combination hy)
  have mV := k1 (√3 / 2) (by linear_combination h3 / 4)
  have mY := k1 (-(√3 / 2)) (by linear_combination h3 / 4)
  have c2 := Drawn.draw c1 mY (m0 _) (m1 _) zero_ne_one
  have mZ : (⟨-1 / 2, -(√3 / 2)⟩ : ℂ) ∈ points {0, 1}
      [⟨⟨1 / 2, -(√3 / 2)⟩, dist (0 : ℂ) 1⟩, ⟨1, dist (0 : ℂ) 1⟩, ⟨0, dist (1 : ℂ) 0⟩] := by
    refine mem_points_of_through (c := ⟨⟨1 / 2, -(√3 / 2)⟩, _⟩)
      (d := ⟨0, dist (1 : ℂ) 0⟩) List.mem_cons_self (by simp)
      (dist_ne_of_re (by norm_num)) ?_ ?_ <;> refine (dist_eq_dist_iff _ _ _ _).2 ?_ <;> simp
    · norm_num
    · linear_combination h3 / 4
  have mV := points_subset_cons ⟨⟨1 / 2, -(√3 / 2)⟩, dist (0 : ℂ) 1⟩ mV
  have mY := points_subset_cons ⟨⟨1 / 2, -(√3 / 2)⟩, dist (0 : ℂ) 1⟩ mY
  have c3 := Drawn.draw c2 mV mV mY (dist_ne_of_im (by simp only; linarith))
  have mZ := points_subset_cons ⟨⟨1 / 2, √3 / 2⟩, dist (⟨1 / 2, √3 / 2⟩ : ℂ) ⟨1 / 2, -(√3 / 2)⟩⟩ mZ
  have c4 := Drawn.draw c3 mZ (m1 _) mZ (dist_ne_of_re (by norm_num))
  have mT (L : List Circle)
      (hc : ⟨⟨1 / 2, √3 / 2⟩, dist (⟨1 / 2, √3 / 2⟩ : ℂ) ⟨1 / 2, -(√3 / 2)⟩⟩ ∈ L)
      (hd : ⟨⟨-1 / 2, -(√3 / 2)⟩, dist (1 : ℂ) (⟨-1 / 2, -(√3 / 2)⟩ : ℂ)⟩ ∈ L) :
      (⟨√2 * √3 / 2, -(√2 / 2)⟩ : ℂ) ∈ points {0, 1} L := by
    refine mem_points_of_through hc hd (dist_ne_of_re (by norm_num)) ?_ ?_ <;>
      refine (dist_eq_dist_iff _ _ _ _).2 ?_ <;> simp
    · linear_combination (√2 * √2 / 4 + 1 / 4) * h3 + h2
    · linear_combination √2 * √2 / 4 * h3 + h2
  have mZ := points_subset_cons ⟨⟨-1 / 2, -(√3 / 2)⟩, dist (1 : ℂ) (⟨-1 / 2, -(√3 / 2)⟩ : ℂ)⟩ mZ
  have c5 := Drawn.draw c4 mZ (mT _ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    (m0 _) (dist_ne_of_im (by simp [p2.ne']))
  have mV := points_subset_cons ⟨⟨-1 / 2, -(√3 / 2)⟩, dist (⟨√2 * √3 / 2, -(√2 / 2)⟩ : ℂ) 0⟩
    (points_subset_cons ⟨⟨-1 / 2, -(√3 / 2)⟩, dist (1 : ℂ) (⟨-1 / 2, -(√3 / 2)⟩ : ℂ)⟩
      (points_subset_cons ⟨⟨1 / 2, √3 / 2⟩, dist (⟨1 / 2, √3 / 2⟩ : ℂ) ⟨1 / 2, -(√3 / 2)⟩⟩ mV))
  have mZ := points_subset_cons ⟨⟨-1 / 2, -(√3 / 2)⟩, dist (⟨√2 * √3 / 2, -(√2 / 2)⟩ : ℂ) 0⟩ mZ
  have mU (ε : ℝ) (hε : ε * ε = 1) (L : List Circle)
      (hc : ⟨⟨-1 / 2, -(√3 / 2)⟩, dist (⟨√2 * √3 / 2, -(√2 / 2)⟩ : ℂ) 0⟩ ∈ L)
      (hd : ⟨0, dist (1 : ℂ) 0⟩ ∈ L) : (⟨-(ε * √3 / 2), ε / 2⟩ : ℂ) ∈ points {0, 1} L := by
    refine mem_points_of_through hc hd (dist_ne_of_re (by norm_num)) ?_ ?_ <;>
      refine (dist_eq_dist_iff _ _ _ _).2 ?_ <;> simp
    · linear_combination (ε * ε / 4 + 1 / 4 - √2 * √2 / 4) * h3 + hε - h2
    · linear_combination ε * ε / 4 * h3 + hε
  refine ⟨_, c5, ⟨1 / 2, √3 / 2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← dist_zero_right, dist_eq_dist_iff]
    simp
    linear_combination h3 / 4
  · rw [zero_add]; exact mV
  · convert mU 1 (by norm_num) _ List.mem_cons_self (c5.subset _ List.mem_cons_self) using 1
    apply Complex.ext <;> simp
  · convert mZ using 1
    apply Complex.ext <;> simp
    norm_num
  · convert mU (-1) (by norm_num) _ List.mem_cons_self (c5.subset _ List.mem_cons_self) using 1
    apply Complex.ext <;> simp <;> ring

/-- **Five circles give an inscribed square, and four do not.** The circle about `O` through `A` is
drawn, and is not counted. -/
theorem isLeast_square {O A : ℂ} (hA : A ≠ O) : IsLeast {n | SquareIn O A n} 5 := by
  constructor
  · obtain ⟨L, h1, v, hv, m1, m2, m3, m4⟩ := upper_square_standard
    have hu : A - O ≠ 0 := sub_ne_zero.2 hA
    have hS : (fun z ↦ O + (A - O) * z) '' {0, 1} = {O, A} := by
      rw [Set.image_pair]
      simp
    have h2 := h1.map (u := O) hu
    have hΓ : ([⟨0, dist (1 : ℂ) 0⟩] : List Circle).map (Circle.map O (A - O)) =
        [⟨O, dist A O⟩] := by
      simp [Circle.map, dist_eq]
    rw [hS, hΓ] at h2
    have key {w : ℂ} (hw : 0 + w ∈ points {0, 1} L) :
        O + (A - O) * w ∈ points {O, A} (L.map (Circle.map O (A - O))) := by
      have h3 := mem_points_map (u := O) hu hw
      rwa [hS, zero_add] at h3
    refine ⟨_, h2, (A - O) * v, ?_, key m1, ?_, ?_, ?_⟩
    · rw [norm_mul, hv, dist_eq A O]
      simp
    · convert key m2 using 1; ring
    · convert key m3 using 1; ring
    · convert key m4 using 1; ring
  · exact fun n hn ↦ lower_square hA hn

end MohrMascheroni
