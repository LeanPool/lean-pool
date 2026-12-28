/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Audit.OwnPolygon

/-! # The inside of a polygon, by counting edges on the way to the right

`Inside p x` means: `x` is not on the polygon `p`, and the horizontal ray from `x` to the right
crosses an odd
number of its edges. A rule is needed for the corners on the ray: the lower end of an edge counts,
the upper
end does not, and horizontal edges never count. This is a common definition in textbooks and
programs.
`Audit/OwnJordan.lean` proves that it means the same as "in a bounded component of the plane
without the
polygon".

This file proves what is needed later. Close to a point that is not on the polygon the parity of
the number of
crossed edges does not change (`par_const`). Every point of the polygon is a limit of points of
either parity
(`touches`). A point with odd parity lies between the corners in both directions (`box`), so
points far away
are not inside.

The parity, cyclic traversal, and bounding-box arguments adapt `Audit/OwnPolygon.lean` and
`Audit/OwnTheoremB.lean` from the earlier orthogonal-polygon work credited in
`formalization.yaml`. -/

@[expose] public section

namespace VertexGuards.InteriorForm
open VertexGuards.PolygonCoordinates

/-- the horizontal ray from `x` to the right crosses the edge from `a` to `b`; the lower end of
the edge
counts, the upper end does not -/
def Crosses (a b x : ℝ × ℝ) : Prop :=
  (a.2 ≤ x.2 ∧ x.2 < b.2 ∨ b.2 ≤ x.2 ∧ x.2 < a.2) ∧ ∃ r, x.1 < r ∧ (r, x.2) ∈ between a b

/-- `x` is strictly inside the polygon `p` -/
def Inside {n : ℕ} (p : Poly n) (x : ℝ × ℝ) : Prop :=
  ¬ p.On x ∧ Odd {i | Crosses (p.v i) (p.v (nxt i)) x}.ncard

open Set Filter Topology

/-! ## One edge -/

/-- the side of the line from `a` to `b` on which `x` lies: positive on the left, zero on the
line, negative
on the right -/
def D (a b x : ℝ × ℝ) : ℝ := (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)

theorem between_symm (a b : ℝ × ℝ) : between a b = between b a := by
  rw [between_eq, between_eq, segment_symm]

theorem crosses_symm (a b x : ℝ × ℝ) : Crosses a b x ↔ Crosses b a x := by
  unfold Crosses; rw [between_symm, or_comm]

theorem left_mem (a b : ℝ × ℝ) : a ∈ between a b := by rw [between_eq]; exact left_mem_segment _ _ _
theorem right_mem (a b : ℝ × ℝ) : b ∈ between a b := by
  rw [between_eq]
  exact right_mem_segment ℝ a b

/-- an edge that goes up is crossed by the ray from `x` if `x` lies at one of its heights, on its
left -/
theorem crosses_up {a b : ℝ × ℝ} (h : a.2 < b.2) (x : ℝ × ℝ) :
    Crosses a b x ↔ a.2 ≤ x.2 ∧ x.2 < b.2 ∧ 0 < D a b x := by
  unfold Crosses D
  constructor
  · rintro ⟨h1 | h1, r, hr, t, t0, t1, e⟩
    · refine ⟨h1.1, h1.2, ?_⟩
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have : (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1) = (b.2 - a.2) * (r - x.1) := by
        rw [e1, e2]; ring
      rw [this]; exact mul_pos (by linarith) (by linarith)
    · linarith [h1.1, h1.2]
  · rintro ⟨h1, h2, h3⟩
    have hp : 0 < b.2 - a.2 := by linarith
    refine ⟨.inl ⟨h1, h2⟩, a.1 + (x.2 - a.2) / (b.2 - a.2) * (b.1 - a.1), ?_, (x.2 - a.2) / (b.2 -
      a.2),
      div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith), ?_⟩
    · have : a.1 + (x.2 - a.2) / (b.2 - a.2) * (b.1 - a.1) - x.1 =
          ((b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)) / (b.2 - a.2) := by
        field_simp
        ring
      have := this ▸ div_pos h3 hp
      linarith
    · ext
      · simp only; ring
      · simp only; field_simp; ring

theorem not_crosses_level {a b : ℝ × ℝ} (h : a.2 = b.2) (x : ℝ × ℝ) : ¬ Crosses a b x := by
  rintro ⟨h1 | h1, _⟩ <;> linarith [h1.1, h1.2]

/-- a point on the line of an edge that goes up, at one of its heights, is on the edge -/
theorem mem_of_D {a b x : ℝ × ℝ} (h : a.2 < b.2) (h1 : a.2 ≤ x.2) (h2 : x.2 ≤ b.2) (h3 : D a b x =
  0) :
    x ∈ between a b := by
  have hp : 0 < b.2 - a.2 := by linarith
  refine ⟨(x.2 - a.2) / (b.2 - a.2), div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by
    linarith), ?_⟩
  unfold D at h3
  ext
  · simp only; field_simp; linarith
  · simp only; field_simp; ring

theorem level_mem {a b x : ℝ × ℝ} (h : a.2 = b.2) (h0 : x.2 = a.2) (h1 : min a.1 b.1 ≤ x.1) (h2 :
  x.1 ≤ max a.1 b.1) :
    x ∈ between a b := by
  have : between a b = segment ℝ ((a.1, a.2) : ℝ × ℝ) (b.1, a.2) := by
    rw [between_eq]; congr 1; exact Prod.ext rfl h.symm
  rw [this, ← Prod.image_mk_segment_left, segment_eq_uIcc]
  exact ⟨x.1, ⟨h1, h2⟩, Prod.ext rfl h0.symm⟩

open Classical in
/-- The contribution of one crossing to the parity of the ray count. -/
noncomputable def c (a b x : ℝ × ℝ) : ZMod 2 := if Crosses a b x then 1 else 0

/-- 1 if the corner `a` lies on the ray from `x`, otherwise 0 -/
noncomputable def ch (x a : ℝ × ℝ) : ZMod 2 := if a.2 = x.2 ∧ x.1 < a.1 then 1 else 0

theorem c_symm (a b x : ℝ × ℝ) : c a b x = c b a x := by
  have h := crosses_symm a b x
  by_cases h1 : Crosses a b x
  · simp [c, h1, h.1 h1]
  · simp [c, h1, mt h.2 h1]

theorem two (a : ZMod 2) : a + a = 0 := by revert a; decide
theorem z01 (a : ZMod 2) : a ≠ 1 ↔ a = 0 := by revert a; decide

theorem near (f : ℝ × ℝ → ℝ) (hf : Continuous f) (r : ℝ) (x : ℝ × ℝ) :
    ∀ᶠ y in 𝓝 x, (f x < r → f y < r) ∧ (r < f x → r < f y) := by
  have h1 : ∀ᶠ y in 𝓝 x, f x < r → f y < r := by
    by_cases h : f x < r
    · exact (hf.continuousAt.eventually_lt_const h).mono fun q hq _ => hq
    · exact .of_forall fun q h' => absurd h' h
  have h2 : ∀ᶠ y in 𝓝 x, r < f x → r < f y := by
    by_cases h : r < f x
    · exact (hf.continuousAt.eventually_const_lt h).mono fun q hq _ => hq
    · exact .of_forall fun q h' => absurd h' h
  exact h1.and h2

theorem D_cont (a b : ℝ × ℝ) : Continuous (D a b) := by unfold D; fun_prop

/-- how the count for one edge changes near a point `x` that is not on the edge: not at all for
points `y` at
the height of `x` or above it; for points below, by the number of ends of the edge that lie on the
ray from
`x` -/
theorem step_up {a b x : ℝ × ℝ} (h : a.2 < b.2) (hx : x ∉ between a b) :
    ∀ᶠ y in 𝓝 x, (x.2 ≤ y.2 → c a b y = c a b x) ∧ (y.2 < x.2 → c a b y = c a b x + (ch x a + ch x
      b)) := by
  have hD : a.2 ≤ x.2 → x.2 ≤ b.2 → D a b x ≠ 0 := fun h1 h2 h3 => hx (mem_of_D h h1 h2 h3)
  have ea : a.2 = x.2 → (0 < D a b x ↔ x.1 < a.1) := by
    intro e
    have : D a b x = (b.2 - a.2) * (a.1 - x.1) := by unfold D; rw [← e]; ring
    rw [this, mul_pos_iff_of_pos_left (by linarith)]; constructor <;> intro <;> linarith
  have eb : b.2 = x.2 → (0 < D a b x ↔ x.1 < b.1) := by
    intro e
    have : D a b x = (b.2 - a.2) * (b.1 - x.1) := by unfold D; rw [← e]; ring
    rw [this, mul_pos_iff_of_pos_left (by linarith)]; constructor <;> intro <;> linarith
  filter_upwards [near _ (D_cont a b) 0 x, near _ continuous_snd a.2 x, near _ continuous_snd b.2 x]
    with y h1 h2 h3
  simp only [c, ch, crosses_up h]
  generalize D a b x = u at *
  generalize D a b y = w at *
  have hs : a.2 ≤ x.2 → x.2 ≤ b.2 → (0 < w ↔ 0 < u) := by
    intro k1 k2
    rcases lt_or_gt_of_ne (hD k1 k2) with k | k
    · have := h1.1 k; constructor <;> intro <;> linarith
    · exact ⟨fun _ => k, h1.2⟩
  rcases lt_trichotomy x.2 a.2 with k | k | k
  · have k1 := h2.1 k
    have e1 : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2 ∧ 0 < w) := fun h => by linarith [h.1]
    have e2 : ¬ (a.2 ≤ x.2 ∧ x.2 < b.2 ∧ 0 < u) := fun h => by linarith [h.1]
    have e3 : ¬ (a.2 = x.2 ∧ x.1 < a.1) := fun h => by linarith [h.1]
    have e4 : ¬ (b.2 = x.2 ∧ x.1 < b.1) := fun h => by linarith [h.1]
    simp [e1, e2, e3, e4]
  · have k1 := h3.1 (by linarith)
    have e4 : ¬ (b.2 = x.2 ∧ x.1 < b.1) := fun h => by linarith [h.1]
    have e5 := ea k.symm
    have e6 := hs k.ge (by linarith)
    constructor
    · intro k2
      have : (a.2 ≤ y.2 ∧ y.2 < b.2 ∧ 0 < w) ↔ (a.2 ≤ x.2 ∧ x.2 < b.2 ∧ 0 < u) := by
        rw [e6]; constructor
        · exact fun h => ⟨k.ge, by linarith, h.2.2⟩
        · exact fun h => ⟨by linarith, k1, h.2.2⟩
      simp only [this]
    · intro k2
      have e1 : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2 ∧ 0 < w) := fun h => by linarith [h.1]
      have e2 : (a.2 ≤ x.2 ∧ x.2 < b.2 ∧ 0 < u) ↔ (a.2 = x.2 ∧ x.1 < a.1) := by
        rw [e5]; exact ⟨fun h => ⟨k.symm, h.2.2⟩, fun h => ⟨k.ge, by linarith, h.2⟩⟩
      simp only [e1, e2, e4, ite_false, add_zero]
      exact (two _).symm
  · have k1 := h2.2 k
    have e3 : ¬ (a.2 = x.2 ∧ x.1 < a.1) := fun h => by linarith [h.1]
    rcases lt_trichotomy x.2 b.2 with l | l | l
    · have l1 := h3.1 l
      have e4 : ¬ (b.2 = x.2 ∧ x.1 < b.1) := fun h => by linarith [h.1]
      have e6 := hs k.le l.le
      have : (a.2 ≤ y.2 ∧ y.2 < b.2 ∧ 0 < w) ↔ (a.2 ≤ x.2 ∧ x.2 < b.2 ∧ 0 < u) := by
        rw [e6]; exact ⟨fun h => ⟨k.le, l, h.2.2⟩, fun h => ⟨k1.le, l1, h.2.2⟩⟩
      simp [this, e3, e4]
    · have e5 := eb l.symm
      have e6 := hs k.le l.le
      have e1 : ¬ (a.2 ≤ x.2 ∧ x.2 < b.2 ∧ 0 < u) := fun h => by linarith [h.2.1]
      constructor
      · intro l2
        have e2 : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2 ∧ 0 < w) := fun h => by linarith [h.2.1]
        simp only [e1, e2]
      · intro l2
        have e2 : (a.2 ≤ y.2 ∧ y.2 < b.2 ∧ 0 < w) ↔ (b.2 = x.2 ∧ x.1 < b.1) := by
          rw [e6, e5]; exact ⟨fun h => ⟨l.symm, h.2.2⟩, fun h => ⟨k1.le, by linarith, h.2⟩⟩
        simp only [e1, e2, e3, ite_false, zero_add]
    · have l1 := h3.2 l
      have e1 : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2 ∧ 0 < w) := fun h => by linarith [h.2.1]
      have e2 : ¬ (a.2 ≤ x.2 ∧ x.2 < b.2 ∧ 0 < u) := fun h => by linarith [h.2.1]
      have e4 : ¬ (b.2 = x.2 ∧ x.1 < b.1) := fun h => by linarith [h.1]
      simp [e1, e2, e3, e4]

theorem step {a b x : ℝ × ℝ} (hx : x ∉ between a b) :
    ∀ᶠ y in 𝓝 x, (x.2 ≤ y.2 → c a b y = c a b x) ∧ (y.2 < x.2 → c a b y = c a b x + (ch x a + ch x
      b)) := by
  rcases lt_trichotomy a.2 b.2 with h | h | h
  · exact step_up h hx
  · refine .of_forall fun y => ?_
    have h1 : ch x a + ch x b = 0 := by
      unfold ch
      rw [← h]
      by_cases h1 : a.2 = x.2
      · have h2 : x.1 < a.1 ↔ x.1 < b.1 := by
          constructor
          · intro h3; by_contra h4
            exact hx (level_mem h h1.symm ((min_le_right _ _).trans (not_lt.1 h4)) (h3.le.trans
              (le_max_left _ _)))
          · intro h3; by_contra h4
            exact hx (level_mem h h1.symm ((min_le_left _ _).trans (not_lt.1 h4)) (h3.le.trans
              (le_max_right _ _)))
        simp only [h2]; exact two _
      · simp [h1]
    have h2 : ∀ z, c a b z = 0 := fun z => ite_eq_right (not_crosses_level h z)
    simp [h1, h2]
  · simp only [c_symm a b, add_comm (ch x a)]
    exact step_up h (by rwa [between_symm])

/-! ## The whole polygon -/

section
variable {n : ℕ} (p : Poly n)

theorem nxt_rot (i : Fin n) : nxt i = finRotate n i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [finRotate_apply, nxt_eq]

theorem sum_nxt (f : Fin n → ZMod 2) : ∑ i, f (nxt i) = ∑ i, f i := by
  simp only [nxt_rot]; exact Equiv.sum_comp (finRotate n) f

/-- the number of crossed edges, modulo 2 -/
noncomputable def par (x : ℝ × ℝ) : ZMod 2 := ∑ i, c (p.v i) (p.v (nxt i)) x

theorem odd_iff (x : ℝ × ℝ) : Odd {i | Crosses (p.v i) (p.v (nxt i)) x}.ncard ↔ par p x = 1 := by
  classical
  have : par p x = ({i | Crosses (p.v i) (p.v (nxt i)) x}.ncard : ZMod 2) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    unfold par c
    rw [Finset.sum_boole]
  rw [this, ZMod.natCast_eq_one_iff_odd]

theorem inside_iff (x : ℝ × ℝ) : Inside p x ↔ x ∈ {x | ¬ p.On x ∧ par p x = 1} := by
  rw [Inside, odd_iff]; rfl

theorem sum_ch (x : ℝ × ℝ) : ∑ i, (ch x (p.v i) + ch x (p.v (nxt i))) = 0 := by
  rw [Finset.sum_add_distrib, sum_nxt fun i => ch x (p.v i)]; exact two _

variable {p}

/-- **near a point that is not on the polygon the parity does not change** -/
theorem par_const {x : ℝ × ℝ} (hx : ¬ p.On x) : ∀ᶠ y in 𝓝 x, par p y = par p x := by
  have hx' : ∀ i, x ∉ between (p.v i) (p.v (nxt i)) := fun i hi => hx ⟨i, hi⟩
  filter_upwards [eventually_all.2 fun i => step (hx' i)] with y hy
  rcases le_or_gt x.2 y.2 with h1 | h1
  · exact Finset.sum_congr rfl fun i _ => (hy i).1 h1
  · have : par p y = par p x + ∑ i, (ch x (p.v i) + ch x (p.v (nxt i))) := by
      unfold par; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hy i).2 h1
    rw [this, sum_ch, add_zero]

theorem between_closed (a b : ℝ × ℝ) : IsClosed (between a b) := by
  rw [between_eq, segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem on_closed : IsClosed {x | p.On x} := by
  have : {x | p.On x} = ⋃ i, between (p.v i) (p.v (nxt i)) := by ext x; simp [Poly.On]
  rw [this]; exact isClosed_iUnion_of_finite fun i => between_closed _ _

theorem isOpen_par (a : ZMod 2) : IsOpen {x | ¬ p.On x ∧ par p x = a} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h1, h2⟩
  filter_upwards [on_closed.isOpen_compl.mem_nhds h1, par_const h1] with y h3 h4
  exact ⟨h3, h4.trans h2⟩

theorem next_ne (i : Fin n) : p.v i ≠ p.v (nxt i) := by
  intro h
  have h1 := congrArg Fin.val (p.different _ _ h)
  have h2 := p.three
  have h3 := i.isLt
  simp only [nxt] at h1
  rcases Nat.lt_or_ge (i.val + 1) n with h4 | h4
  · rw [Nat.mod_eq_of_lt h4] at h1; omega
  · have h5 : i.val + 1 = n := by omega
    rw [h5, Nat.mod_self] at h1; omega

/-- a point of an edge that is not one of its ends is on no other edge -/
theorem only_side {i j : Fin n} {x : ℝ × ℝ} (hx : x ∈ between (p.v i) (p.v (nxt i))) (h1 : x ≠ p.v
  i)
    (h2 : x ≠ p.v (nxt i)) (hj : x ∈ between (p.v j) (p.v (nxt j))) : j = i := by
  by_contra h3
  by_cases h4 : nxt i = j
  · subst h4; exact h2 (p.consecutive i x hx hj)
  · by_cases h5 : nxt j = i
    · subst h5; exact h1 (p.consecutive j x hj hx)
    · exact p.others i j (fun h => h3 h.symm) h4 h5 x hx hj

/-- one edge that is not horizontal: it is crossed from the points on its left and not from those
on its
right -/
theorem jump {a b x : ℝ × ℝ} (h : a.2 ≠ b.2) (hx : x ∈ between a b) (h1 : x ≠ a) (h2 : x ≠ b) {e :
  ℝ} (he : 0 < e) :
    c a b (x.1 - e, x.2) = 1 ∧ c a b (x.1 + e, x.2) = 0 := by
  have key : ∀ {a b : ℝ × ℝ}, a.2 < b.2 → x ∈ between a b → x ≠ b →
      c a b (x.1 - e, x.2) = 1 ∧ c a b (x.1 + e, x.2) = 0 := by
    intro a b h hx h2
    obtain ⟨t, t0, t1, rfl⟩ := hx
    have t2 : t < 1 := lt_of_le_of_ne t1 fun h => h2 (by subst h; ext <;> simp)
    unfold c
    simp only [crosses_up h, D]
    constructor
    · refine ite_eq_left ⟨by nlinarith, by nlinarith, ?_⟩
      have := mul_pos (sub_pos.2 h) he
      nlinarith
    · refine ite_eq_right fun h3 => ?_
      have := mul_pos (sub_pos.2 h) he
      nlinarith [h3.2.2]
  rcases lt_or_gt_of_ne h with h | h
  · exact key h hx h2
  · rw [c_symm a b, c_symm a b]
    exact key h (by rwa [between_symm]) h1

/-- close to a point of an edge that is not one of its ends there are two points off the polygon
with
different parities -/
theorem two_sides {i : Fin n} {x : ℝ × ℝ} (hx : x ∈ between (p.v i) (p.v (nxt i))) (h1 : x ≠ p.v i)
    (h2 : x ≠ p.v (nxt i)) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 x) :
    ∃ q ∈ U, ∃ q' ∈ U, ¬ p.On q ∧ ¬ p.On q' ∧ par p q = par p q' + 1 := by
  have hj : ∀ j, j ≠ i → x ∉ between (p.v j) (p.v (nxt j)) := fun j h3 h4 => h3 (only_side hx h1
    h2 h4)
  have E : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ j, j ≠ i → y ∉ between (p.v j) (p.v (nxt j)) ∧
      (x.2 ≤ y.2 → c (p.v j) (p.v (nxt j)) y = c (p.v j) (p.v (nxt j)) x) ∧
      (y.2 < x.2 → c (p.v j) (p.v (nxt j)) y = c (p.v j) (p.v (nxt j)) x + (ch x (p.v j) + ch x
        (p.v (nxt j)))) := by
    refine Filter.Eventually.and hU (eventually_all.2 fun j => ?_)
    by_cases h3 : j = i
    · exact .of_forall fun q h4 => absurd h3 h4
    · filter_upwards [(between_closed _ _).isOpen_compl.mem_nhds (hj j h3), step (hj j h3)] with q
        h4 h5 _
      exact ⟨h4, h5⟩
  have off : ∀ q : ℝ × ℝ, q ∉ between (p.v i) (p.v (nxt i)) →
      (∀ j, j ≠ i → q ∉ between (p.v j) (p.v (nxt j))) → ¬ p.On q := by
    rintro q h3 h4 ⟨j, h5⟩
    by_cases h6 : j = i
    · subst h6; exact h3 h5
    · exact h4 j h6 h5
  by_cases hv : (p.v i).2 = (p.v (nxt i)).2
  · -- a horizontal edge: one point below, one above
    have lev : ∀ q ∈ between (p.v i) (p.v (nxt i)), q.2 = (p.v i).2 := by
      rintro q ⟨t, _, _, rfl⟩; simp only [← hv]; ring
    have T : ∀ s : ℝ, Tendsto (fun e : ℝ => ((x.1, x.2 + s * e) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 x) := by
      intro s
      have : Continuous (fun e : ℝ => ((x.1, x.2 + s * e) : ℝ × ℝ)) := by fun_prop
      have := this.tendsto 0
      simp only [mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨e, ⟨⟨a1, a2⟩, b1, b2⟩, he⟩ :=
      (((T (-1)).eventually E).and ((T 1).eventually E)).and self_mem_nhdsWithin |>.exists
    have he : 0 < e := he
    have hx2 := lev x hx
    refine ⟨_, a1, _, b1, off _ (fun h => ?_) fun j h3 => (a2 j h3).1,
      off _ (fun h => ?_) fun j h3 => (b2 j h3).1, ?_⟩
    · have := lev _ h; simp only at this; linarith
    · have := lev _ h; simp only at this; linarith
    have ci : ∀ q, c (p.v i) (p.v (nxt i)) q = 0 := fun q => ite_eq_right (not_crosses_level hv q)
    have k1 : par p (x.1, x.2 + 1 * e) = par p x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h4 : j = i
      · subst h4; rw [ci, ci]
      · exact (b2 j h4).2.1 (by simp only; linarith)
    -- exactly one end of the edge lies to the right of `x`
    have k3 : ch x (p.v i) + ch x (p.v (nxt i)) = 1 := by
      obtain ⟨t, t0, t1, rfl⟩ := hx
      have t2 : t ≠ 0 := by rintro rfl; exact h1 (by ext <;> simp)
      have t3 : t ≠ 1 := by rintro rfl; exact h2 (by ext <;> simp)
      have t4 := lt_of_le_of_ne t0 t2.symm
      have t5 := lt_of_le_of_ne t1 t3
      have h3 : (p.v i).1 ≠ (p.v (nxt i)).1 := fun h3 => next_ne i (Prod.ext h3 hv)
      unfold ch
      rcases lt_or_gt_of_ne h3 with h3 | h3
      · rw [ite_eq_right fun h => by have := h.2; simp only at this; nlinarith,
          ite_eq_left ⟨by simp only [hv]; ring, by simp only; nlinarith⟩]; rfl
      · rw [ite_eq_left ⟨by simp only [hv]; ring, by simp only; nlinarith⟩,
          ite_eq_right fun h => by have := h.2; simp only at this; nlinarith]; rfl
    have k2 : par p (x.1, x.2 + -1 * e) + 1 = par p x := by
      have s1 := Finset.add_sum_erase _ (fun j => ch x (p.v j) + ch x (p.v (nxt j)))
        (Finset.mem_univ i)
      rw [sum_ch, k3] at s1
      have s2 : par p (x.1, x.2 + -1 * e) = ∑ j ∈ Finset.univ.erase i, c (p.v j) (p.v (nxt j)) x +
          ∑ j ∈ Finset.univ.erase i, (ch x (p.v j) + ch x (p.v (nxt j))) := by
        unfold par
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ci, zero_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj' => ?_
        exact (a2 j (Finset.ne_of_mem_erase hj')).2.2 (by simp only; linarith)
      have s3 : par p x = ∑ j ∈ Finset.univ.erase i, c (p.v j) (p.v (nxt j)) x := by
        unfold par
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ci, zero_add]
      rw [s2, s3, add_assoc, add_comm _ (1 : ZMod 2), s1, add_zero]
    rw [k1, ← k2, add_assoc, two, add_zero]
  · -- an edge that is not horizontal: one point to the left, one to the right
    have T : ∀ s : ℝ, Tendsto (fun e : ℝ => ((x.1 + s * e, x.2) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 x) := by
      intro s
      have : Continuous (fun e : ℝ => ((x.1 + s * e, x.2) : ℝ × ℝ)) := by fun_prop
      have := this.tendsto 0
      simp only [mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨e, ⟨⟨a1, a2⟩, b1, b2⟩, he⟩ :=
      (((T (-1)).eventually E).and ((T 1).eventually E)).and self_mem_nhdsWithin |>.exists
    have he : 0 < e := he
    -- only one point of the edge has this height
    have one : ∀ s : ℝ, s ≠ 0 → (x.1 + s, x.2) ∉ between (p.v i) (p.v (nxt i)) := by
      rintro s hs ⟨t', _, _, e'⟩
      obtain ⟨t, _, _, rfl⟩ := hx
      have e1 := congrArg Prod.fst e'
      have e2 := congrArg Prod.snd e'
      simp only at e1 e2
      have e3 : (t - t') * ((p.v (nxt i)).2 - (p.v i).2) = 0 := by linarith
      rcases mul_eq_zero.1 e3 with e3 | e3
      · obtain rfl : t = t' := by linarith
        exact hs (by linarith)
      · exact hv (by linarith)
    refine ⟨_, a1, _, b1, off _ (one _ (by linarith)) fun j h3 => (a2 j h3).1,
      off _ (one _ (by linarith)) fun j h3 => (b2 j h3).1, ?_⟩
    unfold par
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
      (Finset.mem_univ i)]
    have h3 : ∀ j ∈ Finset.univ.erase i, c (p.v j) (p.v (nxt j)) (x.1 + -1 * e, x.2) =
        c (p.v j) (p.v (nxt j)) (x.1 + 1 * e, x.2) := by
      intro j hj'
      have h4 := Finset.ne_of_mem_erase hj'
      rw [(a2 j h4).2.1 le_rfl, (b2 j h4).2.1 le_rfl]
    rw [Finset.sum_congr rfl h3]
    obtain ⟨j1, j2⟩ := jump hv hx h1 h2 he
    rw [show x.1 + -1 * e = x.1 - e by ring, one_mul, j1, j2]; ring

/-- **every point of the polygon is a limit of points of parity `a`**, for both values of `a` -/
theorem touches (a : ZMod 2) : {x | p.On x} ⊆ closure {x | ¬ p.On x ∧ par p x = a} := by
  rintro z ⟨i, hz⟩
  rw [between_eq] at hz
  refine (segment_subset_closure_openSegment.trans (closure_minimal ?_ isClosed_closure)) hz
  intro x hx
  have hx' : x ∈ between (p.v i) (p.v (nxt i)) := by
    rw [between_eq]
    exact openSegment_subset_segment ℝ _ _ hx
  have h1 : x ≠ p.v i := by
    rintro rfl; exact next_ne i (left_mem_openSegment_iff.1 hx)
  have h2 : x ≠ p.v (nxt i) := by
    rintro rfl; exact next_ne i (right_mem_openSegment_iff.1 hx)
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨q, q1, q', q2, q3, q4, q5⟩ := two_sides hx' h1 h2 hU
  by_cases h3 : par p q = a
  · exact ⟨q, q1, q3, h3⟩
  · refine ⟨q', q2, q4, ?_⟩
    have : ∀ x y z : ZMod 2, x = y + 1 → x ≠ z → y = z := by decide
    exact this _ _ _ q5 h3

/-- for a point with odd parity there are corners to its right, corners not to its right, corners
above it,
and corners not above it -/
theorem box {x : ℝ × ℝ} (hx : par p x = 1) :
    (∃ i, x.1 < (p.v i).1) ∧ (∃ i, (p.v i).1 ≤ x.1) ∧ (∃ i, x.2 < (p.v i).2) ∧ ∃ i, (p.v i).2 ≤
      x.2 := by
  have h0 : ∃ i, c (p.v i) (p.v (nxt i)) x ≠ 0 := by
    by_contra h1; push Not at h1
    have : par p x = 0 := Finset.sum_eq_zero fun i _ => h1 i
    rw [this] at hx; exact absurd hx (by decide)
  obtain ⟨i, hi⟩ := h0
  have hi : Crosses (p.v i) (p.v (nxt i)) x := by
    by_contra h1; exact hi (ite_eq_right h1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨_, r, hr, t, t0, t1, e⟩ := hi
    have e1 := congrArg Prod.fst e
    simp only at e1
    by_contra h1; push Not at h1
    nlinarith [h1 i, h1 (nxt i)]
  · by_contra h1; push Not at h1
    let t : Fin n → ZMod 2 := fun j => if (p.v j).2 ≤ x.2 then 1 else 0
    have h2 : par p x = ∑ j, (t j + t (nxt j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : Crosses (p.v j) (p.v (nxt j)) x ↔
          ((p.v j).2 ≤ x.2 ∧ x.2 < (p.v (nxt j)).2 ∨ (p.v (nxt j)).2 ≤ x.2 ∧ x.2 < (p.v j).2) := by
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        have h4 := h1 j
        have h5 := h1 (nxt j)
        have key : ∀ a b : ℝ × ℝ, x.1 < a.1 → x.1 < b.1 → a.2 ≤ x.2 → x.2 < b.2 →
            ∃ r, x.1 < r ∧ (r, x.2) ∈ between a b := by
          intro a b k1 k2 k3 k4
          have hp : 0 < b.2 - a.2 := by linarith
          have s0 : 0 ≤ (x.2 - a.2) / (b.2 - a.2) := div_nonneg (by linarith) hp.le
          have s1 : (x.2 - a.2) / (b.2 - a.2) < 1 := (div_lt_one hp).2 (by linarith)
          refine ⟨(1 - (x.2 - a.2) / (b.2 - a.2)) * a.1 + (x.2 - a.2) / (b.2 - a.2) * b.1, ?_, _,
            s0, s1.le, ?_⟩
          · nlinarith [mul_pos (sub_pos.2 s1) (sub_pos.2 k1), mul_nonneg s0 (sub_pos.2 k2).le]
          ext
          · rfl
          · simp only; field_simp; ring
        rcases h with h | h
        · exact key _ _ h4 h5 h.1 h.2
        · rw [between_symm]; exact key _ _ h5 h4 h.1 h.2
      simp only [c, t, h3, ← not_le]
      by_cases h4 : (p.v j).2 ≤ x.2 <;> by_cases h5 : (p.v (nxt j)).2 ≤ x.2 <;> simp [h4, h5]; rfl
    rw [h2, Finset.sum_add_distrib, sum_nxt t, two] at hx
    exact absurd hx (by decide)
  · rcases hi.1 with h | h
    · exact ⟨_, h.2⟩
    · exact ⟨_, h.2⟩
  · rcases hi.1 with h | h
    · exact ⟨_, h.1⟩
    · exact ⟨_, h.1⟩

/-- going around the polygon: what passes from each corner to the next one passes from one corner
to all -/
theorem round {A : Fin n → Prop} (h1 : ∀ i, A i → A (nxt i)) {j : Fin n} (hj : A j) : ∀ i, A i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.isLt; omega⟩
  have h2 : ∀ k : ℕ, A (j + Fin.ofNat (m + 1) k) := by
    intro k
    induction k with
    | zero => simpa using hj
    | succ k ih =>
      have e : Fin.ofNat (m + 1) (k + 1) = Fin.ofNat (m + 1) k + 1 := by ext; simp [Fin.val_add,
        Fin.ofNat]
      have := h1 _ ih
      rw [nxt_eq, add_assoc, ← e] at this; exact this
  intro i
  have e : Fin.ofNat (m + 1) (i - j).val = i - j := by
    ext; exact Nat.mod_eq_of_lt (i - j).isLt
  have := h2 (i - j).val
  rwa [e, add_sub_cancel] at this

theorem not_inside {x : ℝ × ℝ} (h1 : ¬ p.On x) (h2 : ¬ Inside p x) : x ∈ {x | ¬ p.On x ∧ par p x =
  0} := by
  refine ⟨h1, (z01 _).1 fun h3 => h2 ?_⟩
  rw [inside_iff]; exact ⟨h1, h3⟩

end

end VertexGuards.InteriorForm
