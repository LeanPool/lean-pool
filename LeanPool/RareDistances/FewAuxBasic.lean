/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Classes
public import LeanPool.RareDistances.Anchors
public import LeanPool.RareDistances.FewAuxKST

/-!
Lemma 5.1 (Few layers), auxiliary file 2: frames, positions and arcs.

For a unit vector `t`, `U t z` and `V t z` are the coordinates of `z` in the orthonormal
frame `(t, i t)`. An *arc* with frame `t` (`IsArc t X`) is a finite set which, in these
coordinates, is the graph of a strictly convex `1/10`-Lipschitz function of `U`; the outward
normal of the layer along the arc is `- i t`, and the arc is traversed counterclockwise as
`U` increases. `pos X u z` is the number of points of `X` before `z` in the order given by
`u`.
-/

@[expose] public section

open Finset

namespace RareDistances.FewAux

open scoped Real

/-! ### Coordinates in a rotated frame -/

open scoped Classical in
/-- The coordinate of `z` along the unit vector `t`. -/
noncomputable def U (t z : ℂ) : ℝ := z.re * t.re + z.im * t.im

open scoped Classical in
/-- The coordinate of `z` along `i t`. -/
noncomputable def V (t z : ℂ) : ℝ := z.im * t.re - z.re * t.im

open scoped Classical in
theorem norm_one {t : ℂ} (ht : ‖t‖ = 1) : t.re ^ 2 + t.im ^ 2 = 1 := by
  have h := Complex.sq_norm t
  rw [ht, Complex.normSq_apply] at h
  linarith

open scoped Classical in
theorem U_sub (t z w : ℂ) : U t (z - w) = U t z - U t w := by
  simp only [U, Complex.sub_re, Complex.sub_im]
  ring

open scoped Classical in
theorem U_add (t z w : ℂ) : U t (z + w) = U t z + U t w := by
  simp only [U, Complex.add_re, Complex.add_im]
  ring

open scoped Classical in
theorem V_add (t z w : ℂ) : V t (z + w) = V t z + V t w := by
  simp only [V, Complex.add_re, Complex.add_im]
  ring

open scoped Classical in
theorem inner_eq_U (t w : ℂ) : inner ℝ t w = U t w := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  unfold U
  ring

open scoped Classical in
theorem dist_sq_UV {t : ℂ} (ht : ‖t‖ = 1) (z w : ℂ) :
    dist z w ^ 2 = (U t z - U t w) ^ 2 + (V t z - V t w) ^ 2 := by
  have h := norm_one ht
  rw [dist_sq_eq]
  unfold U V
  linear_combination (-((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2)) * h

open scoped Classical in
theorem cross_UV {t : ℂ} (ht : ‖t‖ = 1) (a b c : ℂ) :
    cross (b - a) (c - a) =
      (U t b - U t a) * (V t c - V t a) - (V t b - V t a) * (U t c - U t a) := by
  have h := norm_one ht
  simp only [cross, U, V, Complex.sub_re, Complex.sub_im]
  linear_combination
    (-((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re))) * h

open scoped Classical in
theorem abs_U_sub_le {t : ℂ} (ht : ‖t‖ = 1) (z w : ℂ) : |U t z - U t w| ≤ dist z w := by
  have h := dist_sq_UV ht z w
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  nlinarith [sq_nonneg (V t z - V t w)]

open scoped Classical in
theorem abs_V_sub_le {t : ℂ} (ht : ‖t‖ = 1) (z w : ℂ) : |V t z - V t w| ≤ dist z w := by
  have h := dist_sq_UV ht z w
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  nlinarith [sq_nonneg (U t z - U t w)]

/-! ### Positions -/

open scoped Classical in
/-- The number of points of `X` before `z` in the order given by `u`. -/
noncomputable def pos (X : Finset ℂ) (u : ℂ → ℝ) (z : ℂ) : ℕ :=
  #(X.filter fun z' => u z' < u z)

open scoped Classical in
theorem pos_le_pos {X : Finset ℂ} {u : ℂ → ℝ} {z z' : ℂ} (h : u z ≤ u z') :
    pos X u z ≤ pos X u z' :=
  card_le_card fun _ hw => mem_filter.2 ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2.trans_le h⟩

open scoped Classical in
theorem pos_lt_pos {X : Finset ℂ} {u : ℂ → ℝ} {z z' : ℂ} (hz : z ∈ X) (h : u z < u z') :
    pos X u z < pos X u z' := by
  refine card_lt_card ⟨fun w hw =>
    mem_filter.2 ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2.trans h⟩, fun hsub => ?_⟩
  exact lt_irrefl _ (mem_filter.1 (hsub (mem_filter.2 ⟨hz, h⟩))).2

open scoped Classical in
theorem lt_of_pos_lt {X : Finset ℂ} {u : ℂ → ℝ} {z z' : ℂ} (h : pos X u z < pos X u z') :
    u z < u z' := by
  by_contra hcon
  exact absurd (pos_le_pos (X := X) (not_lt.1 hcon)) (not_le.2 h)

open scoped Classical in
theorem pos_lt_card {X : Finset ℂ} {u : ℂ → ℝ} {z : ℂ} (hz : z ∈ X) : pos X u z < #X := by
  refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
  exact lt_irrefl _ (mem_filter.1 (hsub hz)).2

open scoped Classical in
theorem pos_injOn {X : Finset ℂ} {u : ℂ → ℝ} (hu : Set.InjOn u X) : Set.InjOn (pos X u) X := by
  intro z hz z' hz' h
  by_contra hne
  have hne' : u z ≠ u z' := fun h' => hne (hu hz hz' h')
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact absurd h (ne_of_lt (pos_lt_pos hz hlt))
  · exact absurd h (ne_of_gt (pos_lt_pos hz' hlt))

open scoped Classical in
theorem exists_pos_eq {X : Finset ℂ} {u : ℂ → ℝ} (hu : Set.InjOn u X) {k : ℕ} (hk : k < #X) :
    ∃ z ∈ X, pos X u z = k := by
  have himg : X.image (pos X u) = range #X := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hj
      exact mem_range.2 (pos_lt_card hz)
    · rw [card_range, card_image_of_injOn (pos_injOn hu)]
  have h := mem_range.2 hk
  rw [← himg] at h
  exact mem_image.1 h

open scoped Classical in
/-- A block of `m` consecutive positions contains at most `m` points. -/
theorem card_block_le {X : Finset ℂ} {u : ℂ → ℝ} (hu : Set.InjOn u X) {m : ℕ} (hm : 0 < m)
    (a : ℕ) : #(X.filter fun z => pos X u z / m = a) ≤ m := by
  have h1 : (X.filter fun z => pos X u z / m = a).image (pos X u) ⊆
      Finset.Ico (m * a) (m * a + m) := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hj
    have h := (mem_filter.1 hz).2
    rw [Finset.mem_Ico]
    have h2 := Nat.div_add_mod (pos X u z) m
    have h3 := Nat.mod_lt (pos X u z) hm
    rw [h] at h2
    constructor <;> omega
  have h2 := card_le_card h1
  rw [card_image_of_injOn ((pos_injOn hu).mono (coe_subset.2 (filter_subset _ _))),
    Nat.card_Ico] at h2
  omega

/-! ### Larger distances from a point -/

open scoped Classical in
/-- If the points of `Z ⊆ A` are at pairwise distinct distances from `q ∈ A`, all larger than
`d`, then at least `#Z` distances of `A` exceed `d`. -/
theorem le_rank_of_far {A : Finset ℂ} {q : ℂ} (hq : q ∈ A) {Z : Finset ℂ} (hZ : Z ⊆ A) {d : ℝ}
    (hd : 0 ≤ d) (hfar : ∀ z ∈ Z, d < dist z q) (hinj : Set.InjOn (fun z => dist z q) Z) :
    #Z ≤ rank A d := by
  rw [← card_image_of_injOn hinj]
  unfold rank
  refine card_le_card fun δ hδ => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hδ
  refine mem_filter.2 ⟨mem_distSet.2 ⟨z, hZ hz, q, hq, ?_, rfl⟩, hfar z hz⟩
  intro hzq
  have h := hfar z hz
  rw [hzq, dist_self] at h
  linarith

/-! ### Arcs -/

/-- An arc with frame `t`: the graph of a strictly convex `1/10`-Lipschitz function in the
coordinates `(U t, V t)`, in strictly convex position. -/
structure IsArc (t : ℂ) (X : Finset ℂ) : Prop where
  lip : ∀ z ∈ X, ∀ z' ∈ X, |V t z' - V t z| ≤ 1 / 10 * |U t z' - U t z|
  conv : ∀ z₁ ∈ X, ∀ z₂ ∈ X, ∀ z₃ ∈ X, U t z₁ < U t z₂ → U t z₂ < U t z₃ →
    0 < (U t z₂ - U t z₁) * (V t z₃ - V t z₁) - (V t z₂ - V t z₁) * (U t z₃ - U t z₁)
  scp : StrictConvexPosition (X : Set ℂ)

open scoped Classical in
/-- Two arcs facing each other: each lies in the cone above every point of the other. -/
def Sep (t t' : ℂ) (X Y : Finset ℂ) : Prop :=
  (∀ x ∈ X, ∀ y ∈ Y, 1 / 10 * |U t y - U t x| < V t y - V t x) ∧
  (∀ x ∈ X, ∀ y ∈ Y, 1 / 10 * |U t' x - U t' y| < V t' x - V t' y)

open scoped Classical in
theorem real_dist_mono {a b c e : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : |b| ≤ 1 / 10 * a)
    (he : |e| ≤ 1 / 10 * c) : a ^ 2 + b ^ 2 < (a + c) ^ 2 + (b + e) ^ 2 := by
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  obtain ⟨he1, he2⟩ := abs_le.1 he
  have h1 := mul_nonneg (sub_nonneg.2 hb2) (sub_nonneg.2 he2)
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 10 * a + b)
    (by linarith : (0 : ℝ) ≤ 1 / 10 * c + e)
  have h3 := mul_pos ha hc
  have h4 := sq_nonneg e
  have h5 := mul_pos hc hc
  linarith

open scoped Classical in
theorem IsArc.U_injOn {t : ℂ} {X : Finset ℂ} (ht : ‖t‖ = 1) (hX : IsArc t X) :
    Set.InjOn (U t) X := by
  intro z hz z' hz' h
  have h1 := hX.lip z hz z' hz'
  rw [h, sub_self, abs_zero, mul_zero] at h1
  have h2 : V t z' - V t z = 0 := abs_nonpos_iff.1 h1
  have h3 := dist_sq_UV ht z z'
  have h4 : dist z z' ^ 2 = 0 := by
    rw [h3, h, sub_self]
    have : V t z - V t z' = 0 := by linarith
    rw [this]
    ring
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

open scoped Classical in
/-- Along an arc, the distance from a point increases. -/
theorem IsArc.dist_lt_dist {t : ℂ} {X : Finset ℂ} (ht : ‖t‖ = 1) (hX : IsArc t X) {x y z : ℂ}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hxy : U t x < U t y) (hyz : U t y < U t z) :
    dist x y < dist x z := by
  have h1 := hX.lip x hx y hy
  have h2 := hX.lip y hy z hz
  rw [abs_of_pos (sub_pos.2 hxy)] at h1
  rw [abs_of_pos (sub_pos.2 hyz)] at h2
  have h3 := real_dist_mono (sub_pos.2 hxy) (sub_pos.2 hyz) h1 h2
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [dist_sq_UV ht x y, dist_sq_UV ht x z]
  linarith

open scoped Classical in
/-- The points of an arc, in increasing order of `U t`, satisfy the direction condition of
a chain. -/
theorem IsArc.dir {t : ℂ} {X : Finset ℂ} (ht : ‖t‖ = 1) (hX : IsArc t X) {z z' : ℂ}
    (hz : z ∈ X) (hz' : z' ∈ X) (h : U t z < U t z') :
    Real.cos (π / 6) * dist z z' ≤ inner ℝ t (z' - z) := by
  rw [inner_eq_U, U_sub, Real.cos_pi_div_six]
  have h1 := hX.lip z hz z' hz'
  rw [abs_of_pos (sub_pos.2 h)] at h1
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have h2 := dist_sq_UV ht z z'
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have h5 : (V t z - V t z') ^ 2 ≤ (1 / 10 * (U t z' - U t z)) ^ 2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (sub_pos.2 h).le ?_
  have e : (√3 / 2 * dist z z') ^ 2 = 3 / 4 * dist z z' ^ 2 := by
    rw [mul_pow, div_pow, h3]
    norm_num
  rw [e, h2]
  nlinarith [sq_nonneg (U t z' - U t z)]

end RareDistances.FewAux
