/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Clusters.Geometry
public import LeanPool.OrdinaryChowla.Lift.Graph

/-! # First and second movement counts

We charge the first failure to its two output positions and its second
transport label. The first transport label is then forced. A second
failure is charged to the first failure of its two subsidiary rows.
-/

@[expose] public section
noncomputable section

/-! ## Uniqueness of the exceptional prime in a transport square -/

section

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ} {p q : ℕ} {u v : Pt α}

/-- A square with input coordinates x,x', output positions u,v, and
three controlled sides. The transport labels are p,q on each row. -/
def Corner (C : ℝ) (p : ℕ) (u v : Pt α) : Prop :=
  p ∈ F.P ∧ u.2 ∈ F.P ∧ v.2 ∈ F.P ∧
    ∃ q ∈ F.P, ∃ x x' : α, F.D C (x, p) (u.1, q) ∧
      F.D C (x', p) (v.1, q) ∧ F.D C (x, u.2) (x', v.2)

lemma corner_phase (h : F.Corner C p u v) :
    Near ((p : ℝ) ^ F.d * ((v.2 : ℝ) ^ F.d * F.φ u.1 - (u.2 : ℝ) ^ F.d * F.φ v.1))
      (F.err C) := by
  obtain ⟨_, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  have he := ((hxy.2.pow_mul q F.d).sub (hxu.2.pow_mul v.2 F.d)).add
    (hyv.2.pow_mul u.2 F.d)
  convert he.mono (η := F.err C) ?_ using 1
  · dsimp only
    ring
  · unfold err
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ hxy.2.nonneg
    linarith only [F.power_le hu, F.power_le hv, F.power_le hq]

lemma corner_loc (h : F.Corner C p u v) :
    |F.loc u - F.loc v| ≤ (6 * C) * F.Q := by
  obtain ⟨hp, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  let a := F.loc (x, u.2) - F.loc (y, v.2)
  let b := F.loc (x, p) - F.loc (u.1, q)
  let c := F.loc (y, p) - F.loc (v.1, q)
  have hC : 0 ≤ C * F.Q := (abs_nonneg _).trans hxu.1
  have hscaled (d : ℕ) (hd : d ∈ F.P) (z : ℝ) (hz : |z| ≤ C * F.Q) :
      |d * z| ≤ 2 * F.Q * (C * F.Q) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (F.band d hd).2 hz (abs_nonneg _) (by have := F.Qpos; positivity)
  have hid : (q : ℝ) * (F.loc u - F.loc v) = p * a - u.2 * b + v.2 * c := by
    unfold a b c loc
    dsimp only
    ring
  apply le_of_mul_le_mul_left _ F.Qpos
  calc
    _ ≤ (q : ℝ) * |F.loc u - F.loc v| :=
      mul_le_mul_of_nonneg_right (F.band q hq).1 (abs_nonneg _)
    _ = |(p : ℝ) * a - u.2 * b + v.2 * c| := by rw [← hid, abs_mul, Nat.abs_cast]
    _ ≤ |(p : ℝ) * a| + |(u.2 : ℝ) * b| + |(v.2 : ℝ) * c| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * F.Q * (C * F.Q) + 2 * F.Q * (C * F.Q) + 2 * F.Q * (C * F.Q) :=
      add_le_add (add_le_add (hscaled p hp a hxy.1) (hscaled _ hu b hxu.1))
        (hscaled _ hv c hyv.1)
    _ = _ := by ring

/-- The first label is unique if the fourth side fails the enlarged test. -/
theorem corner_unique (hs : F.Small C) (hC : 0 ≤ C)
    (h : F.Corner C p u v) (h' : F.Corner C q u v) (hbad : ¬ F.D (F.grow C) u v) :
    p = q := by
  by_contra hne
  exact hbad ⟨(F.corner_loc h).trans (mul_le_mul_of_nonneg_right (F.grow_ge hC) F.Qpos.le),
    F.cancel h.1 h'.1 hne hs hC (F.corner_phase h) (F.corner_phase h')⟩

end Chowla.Clusters.Frame

end

/-! ## Witnesses to failure of movement along an edge

Rows are (input vertex, output vertex, carried prime label). The two
counts are defined on the larger set of all geometrically allowed
arcs, independently of the chosen subgraph.
-/

section

open Finset Chowla.Lift
namespace Chowla.Clusters

/-- Directed edge recorded by its source vertex and target state. -/
abbrev Arc (α : Type*) := α × State α
/-- Pair of vertices equipped with a common prime label. -/
abbrev Row (α : Type*) := α × α × ℕ

namespace Frame

variable {α : Type*} (F : Frame α) {C : ℝ}
variable {p q r s : ℕ} {x y x' y' : α}

/-- A configuration where three short comparisons fail to give the fourth at the enlarged
radius. -/
def Failed (C : ℝ) (p q : ℕ) (a b : Row α) : Prop :=
  F.D C (a.1, p) (a.2.1, q) ∧ F.D C (b.1, p) (b.2.1, q) ∧
  F.D C (a.1, a.2.2) (b.1, b.2.2) ∧ ¬F.D (F.grow C) (a.2.1, a.2.2) (b.2.1, b.2.2)

lemma failed_corner (hp : p ∈ F.P) (hq : q ∈ F.P) (hr : r ∈ F.P) (hs : s ∈ F.P)
    (h : F.Failed C p q (x, y, r) (x', y', s)) : F.Corner C p (y, r) (y', s) :=
  ⟨hp, hr, hs, q, hq, x, x', h.1, h.2.1, h.2.2.1⟩

variable [Fintype α]

/-- All pairs of vertices together with a label from the prime band. -/
def rows := (univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P

open scoped Classical in
/-- Edges whose prime dilates satisfy the comparison at radius `C`. -/
def allowed (C : ℝ) :=
  ((univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P ×ˢ F.P).filter
    fun e => F.D C (e.1, e.2.2.1) (e.2.1, e.2.2.2)

@[simp] theorem mem_rows : (x, y, r) ∈ F.rows ↔ r ∈ F.P := by simp [rows]

@[simp] theorem mem_allowed : (x, y, p, q) ∈ F.allowed C ↔
    p ∈ F.P ∧ q ∈ F.P ∧ F.D C (x, p) (y, q) := by
  classical
  simp [allowed, and_assoc]

open scoped Classical in
/-- Rows producing a failed fourth comparison with the prescribed initial row. -/
def first (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α) :=
  F.rows.filter fun a => F.Failed C e.2.2.1 e.2.2.2 (e.1, e.2.1, r) a

open scoped Classical in
/-- Pairs of rows producing a failure after an initial comparison. -/
def second (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α × Row α) :=
  (F.rows ×ˢ F.rows).filter fun z =>
    F.D C (e.1, r) (z.1.1, z.1.2.2) ∧ F.Failed C e.2.2.1 e.2.2.2 z.1 z.2

@[simp] theorem mem_first : (x', y', s) ∈ F.first C r (x, y, p, q) ↔
    s ∈ F.P ∧ F.Failed C p q (x, y, r) (x', y', s) := by
  classical
  simp [first]

@[simp] theorem mem_second {x₁ y₁ x₂ y₂ : α} {s₁ s₂ : ℕ} :
    ((x₁, y₁, s₁), (x₂, y₂, s₂)) ∈ F.second C r (x, y, p, q) ↔
    s₁ ∈ F.P ∧ s₂ ∈ F.P ∧ F.D C (x, r) (x₁, s₁) ∧
      F.Failed C p q (x₁, y₁, s₁) (x₂, y₂, s₂) := by
  classical
  simp [second, and_assoc]

variable [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Restriction to two successive location windows bounds a fibre, even
when the second window depends on the first vertex. -/
lemma fibre_pair {ι : Type*} (S : Finset ι) (f g : ι → α)
    (a : ℝ) (b : α → ℝ) (hp : p ∈ F.P) (hq : q ∈ F.P)
    (hf : ∀ z ∈ S, |(p : ℝ) * F.X (f z) - a| ≤ C * F.Q)
    (hg : ∀ z ∈ S, |(q : ℝ) * F.X (g z) - b (f z)| ≤ C * F.Q)
    (hinj : ∀ z ∈ S, ∀ z' ∈ S, f z = f z' → g z = g z' → z = z') :
    S.card ≤ (width C) ^ 2 := by
  classical
  have hfirst : (S.image f).card ≤ width C := by
    refine F.card_loc _ hp a ?_
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact hf z hz
  rw [sq]
  apply le_trans _ (Nat.mul_le_mul_left _ hfirst)
  apply card_le_mul_card_image_of_maps_to (f := f) (fun _ hz => mem_image_of_mem f hz)
  intro x _
  let T := S.filter fun z => f z = x
  have hi : Set.InjOn g (T : Set ι) := by
    intro z hz z' hz' he
    obtain ⟨h₁, e₁⟩ := mem_filter.mp hz
    obtain ⟨h₂, e₂⟩ := mem_filter.mp hz'
    exact hinj z h₁ z' h₂ (e₁.trans e₂.symm) he
  rw [← card_image_of_injOn hi]
  apply F.card_loc _ hq (b x)
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  obtain ⟨hz, he⟩ := mem_filter.mp hz
  exact he ▸ hg z hz

/-- Total count of incident witnesses is a sum over the first coordinate. -/
def incidence {ι : Type*} [DecidableEq ι] (C : ℝ) (W : Arc α → Finset ι) :=
  (F.allowed C).biUnion fun e => {e} ×ˢ W e

@[simp] lemma mem_incidence {ι : Type*} [DecidableEq ι] {W : Arc α → Finset ι}
    {e : Arc α} {a : ι} : (e, a) ∈ F.incidence C W ↔ e ∈ F.allowed C ∧ a ∈ W e := by
  simp [incidence]

lemma card_incidence {ι : Type*} [DecidableEq ι] (C : ℝ) (W : Arc α → Finset ι) :
    (F.incidence C W).card = ∑ e ∈ F.allowed C, (W e).card := by
  rw [incidence, card_biUnion]
  · simp
  · intro e _ e' _ hne
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact hne ((mem_singleton.mp (mem_product.mp hz).1).symm.trans
      (mem_singleton.mp (mem_product.mp hz').1))

end Frame
end Chowla.Clusters

end

open Finset
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {r : ℕ}

private def key₁ (z : Arc α × Row α) : α × Pt α × ℕ :=
  (z.1.2.1, (z.2.2.1, z.2.2.2), z.1.2.2.2)

private def keys₁ (C : ℝ) (r : ℕ) :=
  (univ : Finset α).biUnion fun y =>
    {y} ×ˢ F.window (6 * C) (F.loc (y, r)) ×ˢ F.P

private lemma card_keys₁ (C : ℝ) (r : ℕ) :
    (F.keys₁ C r).card ≤ Fintype.card α * (width (6 * C) * F.P.card * F.P.card) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro y _
  rw [card_product, card_singleton, one_mul, card_product]
  exact Nat.mul_le_mul_right _ (F.card_window _ _)

private lemma key₁_mem (hr : r ∈ F.P) (z : Arc α × Row α)
    (hz : z ∈ F.incidence C (F.first C r)) : key₁ z ∈ F.keys₁ C r := by
  rcases z with ⟨⟨x, y, p, q⟩, x', y', s⟩
  rw [mem_incidence, mem_allowed, mem_first] at hz
  obtain ⟨⟨hp, hq, -⟩, hS, hbad⟩ := hz
  have hloc := F.corner_loc (F.failed_corner hp hq hr hS hbad)
  rw [abs_sub_comm] at hloc
  exact mem_biUnion.mpr ⟨y, mem_univ _, mem_product.mpr
    ⟨mem_singleton_self _, mem_product.mpr ⟨F.mem_window.mpr ⟨hS, hloc⟩, hq⟩⟩⟩

private lemma fibre₁ (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) (k : α × Pt α × ℕ) :
    ((F.incidence C (F.first C r)).filter fun z => key₁ z = k).card ≤ (width C) ^ 2 := by
  rcases k with ⟨y, ⟨y', s⟩, q⟩
  let S := (F.incidence C (F.first C r)).filter fun z => key₁ z = (y, (y', s), q)
  rcases S.eq_empty_or_nonempty with he | ⟨⟨⟨x₀, y₀, p, q₀⟩, x₀', y₀', s₀⟩, hw⟩
  · change S.card ≤ _
    simp [he]
  simp only [S, mem_filter, mem_incidence, mem_allowed, mem_first, key₁, Prod.mk.injEq] at hw
  obtain ⟨⟨⟨hp, hq, -⟩, hS, hbad⟩, ey, ⟨ey', es⟩, eq⟩ := hw
  subst y₀ y₀' s₀ q₀
  have hfix (z) (hz : z ∈ S) :
      z = ((z.1.1, y, p, q), (z.2.1, y', s)) ∧ F.D C (z.1.1, p) (y, q) ∧
      F.D C (z.2.1, p) (y', q) := by
    rcases z with ⟨⟨x₁, y₁, p₁, q₁⟩, x₂, y₂, s₂⟩
    simp only [S, mem_filter, mem_incidence, mem_allowed, mem_first, key₁, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁, _, hxy⟩, _, hbad'⟩, ey, ⟨ey', es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    have ep := F.corner_unique hs hC (F.failed_corner hp₁ hq hr hS hbad')
      (F.failed_corner hp hq hr hS hbad) hbad.2.2.2
    subst p₁
    exact ⟨rfl, hxy, hbad'.2.1⟩
  apply F.fibre_pair S (fun z => z.1.1) (fun z => z.2.1) (F.loc (y, q))
    (fun _ => F.loc (y', q)) hp hp
  · exact fun z hz => (hfix z hz).2.1.1
  · exact fun z hz => (hfix z hz).2.2.1
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

omit [DecidableEq α] in
/-- First failure count, summed over all geometrically allowed arcs. -/
theorem count_first (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) :
    (∑ e ∈ F.allowed C, (F.first C r e).card) ≤
      width (6 * C) * (width C) ^ 2 * Fintype.card α * F.P.card ^ 2 := by
  classical
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₁) (F.key₁_mem hr)
    ((width C) ^ 2) (fun k _ => F.fibre₁ hr hs hC k)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₁ C r)).trans
  exact le_of_eq (by ring)

private def key₂ (z : Arc α × Row α × Row α) : ℕ × Arc α × Row α :=
  (z.2.1.2.2, (z.2.1.1, z.2.1.2.1, z.1.2.2), z.2.2)

private def keys₂ (C : ℝ) :=
  F.P.biUnion fun s => {s} ×ˢ F.incidence C (F.first C s)

private lemma card_keys₂ (hs : F.Small C) (hC : 0 ≤ C) :
    (F.keys₂ C).card ≤ F.P.card *
      (width (6 * C) * (width C) ^ 2 * Fintype.card α * F.P.card ^ 2) := by
  apply card_biUnion_le_card_mul
  intro s hS
  rw [card_product, card_singleton, one_mul, card_incidence]
  exact F.count_first hS hs hC

private lemma key₂_mem (z : Arc α × Row α × Row α)
    (hz : z ∈ F.incidence C (F.second C r)) : key₂ z ∈ F.keys₂ C := by
  rcases z with ⟨⟨x, y, p, q⟩, ⟨x₁, y₁, s₁⟩, x₂, y₂, s₂⟩
  rw [mem_incidence, mem_allowed, mem_second] at hz
  obtain ⟨⟨hp, hq, -⟩, hs₁, hs₂, -, hbad⟩ := hz
  refine mem_biUnion.mpr ⟨s₁, hs₁, mem_product.mpr ⟨mem_singleton_self _, ?_⟩⟩
  exact F.mem_incidence.mpr ⟨F.mem_allowed.mpr ⟨hp, hq, hbad.1⟩, F.mem_first.mpr ⟨hs₂, hbad⟩⟩

private lemma fibre₂ (hr : r ∈ F.P) (k : ℕ × Arc α × Row α) (hk : k ∈ F.keys₂ C) :
    ((F.incidence C (F.second C r)).filter fun z => key₂ z = k).card ≤ (width C) ^ 2 := by
  rcases k with ⟨s₁, ⟨x₁, y₁, p, q⟩, x₂, y₂, s₂⟩
  obtain ⟨s, _, hk⟩ := mem_biUnion.mp hk
  have hq := (F.mem_allowed.mp (F.mem_incidence.mp (mem_product.mp hk).2).1).2.1
  let S := (F.incidence C (F.second C r)).filter fun z =>
    key₂ z = (s₁, (x₁, y₁, p, q), (x₂, y₂, s₂))
  have hfix (z) (hz : z ∈ S) :
      z = ((z.1.1, z.1.2.1, p, q), (x₁, y₁, s₁), (x₂, y₂, s₂)) ∧
      F.D C (z.1.1, r) (x₁, s₁) ∧ F.D C (z.1.1, p) (z.1.2.1, q) := by
    rcases z with ⟨⟨x, y, p', q'⟩, ⟨a, b, s⟩, c, d, t⟩
    simp only [S, mem_filter, mem_incidence, mem_allowed, mem_second, key₂, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨_, _, hxy⟩, _, _, ha, -⟩, es, ⟨ea, eb, ep, eq⟩, ec, ed, et⟩ := hz
    subst s a b p' q' c d t
    exact ⟨rfl, ha, hxy⟩
  apply F.fibre_pair S (fun z => z.1.1) (fun z => z.1.2.1) (F.loc (x₁, s₁))
    (fun x => F.loc (x, p)) hr hq
  · exact fun z hz => (hfix z hz).2.1.1
  · exact fun z hz => (F.symm (hfix z hz).2.2).1
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

omit [DecidableEq α] in
/-- Second failure count, summed over all geometrically allowed arcs. -/
theorem count_second (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) :
    (∑ e ∈ F.allowed C, (F.second C r e).card) ≤
      width (6 * C) * (width C) ^ 4 * Fintype.card α * F.P.card ^ 3 := by
  classical
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₂) (F.key₂_mem (r := r))
    ((width C) ^ 2) (F.fibre₂ hr)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₂ hs hC)).trans
  exact le_of_eq (by ring)

/-- Multiplicity bound for the two types of failed moves. -/
def moveConst (C : ℝ) := width (6 * C) * ((width C) ^ 2 + (width C) ^ 4)

/-- An arc meets the two movement thresholds k and Nk. -/
def Good (C : ℝ) (r k : ℕ) (e : Arc α) : Prop :=
  (F.first C r e).card ≤ k ∧ (F.second C r e).card ≤ F.P.card * k

open scoped Classical in
/-- Allowed edges for which the required count of good moves fails. -/
def exceptional (C : ℝ) (r k : ℕ) :=
  (F.allowed C).filter fun e => ¬ F.Good C r k e

omit [DecidableEq α] in
/-- For positive k the union of the exceptional sets has size at most
moveConst(C)|A|N²/k. -/
theorem exceptional_le (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) (k : ℕ) :
    (F.exceptional C r k).card * k ≤ moveConst C * Fintype.card α * F.P.card ^ 2 := by
  classical
  have hN : 0 < F.P.card := card_pos.mpr ⟨r, hr⟩
  apply le_of_mul_le_mul_right _ hN
  let w (e : Arc α) := (F.first C r e).card * F.P.card + (F.second C r e).card
  calc
    _ = ∑ _ ∈ F.exceptional C r k, k * F.P.card := by rw [sum_const_nat (fun _ _ => rfl), mul_assoc]
    _ ≤ ∑ e ∈ F.exceptional C r k, w e := by
      apply sum_le_sum
      intro e he
      have hbad := (mem_filter.mp he).2
      by_cases h : (F.first C r e).card ≤ k
      · have h' : F.P.card * k ≤ (F.second C r e).card :=
          (lt_of_not_ge (fun h' => hbad ⟨h, h'⟩)).le
        rw [Nat.mul_comm]
        exact h'.trans (Nat.le_add_left _ _)
      exact (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans (Nat.le_add_right _ _)
    _ ≤ ∑ e ∈ F.allowed C, w e :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (∑ e ∈ F.allowed C, (F.first C r e).card) * F.P.card +
        (∑ e ∈ F.allowed C, (F.second C r e).card) := by
      simp only [w, sum_add_distrib, sum_mul]
    _ ≤ _ := by
      apply (Nat.add_le_add (Nat.mul_le_mul_right _ (F.count_first hr hs hC))
        (F.count_second hr hs hC)).trans
      exact le_of_eq (by unfold moveConst; ring)

end Chowla.Clusters.Frame
