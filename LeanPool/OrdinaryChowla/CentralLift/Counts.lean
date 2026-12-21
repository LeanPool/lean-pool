/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Comparison
public import LeanPool.OrdinaryChowla.Lift.Graph

/-! # First and second movement counts

We charge the first failure to its two output positions and its second
transport label. Only J first transport labels can then occur. A second
failure is charged to the first failure of its two subsidiary rows.
-/

@[expose] public section
noncomputable section

/-! ## Witnesses to failure of movement along an edge

Rows are (input vertex, output vertex, carried prime label). The two
counts are defined on the larger set of all geometrically allowed
arcs, independently of the chosen subgraph.
-/

section

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

namespace System

variable {α ι : Type*} (F : System α ι) {C : ℝ}
variable {p q r s : ℕ} {x y x' y' : α}

/-- Three sides of a comparison square hold but its fourth side fails even at the larger
radius. -/
def Failed (C : ℝ) (p q : ℕ) (a b : Row α) : Prop :=
  F.D C (a.1, p) (a.2.1, q) ∧ F.D C (b.1, p) (b.2.1, q) ∧
  F.D C (a.1, a.2.2) (b.1, b.2.2) ∧ ¬F.D (F.grow C) (a.2.1, a.2.2) (b.2.1, b.2.2)

lemma failed_corner (hp : p ∈ F.P) (hq : q ∈ F.P) (hr : r ∈ F.P) (hs : s ∈ F.P)
    (h : F.Failed C p q (x, y, r) (x', y', s)) : F.Corner C p (y, r) (y', s) :=
  ⟨hp, hr, hs, q, hq, x, x', h.1, h.2.1, h.2.2.1⟩

variable [Fintype α]

/-- All ordered pairs of vertices equipped with one prime label. -/
def rows := (univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P

open scoped Classical in
/-- Ordered pairs of prime-labelled points comparable at radius `C`. -/
def allowed (C : ℝ) :=
  ((univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P ×ˢ F.P).filter
    fun e => F.D C (e.1, e.2.2.1) (e.2.1, e.2.2.2)

@[simp] theorem mem_rows : (x, y, r) ∈ F.rows ↔ r ∈ F.P := by simp [rows]

@[simp] theorem mem_allowed : (x, y, p, q) ∈ F.allowed C ↔
    p ∈ F.P ∧ q ∈ F.P ∧ F.D C (x, p) (y, q) := by
  classical
  simp [allowed, and_assoc]

open scoped Classical in
/-- Rows that form a failed comparison square with the fixed edge and label. -/
def first (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α) :=
  F.rows.filter fun a => F.Failed C e.2.2.1 e.2.2.2 (e.1, e.2.1, r) a

open scoped Classical in
/-- Pairs of rows reached by one comparison followed by a failed square. -/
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

end System
end Chowla.CentralLift

end

open Finset Chowla.Clusters
namespace Chowla.CentralLift.System

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : System α ι)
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
  exact Nat.mul_le_mul_right _ (F.pos.card_window _ _)

private lemma key₁_mem (hr : r ∈ F.P) (z : Arc α × Row α)
    (hz : z ∈ F.incidence C (F.first C r)) : key₁ z ∈ F.keys₁ C r := by
  rcases z with ⟨⟨x, y, p, q⟩, x', y', s⟩
  rw [mem_incidence, mem_allowed, mem_first] at hz
  obtain ⟨⟨hp, hq, -⟩, hS, hbad⟩ := hz
  have hloc := F.corner_loc (F.failed_corner hp hq hr hS hbad)
  rw [abs_sub_comm] at hloc
  exact mem_biUnion.mpr ⟨y, mem_univ _, mem_product.mpr
    ⟨mem_singleton_self _, mem_product.mpr ⟨F.pos.mem_window.mpr ⟨hS, hloc⟩, hq⟩⟩⟩

private lemma fibre₁ (hr : r ∈ F.P) (hs : F.Small C) (k : α × Pt α × ℕ) :
    ((F.incidence C (F.first C r)).filter fun z => key₁ z = k).card ≤ (width C) ^ 2 * F.J := by
  classical
  rcases k with ⟨y, ⟨y', s⟩, q⟩
  let S := (F.incidence C (F.first C r)).filter fun z => key₁ z = (y, (y', s), q)
  rcases S.eq_empty_or_nonempty with he | ⟨⟨⟨x₀, y₀, p, q₀⟩, x₀', y₀', s₀⟩, hw⟩
  · change S.card ≤ _
    simp [he]
  simp only [S, mem_filter, mem_incidence, mem_allowed, mem_first, key₁, Prod.mk.injEq] at hw
  obtain ⟨⟨⟨hp, hq, -⟩, hS, hbad⟩, ey, ⟨ey', es⟩, eq⟩ := hw
  subst y₀ y₀' s₀ q₀
  have hbadD : ¬F.D (F.grow C) (y, r) (y', s) := hbad.2.2.2
  have hpmap (z : Arc α × Row α) (hz : z ∈ S) : z.1.2.2.1 ∈ F.branches C (y, r) (y', s) := by
    rcases z with ⟨⟨x₁, y₁, p₁, q₁⟩, x₂, y₂, s₂⟩
    simp only [S, mem_filter, mem_incidence, mem_allowed, mem_first, key₁, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁, _, _⟩, _, hbad'⟩, ey, ⟨ey', es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    exact F.corner_branch hs (F.failed_corner hp₁ hq hr hS hbad')
  apply le_trans _ (Nat.mul_le_mul_left _ (F.branch_cap hs hbadD))
  apply card_le_mul_card_image_of_maps_to (f := fun z => z.1.2.2.1) hpmap
  intro a ha
  have ha' := (mem_filter.mp ha).1
  let T := S.filter fun z => z.1.2.2.1 = a
  have hfix (z) (hz : z ∈ T) :
      z = ((z.1.1, y, a, q), (z.2.1, y', s)) ∧ F.D C (z.1.1, a) (y, q) ∧
      F.D C (z.2.1, a) (y', q) := by
    obtain ⟨hz, ep⟩ := mem_filter.mp hz
    rcases z with ⟨⟨x₁, y₁, p₁, q₁⟩, x₂, y₂, s₂⟩
    simp only [S, mem_filter, mem_incidence, mem_allowed, mem_first, key₁, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁, _, hxy⟩, _, hbad'⟩, ey, ⟨ey', es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    change p₁ = a at ep
    subst p₁
    exact ⟨rfl, hxy, hbad'.2.1⟩
  apply F.pos.fibre_pair T (fun z => z.1.1) (fun z => z.2.1) (F.loc (y, q))
    (fun _ => F.loc (y', q)) ha' ha'
  · exact fun z hz => F.D_loc (hfix z hz).2.1
  · exact fun z hz => F.D_loc (hfix z hz).2.2
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

omit [DecidableEq α] in
/-- First failure count, summed over all geometrically allowed arcs. -/
theorem count_first (hr : r ∈ F.P) (hs : F.Small C) :
    (∑ e ∈ F.allowed C, (F.first C r e).card) ≤
      F.J * width (6 * C) * (width C) ^ 2 * Fintype.card α * F.P.card ^ 2 := by
  classical
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₁) (F.key₁_mem hr)
    ((width C) ^ 2 * F.J) (fun k _ => F.fibre₁ hr hs k)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₁ C r)).trans
  exact le_of_eq (by ring)

private def key₂ (z : Arc α × Row α × Row α) : ℕ × Arc α × Row α :=
  (z.2.1.2.2, (z.2.1.1, z.2.1.2.1, z.1.2.2), z.2.2)

private def keys₂ (C : ℝ) :=
  F.P.biUnion fun s => {s} ×ˢ F.incidence C (F.first C s)

private lemma card_keys₂ (hs : F.Small C) :
    (F.keys₂ C).card ≤ F.P.card *
      (F.J * width (6 * C) * (width C) ^ 2 * Fintype.card α * F.P.card ^ 2) := by
  apply card_biUnion_le_card_mul
  intro s hS
  rw [card_product, card_singleton, one_mul, card_incidence]
  exact F.count_first hS hs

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
  apply F.pos.fibre_pair S (fun z => z.1.1) (fun z => z.1.2.1) (F.loc (x₁, s₁))
    (fun x => F.loc (x, p)) hr hq
  · exact fun z hz => F.D_loc (hfix z hz).2.1
  · exact fun z hz => F.D_loc (F.symm (hfix z hz).2.2)
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

omit [DecidableEq α] in
/-- Second failure count, summed over all geometrically allowed arcs. -/
theorem count_second (hr : r ∈ F.P) (hs : F.Small C) :
    (∑ e ∈ F.allowed C, (F.second C r e).card) ≤
      F.J * width (6 * C) * (width C) ^ 4 * Fintype.card α * F.P.card ^ 3 := by
  classical
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₂) (F.key₂_mem (r := r))
    ((width C) ^ 2) (F.fibre₂ hr)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₂ hs)).trans
  exact le_of_eq (by ring)

/-- Bound on the multiplicity incurred when moving across one comparison. -/
def moveConst (C : ℝ) := F.J * width (6 * C) * ((width C) ^ 2 + (width C) ^ 4)

/-- An arc meets the two movement thresholds k and Nk. -/
def Good (C : ℝ) (r k : ℕ) (e : Arc α) : Prop :=
  (F.first C r e).card ≤ k ∧ (F.second C r e).card ≤ F.P.card * k

open scoped Classical in
/-- Allowed edges failing the required bound on unsuccessful moves. -/
def exceptional (C : ℝ) (r k : ℕ) :=
  (F.allowed C).filter fun e => ¬ F.Good C r k e

omit [DecidableEq α] in
/-- For positive k the union of the exceptional sets has size at most
moveConst(C)|A|N²/k. -/
theorem exceptional_le (hr : r ∈ F.P) (hs : F.Small C) (k : ℕ) :
    (F.exceptional C r k).card * k ≤ F.moveConst C * Fintype.card α * F.P.card ^ 2 := by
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
      apply (Nat.add_le_add (Nat.mul_le_mul_right _ (F.count_first hr hs))
        (F.count_second hr hs)).trans
      exact le_of_eq (by unfold moveConst; ring)

end Chowla.CentralLift.System
