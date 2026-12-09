/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Counting
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.Positivity

/-!
Lemma 3.1 (No heavy circle), part 3: rings and polar angles.

For a centre `o`, `ring A o ρ` is the set `A_ρ` of sites on `S(o, ρ)`, and `lam A o p ρ` is
the set `Λ(p, ρ)` of distances from `p` to the other sites of `A_ρ`. Polar angles about `o`
are measured from the direction of a point `p ≠ o`: `ang o p q = arg ((q - o) / (p - o))`,
so that `|p - q|² = σ² + ρ² - 2 σ ρ cos (ang o p q)`.

The set of differences of the angles of the sites of a ring has at most `4 (#D + 1)`
elements, since a chord length determines the cosine of the subtended angle.
-/

@[expose] public section

open Finset

namespace RareDistances.CircleAux

open scoped Real

/-! ### Rings -/

open scoped Classical in
/-- The sites on the circle `S(o, ρ)`. -/
noncomputable def ring (A : Finset ℂ) (o : ℂ) (ρ : ℝ) : Finset ℂ :=
  A.filter fun q => dist q o = ρ

open scoped Classical in
/-- `Λ(p, ρ)`: the distances from `p` to the sites of `S(o, ρ)` other than `p`. -/
noncomputable def lam (A : Finset ℂ) (o p : ℂ) (ρ : ℝ) : Finset ℝ :=
  ((ring A o ρ).erase p).image (dist p)

open scoped Classical in
theorem mem_ring {A : Finset ℂ} {o q : ℂ} {ρ : ℝ} :
    q ∈ ring A o ρ ↔ q ∈ A ∧ dist q o = ρ := mem_filter

open scoped Classical in
theorem ring_subset (A : Finset ℂ) (o : ℂ) (ρ : ℝ) : ring A o ρ ⊆ A := filter_subset _ _

open scoped Classical in
theorem mem_lam {A : Finset ℂ} {o p : ℂ} {ρ d : ℝ} :
    d ∈ lam A o p ρ ↔ ∃ q ∈ ring A o ρ, q ≠ p ∧ dist p q = d := by
  simp only [lam, mem_image, mem_erase]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, h3⟩
    exact ⟨q, h2, h1, h3⟩
  · rintro ⟨q, h2, h1, h3⟩
    exact ⟨q, ⟨h1, h2⟩, h3⟩

open scoped Classical in
theorem lam_subset_distSet {A : Finset ℂ} {o p : ℂ} (hp : p ∈ A) (ρ : ℝ) :
    lam A o p ρ ⊆ distSet A := by
  intro d hd
  obtain ⟨q, hq, hqp, rfl⟩ := mem_lam.1 hd
  exact mem_distSet.2 ⟨p, hp, q, (mem_ring.1 hq).1, hqp.symm, rfl⟩

open scoped Classical in
/-- A circle about `p ≠ o` meets `S(o, ρ)` at most twice. -/
theorem card_erase_le_two_mul_card_lam (A : Finset ℂ) {o p : ℂ} (hp : p ≠ o) (ρ : ℝ) :
    #((ring A o ρ).erase p) ≤ 2 * #(lam A o p ρ) := by
  refine card_le_mul_card_image _ 2 fun d _ => ?_
  by_contra hcon
  obtain ⟨z₁, h₁, z₂, h₂, z₃, h₃, h12, h13, h23⟩ := two_lt_card.1 (not_le.1 hcon)
  have e₁ := mem_filter.1 h₁
  have e₂ := mem_filter.1 h₂
  have e₃ := mem_filter.1 h₃
  have r₁ := (mem_ring.1 (mem_erase.1 e₁.1).2).2
  have r₂ := (mem_ring.1 (mem_erase.1 e₂.1).2).2
  have r₃ := (mem_ring.1 (mem_erase.1 e₃.1).2).2
  rcases eq_or_eq_or_eq_of_dist_eq hp
    (by rw [dist_comm z₁ p, dist_comm z₂ p, e₁.2, e₂.2])
    (by rw [dist_comm z₁ p, dist_comm z₃ p, e₁.2, e₃.2])
    (r₁.trans r₂.symm) (r₁.trans r₃.symm) with h | h | h
  · exact h12 h
  · exact h13 h
  · exact h23 h

/-! ### Angles -/

open scoped Classical in
/-- The law of cosines in terms of arguments. -/
theorem norm_sub_sq_arg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z - w‖ ^ 2 =
      ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * ‖z‖ * ‖w‖ * Real.cos (Complex.arg z - Complex.arg w) := by
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [Real.cos_sub, Complex.cos_arg hz, Complex.cos_arg hw, Complex.sin_arg, Complex.sin_arg]
  have e1 : 2 * ‖z‖ * ‖w‖ * (z.re / ‖z‖ * (w.re / ‖w‖) + z.im / ‖z‖ * (w.im / ‖w‖)) =
      2 * (z.re * w.re + z.im * w.im) := by
    field_simp
  rw [e1, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

open scoped Classical in
/-- The polar angle of `q` about `o`, measured from the direction of `p`. -/
noncomputable def ang (o p q : ℂ) : ℝ := Complex.arg ((q - o) / (p - o))

open scoped Classical in
theorem neg_pi_lt_ang (o p q : ℂ) : -π < ang o p q := Complex.neg_pi_lt_arg _

open scoped Classical in
theorem ang_le_pi (o p q : ℂ) : ang o p q ≤ π := Complex.arg_le_pi _

open scoped Classical in
theorem norm_quot {o p q : ℂ} : ‖(q - o) / (p - o)‖ = dist q o / dist p o := by
  rw [norm_div, Complex.dist_eq, Complex.dist_eq]

open scoped Classical in
/-- `|p - q|² = σ² + ρ² - 2 σ ρ cos x`, where `x` is the angle of `q` measured from `p`. -/
theorem dist_sq_eq_cos {o p q : ℂ} (hp : p ≠ o) (hq : q ≠ o) :
    dist p q ^ 2 =
      dist p o ^ 2 + dist q o ^ 2 - 2 * dist p o * dist q o * Real.cos (ang o p q) := by
  have hpo : p - o ≠ 0 := sub_ne_zero.2 hp
  have hqo : q - o ≠ 0 := sub_ne_zero.2 hq
  have hz : (q - o) / (p - o) ≠ 0 := div_ne_zero hqo hpo
  have key := norm_sub_sq_arg hz one_ne_zero
  rw [Complex.arg_one, sub_zero, norm_one] at key
  have e1 : (q - o) / (p - o) - 1 = (q - p) / (p - o) := by field_simp; ring
  rw [e1, norm_quot, norm_div, ← Complex.dist_eq, ← Complex.dist_eq, dist_comm q p] at key
  have hn : dist p o ≠ 0 := dist_ne_zero.2 hp
  unfold ang
  field_simp at key
  linarith

open scoped Classical in
/-- The cosine of the difference of the angles of two sites of a ring is determined by
their distance. -/
theorem cos_ang_sub {o p q₁ q₂ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hp : p ≠ o) (h1 : dist q₁ o = ρ)
    (h2 : dist q₂ o = ρ) :
    Real.cos (ang o p q₁ - ang o p q₂) = 1 - dist q₁ q₂ ^ 2 / (2 * ρ ^ 2) := by
  have hpo : p - o ≠ 0 := sub_ne_zero.2 hp
  have hq1 : q₁ - o ≠ 0 := by
    rw [← norm_ne_zero_iff, ← Complex.dist_eq, h1]; exact hρ.ne'
  have hq2 : q₂ - o ≠ 0 := by
    rw [← norm_ne_zero_iff, ← Complex.dist_eq, h2]; exact hρ.ne'
  have key := norm_sub_sq_arg (div_ne_zero hq1 hpo) (div_ne_zero hq2 hpo)
  have e1 : (q₁ - o) / (p - o) - (q₂ - o) / (p - o) = (q₁ - q₂) / (p - o) := by
    field_simp; ring
  rw [e1, norm_quot, norm_quot, norm_div, ← Complex.dist_eq, ← Complex.dist_eq, h1, h2] at key
  have hn : dist p o ≠ 0 := dist_ne_zero.2 hp
  have hρ' : ρ ≠ 0 := hρ.ne'
  unfold ang
  field_simp at key
  field_simp
  linarith

open scoped Classical in
/-- The angle determines the point of a ring. -/
theorem ang_injOn (A : Finset ℂ) {o p : ℂ} (hp : p ≠ o) (ρ : ℝ) :
    Set.InjOn (ang o p) (ring A o ρ) := by
  intro q₁ h₁ q₂ h₂ h
  have r₁ := (mem_ring.1 (mem_coe.1 h₁)).2
  have r₂ := (mem_ring.1 (mem_coe.1 h₂)).2
  have hpo : p - o ≠ 0 := sub_ne_zero.2 hp
  have e : (q₁ - o) / (p - o) = (q₂ - o) / (p - o) :=
    Complex.ext_norm_arg (by rw [norm_quot, norm_quot, r₁, r₂]) h
  have e2 : q₁ - o = q₂ - o := by
    have := congrArg (· * (p - o)) e
    simpa [div_mul_cancel₀ _ hpo] using this
  exact sub_left_injective e2

/-! ### Fibres of the cosine -/

open scoped Classical in
theorem card_le_of_cos {S W : Finset ℝ} (g : ℝ → ℝ) (hg : Function.Injective g)
    (hcos : ∀ θ, Real.cos (g θ) = Real.cos θ) (hS : ∀ θ ∈ S, g θ ∈ Set.Icc 0 π)
    (hW : ∀ θ ∈ S, Real.cos θ ∈ W) : #S ≤ #W :=
  card_le_card_of_injOn Real.cos hW fun a ha b hb h =>
    hg (Real.injOn_cos (hS a ha) (hS b hb) (by rw [hcos, hcos, h]))

open scoped Classical in
/-- The cosine is at most four-to-one on `(-2π, 2π)`. -/
theorem card_le_four_mul_of_cos {S W : Finset ℝ} (hS : ∀ θ ∈ S, -(2 * π) < θ ∧ θ < 2 * π)
    (hW : ∀ θ ∈ S, Real.cos θ ∈ W) : #S ≤ 4 * #W := by
  have hπ := Real.pi_pos
  have h1 : #((S.filter fun θ => θ < 0).filter fun θ => θ < -π) ≤ #W := by
    refine card_le_of_cos (fun θ => θ + 2 * π) (add_left_injective _) Real.cos_add_two_pi
      (fun θ hθ => ?_) fun θ hθ => hW θ (mem_filter.1 (mem_filter.1 hθ).1).1
    have a := (mem_filter.1 hθ).2
    have b := hS θ (mem_filter.1 (mem_filter.1 hθ).1).1
    exact ⟨by linarith [b.1], by linarith⟩
  have h2 : #((S.filter fun θ => θ < 0).filter fun θ => ¬ θ < -π) ≤ #W := by
    refine card_le_of_cos (fun θ => -θ) neg_injective Real.cos_neg
      (fun θ hθ => ?_) fun θ hθ => hW θ (mem_filter.1 (mem_filter.1 hθ).1).1
    have a := (mem_filter.1 hθ).2
    have b := (mem_filter.1 (mem_filter.1 hθ).1).2
    exact ⟨by linarith, by linarith [not_lt.1 a]⟩
  have h3 : #((S.filter fun θ => ¬ θ < 0).filter fun θ => θ ≤ π) ≤ #W := by
    refine card_le_of_cos (fun θ => θ) (fun _ _ h => h) (fun _ => rfl)
      (fun θ hθ => ?_) fun θ hθ => hW θ (mem_filter.1 (mem_filter.1 hθ).1).1
    have a := (mem_filter.1 hθ).2
    have b := (mem_filter.1 (mem_filter.1 hθ).1).2
    exact ⟨not_lt.1 b, a⟩
  have h4 : #((S.filter fun θ => ¬ θ < 0).filter fun θ => ¬ θ ≤ π) ≤ #W := by
    refine card_le_of_cos (fun θ => 2 * π - θ) (sub_right_injective) Real.cos_two_pi_sub
      (fun θ hθ => ?_) fun θ hθ => hW θ (mem_filter.1 (mem_filter.1 hθ).1).1
    have a := (mem_filter.1 hθ).2
    have b := hS θ (mem_filter.1 (mem_filter.1 hθ).1).1
    exact ⟨by linarith [b.2], by linarith [not_le.1 a]⟩
  have e1 := card_filter_add_card_filter_not (s := S) (fun θ => θ < 0)
  have e2 := card_filter_add_card_filter_not (s := S.filter fun θ => θ < 0) (fun θ => θ < -π)
  have e3 := card_filter_add_card_filter_not (s := S.filter fun θ => ¬ θ < 0) (fun θ => θ ≤ π)
  omega

/-! ### Angle sets -/

open scoped Classical in
/-- The set of angles of the sites of the ring, measured from `p`. -/
noncomputable def angSet (A : Finset ℂ) (o p : ℂ) (ρ : ℝ) : Finset ℝ :=
  (ring A o ρ).image (ang o p)

open scoped Classical in
/-- The set of differences of the elements of `X`. -/
noncomputable def diffSet (X : Finset ℝ) : Finset ℝ :=
  (X ×ˢ X).image fun a => a.1 - a.2

open scoped Classical in
/-- The set of negatives of the elements of `X`. -/
noncomputable def negSet (X : Finset ℝ) : Finset ℝ := X.image Neg.neg

open scoped Classical in
theorem card_negSet (X : Finset ℝ) : #(negSet X) = #X :=
  card_image_of_injective _ neg_injective

open scoped Classical in
theorem card_angSet (A : Finset ℂ) {o p : ℂ} (hp : p ≠ o) (ρ : ℝ) :
    #(angSet A o p ρ) = #(ring A o ρ) :=
  card_image_of_injOn (ang_injOn A hp ρ)

open scoped Classical in
theorem sub_mem_diffSet {X : Finset ℝ} {a b : ℝ} (ha : a ∈ X) (hb : b ∈ X) :
    a - b ∈ diffSet X :=
  mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩

open scoped Classical in
/-- `#(Θ_ρ - Θ_ρ) ≤ 4 #D + 4`. -/
theorem card_diffSet_angSet_le (A : Finset ℂ) {o p : ℂ} (hp : p ≠ o) {ρ : ℝ} (hρ : 0 < ρ) :
    #(diffSet (angSet A o p ρ)) ≤ 4 * (#(distSet A) + 1) := by
  have hπ := Real.pi_pos
  set W : Finset ℝ := insert 1 ((distSet A).image fun d => 1 - d ^ 2 / (2 * ρ ^ 2)) with hW
  have cW : #W ≤ #(distSet A) + 1 := (card_insert_le _ _).trans (by
    have := card_image_le (s := distSet A) (f := fun d => 1 - d ^ 2 / (2 * ρ ^ 2))
    omega)
  refine (card_le_four_mul_of_cos (W := W) ?_ ?_).trans (by omega)
  · intro θ hθ
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hθ
    obtain ⟨h1, h2⟩ := mem_product.1 ha
    obtain ⟨q₁, -, e₁⟩ := mem_image.1 h1
    obtain ⟨q₂, -, e₂⟩ := mem_image.1 h2
    have a1 := neg_pi_lt_ang o p q₁
    have a2 := ang_le_pi o p q₁
    have a3 := neg_pi_lt_ang o p q₂
    have a4 := ang_le_pi o p q₂
    rw [← e₁, ← e₂]
    constructor <;> linarith
  · intro θ hθ
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hθ
    obtain ⟨h1, h2⟩ := mem_product.1 ha
    obtain ⟨q₁, hq₁, e₁⟩ := mem_image.1 h1
    obtain ⟨q₂, hq₂, e₂⟩ := mem_image.1 h2
    rw [← e₁, ← e₂]
    by_cases hq : q₁ = q₂
    · rw [hq, sub_self, Real.cos_zero]
      exact mem_insert_self _ _
    · rw [cos_ang_sub hρ hp (mem_ring.1 hq₁).2 (mem_ring.1 hq₂).2]
      exact mem_insert_of_mem (mem_image.2 ⟨dist q₁ q₂,
        mem_distSet.2 ⟨q₁, (mem_ring.1 hq₁).1, q₂, (mem_ring.1 hq₂).1, hq, rfl⟩, rfl⟩)

end RareDistances.CircleAux
