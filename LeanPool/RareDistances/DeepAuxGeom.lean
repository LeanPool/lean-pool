/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Layers
public import LeanPool.RareDistances.DeepAuxComb
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
Lemma 4.4 (Deep vertices), auxiliary file 2: the `K_{3,5}` configuration at a deep vertex.

Let `p` be a vertex of the core for the top-`j` length `d`, outside `B_2`, with at least
`37` neighbours in the core. By Carathéodory's theorem `p` is a convex combination of at
most three points of `A \ B_1`, and each of these of at most three points of `A`; so there
are nine pairs `(w₂, w₁)` such that every neighbour `q` of `p` has
`d = |p - q| < |w₂ - q| < |w₁ - q|` for one of them, and five neighbours share a pair.
In the configuration `(p, w₂, w₁; q₀, …, q₄)` the three `p`'s are distinct, no three of
the `q`'s are collinear (they are distinct points of a circle about `p`), and the fifteen
distances `|p i - q k|` are top-`j` lengths.
-/

@[expose] public section

open Finset

namespace RareDistances.DeepAux

/-! ### Carathéodory's theorem in the plane -/

open scoped Classical in
/-- **Carathéodory** in the plane: a point of a convex hull is in the convex hull of at
most three of the points. -/
theorem exists_card_le_three {s : Set ℂ} {x : ℂ} (hx : x ∈ convexHull ℝ s) :
    ∃ T : Finset ℂ, (↑T : Set ℂ) ⊆ s ∧ #T ≤ 3 ∧ x ∈ convexHull ℝ (↑T : Set ℂ) := by
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨T, hTs, hai, hxT⟩ := hx
  refine ⟨T, hTs, ?_, hxT⟩
  have h1 := hai.card_le_finrank_succ
  have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → ℂ))) ≤ 2 := by
    rw [← Complex.finrank_real_complex]
    exact Submodule.finrank_le _
  rw [Fintype.card_coe] at h1
  omega

open scoped Classical in
/-- If `z ∈ S` is not a vertex of the convex hull of `S`, there are at most three points
of `S` such that, from any point `q`, one of them is farther than `z`. -/
theorem exists_three_farther {S : Finset ℂ} {z : ℂ} (hz : z ∈ S) (hzv : z ∉ hullVertices S) :
    ∃ T : Finset ℂ, T ⊆ S ∧ #T ≤ 3 ∧ ∀ q : ℂ, ∃ t ∈ T, dist z q < dist t q := by
  have hzc : z ∈ convexHull ℝ (↑(S.erase z) : Set ℂ) := by
    by_contra h
    exact hzv (mem_filter.2 ⟨hz, h⟩)
  obtain ⟨T, hTs, hT3, hzT⟩ := exists_card_le_three hzc
  have hTS : T ⊆ S.erase z := coe_subset.1 hTs
  refine ⟨T, hTS.trans (erase_subset _ _), hT3, fun q => ?_⟩
  have hzT' : z ∉ (↑T : Set ℂ) := fun h => (mem_erase.1 (hTS (mem_coe.1 h))).1 rfl
  obtain ⟨t, ht, hlt⟩ := exists_dist_lt_of_mem_convexHull hzT hzT' q
  exact ⟨t, mem_coe.1 ht, hlt⟩

open scoped Classical in
/-- For `p ∈ A \ B_2` there are at most nine pairs `(w₂, w₁)` of points of `A` such that
every `q` has `|p - q| < |w₂ - q| < |w₁ - q|` for one of them. -/
theorem exists_nine {A : Finset ℂ} {p : ℂ} (hp : p ∈ rest A 2) :
    ∃ U : Finset (ℂ × ℂ), #U ≤ 9 ∧ (∀ u ∈ U, u.1 ∈ A ∧ u.2 ∈ A) ∧
      ∀ q : ℂ, ∃ u ∈ U, dist p q < dist u.1 q ∧ dist u.1 q < dist u.2 q := by
  have hp' := mem_sdiff.1 (show p ∈ rest A 1 \ hullVertices (rest A 1) from hp)
  obtain ⟨T₂, hT₂, hc₂, hfar₂⟩ := exists_three_farther hp'.1 hp'.2
  have hstep : ∀ t ∈ rest A 1, ∃ T : Finset ℂ, T ⊆ A ∧ #T ≤ 3 ∧
      ∀ q : ℂ, ∃ t' ∈ T, dist t q < dist t' q := by
    intro t ht
    have ht' := mem_sdiff.1 (show t ∈ A \ hullVertices A from ht)
    exact exists_three_farther ht'.1 ht'.2
  choose! T₁ hT₁A hT₁c hT₁far using hstep
  refine ⟨T₂.biUnion fun t => (T₁ t).image fun t' => (t, t'), ?_, ?_, ?_⟩
  · have h1 : #(T₂.biUnion fun t => (T₁ t).image fun t' => (t, t')) ≤ #T₂ * 3 :=
      card_biUnion_le_card_mul _ _ _ fun t ht => card_image_le.trans (hT₁c t (hT₂ ht))
    omega
  · intro u hu
    obtain ⟨t, ht, hu⟩ := mem_biUnion.1 hu
    obtain ⟨t', ht', rfl⟩ := mem_image.1 hu
    exact ⟨rest_subset A 1 (hT₂ ht), hT₁A t (hT₂ ht) ht'⟩
  · intro q
    obtain ⟨t, ht, h1⟩ := hfar₂ q
    obtain ⟨t', ht', h2⟩ := hT₁far t (hT₂ ht) q
    exact ⟨(t, t'), mem_biUnion.2 ⟨t, ht, mem_image.2 ⟨t', ht', rfl⟩⟩, h1, h2⟩

open scoped Classical in
theorem injective_vec3 {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective ![x, y, z] := by
  intro i i' h
  fin_cases i <;> fin_cases i' <;> simp_all

open scoped Classical in
/-- A finset with at least `n` elements contains `n` distinct elements. -/
theorem exists_injective_fin {α : Type*} {s : Finset α} {n : ℕ} (h : n ≤ #s) :
    ∃ q : Fin n → α, Function.Injective q ∧ ∀ k, q k ∈ s := by
  obtain ⟨t, hts, htn⟩ := exists_subset_card_eq h
  have e : ↥t ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, htn])
  exact ⟨fun k => (e.symm k : α), Subtype.val_injective.comp e.symm.injective,
    fun k => hts (e.symm k).property⟩

open scoped Classical in
/-- A deep vertex `p` of high degree has five neighbours `q 0, …, q 4` in the core and
two further sites `w₂`, `w₁` with `d = |p - q k| < |w₂ - q k| < |w₁ - q k|`. -/
theorem exists_five {A : Finset ℂ} {d : ℝ} {p : ℂ} (hp : p ∈ core A d)
    (hp2 : p ∉ outer A 2) (hdeg : 36 < coreDeg A d p) :
    ∃ w₂ ∈ A, ∃ w₁ ∈ A, ∃ q : Fin 5 → ℂ, Function.Injective q ∧
      ∀ k, q k ∈ core A d ∧ dist p (q k) = d ∧ d < dist w₂ (q k) ∧
        dist w₂ (q k) < dist w₁ (q k) := by
  have hpA : p ∈ A := core_subset A d hp
  have hpr : p ∈ rest A 2 := by
    by_contra h
    exact hp2 (mem_outer.2 ⟨hpA, h⟩)
  obtain ⟨U, hU9, hUA, hUfar⟩ := exists_nine hpr
  choose f hfU hf using hUfar
  set N := (core A d).filter fun w => dist p w = d with hN
  have hNcard : 36 < #N := hdeg
  have hex : ∃ u ∈ U, 4 < #(N.filter fun q => f q = u) := by
    by_contra hno
    push Not at hno
    have := card_le_mul_card_image_of_maps_to (s := N) (t := U) (f := f)
      (fun q _ => hfU q) 4 hno
    omega
  obtain ⟨u, hu, h5⟩ := hex
  obtain ⟨q, hqinj, hqmem⟩ := exists_injective_fin (n := 5) (Nat.succ_le_of_lt h5)
  refine ⟨u.1, (hUA u hu).1, u.2, (hUA u hu).2, q, hqinj, fun k => ?_⟩
  obtain ⟨hqN, hfq⟩ := mem_filter.1 (hqmem k)
  obtain ⟨hqc, hqd⟩ := mem_filter.1 hqN
  have := hf (q k)
  rw [hfq, hqd] at this
  exact ⟨hqc, hqd, this⟩

/-! ### Three points of a circle are not collinear -/

open scoped Classical in
/-- In coordinates relative to `q₀`: if `q₀`, `q₀ + a`, `q₀ + b` are at the same distance
from `q₀ - u`, and `a ≠ 0` and `b` are parallel, then `b = 0` or `b = a`. -/
private theorem collinear_circle {u1 u2 a1 a2 b1 b2 : ℝ}
    (E1 : 2 * (u1 * a1 + u2 * a2) + (a1 ^ 2 + a2 ^ 2) = 0)
    (E2 : 2 * (u1 * b1 + u2 * b2) + (b1 ^ 2 + b2 ^ 2) = 0)
    (C : a1 * b2 - a2 * b1 = 0) (ha : a1 ^ 2 + a2 ^ 2 ≠ 0) :
    (b1 = 0 ∧ b2 = 0) ∨ (b1 = a1 ∧ b2 = a2) := by
  have hb1 : (a1 ^ 2 + a2 ^ 2) * b1 = (a1 * b1 + a2 * b2) * a1 := by
    linear_combination (-a2) * C
  have hb2 : (a1 ^ 2 + a2 ^ 2) * b2 = (a1 * b1 + a2 * b2) * a2 := by
    linear_combination a1 * C
  have key : (a1 ^ 2 + a2 ^ 2) *
      ((a1 * b1 + a2 * b2) * ((a1 * b1 + a2 * b2) - (a1 ^ 2 + a2 ^ 2))) = 0 := by
    linear_combination (a1 ^ 2 + a2 ^ 2) ^ 2 * E2 -
      (a1 ^ 2 + a2 ^ 2) * (a1 * b1 + a2 * b2) * E1 -
      (2 * (a1 ^ 2 + a2 ^ 2) * u1 + 2 * (a1 * b1 + a2 * b2) * a1 +
        ((a1 ^ 2 + a2 ^ 2) * b1 - (a1 * b1 + a2 * b2) * a1)) * hb1 -
      (2 * (a1 ^ 2 + a2 ^ 2) * u2 + 2 * (a1 * b1 + a2 * b2) * a2 +
        ((a1 ^ 2 + a2 ^ 2) * b2 - (a1 * b1 + a2 * b2) * a2)) * hb2
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left ha) with hs | hs
  · left
    rw [hs, zero_mul] at hb1 hb2
    exact ⟨(mul_eq_zero.1 hb1).resolve_left ha, (mul_eq_zero.1 hb2).resolve_left ha⟩
  · right
    rw [sub_eq_zero.1 hs] at hb1 hb2
    exact ⟨mul_left_cancel₀ ha hb1, mul_left_cancel₀ ha hb2⟩

open scoped Classical in
/-- Three distinct points at the same distance from `p` are not collinear: a line meets a
circle in at most two points. -/
theorem cross_ne_zero_of_dist_eq {p q0 q1 q2 : ℂ} {d : ℝ} (h0 : dist p q0 = d)
    (h1 : dist p q1 = d) (h2 : dist p q2 = d) (h01 : q0 ≠ q1) (h02 : q0 ≠ q2)
    (h12 : q1 ≠ q2) : cross (q1 - q0) (q2 - q0) ≠ 0 := by
  intro hc
  have e0 := congrArg (· ^ 2) h0
  have e1 := congrArg (· ^ 2) h1
  have e2 := congrArg (· ^ 2) h2
  simp only [dist_sq_eq] at e0 e1 e2
  unfold cross at hc
  simp only [Complex.sub_re, Complex.sub_im] at hc
  have E1 : 2 * ((q0.re - p.re) * (q1.re - q0.re) + (q0.im - p.im) * (q1.im - q0.im)) +
      ((q1.re - q0.re) ^ 2 + (q1.im - q0.im) ^ 2) = 0 := by linear_combination e1 - e0
  have E2 : 2 * ((q0.re - p.re) * (q2.re - q0.re) + (q0.im - p.im) * (q2.im - q0.im)) +
      ((q2.re - q0.re) ^ 2 + (q2.im - q0.im) ^ 2) = 0 := by linear_combination e2 - e0
  have ha : (q1.re - q0.re) ^ 2 + (q1.im - q0.im) ^ 2 ≠ 0 := by
    intro h
    obtain ⟨hre, him⟩ := sq_add_sq_eq_zero.mp h
    exact h01 (Complex.ext (sub_eq_zero.mp hre).symm (sub_eq_zero.mp him).symm)
  rcases collinear_circle E1 E2 hc ha with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · exact h02 (Complex.ext (by linarith) (by linarith))
  · exact h12 (Complex.ext (by linarith) (by linarith))

/-! ### Top lengths -/

open scoped Classical in
/-- A distance between sites that is at least a top-`j` length is a top-`j` length. -/
theorem mem_topSet_of_le {A : Finset ℂ} {j : ℕ} {d : ℝ} (hd : d ∈ topSet A j) {u w : ℂ}
    (hu : u ∈ A) (hw : w ∈ A) (h : d ≤ dist u w) : dist u w ∈ topSet A j := by
  have hd' := mem_topSet.1 hd
  have hd0 := pos_of_mem_distSet hd'.1
  have hne : u ≠ w := fun e => by
    rw [e, dist_self] at h
    linarith
  have hmem : dist u w ∈ distSet A := mem_distSet.2 ⟨u, hu, w, hw, hne, rfl⟩
  refine mem_topSet.2 ⟨hmem, ?_⟩
  rcases h.eq_or_lt with e | e
  · rw [← e]
    exact hd'.2
  · exact (rank_lt_rank hmem e).trans hd'.2

open scoped Classical in
/-- A distance between sites that is not a top-`j` length is smaller than every top-`j`
length (this includes the case of equal sites). -/
theorem dist_lt_of_notMem_topSet {A : Finset ℂ} {j : ℕ} {d : ℝ} (hd : d ∈ topSet A j)
    {u w : ℂ} (hu : u ∈ A) (hw : w ∈ A) (h : dist u w ∉ topSet A j) : dist u w < d := by
  by_contra hle
  exact h (mem_topSet_of_le hd hu hw (not_lt.1 hle))

/-! ### The configuration at a deep vertex -/

open scoped Classical in
/-- At a deep vertex `p` of high degree, some representative `G ∈ R` of the `K_{3,5}`
configurations with distances among the top-`j` lengths (three distinct `p`'s, five `q`'s,
no three collinear, up to direct isometries) has a congruent copy with `G.1 0` at `p` and
`G.2 0`, `G.2 1` at two distinct neighbours of `p` in the core. -/
theorem exists_copy {A : Finset ℂ} {j : ℕ} {d : ℝ} (hd : d ∈ topSet A j)
    {R : Finset ((Fin 3 → ℂ) × (Fin 5 → ℂ))}
    (hR : ∀ (P : Fin 3 → ℂ) (q : Fin 5 → ℂ), Function.Injective P →
      (∀ i₁ i₂ i₃ : Fin 5, i₁ < i₂ → i₂ < i₃ → cross (q i₂ - q i₁) (q i₃ - q i₁) ≠ 0) →
      (∀ i k, dist (P i) (q k) ∈ topSet A j) →
      ∃ G ∈ R, ∃ a b : ℂ, ‖a‖ = 1 ∧ (∀ i, P i = a * G.1 i + b) ∧
        (∀ k, q k = a * G.2 k + b))
    {p : ℂ} (hp : p ∈ core A d) (hp2 : p ∉ outer A 2) (hdeg : 36 < coreDeg A d p) :
    ∃ G ∈ R, ∃ a b : ℂ, ‖a‖ = 1 ∧ G.2 0 ≠ G.2 1 ∧ p = a * G.1 0 + b ∧
      a * G.2 0 + b ∈ core A d ∧ dist p (a * G.2 0 + b) = d ∧
      a * G.2 1 + b ∈ core A d ∧ dist p (a * G.2 1 + b) = d := by
  obtain ⟨w₂, hw₂, w₁, hw₁, q, hqinj, hq⟩ := exists_five hp hp2 hdeg
  have hpA : p ∈ A := core_subset A d hp
  have h01 : p ≠ w₂ := fun e => by
    have := (hq 0).2.2.1
    rw [← e, (hq 0).2.1] at this
    exact lt_irrefl _ this
  have h02 : p ≠ w₁ := fun e => by
    have := (hq 0).2.2.1.trans (hq 0).2.2.2
    rw [← e, (hq 0).2.1] at this
    exact lt_irrefl _ this
  have h12 : w₂ ≠ w₁ := fun e => by
    have := (hq 0).2.2.2
    rw [e] at this
    exact lt_irrefl _ this
  have hPA : ∀ i, ![p, w₂, w₁] i ∈ A := by
    intro i
    fin_cases i
    · exact hpA
    · exact hw₂
    · exact hw₁
  have hPQ : ∀ i k, d ≤ dist (![p, w₂, w₁] i) (q k) := by
    intro i k
    obtain ⟨-, e1, e2, e3⟩ := hq k
    fin_cases i
    · exact e1.ge
    · exact e2.le
    · exact (e2.trans e3).le
  have hnc : ∀ i₁ i₂ i₃ : Fin 5, i₁ < i₂ → i₂ < i₃ →
      cross (q i₂ - q i₁) (q i₃ - q i₁) ≠ 0 := fun i₁ i₂ i₃ h12 h23 =>
    cross_ne_zero_of_dist_eq (hq i₁).2.1 (hq i₂).2.1 (hq i₃).2.1 (hqinj.ne h12.ne)
      (hqinj.ne (h12.trans h23).ne) (hqinj.ne h23.ne)
  have hdist : ∀ i k, dist (![p, w₂, w₁] i) (q k) ∈ topSet A j := fun i k =>
    mem_topSet_of_le hd (hPA i) (core_subset A d (hq k).1) (hPQ i k)
  obtain ⟨G, hG, a, b, ha, hGp, hGq⟩ :=
    hR ![p, w₂, w₁] q (injective_vec3 h01 h02 h12) hnc hdist
  refine ⟨G, hG, a, b, ha, ?_, hGp 0, ?_, ?_, ?_, ?_⟩
  · intro e
    have hq01 : q 0 = q 1 := by rw [hGq 0, hGq 1, e]
    exact absurd (hqinj hq01) (by decide)
  · rw [← hGq 0]; exact (hq 0).1
  · rw [← hGq 0]; exact (hq 0).2.1
  · rw [← hGq 1]; exact (hq 1).1
  · rw [← hGq 1]; exact (hq 1).2.1

end RareDistances.DeepAux
