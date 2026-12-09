/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Core
public import LeanPool.RareDistances.Plane

/-!
Lemma 4.1(b), first part: for a top-`j` length `d`, the 2-core of the distance-`d` graph
has maximum degree less than `8 j`.

Let `v` be a vertex of the core and `W` its set of neighbours, on the circle
`Γ = S(v, d)`. Each `z ∈ W` has another neighbour `w_z ≠ v` in the core. The points of `W`
farther than `d` from `w_z` lie on the at most `j - 1` circles about `w_z` whose radius is
a larger distance, so there are at most `2 (j - 1)` of them. Every other `u ∈ W`, `u ≠ z`,
lies strictly on one side of the line `v z`, the side of `w_z`. Split `W` according to
that side; within one class, for any two points `z ≠ u` one of them is exceptional for the
other, and counting pairs gives at most `4 (j - 1) + 1` points in each class.
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical in
/-- If each `z ∈ P` has a set `Ex z` of at most `m` exceptions, and of any two points of
`P` one is an exception for the other, then `#P ≤ 2 m + 1`. -/
theorem card_le_of_tournament {β : Type*} (P : Finset β) (Ex : β → Finset β) (m : ℕ)
    (hEx : ∀ z ∈ P, #(Ex z) ≤ m)
    (h : ∀ z ∈ P, ∀ u ∈ P, z ≠ u → u ∈ Ex z ∨ z ∈ Ex u) : #P ≤ 2 * m + 1 := by
  set Bad := P.offDiag.filter fun e => e.2 ∈ Ex e.1 with hBad
  have h1 : P.offDiag ⊆ Bad ∪ Bad.image Prod.swap := by
    intro e he
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.1 he
    rcases h e.1 h1 e.2 h2 hne with hb | hb
    · exact mem_union_left _ (mem_filter.2 ⟨he, hb⟩)
    · exact mem_union_right _ (mem_image.2
        ⟨e.swap, mem_filter.2 ⟨mem_offDiag.2 ⟨h2, h1, hne.symm⟩, hb⟩, Prod.swap_swap e⟩)
  have h2 : #Bad ≤ #P * m := by
    have hmaps : (Bad : Set (β × β)).MapsTo Prod.fst P :=
      fun e he => (mem_offDiag.1 (mem_filter.1 (mem_coe.1 he)).1).1
    rw [card_eq_sum_card_fiberwise hmaps]
    calc ∑ z ∈ P, #(Bad.filter fun e => e.1 = z) ≤ ∑ _z ∈ P, m := sum_le_sum fun z hz => by
          refine (card_le_card_of_injOn Prod.snd ?_ ?_).trans (hEx z hz)
          · intro e he
            have he' := mem_filter.1 (mem_coe.1 he)
            have hmem := (mem_filter.1 he'.1).2
            rw [he'.2] at hmem
            exact mem_coe.2 hmem
          · intro e he e' he' hsnd
            exact Prod.ext ((mem_filter.1 (mem_coe.1 he)).2.trans
              (mem_filter.1 (mem_coe.1 he')).2.symm) hsnd
      _ = #P * m := by simp
  have h3 : #P * #P - #P ≤ 2 * (#P * m) := by
    rw [← offDiag_card]
    have h4 := (card_le_card h1).trans (card_union_le _ _)
    have h5 : #(Bad.image Prod.swap) ≤ #Bad := card_image_le
    omega
  by_contra hcon
  rw [not_le] at hcon
  have h4 : #P * (2 * m + 2) ≤ #P * #P := Nat.mul_le_mul_left _ (by omega)
  have h5 : #P * (2 * m + 2) = 2 * (#P * m) + 2 * #P := by ring
  omega

open scoped Classical in
/-- The side of the line `0 z` on which `u` lies is that of `w`, when `|z| = |u|`,
`|w - z| = |z|`, `|u - w| ≤ |z|`, `w ≠ 0` and `u ≠ z`. In coordinates. -/
private theorem cross_mul_cross_pos {z1 z2 u1 u2 w1 w2 D : ℝ} (hZ : z1 ^ 2 + z2 ^ 2 = D)
    (hU : u1 ^ 2 + u2 ^ 2 = D) (hW : (w1 - z1) ^ 2 + (w2 - z2) ^ 2 = D)
    (hUW : (u1 - w1) ^ 2 + (u2 - w2) ^ 2 ≤ D) (hW0 : 0 < w1 ^ 2 + w2 ^ 2)
    (hUZ : 0 < (u1 - z1) ^ 2 + (u2 - z2) ^ 2) :
    0 < (z1 * u2 - z2 * u1) * (z1 * w2 - z2 * w1) := by
  have hD0 : 0 ≤ D := by rw [← hZ]; positivity
  have hZW : z1 * w1 + z2 * w2 = (w1 ^ 2 + w2 ^ 2) / 2 := by linarith
  have hUWl : (w1 ^ 2 + w2 ^ 2) / 2 ≤ u1 * w1 + u2 * w2 := by linarith
  have hUZ' : 0 < D - (u1 * z1 + u2 * z2) := by linarith
  have hid : (z1 * u2 - z2 * u1) * (z1 * w2 - z2 * w1) =
      (z1 ^ 2 + z2 ^ 2) * (u1 * w1 + u2 * w2) - (u1 * z1 + u2 * z2) * (z1 * w1 + z2 * w2) := by
    ring
  rw [hid, hZ, hZW]
  have e1 := mul_le_mul_of_nonneg_left hUWl hD0
  have e2 := mul_pos hW0 hUZ'
  linarith

open scoped Classical in
theorem cross_sub_mul_pos {v z u w : ℂ} {d : ℝ} (hz : dist v z = d) (hu : dist v u = d)
    (hzw : dist z w = d) (hwv : w ≠ v) (huz : u ≠ z) (huw : dist u w ≤ d) :
    0 < cross (z - v) (u - v) * cross (z - v) (w - v) := by
  have h1 : (z.re - v.re) ^ 2 + (z.im - v.im) ^ 2 = d ^ 2 := by
    rw [← dist_sq_eq, dist_comm, hz]
  have h2 : (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 = d ^ 2 := by
    rw [← dist_sq_eq, dist_comm, hu]
  have h3 : (w.re - v.re - (z.re - v.re)) ^ 2 + (w.im - v.im - (z.im - v.im)) ^ 2 = d ^ 2 := by
    have e := dist_sq_eq w z
    rw [dist_comm, hzw] at e
    rw [e]
    ring
  have h4 : (u.re - v.re - (w.re - v.re)) ^ 2 + (u.im - v.im - (w.im - v.im)) ^ 2 ≤ d ^ 2 := by
    have e := dist_sq_eq u w
    have e' : dist u w ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ dist_nonneg huw 2
    rw [e] at e'
    linarith
  have h5 : 0 < (w.re - v.re) ^ 2 + (w.im - v.im) ^ 2 := by
    rw [← dist_sq_eq]
    exact pow_pos (dist_pos.2 hwv) 2
  have h6 : 0 < (u.re - v.re - (z.re - v.re)) ^ 2 + (u.im - v.im - (z.im - v.im)) ^ 2 := by
    have e := pow_pos (dist_pos.2 huz) 2
    rw [dist_sq_eq] at e
    linarith
  have key := cross_mul_cross_pos h1 h2 h3 h4 h5 h6
  unfold cross
  simp only [Complex.sub_re, Complex.sub_im]
  exact key

open scoped Classical in
private theorem pos_of_mul_pos' {x y : ℝ} (h : 0 < x * y) (hy : 0 < y) : 0 < x := by
  by_contra hx
  rw [not_lt] at hx
  linarith [mul_nonneg (neg_nonneg.2 hx) hy.le]

open scoped Classical in
private theorem neg_of_mul_pos' {x y : ℝ} (h : 0 < x * y) (hy : ¬ 0 < y) : x < 0 := by
  by_contra hx
  rw [not_lt] at hx
  linarith [mul_nonneg hx (neg_nonneg.2 (not_lt.1 hy))]

open scoped Classical in
/-- **Lemma 4.1(b), first part.** For a top-`j` length `d`, the 2-core of the
distance-`d` graph has maximum degree less than `8 j` (in fact at most `8 j - 6`). -/
theorem coreDeg_lt (A : Finset ℂ) {j : ℕ} {d : ℝ} (hd : d ∈ topSet A j) {v : ℂ}
    (_hv : v ∈ core A d) : coreDeg A d v < 8 * j := by
  have hdA : d ∈ distSet A := topSet_subset A j hd
  have hd0 : 0 < d := pos_of_mem_distSet hdA
  have hrank : rank A d < j := (mem_topSet.1 hd).2
  have hdeg : coreDeg A d v = #((core A d).filter fun w => dist v w = d) := rfl
  rw [hdeg]
  set W := (core A d).filter (fun w => dist v w = d) with hW
  -- each neighbour `z` of `v` has another neighbour `w_z ≠ v` in the core
  have hw : ∀ z ∈ W, ∃ w, w ∈ core A d ∧ dist z w = d ∧ w ≠ v := by
    intro z hz
    have hzC : z ∈ core A d := (mem_filter.1 hz).1
    have h2 : 1 < #((core A d).filter fun w => dist z w = d) :=
      Nat.lt_of_lt_of_le one_lt_two (two_le_coreDeg hzC)
    obtain ⟨w, hw, hne⟩ := exists_mem_ne h2 v
    exact ⟨w, (mem_filter.1 hw).1, (mem_filter.1 hw).2, hne⟩
  choose! wf hwf using hw
  -- the exceptional neighbours of `v`: those farther than `d` from `w_z`
  set Ex : ℂ → Finset ℂ := fun z => W.filter fun u => d < dist u (wf z) with hEx
  have hExcard : ∀ z ∈ W, #(Ex z) ≤ 2 * (j - 1) := by
    intro z hz
    obtain ⟨hwC, hzw, hwv⟩ := hwf z hz
    have hwA : wf z ∈ A := core_subset A d hwC
    have himg : (Ex z).image (fun u => dist u (wf z)) ⊆ (distSet A).filter fun δ => d < δ := by
      intro δ hδ
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hδ
      have hu' := mem_filter.1 hu
      have huA : u ∈ A := core_subset A d (mem_filter.1 hu'.1).1
      refine mem_filter.2 ⟨mem_distSet.2 ⟨u, huA, wf z, hwA, ?_, rfl⟩, hu'.2⟩
      intro huw
      have hlt := hu'.2
      rw [huw, dist_self] at hlt
      linarith
    have hfib : ∀ δ ∈ (Ex z).image (fun u => dist u (wf z)),
        #((Ex z).filter fun u => dist u (wf z) = δ) ≤ 2 := by
      intro δ _
      by_contra hcon
      obtain ⟨u₁, h₁, u₂, h₂, u₃, h₃, h12, h13, h23⟩ := two_lt_card.1 (not_le.1 hcon)
      have g : ∀ u, u ∈ (Ex z).filter (fun u => dist u (wf z) = δ) →
          dist u v = d ∧ dist u (wf z) = δ := by
        intro u hu
        have hu1 := mem_filter.1 hu
        have hu2 := mem_filter.1 hu1.1
        have hu3 := mem_filter.1 hu2.1
        exact ⟨by rw [dist_comm]; exact hu3.2, hu1.2⟩
      obtain ⟨a1, b1⟩ := g u₁ h₁
      obtain ⟨a2, b2⟩ := g u₂ h₂
      obtain ⟨a3, b3⟩ := g u₃ h₃
      rcases eq_or_eq_or_eq_of_dist_eq (a := v) (b := wf z) hwv.symm (a1.trans a2.symm)
        (a1.trans a3.symm) (b1.trans b2.symm) (b1.trans b3.symm) with h | h | h
      · exact h12 h
      · exact h13 h
      · exact h23 h
    have h1 := card_le_mul_card_image (Ex z) 2 hfib
    have h2 := card_le_card himg
    have h3 : #((distSet A).filter fun δ => d < δ) = rank A d := rfl
    omega
  -- a non-exceptional neighbour lies on the side of `w_z`
  have hgeo : ∀ z ∈ W, ∀ u ∈ W, u ≠ z → u ∉ Ex z →
      0 < cross (z - v) (u - v) * cross (z - v) (wf z - v) := by
    intro z hz u hu huz huEx
    obtain ⟨-, hzw, hwv⟩ := hwf z hz
    have huw : dist u (wf z) ≤ d := by
      by_contra hcon
      exact huEx (mem_filter.2 ⟨hu, not_le.1 hcon⟩)
    exact cross_sub_mul_pos (mem_filter.1 hz).2 (mem_filter.1 hu).2 hzw hwv huz huw
  have hanti : ∀ a b : ℂ, cross b a = -cross a b := fun a b => by unfold cross; ring
  -- split the neighbours by the side of `w_z`
  have hPp : #(W.filter fun z => 0 < cross (z - v) (wf z - v)) ≤ 2 * (2 * (j - 1)) + 1 := by
    refine card_le_of_tournament _ Ex _ (fun z hz => hExcard z (mem_filter.1 hz).1) ?_
    intro z hz u hu hne
    have hz' := mem_filter.1 hz
    have hu' := mem_filter.1 hu
    by_contra hcon
    rw [not_or] at hcon
    have p1 := pos_of_mul_pos' (hgeo z hz'.1 u hu'.1 (Ne.symm hne) hcon.1) hz'.2
    have p2 := pos_of_mul_pos' (hgeo u hu'.1 z hz'.1 hne hcon.2) hu'.2
    rw [hanti] at p2
    linarith
  have hPm : #(W.filter fun z => ¬ 0 < cross (z - v) (wf z - v)) ≤ 2 * (2 * (j - 1)) + 1 := by
    refine card_le_of_tournament _ Ex _ (fun z hz => hExcard z (mem_filter.1 hz).1) ?_
    intro z hz u hu hne
    have hz' := mem_filter.1 hz
    have hu' := mem_filter.1 hu
    by_contra hcon
    rw [not_or] at hcon
    have p1 := neg_of_mul_pos' (hgeo z hz'.1 u hu'.1 (Ne.symm hne) hcon.1) hz'.2
    have p2 := neg_of_mul_pos' (hgeo u hu'.1 z hz'.1 hne hcon.2) hu'.2
    rw [hanti] at p2
    linarith
  have hsplit : #(W.filter fun z => 0 < cross (z - v) (wf z - v)) +
      #(W.filter fun z => ¬ 0 < cross (z - v) (wf z - v)) = #W :=
    card_filter_add_card_filter_not _
  omega

end RareDistances
