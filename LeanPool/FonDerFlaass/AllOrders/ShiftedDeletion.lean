/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedPhi
public import LeanPool.FonDerFlaass.MultipleOfThree.Ferrers
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPieces

/-! # Deleting a maximum degree vertex of the error graph -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type} {R G : V → V → Prop} {S A B : Finset V} {u : V}

open scoped Classical in
private def linkSum (R : V → V → Prop) (T : Finset V) (u : V) : ℤ :=
  ∑ v ∈ T, ∑ w ∈ T, bit (R v w) * bit (R v u) * bit (R w u)

open scoped Classical in
private def incidence (R : V → V → Prop) (T : Finset V) (u : V) : ℤ :=
  ∑ v ∈ T, bit (R v u) * deg R T v

open scoped Classical in
private theorem tri6_erase (hs : symm0 R) (hu : u ∈ S) :
    tri6 R S = tri6 R (S.erase u) + 3 * linkSum R (S.erase u) u := by
  let F : V → V → V → ℤ := fun x y z => bit (R x y) * bit (R x z) * bit (R y z)
  have h12 : ∀ x y z, F x y z = F y x z := by
    intro x y z
    unfold F
    rw [shifted_bit_symm hs x y]
    ring
  have h23 : ∀ x y z, F x y z = F x z y := by
    intro x y z
    unfold F
    rw [shifted_bit_symm hs y z]
    ring
  have hd : Disjoint (S.erase u) {u} := disjoint_singleton_right.mpr (notMem_erase _ _)
  have h := coreTripleSum_union F h12 h23 (S.erase u) {u} hd
  rw [show S.erase u ∪ {u} = S by rw [union_comm, singleton_union, insert_erase hu]] at h
  have h0 : bit (R u u) = 0 := by simp [bit, hs.1 u]
  simp only [coreTripleSum, F, sum_singleton, h0, zero_mul, sum_const_zero, mul_zero, add_zero] at h
  exact h

open scoped Classical in
private theorem squares_erase (hs : symm0 R) (hu : u ∈ S) :
    squares R S = squares R (S.erase u) + (deg R S u) ^ 2 + deg R S u+
      2 * incidence R (S.erase u) u := by
  let T := S.erase u
  have hv (v : V) :
      (deg R S v) ^ 2 = (deg R T v) ^ 2 + bit (R u v) + 2 * (bit (R v u) * deg R T v) := by
    have hbit : bit (R v u) ^ 2 = bit (R v u) := by
      by_cases h : R v u <;> simp [bit, h]
    rw [shifted_deg_erase R hu v, shifted_bit_symm hs u v]
    change (bit (R v u) + deg R T v) ^ 2 = _
    nlinarith only [hbit]
  have hu' : deg R S u = deg R T u := by
    rw [shifted_deg_erase R hu u]
    simp [bit, hs.1 u, T]
  unfold squares
  rw [← add_sum_erase S (fun v => deg R S v ^ 2) hu]
  conv_lhs =>
    rhs
    arg 2
    ext v
    rw [hv]
  simp only [sum_add_distrib, ← mul_sum]
  have h : (∑ v ∈ S.erase u, bit (R u v)) = deg R S u := hu'.symm
  rw [h]
  unfold incidence
  change (deg R S u) ^ 2 + ((∑ v ∈ T, deg R T v ^ 2) + deg R S u+
    2 * (∑ v ∈ T, bit (R v u) * deg R T v)) = _
  dsimp only [T]
  ring

open scoped Classical in
private theorem incidence_le (hs : symm0 R) (T : Finset V) (u : V) :
    2 * incidence R T u ≤ arcs R T + linkSum R T u := by
  have h₁ : (∑ v ∈ T, ∑ w ∈ T, bit (R v u) * bit (R v w)) = incidence R T u := by
    simp only [incidence, deg, ← mul_sum]
  have h₂ : (∑ v ∈ T, ∑ w ∈ T, bit (R w u) * bit (R v w)) = incidence R T u := by
    rw [sum_comm, ← h₁]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [shifted_bit_symm hs w v]
  rw [two_mul]
  calc
    _ = (∑ v ∈ T, ∑ w ∈ T, bit (R v u) * bit (R v w))+
        (∑ v ∈ T, ∑ w ∈ T, bit (R w u) * bit (R v w)) := by rw [h₁, h₂]
    _ ≤ _ := by
      unfold arcs deg linkSum
      simp only [← sum_add_distrib]
      exact sum_le_sum fun v _ => sum_le_sum fun w _ => by
        by_cases h : R v u <;> by_cases h' : R w u <;> simp [bit, h, h']
        split <;> omega

open scoped Classical in
theorem shiftedZ_erase (hs : symm0 R) (hu : u ∈ S) (e : ℤ) (he : arcs R S = 2 * e) :
    shiftedZ R S ≤ deg R S u * (deg R S u - 1) + 2 * e + shiftedZ R (S.erase u) := by
  have hn : 0 ≤ linkSum R (S.erase u) u :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _)
  have h : 6 * squares R S - 4 * tri6 R S ≤ 6 * (deg R S u * (deg R S u - 1) + 2 * e)+
      (6 * squares R (S.erase u) - 4 * tri6 R (S.erase u)) := by
    nlinarith only [hn, tri6_erase hs hu, squares_erase hs hu, incidence_le hs (S.erase u) u,
      shifted_arcs_erase hs hu, he]
  unfold shiftedZ
  omega

open scoped Classical in
theorem shifted_deg_subset (R : V → V → Prop) {T S : Finset V} (h : T ⊆ S) (u : V) :
    deg R T u ≤ deg R S u :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => bit_nonneg _)

open scoped Classical in
theorem shifted_arcs_subset (R : V → V → Prop) {T S : Finset V} (h : T ⊆ S) :
    arcs R T ≤ arcs R S :=
  (sum_le_sum fun u _ => shifted_deg_subset R h u).trans
    (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => deg_nonneg _ _ _)

open scoped Classical in
theorem shifted_qsum_erase (G : V → V → Prop) (hu : u ∈ S) (r : ℤ) :
    qsum G (S.erase u) (r - 1) ≤ qsum G S r := by
  have h : (∑ v ∈ S.erase u, cost (r - 1) (deg G (S.erase u) v)) ≤
      ∑ v ∈ S.erase u, cost r (deg G S v) := by
    apply sum_le_sum
    intro v _
    have hv := shifted_deg_erase G hu v
    have hv' := bit_le_one (G v u)
    unfold cost
    exact mul_le_mul (by omega) (by omega) (le_max_left ..) (le_max_left ..)
  exact h.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    fun _ _ _ => mul_nonneg (le_max_left ..) (le_max_left ..))

open scoped Classical in
theorem shifted_erase_size (S : Finset V) (u : V) (r : ℤ) (h : r ≤ (S.card : ℤ)) :
    r - 1 ≤ ((S.erase u).card: ℤ) := by
  by_cases hu : u ∈ S
  · rw [card_erase_of_mem hu]
    omega
  · rw [erase_eq_of_notMem hu]
    omega

open scoped Classical in
theorem shifted_jj_arcs_subset (ho : oriented G) (hd : Disjoint A B)
    {P Q : Finset V} (hp : P ⊆ A) (hq : Q ⊆ B) :
    arcs (jj G A B) (P ∪ Q) = 2 * err G P Q := by
  have hpq := hd.mono hp hq
  have hside (v : V) (hv : v ∈ P ∪ Q) : (v ∈ A ↔ v ∈ P) ∧ (v ∈ B ↔ v ∈ Q) := by
    rcases mem_union.mp hv with h | h
    · have ha := hp h
      have hb : v ∉ B := fun hh => disjoint_left.mp hd ha hh
      have hq' : v ∉ Q := fun hh => hb (hq hh)
      simp [ha, hb, h, hq']
    · have hb := hq h
      have ha : v ∉ A := fun hh => disjoint_left.mp hd hh hb
      have hp' : v ∉ P := fun hh => ha (hp hh)
      simp [ha, hb, h, hp']
  rw [← coreJ_arcs_adj ho hpq]
  exact sum_congr rfl fun v hv => sum_congr rfl fun w hw => by
    simp only [jj, (hside v hv).1, (hside v hv).2, (hside w hw).1, (hside w hw).2]

open scoped Classical in
theorem shifted_independent_dispersion (ho : oriented G) (hc : clean G)
    (hd : Disjoint A B) (r D : ℤ) (hr : 2 ≤ r)
    (ha : r ≤ (A.card : ℤ)) (hb : r ≤ (B.card : ℤ))
    (h0 : arcs G A = 0 ∨ arcs G B = 0) (hD : qsum G (A ∪ B) r ≤ D) :
    max 0 (ShiftedFinite.base r - 2 * (r - 1) * err G A B) ≤ D := by
  have h : 3 * qsum G (A ∪ B) r ≥ r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G A B := by
    rcases h0 with h0 | h0
    · rw [union_comm, coord_err_swap]
      exact qsum_ferrers G B A r ho hc hd.symm hr hb ha h0
    exact qsum_ferrers G A B r ho hc hd hr ha hb h0
  have hdiv := Int.ediv_mul_le (r * (r - 1) * (2 * r - 1)) (show (3 : ℤ) ≠ 0 by decide)
  refine max_le (le_trans ?_ hD) ?_
  · exact sum_nonneg fun _ _ => mul_nonneg (le_max_left ..) (le_max_left ..)
  · unfold ShiftedFinite.base
    nlinarith only [h, hdiv, hD]

open scoped Classical in
private theorem positive_maximum (R : V → V → Prop) (S : Finset V) (h : 0 < arcs R S) :
    ∃ u ∈ S, 0 < deg R S u ∧ ∀ v ∈ S, deg R S v ≤ deg R S u := by
  have hs : S.Nonempty := by
    by_contra! he
    simp [he, arcs] at h
  obtain ⟨u, hu, hm⟩ := exists_max_image S (deg R S) hs
  refine ⟨u, hu, ?_, hm⟩
  by_contra! hn
  exact (not_le_of_gt h) (sum_nonpos fun v hv => (hm v hv).trans hn)

open scoped Classical in
private theorem deletion_aux (ho : oriented G) (hc : clean G) (hs : symm0 R)
    (j : ℕ) (A B : Finset V) (r x D : ℤ) (hd : Disjoint A B)
    (hr : 2 ≤ r) (ha : r ≤ (A.card : ℤ)) (hb : r ≤ (B.card : ℤ))
    (h0 : arcs G A = 0 ∨ arcs G B = 0) (hD : qsum G (A ∪ B) r ≤ D)
    (hx : 0 < x) (hdeg : ∀ v ∈ A ∪ B, deg R (A ∪ B) v ≤ x)
    (hJ : ∀ P ⊆ A, ∀ Q ⊆ B, arcs R (P ∪ Q) = 2 * err G P Q) :
    ShiftedFinite.deletion j r (err G A B) x (shiftedZ R (A ∪ B) - D) := by
  induction j generalizing A B r x with
  | zero =>
    rw [ShiftedFinite.deletion]
    exact sub_le_sub (shiftedZ_le _ _ _ hs (hJ A Subset.rfl B Subset.rfl) hx hdeg)
      (shifted_independent_dispersion ho hc hd r D hr ha hb h0 hD)
  | succ j ih =>
    have hJ₀ := hJ A Subset.rfl B Subset.rfl
    have hQ := shifted_independent_dispersion ho hc hd r D hr ha hb h0 hD
    rw [ShiftedFinite.deletion]
    refine ⟨sub_le_sub (shiftedZ_le _ _ _ hs hJ₀ hx hdeg) hQ, ?_⟩
    intro hr' he
    obtain ⟨u, hu, hq, hmax⟩ := positive_maximum R (A ∪ B) (by omega)
    let q := deg R (A ∪ B) u
    let P := A.erase u
    let Q := B.erase u
    have hp : P ⊆ A := erase_subset _ _
    have hq' : Q ⊆ B := erase_subset _ _
    have hu' : (A ∪ B).erase u = P ∪ Q := erase_union_distrib A B u
    have hdel := shifted_arcs_erase hs hu
    rw [hu', hJ P hp Q hq'] at hdel
    have heq : err G P Q = err G A B - q := by unfold q; omega
    have hqmax := shifted_degree_edges hs hu
    have hsub : P ∪ Q ⊆ A ∪ B := union_subset_union hp hq'
    refine ⟨q, shiftedZ R (P ∪ Q) - D, hq, le_min (hdeg u hu) (by unfold q; omega),
      sub_le_sub (shiftedZ_le _ _ _ hs hJ₀ hq hmax) hQ, ?_, ?_⟩
    · have hz := shiftedZ_erase hs hu (err G A B) hJ₀
      rw [hu'] at hz
      unfold q
      omega
    · have h0' : arcs G P = 0 ∨ arcs G Q = 0 := by
        rcases h0 with h0 | h0
        · exact Or.inl (le_antisymm ((shifted_arcs_subset G hp).trans_eq h0) (arcs_nonneg _ _))
        · exact Or.inr (le_antisymm ((shifted_arcs_subset G hq').trans_eq h0) (arcs_nonneg _ _))
      have hD' := (shifted_qsum_erase G hu r).trans hD
      rw [hu'] at hD'
      rw [← heq]
      exact ih P Q (r - 1) q (hd.mono hp hq') (by omega)
        (shifted_erase_size A u r ha) (shifted_erase_size B u r hb) h0' hD' hq
        (fun v hv => (shifted_deg_subset R hsub v).trans (hmax v (hsub hv)))
        (fun _ h₁ _ h₂ => hJ _ (h₁.trans hp) _ (h₂.trans hq'))

open scoped Classical in
theorem shifted_deletion (ho : oriented G) (hc : clean G)
    (hd : Disjoint A B) (j : ℕ) (r x D : ℤ)
    (hr : 2 ≤ r) (ha : r ≤ (A.card : ℤ)) (hb : r ≤ (B.card : ℤ))
    (h0 : min (arcs G A) (arcs G B) = 0) (hD : qsum G (A ∪ B) r ≤ D)
    (hx : 0 < x) (hdeg : ∀ v ∈ A ∪ B, deg (jj G A B) (A ∪ B) v ≤ x) :
    ShiftedFinite.deletion j r (err G A B) x (shiftedZ (jj G A B) (A ∪ B) - D) := by
  apply deletion_aux ho hc (show symm0 (jj G A B) from coreJ_symm0 (adj_symm0 ho) hd)
    j A B r x D hd hr ha hb (by omega) hD hx hdeg
  exact fun _ hp _ hq => shifted_jj_arcs_subset ho hd hp hq

open scoped Classical in
private theorem independent_erase_or_bound (ho : oriented G) (S : Finset V)
    (e : ℤ) (he : arcs G S = e) (he' : 1 < e) :
    (∃ u ∈ S, arcs G (S.erase u) = 0) ∨
      phi2 (adj G) S ≤ 2 * ShiftedFinite.phi (e - 1) e := by
  have hdeg := core_adj_arcs ho S
  rw [he] at hdeg
  by_cases h : ∀ u ∈ S, deg (adj G) S u ≤ e - 1
  · exact Or.inr (shifted_phi2_le S (e - 1) e (adj_symm0 ho) hdeg (by omega) h)
  push Not at h
  obtain ⟨u, hu, hq⟩ := h
  have h' := shifted_arcs_erase (adj_symm0 ho) hu
  rw [hdeg, core_adj_arcs ho] at h'
  have hn := arcs_nonneg G (S.erase u)
  exact Or.inl ⟨u, hu, by omega⟩

open scoped Classical in
private theorem side_pairs (ho : oriented G) (S : Finset V) (e : ℤ) (he : arcs G S = e) :
    phi2 (adj G) S ≤ 2 * (e * (e + 1)) := by
  have h := shifted_squares_pairs (adj_symm0 ho) S e (by rw [core_adj_arcs ho, he])
  have hn := core_tri6_nonneg (adj G) S
  unfold phi2
  omega

open scoped Classical in
private theorem shiftedZ_complete_sides (ho : oriented G) (hd : Disjoint A B)
    (hm : miss G A B = 0) :
    2 * shiftedZ (jj G A B) (A ∪ B) ≤ phi2 (adj G) A + phi2 (adj G) B := by
  have hdeg (v : V) (hv : v ∈ A ∪ B) : deg (jj G A B) (A ∪ B) v ≤ err G A B := by
    have h := shifted_degree_edges
      (show symm0 (jj G A B) from coreJ_symm0 (adj_symm0 ho) hd) hv
    rw [coreJ_arcs_adj ho hd] at h
    omega
  have h := shiftedZ_split ho hd (err G A B) (err G A B)
    (fun v hv => hdeg v (mem_union_left _ hv)) (fun v hv => hdeg v (mem_union_right _ hv))
  rwa [hm, mul_zero, add_zero] at h

open scoped Classical in
private theorem miss_zero_subset (hm : miss G A B = 0)
    {P Q : Finset V} (hp : P ⊆ A) (hq : Q ⊆ B) : miss G P Q = 0 := by
  refine le_antisymm (le_trans ?_ hm.le) (miss_nonneg G P Q)
  unfold miss
  exact (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hq
    fun _ _ _ => bit_nonneg _).trans (sum_le_sum_of_subset_of_nonneg hp
      fun _ _ _ => sum_nonneg fun _ _ => bit_nonneg _)

open scoped Classical in
private theorem qsum_erase_left (G : V → V → Prop) (hd : Disjoint A B)
    (hu : u ∈ A) (r : ℤ) : qsum G (A.erase u ∪ B) (r - 1) ≤ qsum G (A ∪ B) r := by
  have hu' : u ∉ B := fun h => disjoint_left.mp hd hu h
  have h := shifted_qsum_erase G (mem_union_left B hu) r
  rwa [erase_union_distrib, erase_eq_of_notMem hu'] at h

open scoped Classical in
/-- The `(5,1)` internal edge counts. A degree-five vertex, when present,
leaves an independent first side and a single remaining error edge. -/
theorem shifted_exception_five (ho : oriented G) (hc : clean G)
    (hd : Disjoint A B) (D : ℤ) (ha : 5 ≤ (A.card : ℤ)) (hb : 5 ≤ (B.card : ℤ))
    (ha5 : arcs G A = 5) (hb1 : arcs G B = 1) (hm : miss G A B = 0)
    (hD : qsum G (A ∪ B) 5 ≤ D) :
    shiftedZ (jj G A B) (A ∪ B) ≤ 28 ∨ 22 ≤ D := by
  rcases independent_erase_or_bound ho A 5 ha5 (by decide) with ⟨u, hu, hu'⟩ | hx
  · right
    have hd' : Disjoint (A.erase u) B := hd.mono_left (erase_subset _ _)
    have hD' := (qsum_erase_left G hd hu 5).trans hD
    have h := shifted_independent_dispersion ho hc hd' 4 D (by decide)
      (shifted_erase_size A u 5 ha) (by omega) (Or.inl hu') hD'
    rw [err, hu', hb1, miss_zero_subset hm (erase_subset u A) Subset.rfl] at h
    exact le_trans (by decide) h
  · left
    have h := shiftedZ_complete_sides ho hd hm
    have h₁ := side_pairs ho B 1 hb1
    have h₂ : 2 * ShiftedFinite.phi (5 - 1) 5 = 52 := by decide
    omega

open scoped Classical in
/-- The `(6,6)` internal edge counts. Two degree-six vertices leave two
independent sides without missing cross edges. -/
theorem shifted_exception_eight (ho : oriented G) (hc : clean G)
    (hd : Disjoint A B) (D : ℤ) (ha : 8 ≤ (A.card : ℤ)) (hb : 8 ≤ (B.card : ℤ))
    (ha6 : arcs G A = 6) (hb6 : arcs G B = 6) (hm : miss G A B = 0)
    (hD : qsum G (A ∪ B) 8 ≤ D) :
    shiftedZ (jj G A B) (A ∪ B) ≤ 79 ∨ 110 ≤ D := by
  have hz := shiftedZ_complete_sides ho hd hm
  have hphi : 2 * ShiftedFinite.phi (6 - 1) 6 = 74 := by decide
  rcases independent_erase_or_bound ho A 6 ha6 (by decide) with ⟨u, hu, hu'⟩ | hx
  · rcases independent_erase_or_bound ho B 6 hb6 (by decide) with ⟨v, hv, hv'⟩ | hy
    · right
      have hd' : Disjoint (A.erase u) B := hd.mono_left (erase_subset _ _)
      have hd'' : Disjoint (A.erase u) (B.erase v) := hd'.mono_right (erase_subset _ _)
      have hD' := (qsum_erase_left G hd hu 8).trans hD
      have hD'' := qsum_erase_left G hd'.symm hv 7
      rw [union_comm (B.erase v), union_comm B] at hD''
      have ha' := shifted_erase_size A u 8 ha
      have hb' := shifted_erase_size B v 8 hb
      have h := shifted_independent_dispersion ho hc hd'' 6 D (by decide)
        (by omega) (by omega) (Or.inl hu') (hD''.trans hD')
      rw [err, hu', hv', miss_zero_subset hm (erase_subset u A) (erase_subset v B)] at h
      exact le_trans (by decide) h
    · have h₁ := side_pairs ho A 6 ha6
      exact Or.inl (by omega)
  · have h₁ := side_pairs ho B 6 hb6
    exact Or.inl (by omega)

open scoped Classical in
theorem shifted_tri6_three (hs : symm0 R) (S : Finset V) : (3 : ℤ) ∣ tri6 R S := by
  induction S using Finset.induction_on with
  | empty => simp [tri6]
  | @insert u S hu ih =>
    rw [tri6_erase hs (mem_insert_self u S), erase_insert hu]
    exact dvd_add ih (dvd_mul_right _ _)

open scoped Classical in
theorem shiftedZ_eq (hs : symm0 R) (S : Finset V) :
    6 * shiftedZ R S = 6 * squares R S - 4 * tri6 R S := by
  obtain ⟨k, hk⟩ := shifted_tri6_three hs S
  unfold shiftedZ
  apply Int.mul_ediv_cancel'
  exact ⟨squares R S - 2 * k, by rw [hk]; ring⟩

end FonDerFlaassV2
