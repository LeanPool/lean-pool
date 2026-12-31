/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for the standalone crossing inequalities project.
-/
module

/- Source paper attribution (adapted work):
Aaron Büngener, A Simplified Proof for the Edge-Density of 4-Planar Graphs,
https://arxiv.org/abs/2509.20999v3 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Our face estimates allow marked strands and nonsimple boundaries. -/

public import LeanPool.CrossingInequalities.AckermanTriangleFree

/-!
# Face accounts for four-plane maps

Each ordinary crossing corner contributes 18 units and each ordinary original corner 30.
A face requires 72.
In addition to the transfers along sides, a face offers two units at each eligible corner.
An offer is honored only if all the offers of that face can be honored simultaneously.
This convention lets us check the exceptional cases one face at a time.

The central estimate is that an ordinary face can honor these offers whenever its length
plus its number of original corners is at least six. Of the smaller faces only a pentagon
without original corners can have a deficit before the offers.

## References

* A. Büngener, [arXiv:2509.20999v3](https://arxiv.org/abs/2509.20999v3), Proposition 11,
  for the classification of deficient faces.
-/

public section

open Equiv Function

namespace PaperLib.SimpleGraph.Planarization.TriangleFreeOutside

variable {V D : Type*} {P : Planarization V D} {mark : Sym2 V → Prop} {d : D}

local notation "F" => P.face
local notation "B" => P.face.symm
local notation "R" => P.rev
local notation "O" => P.Original
local notation "X" => Corner P mark
local notation "T" => Triangle P mark
local notation "Q" => Square P mark

variable [Fintype D]

open Classical in
/-- The charge supplied by ordinary corners and the external accounting of the components
set aside before discharging. -/
structure ValidCharge (P : Planarization V D) (mark : Sym2 V → Prop) (w : D → ℤ) : Prop where
  /-- The contribution at one dart, according to its marking and initial vertex. -/
  lower : ∀ d, (if P.Original d then if mark (P.edge d) then 42 else 30
    else if mark (P.edge d) then 0 else 18) ≤ w d
  /-- A face whose entire boundary is marked has already received its full charge. -/
  marked : ∀ d, (∀ x ∈ boundary P d, mark (P.edge x)) → 72 ≤ total P w d

variable (h : P.TriangleFreeOutside mark) {w : D → ℤ} (hw : ValidCharge P mark w)

local notation "A" => h.balance w
local notation "E" => offer P mark
local notation "U" => reserve P mark

/-- All offers of this face can be met. -/
abbrev Funded (h : P.TriangleFreeOutside mark) (w : D → ℤ) (d : D) : Prop :=
  72 ≤ total P (fun x ↦ h.balance w x - offer P mark x) d

include hw in
private theorem ordinary_vertex (ho : O d) : 30 ≤ w d := by
  have hp := hw.lower d
  rw [ite_eq_left ho] at hp
  split at hp <;> omega

include hw in
private theorem crossing_charge (hx : X d) : 18 ≤ w d := by
  have hp := hw.lower d
  rwa [ite_eq_right hx.left, ite_eq_right hx.right] at hp

omit [Fintype D] in
private theorem side_outer (ho : O d) (he : O (F d)) : side P mark d = 0 := by
  rw [side_start_formula ho]
  refine ite_eq_right (fun hs ↦ hs.left.finish.left ?_)
  rw [P.face.apply_symm_apply]
  exact (P.original_face d).mp he

/-! ### Mixed faces -/

open Classical in
private noncomputable def outgoing (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) : ℤ :=
  if P.Original d then side P mark d else 0

omit [Fintype D] in
private theorem outgoing_prev_zero (ho : O d) : outgoing P mark (B d) = 0 := by
  unfold outgoing
  split
  · exact side_outer (by assumption) (by rwa [P.face.apply_symm_apply])
  · rfl

include h hw

open Classical in
/-- Charging the cost of a one-side to its crossing end leaves the full contributions of the
two original corners at transitions between marked and ordinary darts. -/
private theorem mixed_estimate (d : D) :
    (if O d then if mark (P.edge d) then 42 else 30 else 0) ≤
      A d - E d + outgoing P mark d - outgoing P mark (B d) := by
  have hp := hw.lower d
  by_cases ho : O d
  · have hn := h.balance_original w (Or.inl ho)
    have he : E d = 0 := offer_zero (fun hc ↦ hc.start.left ho)
    rw [ite_eq_left ho, outgoing_prev_zero ho, outgoing, ite_eq_left ho, he]
    rw [ite_eq_left ho] at hp
    omega
  rw [ite_eq_right ho] at hp ⊢
  by_cases hm : mark (P.edge d)
  · have hm' : mark (P.edge (B d)) := by
      by_contra hn
      have hh := (h.corner_next (B d)).mpr
        ⟨mt (P.original_face _).mpr (by rwa [P.face.apply_symm_apply]),
          by rwa [edge_rev]⟩
      rw [P.face.apply_symm_apply] at hh
      exact hh.right hm
    rw [ite_eq_left hm] at hp
    rw [(h.balance_marked w hm).left, (h.balance_marked w hm).right]
    simp only [outgoing, h.side_marked hm, h.side_marked hm', ite_self]
    omega
  have hb := h.balance_lower w d
  have hr := h.demand_bounds d
  have hs := side_bounds P mark d
  have ht := side_bounds P mark (B d)
  have hc := reserve_bounds P mark d
  have he := offer_bounds P mark d
  rw [ite_eq_right hm] at hp
  unfold outgoing
  split_ifs <;> omega

omit h hw in
private theorem exists_original_at_transition (p : D → Prop)
    (hprop : ∀ x, ¬ O x → (p (B x) ↔ p x))
    {a b : D} (ha : a ∈ boundary P d) (hb : b ∈ boundary P d) (hpa : p a) (hpb : ¬ p b) :
    ∃ x ∈ boundary P d, O x ∧ p x := by
  by_contra! hnone
  let s := {x | x ∈ boundary P d ∧ ¬ p x}
  have hs : Set.MapsTo F s s := by
    rintro x ⟨hx, hn⟩
    refine ⟨mem_next hx, fun hp ↦ hn ?_⟩
    have ho : ¬ O (F x) := fun hox ↦ hnone _ (mem_next hx) hox hp
    have hh := (hprop _ ho).mpr hp
    rwa [P.face.symm_apply_apply] at hh
  obtain ⟨k, hk⟩ := ((mem_boundary.mp hb).symm.trans (mem_boundary.mp ha)).exists_nat_pow_eq
  rw [Perm.coe_pow] at hk
  exact (hs.iterate k ⟨hb, hpb⟩).right (hk.symm ▸ hpa)

private theorem mixed_funded {a b : D} (ha : a ∈ boundary P d) (hb : b ∈ boundary P d)
    (hma : mark (P.edge a)) (hmb : ¬ mark (P.edge b)) : h.Funded w d := by
  have hr : ∀ x, ¬ O x → (mark (P.edge (B x)) ↔ mark (P.edge x)) := by
    intro x hx
    have hc : ¬ O (R (B x)) :=
      mt (P.original_face _).mpr (by rwa [P.face.apply_symm_apply])
    have hn := h.mark_rot _ hc
    rw [P.rev_back, edge_rev] at hn
    exact hn.symm
  obtain ⟨u, hu, hou, hmu⟩ := exists_original_at_transition (fun x ↦ mark (P.edge x))
    hr ha hb hma hmb
  obtain ⟨v, hv, hov, hmv⟩ := exists_original_at_transition (fun x ↦ ¬ mark (P.edge x))
    (fun x hx ↦ not_congr (hr x hx)) hb ha hmb (not_not.mpr hma)
  have huv : u ≠ v := fun he ↦ hmv (he ▸ hmu)
  classical
  let f : D → ℤ := fun x ↦ if O x then if mark (P.edge x) then 42 else 30 else 0
  have hs : ({u, v} : Finset D) ⊆ boundary P d :=
    Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have hlo : 72 ≤ total P f d := by
    have he := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hs
      (fun x _ _ ↦ by unfold f; split_ifs <;> decide)
    rwa [Finset.sum_pair huv, show f u = 42 by simp [f, hou, hmu],
      show f v = 30 by simp [f, hov, hmv]] at he
  have hp := hlo.trans (Finset.sum_le_sum (fun x _ ↦ h.mixed_estimate hw x))
  unfold Funded
  have ht := total_shift_prev (P := P) (outgoing P mark) d
  simp only [total, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hp ht ⊢
  omega

private theorem unmarked_of_not_funded (hd : ¬ h.Funded w d) :
    ∀ x ∈ boundary P d, ¬ mark (P.edge x) := by
  intro x hx hm
  by_cases hn : ∀ y ∈ boundary P d, mark (P.edge y)
  · apply hd
    refine (hw.marked d hn).trans (Finset.sum_le_sum (fun y hy ↦ ?_))
    obtain ⟨he, he'⟩ := h.balance_marked w (hn y hy)
    rw [he, he', sub_zero]
  push Not at hn
  obtain ⟨y, hy, hmy⟩ := hn
  exact hd (h.mixed_funded hw hx hy hm hmy)

/-! ### Ordinary faces -/

open Classical in
private noncomputable def vertex (P : Planarization V D) (d : D) : ℤ :=
  if P.Original d then 1 else 0

/-- Each flanked dart reserves two units for each of the two ways of reaching it through
a quadrilateral. Charge all four to the preceding original corner. Its outgoing side then
costs at most two, since the next two corners are crossings. Thus an original corner
retains at least 24. A crossing pays at most four along its side and two at its corner. -/
private theorem ordinary_estimate {d : D} (hd : ¬ mark (P.edge d)) :
    12 + 12 * vertex P d ≤ A d - E d + 2 * U d - 2 * U (F d) := by
  have hb := h.balance_lower w d
  have hs := side_bounds P mark d
  unfold vertex
  by_cases ho : O d
  · have := ordinary_vertex hw ho
    have := h.demand_not_inner (d := d) (fun hi ↦ hi.left ho)
    have hf : E d = 0 := offer_zero (fun hc ↦ hc.start.left ho)
    rw [ite_eq_left ho]
    by_cases hr : Flanked P mark (F d)
    · rw [reserve_eq hr]
      rw [side_start_formula ho, ite_eq_right hr.finish.left] at hb
      split_ifs at hb <;> omega
    · rw [reserve_zero hr]
      omega
  have := crossing_charge hw ⟨ho, hd⟩
  have := offer_bounds P mark d
  have ht : U (F d) = 0 := reserve_zero fun hp ↦ ho (by
    simpa only [P.face.symm_apply_apply] using hp.before)
  rw [ite_eq_right ho, ht]
  by_cases hi : P.Inner d
  · rw [side_inner hi] at hb
    have := h.demand_bounds d
    omega
  · rw [h.demand_not_inner hi] at hb
    omega

private theorem short_boundary (hd : ¬ h.Funded w d) :
    (minimalPeriod F d : ℤ) + total P (vertex P) d < 6 := by
  have hu := h.unmarked_of_not_funded hw hd
  have he := Finset.sum_le_sum (s := boundary P d) (fun x hx ↦ h.ordinary_estimate hw (hu x hx))
  have ht := total_shift (P := P) (reserve P mark) d
  unfold Funded at hd
  simp only [total, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, card_boundary] at he ht hd ⊢
  omega

/-! ### Short faces -/

omit h hw [Fintype D] in
private theorem period_three (hn : F (F d) ≠ d) (he : F (F d) = B d) :
    minimalPeriod F d = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply minimalPeriod_eq_prime
  · change F (F (F d)) = d
    rw [he, P.face.apply_symm_apply]
  · exact fun hfix ↦ hn ((congrArg P.face hfix).trans hfix)

omit h hw [Fintype D] in
private theorem period_four (hn : F (F d) ≠ d) (he : F (F (F d)) = B d) :
    minimalPeriod F d = 4 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine minimalPeriod_eq_prime_pow (p := 2) (k := 1) hn ?_
  change F (F (F (F d))) = d
  rw [he, P.face.apply_symm_apply]

omit h hw [Fintype D] in
private theorem period_five (hn : F (F d) ≠ d) (he : F (F (F d)) = B (B d)) :
    minimalPeriod F d = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply minimalPeriod_eq_prime
  · change F (F (F (F (F d)))) = d
    rw [he, P.face.apply_symm_apply, P.face.apply_symm_apply]
  · exact fun hfix ↦ hn ((congrArg P.face hfix).trans hfix)

omit h hw in
private theorem total_three (f : D → ℤ) (hn : F (F d) ≠ d) (he : F (F d) = B d) :
    total P f d = f d + f (F d) + f (B d) := by
  rw [total_range, period_three hn he]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Perm.coe_pow,
    iterate_zero_apply, iterate_succ_apply', he]

omit h hw in
private theorem total_four (f : D → ℤ) (hn : F (F d) ≠ d) (he : F (F (F d)) = B d) :
    total P f d = f d + f (F d) + f (F (F d)) + f (B d) := by
  rw [total_range, period_four hn he]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Perm.coe_pow,
    iterate_zero_apply, iterate_succ_apply', he]

omit h hw in
private theorem total_five (f : D → ℤ) (hn : F (F d) ≠ d) (he : F (F (F d)) = B (B d)) :
    total P f d = f d + f (F d) + f (F (F d)) + f (B (B d)) + f (B d) := by
  rw [total_range, period_five hn he]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Perm.coe_pow,
    iterate_zero_apply, iterate_succ_apply', he, P.face.apply_symm_apply]

/-- Orient a quadrilateral with one real corner by starting immediately after that corner. -/
structure OneSquare (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) : Prop where
  start : Corner P mark d
  first : Corner P mark (P.face d)
  second : Corner P mark (P.face (P.face d))
  apex : P.Original (P.face.symm d)
  close : P.face (P.face (P.face d)) = P.face.symm d

/-- A face bounded by five ordinary crossings. -/
structure Pentagon (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) : Prop where
  start : Corner P mark d
  first : Corner P mark (P.face d)
  second : Corner P mark (P.face (P.face d))
  third : Corner P mark (P.face.symm (P.face.symm d))
  fourth : Corner P mark (P.face.symm d)
  close : P.face (P.face (P.face d)) = P.face.symm (P.face.symm d)

local notation "W" => OneSquare P mark
local notation "Z" => Pentagon P mark

omit h hw [Fintype D] in
private theorem pentagon_next (hp : Z d) : Z (F d) := by
  refine ⟨hp.first, hp.second, ?_, ?_, ?_, ?_⟩
  · rw [hp.close]
    exact hp.third
  · rw [P.face.symm_apply_apply]
    exact hp.fourth
  · rw [P.face.symm_apply_apply]
    exact hp.start
  · rw [hp.close, P.face.apply_symm_apply, P.face.symm_apply_apply]

omit h hw [Fintype D] in
theorem pentagon_prev (hp : Z d) : Z (B d) := by
  have hh := pentagon_next (pentagon_next (pentagon_next (pentagon_next hp)))
  rwa [hp.close, P.face.apply_symm_apply] at hh

private theorem oneSquare_of_prev {a : D} (hd : ¬ h.Funded w d)
    (hp : minimalPeriod F d = 4) (ha : a ∈ boundary P d) (ho : O (B a)) : W a := by
  have hh := (mem_boundary.mp ha).minimalPeriod_eq.symm.trans hp
  have hc : F (F (F a)) = B a := by
    have he := iterate_minimalPeriod (f := P.face) (x := a)
    rw [hh] at he
    exact P.face.injective (by rw [P.face.apply_symm_apply]; exact he)
  have hu := h.unmarked_of_not_funded hw hd
  have hs := h.short_boundary hw hd
  rw [hp, ← total_same _ ha, total_four _ (h.noDigon _ (hu _ ha)) hc] at hs
  unfold vertex at hs
  rw [ite_eq_left ho] at hs
  refine ⟨⟨?_, hu _ ha⟩, ⟨?_, hu _ (mem_next ha)⟩, ⟨?_, hu _ (mem_next (mem_next ha))⟩,
    ho, hc⟩ <;> split_ifs at hs <;> omega

private theorem pentagon_of_five (hd : ¬ h.Funded w d) (hp : minimalPeriod F d = 5) : Z d := by
  have ha := boundary_self P d
  have hu := h.unmarked_of_not_funded hw hd
  have hs := h.short_boundary hw hd
  rw [hp] at hs
  have hx : ∀ a ∈ boundary P d, X a := by
    intro a ha'
    refine ⟨?_, hu _ ha'⟩
    intro ho
    have ht : vertex P a ≤ total P (vertex P) d := Finset.single_le_sum
      (f := vertex P) (fun _ _ ↦ by unfold vertex; split <;> decide) ha'
    have hu' : vertex P a = 1 := ite_eq_left ho
    omega
  refine ⟨hx _ ha, hx _ (mem_next ha), hx _ (mem_next (mem_next ha)),
    hx _ (mem_prev (mem_prev ha)), hx _ (mem_prev ha), ?_⟩
  have he := iterate_minimalPeriod (f := P.face) (x := d)
  rw [hp] at he
  apply P.face.injective
  rw [P.face.apply_symm_apply]
  apply P.face.injective
  rw [P.face.apply_symm_apply]
  exact he

/-- The remaining possibilities for a face that cannot make all its offers. A
quadrilateral with one original vertex may occur in any of four orientations. -/
theorem short_face (hd : ¬ h.Funded w d) :
    F (F d) = B d ∨ Q d ∨ (W d ∨ W (F d) ∨ W (F (F d)) ∨ W (B d)) ∨ Z d := by
  have hu := h.unmarked_of_not_funded hw hd
  have hn := h.noDigon d (hu d (boundary_self _ _))
  have hs := h.short_boundary hw hd
  have hv : 0 ≤ total P (vertex P) d :=
    Finset.sum_nonneg fun _ _ ↦ by unfold vertex; split <;> decide
  have hp := minimalPeriod_pos_of_mem_periodicPts (P.face.injective.mem_periodicPts d)
  have he := iterate_minimalPeriod (f := P.face) (x := d)
  have hl : 3 ≤ minimalPeriod F d := by
    by_contra! hlt
    rcases (show minimalPeriod F d = 1 ∨ minimalPeriod F d = 2 by omega) with hh | hh
    · rw [hh] at he
      exact hn ((congrArg P.face he).trans he)
    · rw [hh] at he
      exact hn he
  have ha := boundary_self P d
  rcases (show minimalPeriod F d = 3 ∨ minimalPeriod F d = 4 ∨ minimalPeriod F d = 5 by
    omega) with hh | hh | hh
  · rw [hh] at he
    exact Or.inl (P.face.injective (by rw [P.face.apply_symm_apply]; exact he))
  · rw [hh] at he
    have hc : F (F (F d)) = B d :=
      P.face.injective (by rw [P.face.apply_symm_apply]; exact he)
    right
    by_cases h₀ : O (B d)
    · exact Or.inr (Or.inl (Or.inl (h.oneSquare_of_prev hw hd hh ha h₀)))
    by_cases h₁ : O d
    · right; left; right; left
      apply h.oneSquare_of_prev hw hd hh (mem_next ha)
      rwa [P.face.symm_apply_apply]
    by_cases h₂ : O (F d)
    · right; left; right; right; left
      apply h.oneSquare_of_prev hw hd hh (mem_next (mem_next ha))
      rwa [P.face.symm_apply_apply]
    by_cases h₃ : O (F (F d))
    · right; left; right; right; right
      apply h.oneSquare_of_prev hw hd hh (mem_prev ha)
      rwa [← hc, P.face.symm_apply_apply]
    exact Or.inl ⟨⟨h₁, hu _ ha⟩, ⟨h₂, hu _ (mem_next ha)⟩, ⟨h₃, hu _ (mem_next (mem_next ha))⟩,
      ⟨h₀, hu _ (mem_prev ha)⟩, hc⟩
  · exact Or.inr (Or.inr (Or.inr (h.pentagon_of_five hw hd hh)))

private theorem pentagon_side (hp : Z d) : 18 - h.demand d ≤ A d :=
  le_trans (sub_le_sub (crossing_charge hw hp.start) le_rfl)
    (h.balance_inner w hp.start hp.first (fun hf ↦ hp.fourth.left hf.before))

private theorem pentagon_balance (hp : Z d) :
    90 - total P h.demand d ≤ total P A d := by
  have hn := h.noDigon d hp.start.right
  rw [total_five _ hn hp.close, total_five _ hn hp.close]
  have h₀ := h.pentagon_side hw hp
  have h₁ := h.pentagon_side hw (pentagon_next hp)
  have h₂ := h.pentagon_side hw (pentagon_next (pentagon_next hp))
  have h₃ := h.pentagon_side hw (pentagon_prev (pentagon_prev hp))
  have h₄ := h.pentagon_side hw (pentagon_prev hp)
  omega

/-- A pentagon with one side free and only one possible recipient can honor every offer. -/
theorem pentagon_funded (hp : Z d)
    (he₁ : ¬ Eligible P mark (F d)) (he₂ : ¬ Eligible P mark (F (F d)))
    (he₃ : ¬ Eligible P mark (B (B d))) (he₄ : ¬ Eligible P mark (B d))
    (hz : h.demand d = 0 ∨ h.demand (F d) = 0 ∨ h.demand (F (F d)) = 0 ∨
      h.demand (B (B d)) = 0 ∨ h.demand (B d) = 0) : h.Funded w d := by
  have hn := h.noDigon d hp.start.right
  have hb := h.pentagon_balance hw hp
  rw [total_five _ hn hp.close, total_five _ hn hp.close] at hb
  rw [Funded, total_five _ hn hp.close, offer_zero he₁, offer_zero he₂, offer_zero he₃,
    offer_zero he₄]
  have ho := offer_bounds P mark d
  have h₀ := h.demand_bounds d
  have h₁ := h.demand_bounds (F d)
  have h₂ := h.demand_bounds (F (F d))
  have h₃ := h.demand_bounds (B (B d))
  have h₄ := h.demand_bounds (B d)
  omega

/-! ### Only a fully charged pentagon can run a deficit -/

omit hw in
private theorem not_funded_of_deficit (hl : total P A d < 72) : ¬ h.Funded w d := by
  intro hf
  have he : total P (fun x ↦ A x - E x) d ≤ total P A d :=
    Finset.sum_le_sum fun x _ ↦ sub_le_self _ (offer_bounds _ _ x).left
  exact hl.not_ge (hf.trans he)

private theorem triangle_balance (ht : T d) : 72 ≤ total P A d := by
  rw [total_three _ (h.noDigon d ht.start.right) ht.close, h.balance_triangle w ht]
  have hs := side_triangle ht
  have ha := h.balance_original w (d := F d) (Or.inr (ht.close.symm ▸ ht.apex))
  have hb := h.balance_original w (d := B d) (Or.inl ht.apex)
  have hc := crossing_charge hw ht.start
  have hd := crossing_charge hw ht.finish
  have he := ordinary_vertex hw ht.apex
  omega

private theorem outer_triangle_balance (hc : F (F d) = B d)
    (hu : ∀ x ∈ boundary P d, ¬ mark (P.edge x)) (ho : O d) (he : O (F d)) :
    72 ≤ total P A d := by
  rw [total_three _ (h.noDigon d (hu _ (boundary_self _ _))) hc]
  have ha := h.balance_original w (d := d) (Or.inl ho)
  have hb := h.balance_original w (d := F d) (Or.inl he)
  have hf := h.balance_original w (d := B d) (Or.inr (by rwa [P.face.apply_symm_apply]))
  have h₀ := ordinary_vertex hw ho
  have h₁ := ordinary_vertex hw he
  have h₂ : 18 ≤ w (B d) := by
    have hh := hw.lower (B d)
    have hm := hu _ (mem_prev (boundary_self _ _))
    simp only [hm, ite_false] at hh
    split at hh <;> omega
  have hs := side_outer (mark := mark) ho he
  have ht := side_bounds P mark (F d)
  have hr := side_bounds P mark (B d)
  omega

private theorem triangle_not_deficient (ht : F (F d) = B d) (hl : total P A d < 72) :
    False := by
  have he : ∃ e ∈ boundary P d, F (F e) = B e ∧ (O e ↔ O (F e)) := by
    have hd := boundary_self P d
    by_cases h₀ : O d ↔ O (F d)
    · exact ⟨d, hd, ht, h₀⟩
    by_cases h₁ : O (F d) ↔ O (B d)
    · refine ⟨F d, mem_next hd, ?_, ?_⟩
      · rw [ht, P.face.apply_symm_apply, P.face.symm_apply_apply]
      · rwa [ht]
    refine ⟨B d, mem_prev hd, ?_, ?_⟩
    · rw [P.face.apply_symm_apply, ← ht, P.face.symm_apply_apply]
    · rw [P.face.apply_symm_apply]
      tauto
  obtain ⟨e, he, hc, ho⟩ := he
  rw [← total_same _ he] at hl
  have hu := h.unmarked_of_not_funded hw (h.not_funded_of_deficit hl)
  by_cases hv : O e
  · exact hl.not_ge (h.outer_triangle_balance hw hc hu hv (ho.mp hv))
  have ha : X e := ⟨hv, hu _ (boundary_self _ _)⟩
  have hb : X (F e) := ⟨mt ho.mpr hv, hu _ (mem_next (boundary_self _ _))⟩
  exact hl.not_ge (h.triangle_balance hw ⟨ha, hb, h.triangle_apex ha hb hc, hc⟩)

private theorem square_balance (hq : Q d) : 72 ≤ total P A d := by
  have ha := square_next hq
  have hb := square_next ha
  have hc := square_next hb
  rw [hq.close] at hc
  have h₀ := crossing_charge hw hq.start
  have h₁ := crossing_charge hw hq.first
  have h₂ := crossing_charge hw hq.second
  have h₃ := crossing_charge hw hq.third
  rw [total_four _ (h.noDigon d hq.start.right) hq.close, h.balance_square w hq,
    h.balance_square w ha, h.balance_square w hb, h.balance_square w hc, hq.close,
    P.face.apply_symm_apply]
  omega

omit h hw [Fintype D] in
/-- The two sides at the original vertex cannot be terminal payments. -/
theorem oneSquare_costs (hq : W d) :
    side P mark (B d) ≤ 2 ∧ side P mark (F (F d)) ≤ 2 := by
  constructor
  · rw [side_start_formula hq.apex]
    simp only [P.face.apply_symm_apply, hq.first.left, ite_false]
    split_ifs <;> decide
  · rw [side_finish_formula (d := F (F d)) (hq.close.symm ▸ hq.apex)]
    simp only [P.face.symm_apply_apply, hq.first.left, ite_false]
    split_ifs <;> decide

private theorem oneSquare_balance (hq : W d) :
    84 - h.demand d - h.demand (F d) - side P mark (B d) - side P mark (F (F d)) ≤
      total P A d := by
  rw [total_four _ (h.noDigon d hq.start.right) hq.close]
  have h₀ := crossing_charge hw hq.start
  have h₁ := crossing_charge hw hq.first
  have h₂ := crossing_charge hw hq.second
  have h₃ := ordinary_vertex hw hq.apex
  have ha := h.balance_inner w hq.start hq.first (fun hf ↦ hq.second.left hf.after)
  have hb := h.balance_inner w hq.first hq.second (fun hf ↦ hq.start.left (by
    have ho := hf.before
    rwa [P.face.symm_apply_apply] at ho))
  have hc := h.balance_original w (d := F (F d)) (Or.inr (hq.close.symm ▸ hq.apex))
  have hd := h.balance_original w (d := B d) (Or.inl hq.apex)
  omega

/-- The extra charge needed to cover all offers on a quadrilateral with one vertex. -/
theorem oneSquare_funded (hq : W d)
    (hc : h.demand d + h.demand (F d) + side P mark (B d) + side P mark (F (F d)) +
      E d + E (F d) + E (F (F d)) ≤ 12) : h.Funded w d := by
  have hn := h.noDigon d hq.start.right
  have hh := h.oneSquare_balance hw hq
  have hv : E (B d) = 0 := offer_zero (fun he ↦ he.start.left hq.apex)
  rw [total_four _ hn hq.close] at hh
  rw [Funded, total_four _ hn hq.close]
  omega

private theorem oneSquare_satisfied (hq : W d) : 72 ≤ total P A d := by
  have ha := h.oneSquare_balance hw hq
  have hb := oneSquare_costs hq
  have hc := h.demand_bounds d
  have hd := h.demand_bounds (F d)
  omega

/-- Only pentagons without original vertices can be short before making offers. -/
theorem pentagon_of_deficit (hl : total P A d < 72) : Z d := by
  have hd := boundary_self P d
  rcases h.short_face hw (h.not_funded_of_deficit hl) with ha | ha | (ha | ha | ha | ha) | ha
  · exact (h.triangle_not_deficient hw ha hl).elim
  · exact (hl.not_ge (h.square_balance hw ha)).elim
  · exact (hl.not_ge (h.oneSquare_satisfied hw ha)).elim
  · rw [← total_same _ (mem_next hd)] at hl
    exact (hl.not_ge (h.oneSquare_satisfied hw ha)).elim
  · rw [← total_same _ (mem_next (mem_next hd))] at hl
    exact (hl.not_ge (h.oneSquare_satisfied hw ha)).elim
  · rw [← total_same _ (mem_prev hd)] at hl
    exact (hl.not_ge (h.oneSquare_satisfied hw ha)).elim
  · exact ha

/-- A deficient face needs at most two units. All its sides make payments of at least
three, and two consecutive payments total at least seven. -/
theorem deficit_bounds (hl : total P A d < 72) :
    70 ≤ total P A d ∧ 3 ≤ h.demand d ∧ 7 ≤ h.demand d + h.demand (F d) := by
  have hp := h.pentagon_of_deficit hw hl
  have hb := h.pentagon_balance hw hp
  rw [total_five _ (h.noDigon d hp.start.right) hp.close] at hb
  have h₀ := h.demand_bounds d
  have h₁ := h.demand_bounds (F d)
  have h₂ := h.demand_bounds (F (F d))
  have h₃ := h.demand_bounds (B (B d))
  have h₄ := h.demand_bounds (B d)
  omega

end PaperLib.SimpleGraph.Planarization.TriangleFreeOutside
