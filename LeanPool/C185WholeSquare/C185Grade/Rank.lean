/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Collar.SmallSites

/-!
# Rank in grade
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace C185Grade
variable {I : Type*} [Fintype I]
/-- Necessary grades decrease along every arrow and each positive grade has a tight witness. -/
structure Profile (R : I → I → Prop) (d : I → ℕ) : Prop where
  step : ∀ i j, R i j → d j < d i
  witness : ∀ i, 0 < d i → ∃ j, R i j ∧ d i = d j + 1

omit [Fintype I] in
theorem profile_caps {R : I → I → Prop} {d : I → ℕ} (D : Profile R d) {s : ℝ} (hs : 0 ≤ s)
    {x : I → ℝ} (hb : ∀ i, x i ≤ 1) (hx : ∀ i j, R i j → x i < s * x j) :
    ∀ i, x i ≤ s^(d i) := by
  suffices h : ∀ n i, d i = n → x i ≤ s^n from fun i => h _ i rfl
  intro n; induction n with
  | zero => intro i _; simpa using hb i
  | succ n ih =>
    intro i hi
    obtain ⟨j,r,hj⟩ := D.witness i (by omega)
    rw [pow_succ']
    exact (hx i j r).le.trans (mul_le_mul_of_nonneg_left (ih j (by omega)) hs)

theorem slack_cost {R : I → I → Prop} {d : I → ℕ} (D : Profile R d)
    {i j : I} (h : d j + 1 < d i) : 3 ≤ ∑ k, d k := by
  classical
  obtain ⟨k,r,eq⟩ := D.witness i (by omega)
  have ne : i≠k := by rintro rfl; omega
  have H := Finset.sum_le_sum_of_subset (s := {i,k}) (t := Finset.univ)
    (f := d) (Finset.subset_univ _)
  simp [ne] at H; omega

omit [Fintype I] in
/-- A strict finite ranking admits canonical longest-distance grades: minimize the sum
of feasible nonnegative rankings, then every positive vertex must have a tight successor. -/
theorem profile_of_order [Finite I] {R : I → I → Prop} {x : I → ℝ}
    (hx : ∀ i j, R i j → x i < x j) : ∃ d, Profile R d := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let valid := fun d : I → ℕ => ∀ i j, R i j → d j < d i
  let P := fun n : ℕ => ∃ d, valid d ∧ ∑ i, d i = n
  let t := fun i => Finset.univ.filter fun j => x i ≤ x j
  have ex : ∃ n, P n := by
    refine ⟨_,fun i => (t i).card,?_,rfl⟩
    intro i j hij
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro k hk; simp only [t,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
      exact (hx _ _ hij).le.trans hk
    · intro eq
      have hi : i ∈ t i := by simp [t]
      rw [←eq] at hi; simp only [t,Finset.mem_filter,Finset.mem_univ,true_and] at hi
      exact (not_le_of_gt (hx _ _ hij)) hi
  obtain ⟨d,hv,hd⟩ := Nat.find_spec ex
  refine ⟨d,hv,?_⟩
  intro i hi; by_contra! hn
  let g := Function.update d i (d i-1)
  have vg : valid g := by
    intro a b hab
    have less := hv a b hab
    by_cases ha : a=i
    · subst a; have hb : b≠i := by rintro rfl; omega
      have h := hn b hab
      simp [g,hb]; omega
    · by_cases hb : b=i
      · subst b; simp [g,ha]; omega
      · simpa [g,ha,hb] using less
  have geq : (∑ k, g k) < ∑ k, d k := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ←Finset.sum_erase_add _ d (Finset.mem_univ i)]
    have e : (∑ k ∈ Finset.univ.erase i, g k) = ∑ k ∈ Finset.univ.erase i, d k :=
      Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
    rw [e]; simp [g]; omega
  exact (Nat.not_lt_of_ge (Nat.find_min' ex ⟨g,vg,rfl⟩)) (geq.trans_eq hd)
end C185Grade
