/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Seed1019
public import LeanPool.SparseCirculantTwists.Paired
public import LeanPool.SparseCirculantTwists.Minimum

/-! The exact integer packing inequality for cyclic groups gives degree
at least 12 already at order 1019. -/

@[expose] public section

namespace Twist
open Lower

variable {n : ℕ} [NeZero n]

private theorem interval_close (i j : Fin ((n + 3) / 4)) :
    rho ((i.val : ZMod n) - (j.val : ZMod n)) < 1 / 4 := by
  have hi := i.isLt
  have hj := j.isLt
  have ht (x : ZMod n) (hx : 4 * x.val < n) : rho x < 1 / 4 := by
    rw [rho, div_lt_iff₀ (show (0 : ℝ) < n by exact_mod_cast NeZero.pos n)]
    have h : (4 : ℝ) * (min x.val (n - x.val) : ℕ) < n :=
      by exact_mod_cast (show 4 * min x.val (n - x.val) < n by omega)
    linarith
  have hv : (i.val : ZMod n).val = i.val := ZMod.val_natCast_of_lt (by omega)
  have hw : (j.val : ZMod n).val = j.val := ZMod.val_natCast_of_lt (by omega)
  rcases le_total (j.val : ZMod n).val (i.val : ZMod n).val with h | h
  · apply ht
    rw [ZMod.val_sub h]
    omega
  · rw [← rho_neg, neg_sub]
    apply ht
    rw [ZMod.val_sub h]
    omega

/-- Disjoint translated boxes on the finite grid. -/
theorem packing_cyclic {s : Finset (ZMod n)} (hs : Separated s) :
    n * ((n + 3) / 4) ^ s.card ≤ n ^ s.card := by
  let A := ZMod n × (↥s → Fin ((n + 3) / 4))
  let f (z : A) (a : ↥s) : ZMod n := z.1 * a.val + (z.2 a).val
  have hinj : Function.Injective f := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have e (a : ↥s) : x * a.val + (i a).val = y * a.val + (j a).val := congrFun he a
    have ex : x = y := by
      by_contra hxy
      obtain ⟨a, ha, h⟩ := hs (x - y) (sub_ne_zero.mpr hxy)
      let z : ↥s := ⟨a, ha⟩
      have hz : (x - y) * a = (j z).val - (i z).val := by
        rw [sub_mul, sub_eq_sub_iff_add_eq_add]
        exact (e z).trans (add_comm _ _)
      rw [hz] at h
      exact not_le_of_gt (interval_close (j z) (i z)) h
    subst y
    congr 1
    funext a
    have h := congrArg ZMod.val (add_left_cancel (e a))
    have hi := (i a).isLt
    have hj := (j a).isLt
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
    exact Fin.ext h
  have hle := Fintype.card_le_of_injective f hinj
  simpa only [A, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, ZMod.card] using hle

theorem reps_degree_odd (ho : n % 2 = 1) (T : Finset (ZMod n)) :
    (circulant T).degree 0 = 2 * (reps T).card := by
  let s := reps T
  have hdis : Disjoint s (s.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro a ha h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_, h₁⟩ := Finset.mem_filter.mp ha
    obtain ⟨hmem, h₂⟩ := Finset.mem_filter.mp hb
    have hne := (mem_jumps.mp hmem).1
    have hneg := ZMod.neg_val b
    rw [ite_eq_right hne] at hneg
    change (-b).val ≤ (- -b).val at h₁
    change b.val ≤ (-b).val at h₂
    rw [neg_neg] at h₁
    have ht := b.val_lt
    omega
  have hsub : s ∪ s.image Neg.neg ⊆ (circulant T).neighborFinset 0 := by
    intro a h
    rcases Finset.mem_union.mp h with ha | ha
    · exact (Finset.mem_filter.mp ha).1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hm := mem_jumps.mp (Finset.mem_filter.mp hb).1
    exact mem_jumps.mpr ⟨neg_ne_zero.mpr hm.1, by rw [neg_neg]; exact hm.2.symm⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ neg_injective,
    SimpleGraph.card_neighborFinset_eq_degree, ← two_mul] at hcard
  exact le_antisymm (reps_degree T).1 hcard

theorem lower1019 : 12 ≤ minNoStableDegree 1019 := by
  obtain ⟨T, hc, hd, hn⟩ := (minNoStableDegree_spec 1019).1
  have h := packing_cyclic (reps_separated hc hn)
  rw [← hd, reps_degree_odd (by decide : 1019 % 2 = 1)]
  generalize (reps T).card = d at h ⊢
  by_contra! hbad
  have hu : d ≤ 5 := by omega
  interval_cases d <;> norm_num at h

end Twist
