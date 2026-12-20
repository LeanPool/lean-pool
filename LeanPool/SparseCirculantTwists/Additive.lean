/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Paired
public import LeanPool.SparseCirculantTwists.LowerAsymptotic
public import LeanPool.SparseCirculantTwists.GapLimit

/-! Closing the unconditional lower bound. All probability spaces are finite. -/

@[expose] public section

noncomputable section
namespace Twist
open Lower
variable {n : ℕ} [NeZero n]

namespace Lower

private theorem cyclic_data {s : Finset (ZMod n)} (hs : Separated s)
    [DecidablePred (shortOrder s)] :
    ModeData s (Finset.univ.erase 0) (bigSet s) modeWeight (shortOrder s) where
  subset _ _ := Finset.filter_subset _ _
  nonempty k hk := by
    obtain ⟨a, ha, hh⟩ := hs k (Finset.mem_erase.mp hk).1
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, by linarith⟩⟩
  nonneg k _ a _ := (modeWeight_bounds k a).1
  big _ _ _ ha := modeWeight_big (Finset.mem_filter.mp ha).2
  extra k _ hk := by
    obtain ⟨a, ha, hout, h⟩ := extra_coordinate hs k hk
    exact ⟨a, ha, hout, modeWeight_extra h⟩
  low_count j _ := count_short (s:=s) _ j fun _ hk => (Finset.mem_filter.mp hk).2
  high_count j _ := count_support hs _ j fun _ hk => (Finset.mem_filter.mp hk).2.2

private def step (a : ZMod n) : ZMod n →+ ZMod n where
  toFun k := k * a
  map_zero' := zero_mul _
  map_add' := fun x y => add_mul x y a

theorem stable_of_large_mass {T : Finset (ZMod n)} (hs : Separated (reps T))
    (hd : 0 < (reps T).card) {C : ℝ} (hc : C = Real.log (reps T).card / 10000)
    (hC : 2 ≤ C)
    (hP : 4 ^ (reps T).card * Real.exp (-3 * C) ≤ (n : ℝ)) :
    ∃ p, p ≠ 0 ∧ Stable T p := by
  classical
  let s := reps T
  let ε := C / s.card
  let t := 1 / 4 + ε
  let R := 10240 * C ^ 2 / s.card
  have he : 0 < ε := div_pos (by linarith) (by exact_mod_cast hd)
  obtain ⟨p, hp, hw, hl, hbud⟩ := exists_good (step (n:=n)) (cyclic_data hs) hd hc hC
    (show ε = C / s.card from rfl) (show t = 1 / 4 + ε from rfl)
    (show R = 10240 * C ^ 2 / s.card from rfl) (by simpa only [ZMod.card] using hP)
  refine ⟨p, hp, stable_iff_modes.mpr ?_⟩
  intro k hk
  by_contra! hbad
  rw [half_mode] at hbad
  have hf : ∀ i ∈ s, 0 < tent t (p * i) := by
    intro i hi
    refine lt_of_le_of_ne (le_max_right _ _) ?_
    intro hz
    have hw0 : weight step t s p = 0 :=
      Finset.prod_eq_zero hi (show tent t (step i p) = 0 from hz.symm)
    exact (ne_of_gt hw) hw0
  exact (not_le.mpr (hbud k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)))
    (budget_of_mode s (modeWeight k) (fun i => p * i) he (show t = 1 / 4 + ε from rfl)
      (show ε * s.card = C from div_mul_cancel₀ _ (by exact_mod_cast hd.ne'))
      (fun i _ => modeWeight_bounds k i) hf hl (by linarith only [hbad]))

end Lower

/-- The finite saving with d = ceil(degree / 2). -/
theorem verified_gap_estimate : GapEstimate := by
  intro N hn T hc hns d hl hu hd
  have hcard : (reps T).card = d := by have := reps_degree T; omega
  have hd0 : 0 < (reps T).card := by
    rw [hcard]
    by_contra! hh
    have e : d = 0 := by omega
    norm_num [e] at hd
  by_contra! hh
  obtain ⟨p, hp, hs⟩ := stable_of_large_mass (reps_separated hc hns) hd0
    (C:=Real.log d / 10000) (by rw [hcard]) hd (by rw [hcard]; exact hh)
  exact hns p hp hs

theorem additive_lower {T : Finset (ZMod n)}
    (hc : (circulant T).Connected) (hs : ∀ p, p ≠ 0 → ¬ Stable T p)
    {d : ℕ} (hl : (circulant T).degree 0 ≤ 2 * d)
    (hu : 2 * d ≤ (circulant T).degree 0 + 1) (hd : 2 ≤ Real.log d / 10000) :
    (n : ℝ) < 2 ^ (circulant T).degree 0 * (d : ℝ) ^ (-(2 : ℝ) / 10000) :=
  gap_bound_rpow verified_gap_estimate hc hs hl hu hd

theorem additive_lower_explicit (hn : 2 * Real.exp 20000 ≤ Real.logb 2 n) :
    Real.log (Real.logb 2 n / 2) / (5000 * Real.log 2) < degreeLogGap n :=
  gap_explicit verified_gap_estimate hn

open Filter in
theorem degreeLogGap_tendsto : Tendsto degreeLogGap atTop atTop :=
  gap_tendsto verified_gap_estimate

end Twist
