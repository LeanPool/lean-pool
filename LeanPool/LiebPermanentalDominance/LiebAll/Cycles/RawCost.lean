/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.GainCost
import Mathlib.Tactic.FieldSimp

/-! # The reserve ratio at the lower end of a bin -/

public section

namespace LiebAll.Cycles.Width

open Rank Finset

variable {i : ℕ} {e : Levels} {v : Prices} {f : ℕ → ℚ}

/-- The reflected site height used by the negative part of the cost. -/
@[expose] def shifted (q i : ℕ) (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  (↑(q+(q-i)+j:ℕ):ℚ) - f j

theorem Heights.shifted_pos (hf : Heights v i f) (hR : v.R < v.q) :
    Positive i (shifted v.q i f) := by
  intro j hj
  exact sub_pos.mpr ((hf.upper j hj).trans_lt (by exact_mod_cast
    (show v.q-i+v.R < v.q+(v.q-i)+j by omega)))

private theorem rawSite_eq (h : e.basic v i = true) (hR : v.R < v.q) (j : ℕ) :
    (rawSite v e i j:ℚ) = shifted v.q i (e.value (v.R+1)) j * e.den := by
  have hd := (Levels.basic_ok h).1
  have he := (Levels.entry_ok h (v.R+1) j).2.trans
    (Nat.mul_le_mul_right e.den (show v.q-i+v.R ≤ v.q+(v.q-i)+j by omega))
  rw [rawSite,Nat.cast_sub he,shifted,Levels.value,Nat.cast_mul,sub_mul,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr hd).ne']

private theorem simple_block (h : e.basic v i = true) (hR : v.R < v.q)
    (hi : i ≤ v.q) (he : integral e = true) (a : ℕ) :
    (down (2*v.q-1-e.head/e.den+a) i : ℚ) =
      ∏ j ∈ range i, (shifted v.q i (e.value (v.R+1)) j + a) := by
  have hh := Levels.integral_le h
  rw [down_eq (by omega), ← prod_range_reflect
    (fun j => shifted v.q i (e.value (v.R+1)) j + a) i]
  apply prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [shifted, Levels.integral_value h he, ← Nat.cast_sub (by omega),
    ← Nat.cast_sub (by omega), ← Nat.cast_add]
  exact_mod_cast (by omega :
    2*v.q-1-e.head/e.den+a-j = v.q+(v.q-i)+(i-1-j)-e.head/e.den+a)

theorem raw_eq (h : e.basic v i = true) (hR : v.R < v.q) (hi : i ≤ v.q) :
    ∃ c : ℚ, 0 < c ∧
      (raw v i e).1 = c * down v.q i *
        ∏ j ∈ range i, (shifted v.q i (e.value (v.R+1)) j + ↑(v.R+v.q:ℕ)) ∧
      (raw v i e).2 = c * up v.R i * ∏ j ∈ range i, shifted v.q i (e.value (v.R+1)) j := by
  unfold raw
  split
  · rename_i he
    refine ⟨1,zero_lt_one,?_,?_⟩
    · have hh := Levels.integral_le h
      simp only [Nat.cast_mul,one_mul]
      rw [← simple_block h hR hi he (v.R+v.q),
        show v.R+3*v.q-1-e.head/e.den = 2*v.q-1-e.head/e.den+(v.R+v.q) by omega]
    have hb := simple_block h hR hi he 0
    simp only [Nat.cast_zero,add_zero] at hb
    simp only [Nat.cast_mul,hb,one_mul]
  have hd := (Levels.basic_ok h).1
  refine ⟨(e.den:ℚ)^i,by positivity,?_,?_⟩
  · simp only [rawSlow,Nat.cast_mul,block_prod,Nat.cast_add,rawSite_eq h hR]
    rw [← show ∏ _ ∈ range i, (e.den:ℚ) = e.den^i by simp,
      mul_comm _ (down v.q i:ℚ), mul_assoc (down v.q i:ℚ), ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro j _
    ring
  simp only [rawSlow,Nat.cast_mul,block_prod,rawSite_eq h hR]
  rw [← show ∏ _ ∈ range i, (e.den:ℚ) = e.den^i by simp,
    mul_comm _ (up v.R i:ℚ), mul_assoc (up v.R i:ℚ), mul_comm (∏ _ ∈ range i, (e.den:ℚ)),
    ← prod_mul_distrib]

theorem Heights.ratio_le (hf : Heights v i f) (hR : v.R < v.q)
    {j : ℕ} (hD : 0 < v.D) (ht : e.testLow v i j = true)
    (hlo : (↑(i * j : ℕ) : ℚ) ≤ (∑ s ∈ range i, f s) * v.D) :
    let u := e.value (v.R+1)
    (∏ s ∈ range i, shifted v.q i f s / (shifted v.q i f s + ↑(v.R+v.q:ℕ))) ≤
      ∏ s ∈ range i, shifted v.q i u s / (shifted v.q i u s + ↑(v.R+v.q:ℕ)) := by
  intro u
  let x s := shifted v.q i f (i-1-s)
  let y s := shifted v.q i u (i-1-s)
  rw [← prod_range_reflect (fun s => shifted v.q i f s / _) i,
    ← prod_range_reflect (fun s => shifted v.q i u s / _) i]
  by_cases hi : i = 0
  · simp [hi]
  apply ratioProd_le (x := x) (y := y) (Nat.cast_nonneg _)
  · intro a ha
    exact hf.shifted_pos hR _ (by omega)
  · intro a ha b hb hab
    have ha' : i-1-b ≤ i-1-a := by omega
    have hu : Antitone u := Levels.anti (Bool.and_eq_true_iff.mp ht).1 _
    exact sub_le_sub (Nat.cast_le.mpr (Nat.add_le_add_left ha' _)) (hu ha')
  intro a ha
  simp only [x,y,shifted,sum_sub_distrib]
  apply sub_le_sub le_rfl
  rw [sum_Ico_reflect u a (by omega : i ≤ i-1+1),
    sum_Ico_reflect f a (by omega : i ≤ i-1+1), Nat.sub_add_cancel (by omega : 1 ≤ i),
    Nat.sub_self, Nat.Ico_zero_eq_range]
  exact hf.low hD ht hlo _ (Nat.sub_le _ _)

end LiebAll.Cycles.Width
