/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Square.Packing
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Square exposure

Block counts and exposure asymptotics on the square grid.
-/

@[expose] public section

open Filter
open scoped Topology
namespace C185Square

theorem blocks_grow (m : ℕ) : Tendsto (fun N => blocks N m) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k*(m+1)+m)] with N hN
  have hq : k ≤ strips N m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hs : 1 ≤ starts N m := by dsimp [starts]; omega
  exact hq.trans (by simpa [blocks] using Nat.mul_le_mul_left (strips N m) hs)

/-- Two elementary boundary losses: the horizontal integer remainder and
the diagonal end strip. No uniformity in the fixed block length is needed. -/
theorem block_exposure (m : ℕ) {s : ℕ → ℝ} {B : ℝ}
    (hs : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    Tendsto (fun N => (blocks N m : ℝ)*(s N)^4) atTop (𝓝 (B^2/(m+1))) := by
  have hsq : Tendsto (fun N => s N ^ 2) atTop (𝓝 0) := by simpa using hs.pow 2
  have hup : Tendsto (fun N : ℕ => ((N:ℝ)+1)*s N^2) atTop (𝓝 B) := by
    simpa only [add_mul,one_mul,add_zero] using hB.add hsq
  have hlo : Tendsto (fun N : ℕ => ((N:ℝ)-(m:ℝ))*s N^2) atTop (𝓝 B) := by
    simpa only [sub_mul,mul_zero,sub_zero] using hB.sub (hsq.const_mul (m:ℝ))
  have hst : Tendsto (fun N => (starts N m:ℝ)*s N^2) atTop (𝓝 B) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    · filter_upwards [eventually_ge_atTop m] with N hN
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simp only [starts,Nat.cast_sub (by omega : m ≤ N+1),Nat.cast_add,Nat.cast_one]
      linarith
    · exact Eventually.of_forall fun N => mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le (N+1) m) (sq_nonneg _)
  have hq : Tendsto (fun N => ((strips N m:ℝ)*(m+1))*s N^2) atTop (𝓝 B) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
    · intro N
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have ha := Nat.mod_add_div (N+1) (m+1)
      have hb := Nat.mod_lt (N+1) (Nat.succ_pos m)
      have hc : N ≤ strips N m*(m+1)+m  := calc
        N ≤ N+1 := by omega
        _ = strips N m*(m+1)+(N+1)%(m+1) := by simpa [strips,Nat.mul_comm,Nat.add_comm] using
            ha.symm
        _ ≤ _ := Nat.add_le_add_left (Nat.le_of_lt_succ hb) (strips N m*(m+1))
      have hd : (N:ℝ) ≤ (strips N m:ℝ)*(m+1)+m := by exact_mod_cast hc
      linarith
    · intro N
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast Nat.div_mul_le_self (N+1) (m+1)
  have hf := (hq.mul hst).div_const ((m:ℝ)+1)
  have hden : (m:ℝ)+1 ≠ 0 := by positivity
  convert hf using 1
  · ext N
    simp only [blocks,Nat.cast_mul]
    field_simp [hden]
  · simp [sq]

end C185Square
