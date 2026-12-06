/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Complete.Limit

/-!
# Exposure in complete
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace C185Complete
theorem copies_grow (q : ℕ) (hq : 21 ≤ q) : Tendsto (fun N => copies N q) atTop atTop := by
  apply tendsto_atTop.mpr; intro k
  filter_upwards [eventually_ge_atTop (40+(k+2)*q+q)] with N h
  have pos : 0<q := by omega
  have x : k+2 ≤ R N q := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have y : 1 ≤ N-q := by omega
  unfold copies
  exact (show k≤R N q-1 by omega).trans (by simpa using Nat.mul_le_mul_left (R N q-1) y)

theorem critical_exposure (q : ℕ) (hq : 21 ≤ q) {s : ℕ → ℝ} {B : ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    Tendsto (fun N => (copies N q : ℝ)*(s N)^4) atTop (𝓝 (B^2/q)) := by
  have sqs : Tendsto (fun N => (s N)^2) atTop (𝓝 0) := by simpa using hs.pow 2
  have qpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have lower (d : ℝ) : Tendsto (fun N : ℕ => ((N:ℝ)-d)*(s N)^2) atTop (𝓝 B) := by
    simpa only [sub_mul,mul_zero,sub_zero] using hB.sub (sqs.const_mul d)
  have A : Tendsto (fun N => ((R N q-1 : ℕ):ℝ)*q*(s N)^2) atTop (𝓝 B) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lower (40+2*(q:ℝ))) hB
    · filter_upwards [eventually_ge_atTop (40+q)] with N big
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have P : 1≤R N q := (Nat.le_div_iff_mul_le (by omega : 0<q)).mpr (by omega)
      have rem := Nat.mod_lt (N-40) (by omega : 0<q)
      have divi := Nat.div_add_mod (N-40) q
      change q*R N q+(N-40)%q=N-40 at divi
      rw [Nat.mul_comm q] at divi
      have n : N ≤ R N q*q+40+q := by omega
      have nd : (N:ℝ) ≤ (R N q :ℝ)*q+40+q := by exact_mod_cast n
      rw [Nat.cast_sub P,Nat.cast_one,sub_mul,one_mul];linarith
    · exact Eventually.of_forall fun N => mul_le_mul_of_nonneg_right (by
        exact_mod_cast (Nat.mul_le_mul_right q (Nat.sub_le (R N q) 1)).trans
          ((Nat.div_mul_le_self (N-40) q).trans (Nat.sub_le ..))) (sq_nonneg _)
  have D : Tendsto (fun N => ((N-q : ℕ):ℝ)*(s N)^2) atTop (𝓝 B) := by
    apply (lower (q:ℝ)).congr'
    filter_upwards [eventually_ge_atTop q] with N hn
    rw [Nat.cast_sub hn]
  have T := (A.mul D).div_const (q:ℝ)
  rw [←sq] at T
  apply T.congr' (Eventually.of_forall fun N => ?_)
  unfold copies; push_cast; field_simp [qpos.ne']
end C185Complete
