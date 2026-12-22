/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_8.ChoiceNum

/-! # Constants for the cases of the choices argument -/

@[expose] public section

noncomputable section

namespace Halving
namespace Prop38

theorem c_F1 {d L K n Cs Cc δ : ℝ} (hK : 0 < K) (hL : 0 ≤ L) (hδ : 0 < δ) (hCc : 0 < Cc)
    (hn : n ≤ Cs * (L / K)) (hCsCcδ : Cs * Cc * δ ≤ (1 - d) ^ 2 / 48) :
    n * (Cc * (δ * K)) ≤ (1 - d) ^ 2 / 48 * L := by
  have h1 := mul_le_mul_of_nonneg_right hn (show 0 ≤ Cc * (δ * K) by positivity)
  have e : Cs * (L / K) * (Cc * (δ * K)) = Cs * Cc * δ * L := by field_simp
  have h2 := mul_le_mul_of_nonneg_right hCsCcδ hL
  linarith only [h1, e, h2]

theorem c_F3' {d L n Lc : ℝ} (hn : 0 ≤ n) (F3 : |Lc| * n ≤ (1 - d) ^ 2 / 48 * L) :
    n * Lc ≤ (1 - d) ^ 2 / 48 * L := by
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self Lc) hn
  linarith only [h1, F3]

theorem c_hΛ0 {L0 ν Cc Λ : ℝ} (hΛ : Λ = L0 + ν + Cc + 1) (hν : 0 < ν) (hCc0 : 0 < Cc) :
    L0 ≤ Λ := by
  rw [hΛ]; linarith only [hν, hCc0]

theorem c_hΛ {L0 ν Cc Λ δ K : ℝ} (hΛ : Λ = L0 + ν + Cc + 1) (hδ1 : δ ≤ 1) (hCc0 : 0 < Cc)
    (hKr : 0 < K) : L0 * K + ν * K + (Cc + 1) * (δ * K) ≤ Λ * K := by
  rw [hΛ]
  have h1 := mul_le_mul_of_nonneg_left hδ1 (show 0 ≤ Cc + 1 by linarith only [hCc0])
  have h2 := mul_le_mul_of_nonneg_right h1 hKr.le
  linarith only [h2]

theorem c_hc1 {d L s n Cc δ K : ℝ} {b0 : ℕ} (hs4 : 2 * s ≤ (1 - d) * L / 32)
    (F1 : n * (Cc * (δ * K)) ≤ (1 - d) ^ 2 / 48 * L)
    (F2 : 2 * ((b0 : ℝ) + 1) * n ≤ (1 - d) ^ 2 / 48 * L)
    (hβL : (1 - d) ^ 2 / 48 * L ≤ (1 - d) * L / 96) (hβL0 : 0 ≤ (1 - d) * L) :
    (1 - d) * L / 32 + 2 * s + n * (Cc * (δ * K) + 2 * ((b0 : ℝ) + 1)) ≤
      (1 - (1 + d) / 2) * L / 4 := by
  have e : n * (Cc * (δ * K) + 2 * ((b0 : ℝ) + 1)) = n * (Cc * (δ * K)) + 2 * ((b0 : ℝ) +
      1) * n := by
    ring
  rw [e]
  linarith only [hs4, F1, F2, hβL, hβL0]

theorem c_hc2 {d L s n Cc δ K q ϑ ε52 Cq Cv C8 : ℝ} {b0 : ℕ} (hd : d < 1) (hn : 0 ≤ n)
    (hs0 : 0 ≤ s) (hCc0 : 0 < Cc) (hδK : 0 < δ * K) (hL : 0 ≤ L) (hϑ0 : 0 < ϑ)
    (hq1q : 1 / q = d - ϑ) (hϑ1 : ϑ ≤ (1 - d) ^ 2 / 48) (hε52 : ε52 ≤ (1 - d) ^ 2 / 48)
    (F1 : n * (Cc * (δ * K)) ≤ (1 - d) ^ 2 / 48 * L)
    (F2 : 2 * ((b0 : ℝ) + 1) * n ≤ (1 - d) ^ 2 / 48 * L)
    (F3' : n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) ≤ (1 - d) ^ 2 / 48 * L)
    (hs3 : 3 * s ≤ (1 - d) ^ 2 / 48 * L) :
    (d - 1 / q) * L + d * (n * (Cc * (δ * K) + 2 * ((b0 : ℝ) + 1)) + s)
      + ε52 * L + (n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) + (1 + 1 / q) * s)
      ≤ (1 - d) * ((1 - (1 + d) / 2) * L / 4) := by
  have e : n * (Cc * (δ * K) + 2 * ((b0 : ℝ) + 1)) = n * (Cc * (δ * K)) + 2 * ((b0 : ℝ) +
      1) * n := by
    ring
  rw [e, hq1q]
  have h1 : d * (n * (Cc * (δ * K)) + 2 * ((b0 : ℝ) + 1) * n + s) ≤
      n * (Cc * (δ * K)) + 2 * ((b0 : ℝ) + 1) * n + s :=
    mul_le_of_le_one_left (by positivity) hd.le
  have h2 : (d - (d - ϑ)) * L ≤ (1 - d) ^ 2 / 48 * L := by
    rw [show d - (d - ϑ) = ϑ by ring]
    exact mul_le_mul_of_nonneg_right hϑ1 hL
  have h3 : ε52 * L ≤ (1 - d) ^ 2 / 48 * L := mul_le_mul_of_nonneg_right hε52 hL
  have h4 : (1 + (d - ϑ)) * s ≤ 2 * s := by
    have h6 := mul_le_mul_of_nonneg_right (show 1 + (d - ϑ) ≤ 2 by linarith only [hd, hϑ0]) hs0
    linarith only [h6]
  have h5 : (1 - d) * ((1 - (1 + d) / 2) * L / 4) = 6 * ((1 - d) ^ 2 / 48 * L) := by ring
  rw [h5]
  linarith only [h1, h2, h3, h4, F1, F2, F3', hs3]

theorem c_hthr {c2 Cc δ K ct : ℝ} (hc2 : 0 < c2) (hCc0 : 0 < Cc) (hct0 : 0 < ct) (hKr : 0 < K)
    (hδb : δ ≤ ct / (4 * c2 * Cc)) : c2 * (Cc * (δ * K) / 2) < ct * K / 6 := by
  have h1 : c2 * Cc * δ ≤ ct / 4 := by
    have := mul_le_mul_of_nonneg_left hδb (show 0 ≤ c2 * Cc by positivity)
    have e : c2 * Cc * (ct / (4 * c2 * Cc)) = ct / 4 := by field_simp
    linarith only [this, e]
  have h2 := mul_le_mul_of_nonneg_right h1 hKr.le
  have h3 : 0 < ct * K := by positivity
  have e1 : c2 * (Cc * (δ * K) / 2) = c2 * Cc * δ * K / 2 := by ring
  rw [e1]
  linarith only [h2, h3]

theorem c_hq' {d L K η η1 ϑ q ρD Db : ℝ} (hd : d < 1) (hL : 0 ≤ L) (hϑ0 : 0 < ϑ)
    (hWeq : Db * (L / K) = ρD * L) (hq1q : 1 / q = d - ϑ) (hη2 : η ≤ 1 / 2)
    (hϑ2 : ϑ ≤ η1 * ρD / 2) :
    (d - 1 / q) * ((1 + d) / 2 * L + η * L) ≤ η1 * (Db * (L / K)) := by
  rw [hWeq, hq1q, show d - (d - ϑ) = ϑ by ring]
  have h1 : (1 + d) / 2 * L + η * L ≤ 2 * L := by
    have a1 := mul_le_mul_of_nonneg_right hη2 hL
    have a2 := mul_le_mul_of_nonneg_right (show (1 + d) / 2 ≤ 1 by linarith only [hd]) hL
    linarith only [a1, a2, hL]
  have h2 := mul_le_mul_of_nonneg_left h1 hϑ0.le
  have h3 := mul_le_mul_of_nonneg_right hϑ2 hL
  linarith only [h2, h3]

theorem c_he1 {d L K s η ε52 τ ρD Db : ℝ} (hd0 : 0 < d) (hβ0 : 0 < 1 - d) (hL0 : 0 < L)
    (hWeq : Db * (L / K) = ρD * L) (hε52 : ε52 ≤ τ * ρD / 3) (hη3 : η ≤ τ * ρD / 1152)
    (hs2 : (2 : ℝ) ^ (-s) ≤ τ * ρD / 144) :
    Packing.errorEq57 d (ε52 * L) (12 * L) s ((1 - d) * L / 32) (η * L) ≤ τ * (Db * (L / K)) := by
  have hL := hL0.le
  rw [hWeq]
  unfold Packing.errorEq57
  have e : η * L / ((1 - d) * L / 32) = 32 * η / (1 - d) := by field_simp
  rw [e]
  have h1 : ε52 * L ≤ τ * ρD / 3 * L := mul_le_mul_of_nonneg_right hε52 hL
  have e2 : (1 - d) * (12 * L) * (4 * (2 : ℝ) ^ (-s) + 32 * η / (1 - d)) =
      48 * (1 - d) * L * (2 : ℝ) ^ (-s) + 384 * η * L := by
    field_simp; ring
  rw [e2]
  have h2 : 48 * (1 - d) * L * (2 : ℝ) ^ (-s) ≤ τ * ρD / 3 * L := by
    have hp : (0 : ℝ) ≤ 2 ^ (-s) := by positivity
    have h48 : 48 * (1 - d) * L * (2 : ℝ) ^ (-s) ≤ 48 * L * (2 : ℝ) ^ (-s) := by
      have a1 := mul_le_mul_of_nonneg_right (show 1 - d ≤ 1 by linarith only [hd0]) hL
      have a2 := mul_le_mul_of_nonneg_right (show 48 * (1 - d) * L ≤ 48 * L by
        linarith only [a1]) hp
      linarith only [a2]
    have a3 := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 48 * L by positivity)
    linarith only [h48, a3]
  have h3 : 384 * η * L ≤ τ * ρD / 3 * L := by
    have a4 := mul_le_mul_of_nonneg_right hη3 hL; linarith only [a4]
  linarith only [h1, h2, h3]

theorem c_he2 {L K n Cs τ ρD Db : ℝ} {b0 : ℕ} (hn : n ≤ Cs * (L / K)) (hK : 0 < K) (hL : 0 ≤ L)
    (hWeq : Db * (L / K) = ρD * L) (kK3 : (Real.logb 2 12 + 2 * b0) * Cs ≤ τ * ρD * K) :
    n * (Real.logb 2 12 + 2 * b0) ≤ τ * (Db * (L / K)) := by
  rw [hWeq]
  have := lin_nL (c := Real.logb 2 12 + 2 * b0) (t := τ * ρD) (by
    have := Real.logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ 12 by norm_num)
    positivity) hn hK hL kK3
  linarith only [this, mul_comm n (Real.logb 2 12 + 2 * b0)]

theorem c_heB {L K n Cs τ ρD Db EB : ℝ} (hEB0 : 0 ≤ EB) (hn : n ≤ Cs * (L / K)) (hK : 0 < K)
    (hL : 0 ≤ L) (hWeq : Db * (L / K) = ρD * L) (kK4 : EB * Cs ≤ τ * ρD * K) :
    n * EB ≤ τ * (Db * (L / K)) := by
  rw [hWeq]
  have := lin_nL (t := τ * ρD) hEB0 hn hK hL kK4
  linarith only [this, mul_comm n EB]

theorem c_kgrid3 {κ Cc Cs t θ : ℝ} {Jx ND : ℕ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hCc0 : 0 < Cc)
    (hCs0 : 0 < Cs) (ht : 0 ≤ t) (hκ : 576 * κ * (1 + Real.logb 2 (1 / κ)) ≤ θ)
    (hJx : 32 / (2 : ℝ) ^ Jx ≤ θ) (hθ : θ = t / (6 * (1 + Cc) * (1 + Cs))) :
    3 * Choices.Kgrid κ Cc ND (ND + Jx) * Cs ≤ t := by
  have h1 := kgrid_real hκ0 hκ1 hCc0.le hκ hJx ND
  have h2 := mul_le_mul_of_nonneg_right h1 hCs0.le
  have e : 3 * (2 * θ * (1 + Cc)) * Cs = t * (Cs / (1 + Cs)) := by rw [hθ]; field_simp; ring
  have h3 : t * (Cs / (1 + Cs)) ≤ t := mul_le_of_le_one_right ht (by
    rw [div_le_one (by positivity)]; linarith only [])
  linarith only [h2, e, h3]

theorem c_he3a {A Cc Cs τ θA : ℝ} {Jx ND : ℕ} (hA4 : 4 ≤ A) (hCc0 : 0 < Cc) (hCs0 : 0 < Cs)
    (hτ0 : 0 < τ) (hA : 576 * (2 / A) * (1 + Real.logb 2 (1 / (2 / A))) ≤ θA)
    (hJxA : 32 / (2 : ℝ) ^ Jx ≤ θA) (hθA : θA = τ / (6 * (1 + Cc) * (1 + Cs))) :
    3 * Choices.Kgrid (2 / A) Cc ND (ND + Jx) * Cs ≤ τ := by
  have hA0 : 0 < A := by linarith only [hA4]
  have hκ0 : 0 < 2 / A := by positivity
  have hκ1 : 2 / A ≤ 1 / 2 := by rw [div_le_iff₀ hA0]; linarith only [hA4]
  exact c_kgrid3 hκ0 hκ1 hCc0 hCs0 hτ0.le hA hJxA hθA

theorem c_hu1 {κx Cc Cs ζ θx : ℝ} {Jx ND : ℕ} (hκx0 : 0 < κx) (hκx1 : κx ≤ 1 / 2)
    (hCc0 : 0 < Cc) (hCs0 : 0 < Cs) (hζ0 : 0 < ζ)
    (hκx : 576 * κx * (1 + Real.logb 2 (1 / κx)) ≤ θx) (hJxx : 32 / (2 : ℝ) ^ Jx ≤ θx)
    (hθx : θx = ζ / (36 * (1 + Cc) * (1 + Cs))) :
    3 * Choices.Kgrid κx Cc ND (ND + Jx) * Cs ≤ ζ / 6 := by
  refine c_kgrid3 hκx0 hκx1 hCc0 hCs0 (by positivity) hκx hJxx ?_
  rw [hθx]; field_simp; ring

theorem c_he3b {L K n Cs τ ρD Db C12 : ℝ} (hC12 : 1 ≤ C12) (hn : n ≤ Cs * (L / K)) (hK : 0 < K)
    (hL : 0 ≤ L) (hWeq : Db * (L / K) = ρD * L)
    (kK5 : (2 + 2 * Real.logb 2 C12) * Cs ≤ τ * ρD * K) :
    (2 + 2 * Real.logb 2 C12) * n ≤ τ * (Db * (L / K)) := by
  rw [hWeq, ← mul_assoc]
  exact lin_nL (by have h0 := Real.logb_nonneg (b := 2) (by norm_num) hC12; linarith only [h0])
    hn hK hL kK5

theorem c_he4a {L K n Cs τ ρD Db Q1 : ℝ} (hQ10 : 0 ≤ Q1) (hn : n ≤ Cs * (L / K)) (hK : 0 < K)
    (hL : 0 ≤ L) (hWeq : Db * (L / K) = ρD * L) (kK6 : Q1 * Cs ≤ τ * ρD * K) :
    n * Q1 ≤ τ * (Db * (L / K)) := by
  rw [hWeq, mul_comm, ← mul_assoc]
  exact lin_nL hQ10 hn hK hL kK6

theorem c_he4b {L K n Cs τ ρD Db c3 Cc δ αE ct c'' : ℝ} (hn0 : 0 ≤ n)
    (hn : n ≤ Cs * (L / K)) (hK : 0 < K) (hL : 0 ≤ L) (hWeq : Db * (L / K) = ρD * L)
    (hc3 : 0 < c3) (hCc0 : 0 < Cc) (hδ0 : 0 < δ) (hαE : 0 < αE) (hct0 : 0 < ct) (hτ0 : 0 < τ)
    (hρD0 : 0 < ρD)
    (hLc3 : 3 * c3 * Cc * δ * K * (1 + 4 / αE) / (2 * τ * ρD) ≤ L)
    (kK7 : 2 * c3 * Cc * Cs ≤ τ / 3 * ρD * K) (hc'' : c'' = 24 * c3 * Cc * δ / (αE * ct))
    (kK8 : c'' * Cs ≤ τ / 3 * ρD * K) :
    c3 / 2 * Cc * (δ * K + 4 * n + δ * K * ((4 / αE) * (1 + (6 / (ct * K)) *
      (n / Real.log 2)))) ≤ τ * (Db * (L / K)) := by
  rw [hWeq]
  have hl2 : 1 / 2 ≤ Real.log 2 := by have h0 := Real.log_two_gt_d9; linarith only [h0]
  have hT : δ * K * (4 / αE) * (6 / (ct * K)) * (n / Real.log 2) ≤ 48 * δ / (αE * ct) * n := by
    have h1 : n / Real.log 2 ≤ 2 * n := by
      rw [div_le_iff₀ (by linarith only [hl2])]
      have h0 := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ 2 * n by positivity)
      linarith only [h0]
    have e : δ * K * (4 / αE) * (6 / (ct * K)) * (2 * n) = 48 * δ / (αE * ct) * n := by
      field_simp; ring
    calc _ ≤ δ * K * (4 / αE) * (6 / (ct * K)) * (2 * n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := e
  have T1 : c3 / 2 * Cc * (δ * K * (1 + 4 / αE)) ≤ τ / 3 * ρD * L := by
    rw [div_le_iff₀ (by positivity)] at hLc3
    linarith only [hLc3]
  have T2 : 2 * c3 * Cc * n ≤ τ / 3 * ρD * L := by
    have h0 := lin_nL (by positivity) hn hK hL kK7
    linarith only [h0]
  have T3 : c3 / 2 * Cc * (48 * δ / (αE * ct) * n) ≤ τ / 3 * ρD * L := by
    have := lin_nL (by rw [hc'']; positivity) hn hK hL kK8
    have e : c3 / 2 * Cc * (48 * δ / (αE * ct) * n) = c'' * n := by rw [hc'']; field_simp; ring
    linarith only [this, e]
  have hT' := mul_le_mul_of_nonneg_left hT (show 0 ≤ c3 / 2 * Cc by positivity)
  have e : c3 / 2 * Cc * (δ * K + 4 * n + δ * K * ((4 / αE) * (1 + (6 / (ct * K)) *
      (n / Real.log 2)))) = c3 / 2 * Cc * (δ * K * (1 + 4 / αE)) + 2 * c3 * Cc * n +
      c3 / 2 * Cc * (δ * K * (4 / αE) * (6 / (ct * K)) * (n / Real.log 2)) := by
    ring
  rw [e]
  linarith only [T1, T2, T3, hT']

theorem c_he4c {κ c3 Cc Cs τ θκ : ℝ} {Jx ND : ℕ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2)
    (hc3 : 0 < c3) (hC7 : 7 ≤ Cc) (hCs0 : 0 < Cs) (hτ0 : 0 < τ)
    (hκ : 576 * κ * (1 + Real.logb 2 (1 / κ)) ≤ θκ) (hJxκ : 32 / (2 : ℝ) ^ Jx ≤ θκ)
    (hθκ : θκ = τ * (Cc - 1) / (3 * c3 * Cc * (1 + Cc) * (1 + Cs))) :
    c3 / 2 * Cc * (3 * Choices.Kgrid κ Cc ND (ND + Jx) / (Cc - 1)) * Cs ≤ τ := by
  have hCc0 : 0 < Cc := by linarith only [hC7]
  have h1 := kgrid_real hκ0 hκ1 hCc0.le hκ hJxκ ND
  have hC1 : 0 < Cc - 1 := by linarith only [hC7]
  have h2 : c3 / 2 * Cc * (3 * Choices.Kgrid κ Cc ND (ND + Jx) / (Cc - 1)) * Cs ≤
      c3 / 2 * Cc * (3 * (2 * θκ * (1 + Cc)) / (Cc - 1)) * Cs := by
    apply mul_le_mul_of_nonneg_right _ hCs0.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith only [h1]) hC1.le
  have e : c3 / 2 * Cc * (3 * (2 * θκ * (1 + Cc)) / (Cc - 1)) * Cs = τ * (Cs / (1 + Cs)) := by
    rw [hθκ]; field_simp
  have h3 : τ * (Cs / (1 + Cs)) ≤ τ := mul_le_of_le_one_right hτ0.le (by
    rw [div_le_one (by positivity)]; linarith only [])
  linarith only [h2, e, h3]

theorem c_he4d {c3 Cc δ K αE ct Cv τ : ℝ} (hc3 : 0 < c3) (hCc0 : 0 < Cc) (hK : 0 < K)
    (hαE : 0 < αE) (hct0 : 0 < ct) (hCv0 : 0 < Cv) (hδc : δ ≤ τ * αE * ct / (12 * c3 * Cc * Cv)) :
    c3 / 2 * Cc * (δ * K) * (4 / αE) * (6 / (ct * K)) * Cv ≤ τ := by
  have e : c3 / 2 * Cc * (δ * K) * (4 / αE) * (6 / (ct * K)) * Cv =
      12 * c3 * Cc * Cv * δ / (αE * ct) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hδc (show 0 ≤ 12 * c3 * Cc * Cv by positivity)
  have e2 : 12 * c3 * Cc * Cv * (τ * αE * ct / (12 * c3 * Cc * Cv)) = τ * (αE * ct) := by
    field_simp
  linarith only [this, e2]

theorem c_he5 {L K n Cs τ ρD Db Cv : ℝ} (hn0 : 0 ≤ n) (hn : n ≤ Cs * (L / K)) (hK : 0 < K)
    (hL : 0 ≤ L) (hWeq : Db * (L / K) = ρD * L) (kK9 : |Real.logb 2 Cv| * Cs ≤ τ * ρD * K) :
    n * Real.logb 2 Cv ≤ τ * (Db * (L / K)) := by
  rw [hWeq]
  have h1 := lin_nL (abs_nonneg _) hn hK hL kK9
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (Real.logb 2 Cv)) hn0
  linarith only [h1, h2, mul_comm n (|Real.logb 2 Cv|)]

theorem c_hsmall {d L K n Cs δ s η η1 g0 ρD Db : ℝ} (hβ0 : 0 < 1 - d) (hL0 : 0 < L)
    (hK : 0 < K) (hn : n ≤ Cs * (L / K)) (hCs0 : 0 < Cs) (hδ0 : 0 < δ)
    (hg0 : 0 < g0) (hρD0 : 0 < ρD) (hη0 : 0 < η) (hWeq : Db * (L / K) = ρD * L)
    (hs1 : (2 : ℝ) ^ (-s) ≤ g0 * ρD / (48 * (1 + Cs) * δ))
    (hη4 : η ≤ g0 * ρD * (1 - d) / (384 * (1 + Cs) * δ))
    (hη1le : η1 ≤ (1 - d) * g0 / 12) :
    (1 - d) * (δ * K * (n * (4 * (2 : ℝ) ^ (-s) + η * L / ((1 - d) * L / 32)))) +
      (η1 + η1) * (Db * (L / K)) ≤ (1 - d) * g0 / 2 * (Db * (L / K)) := by
  have hL := hL0.le
  rw [hWeq]
  have e : η * L / ((1 - d) * L / 32) = 32 * η / (1 - d) := by field_simp
  rw [e]
  have hδn : δ * K * n ≤ Cs * δ * L := by
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ δ * K by positivity)
    have e2 : δ * K * (Cs * (L / K)) = Cs * δ * L := by field_simp
    linarith only [this, e2]
  have hX : 4 * (2 : ℝ) ^ (-s) + 32 * η / (1 - d) ≤ g0 * ρD / (6 * (1 + Cs) * δ) := by
    have h1 := mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ 4 by norm_num)
    have h2 : 32 * η / (1 - d) ≤ g0 * ρD / (12 * (1 + Cs) * δ) := by
      rw [div_le_iff₀ (by linarith only [hβ0])]
      have := mul_le_mul_of_nonneg_left hη4 (show (0 : ℝ) ≤ 32 by norm_num)
      have e3 : 32 * (g0 * ρD * (1 - d) / (384 * (1 + Cs) * δ)) =
          g0 * ρD / (12 * (1 + Cs) * δ) * (1 - d) := by field_simp; ring
      linarith only [this, e3]
    have e4 : 4 * (g0 * ρD / (48 * (1 + Cs) * δ)) = g0 * ρD / (12 * (1 + Cs) * δ) := by
      field_simp; ring
    have e5 : g0 * ρD / (12 * (1 + Cs) * δ) + g0 * ρD / (12 * (1 + Cs) * δ) =
        g0 * ρD / (6 * (1 + Cs) * δ) := by field_simp; ring
    linarith only [h1, h2, e4, e5]
  have hX0 : 0 ≤ 4 * (2 : ℝ) ^ (-s) + 32 * η / (1 - d) := by positivity
  have h1 : δ * K * (n * (4 * (2 : ℝ) ^ (-s) + 32 * η / (1 - d))) ≤
      Cs * δ * L * (g0 * ρD / (6 * (1 + Cs) * δ)) := by
    rw [← mul_assoc]
    exact mul_le_mul hδn hX hX0 (by positivity)
  have h2 : Cs * δ * L * (g0 * ρD / (6 * (1 + Cs) * δ)) ≤ g0 * ρD * L / 6 := by
    have e6 : Cs * δ * L * (g0 * ρD / (6 * (1 + Cs) * δ)) =
        g0 * ρD * L / 6 * (Cs / (1 + Cs)) := by field_simp
    rw [e6]
    exact mul_le_of_le_one_right (by positivity)
      (by rw [div_le_one (by positivity)]; linarith only [])
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 1 - d by linarith only [hβ0])
  have e7 := mul_le_mul_of_nonneg_right hη1le (show 0 ≤ ρD * L by positivity)
  have e8 : (1 - d) * g0 / 2 * (ρD * L) - 2 * ((1 - d) * g0 / 12 * (ρD * L)) =
      2 * ((1 - d) * (g0 * ρD * L / 6)) := by ring
  have h8 : 0 ≤ (1 - d) * (g0 * ρD * L / 6) := by positivity
  linarith only [h3, e7, e8, h8]

theorem c_hu2 {Cc Cs ζ ν K : ℝ} {kν : ℕ} (hCc0 : 0 < Cc) (hCs0 : 0 < Cs)
    (hkν : (2 : ℝ) ^ (-(kν : ℝ)) ≤ ζ / (18 * Cc * Cs)) (kK10 : (kν : ℝ) ≤ ν / 3 * K) :
    3 * Cc * Cs * (2 : ℝ) ^ (-(ν * K / 3)) ≤ ζ / 6 := by
  have h1 : (2 : ℝ) ^ (-(ν * K / 3)) ≤ 2 ^ (-(kν : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [kK10])
  have h2 := h1.trans hkν
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * Cc * Cs by positivity)
  have e : 3 * Cc * Cs * (ζ / (18 * Cc * Cs)) = ζ / 6 := by field_simp; ring
  linarith only [h3, e]

theorem c_hu3 {Cc Cv ζ ν K ρD δ Db : ℝ} (hCc0 : 0 < Cc) (hCv0 : 0 < Cv) (hν : 0 < ν) (hK : 0 < K)
    (hDb : Db = ρD * K) (hρDδ : ρD ≤ δ) (hδd : δ ≤ ζ * ν / (18 * Cc * Cv)) :
    3 * Cc * Cv * Db / (ν * K) ≤ ζ / 6 := by
  rw [hDb]
  have e : 3 * Cc * Cv * (ρD * K) / (ν * K) = 3 * Cc * Cv * ρD / ν := by field_simp
  rw [e, div_le_iff₀ hν]
  have h1 := mul_le_mul_of_nonneg_left (hρDδ.trans hδd) (show 0 ≤ 3 * Cc * Cv by positivity)
  have e2 : 3 * Cc * Cv * (ζ * ν / (18 * Cc * Cv)) = ζ / 6 * ν := by field_simp; ring
  linarith only [h1, e2]

theorem c_hu4 {Cc Cs ζ ε71 : ℝ} (hCc0 : 0 < Cc) (hCs0 : 0 < Cs) (hζ0 : 0 < ζ)
    (hε71 : ε71 = ζ / (6 * Cc * (1 + Cs))) : Cc * Cs * ε71 ≤ ζ / 6 := by
  have e : Cc * Cs * ε71 = ζ / 6 * (Cs / (1 + Cs)) := by rw [hε71]; field_simp
  rw [e]
  exact mul_le_of_le_one_right (by positivity)
    (by rw [div_le_one (by positivity)]; linarith only [])

theorem c_hu6 {Cs CB ζ ρD K Db : ℝ} (hρD0 : 0 < ρD) (hK : 0 < K) (hζ0 : 0 < ζ)
    (hDb : Db = ρD * K) (kK11 : 12 * Cs * (1 + CB) ≤ ζ * ρD * K) :
    Cs * (1 + CB) / (Db * Real.log 2) ≤ ζ / 6 := by
  rw [hDb]
  have hl2 : 1 / 2 ≤ Real.log 2 := by have h0 := Real.log_two_gt_d9; linarith only [h0]
  rw [div_le_iff₀ (by have := Real.log_pos one_lt_two; positivity)]
  have h1 := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ ζ / 6 * (ρD * K) by positivity)
  linarith only [h1, kK11]

theorem c_hη13 {η1 τ : ℝ} (hτ : τ = η1 / 9) (hη1b : η1 ≤ 1 / 4) : η1 + 3 * τ ≤ 1 := by
  rw [hτ]; linarith only [hη1b]

theorem c_hτη {η1 τ : ℝ} (hτ : τ = η1 / 9) : 9 * τ ≤ η1 := by
  rw [hτ]; linarith only []

end Prop38
end Halving
