/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterArc

/-! # [Jas26b, Lemma 6.1(a),(d) and Lemma 6.9(d)] at the center of a satellite component -/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Center.Data
open MLC.Pick
variable {C : ℝ}

/-- a point of the lifted arm that is not in `D_a` has a cusp height between absolute bounds -/
theorem thick_height (hC : 1 ≤ C) {a : ℝ} (ha : 1 ≤ a) : ∃ b Q : ℝ, 0 < b ∧ ∀ (D : Data C) (i : ℤ)
    (s : ℝ), 0 < s → s ≤ 1 →
    1 - ‖D.arm i s‖ ≤ a / D.k → b ≤ (D.zz i (Complex.I * s)).im ∧ (D.zz i (Complex.I * s)).im ≤ Q
        := by
  obtain ⟨C₈, hC₈, h68⟩ := lemma_6_8 hC
  obtain ⟨A, hA, hst⟩ := arm_start hC
  obtain ⟨K, hK, h69⟩ := lemma_6_9b hC
  refine ⟨1 / (C₈ * K ^ 2 * a), 2 * A * C₈, by positivity, fun D i s hs hs1 hu => ?_⟩
  have hk := D.k_pos
  have hy := D.y_pos i
  obtain ⟨hy1, hy2⟩ := (h68 D).2.2 i
  have hz : 0 < (D.zz i (Complex.I * s)).im := by
    have := D.zz_im i (ζ := Complex.I * s) (by simpa using hs); simp at this; linarith
  obtain ⟨-, h1, h2, -⟩ := cay_add (D.norm_η i) hy hz
  have hu1 : ‖D.arm i s‖ < 1 := D.arm_lt i hs
  have h3 := h69 D i s hs
  -- the deficit is at least `1 / (A k)`
  have hdef : 1 / (A * D.k) ≤ 1 - ‖D.arm i s‖ := by
    obtain ⟨j, s', h4, h5, h6⟩ := dyadic hs hs1
    have h7 : ‖D.arm i s‖ ≤ ‖D.arm i s'‖ := by
      rw [h6, ← D.R_iter_arm i (by linarith) j]
      have : ∀ j : ℕ, ‖(D.R i)^[j] (D.arm i s')‖ ≤ ‖D.arm i s'‖ := fun j => by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          have hlt := ih.trans_lt (D.arm_lt i (by linarith : 0 < s'))
          rw [(D.dslope_facts i).2.2, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) ((D.dslope_facts i).2.1 _ hlt)).trans ih
      exact this j
    linarith [(hst D i s' h4 h5).2]
  change ‖D.η i - D.arm i s‖ * _ = _ at h1
  change (1 - ‖D.arm i s‖ ^ 2) * _ = _ at h2
  rw [norm_sub_rev] at h1
  set u := D.arm i s
  set w := ‖D.zz i (Complex.I * s) + Complex.I * D.y i‖
  set Z := (D.zz i (Complex.I * s)).im
  set δ := 1 - ‖u‖ with hδ
  have hδ0 : 0 < δ := by linarith
  have hw0 : 0 ≤ w := norm_nonneg _
  have hηu : δ ≤ ‖u - D.η i‖ := by
    have := norm_sub_norm_le (D.η i) u; rw [D.norm_η, norm_sub_rev] at this; exact this
  have hsq : 1 - ‖u‖ ^ 2 = δ * (1 + ‖u‖) := by rw [hδ]; ring
  have hun := norm_nonneg u
  constructor
  · -- `2 y ≤ K δ w`, `δ w² ≤ 4 y Z`
    have h4 : 2 * D.y i ≤ K * δ * w := by rw [← h1]; gcongr
    have h5 : δ * w ^ 2 ≤ 4 * D.y i * Z := by
      rw [← h2, hsq]; have : 0 ≤ δ * w ^ 2 := by positivity
      nlinarith
    have h6 : w ≤ 2 * K * Z := by
      have h7 : 2 * D.y i * w ≤ 2 * D.y i * (2 * K * Z) := by
        calc 2 * D.y i * w ≤ K * δ * w * w := by gcongr
          _ = K * (δ * w ^ 2) := by ring
          _ ≤ K * (4 * D.y i * Z) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left h7 (by positivity)
    have h8 : 2 / (C₈ * D.k) ≤ K * (a / D.k) * (2 * K * Z) := by
      calc 2 / (C₈ * D.k) = 2 * (1 / (C₈ * D.k)) := by ring
        _ ≤ 2 * D.y i := by gcongr
        _ ≤ K * δ * w := h4
        _ ≤ _ := by gcongr
    have h9 : K * (a / D.k) * (2 * K * Z) = 2 * K ^ 2 * a * Z / D.k := by ring
    rw [h9, div_le_div_iff₀ (by positivity) hk] at h8
    rw [div_le_iff₀ (by positivity)]
    have h10 : 2 * D.k ≤ 2 * D.k * (Z * (C₈ * K ^ 2 * a)) := by linarith
    have := le_of_mul_le_mul_left (by linarith : 2 * (D.k : ℝ) * 1 ≤ 2 * D.k * (Z * (C₈ * K ^ 2 *
        a))) (by positivity)
    exact this
  · -- `Z ≤ 2 y / δ`
    have h4 : δ * w ≤ 2 * D.y i := by rw [← h1]; gcongr
    have h5 : δ * (4 * D.y i * Z) ≤ 4 * D.y i * (2 * D.y i) := by
      rw [← h2, hsq]
      have e1 : (δ * w) ^ 2 ≤ (2 * D.y i) ^ 2 := by gcongr
      have e2 : 0 ≤ (δ * w) ^ 2 := by positivity
      nlinarith
    have h6 : δ * Z ≤ 2 * D.y i := le_of_mul_le_mul_left (by linarith : 4 * D.y i * (δ * Z)
        ≤ 4 * D.y i * (2 * D.y i)) (by positivity)
    have h7 : 1 / (A * D.k) * Z ≤ 2 * (C₈ / D.k) := by
      calc 1 / (A * D.k) * Z ≤ δ * Z := by gcongr
        _ ≤ 2 * D.y i := h6
        _ ≤ _ := by gcongr
    have h8 : Z / (A * D.k) ≤ 2 * C₈ / D.k := by convert h7 using 1 <;> ring
    rw [div_le_div_iff₀ (by positivity) hk] at h8
    exact le_of_mul_le_mul_right (by linarith : Z * D.k ≤ 2 * A * C₈ * D.k) hk

/-- the logarithm `τ` is bounded for internal moduli at most `1/2` -/
theorem tau_bound (hC : 1 ≤ C) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (D : Data C) (i : ℤ) (t : ℂ), ‖t‖ ≤ 1 / 2 → ‖D.τ i t‖ ≤ Q :=
  by
  obtain ⟨C₈, hC₈, h68⟩ := lemma_6_8 hC
  refine ⟨20 * (110 * (1 + C₈) + 2), by linarith, fun D i t ht => ?_⟩
  have hk1 : (1 : ℝ) ≤ D.k := by have := D.two_le; exact_mod_cast (by omega : 1 ≤ D.k)
  have hy : D.y i ≤ C₈ := ((h68 D).2.2 i).2.trans (div_le_self (by linarith) hk1)
  have h1 := D.Z_bound i hy
  have h2 : ‖D.τ i (1 / 2)‖ ≤ 110 * (1 + C₈) + 1 :=
    by
    have e : D.τ i (1 / 2) = D.Z i - Complex.I * (Real.log 2 / (2 * π) : ℝ) := by rw [Z]; ring
    rw [e]; refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul, Complex.norm_I, one_mul, norm_real,
      Real.norm_of_nonneg (by linarith [s₀_bounds.1])];
    exact s₀_bounds.2
  have h3 : ‖D.τ i 0‖ ≤ 4 * (110 * (1 + C₈) + 1 + 1 / 10) + 1 / 10 :=
    by
    have :=
      harnack_im (D.τ_diff i) (D.τ_im i) (δ := 1 / 10) (by norm_num) (u := 0) (v := 1 / 2)
        (by simp) (by norm_num)
    have e : ‖φ (1 / 2) 0‖ = 1 / 2 := by simp [φ]
    rw [e] at this
    refine this.trans ?_
    norm_num; linarith
  have h4 :=
    harnack_im (D.τ_diff i) (D.τ_im i) (δ := 1 / 10) (by norm_num) (u := t) (v := 0)
      (by linarith) (by simp)
  have e : ‖φ 0 t‖ = ‖t‖ := by simp [φ]
  rw [e] at h4
  have h5 : 2 / (1 - ‖t‖) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h6 :
    (‖D.τ i 0‖ + 1 / 10) * (2 / (1 - ‖t‖)) ≤
      (4 * (110 * (1 + C₈) + 1 + 1 / 10) + 1 / 10 + 1 / 10) * 4 :=
    mul_le_mul (by linarith) h5 (div_nonneg (by norm_num) (by linarith)) (by positivity)
  linarith

end MLC.Center.Data
