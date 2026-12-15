/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.LaguerreMatrixElements

/-! C182 Appendix B, the geometric square-tail estimate for every bounded-degree
input. The matrix elements are the actual half-line integrals identified in
LaguerreMatrixElements. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators
namespace U22V.Laguerre

/-- A finite ordinary Laguerre superposition. -/
def packet {n : ℕ} (c : Fin (n + 1) → ℂ) (t : ℝ) : ℂ :=
  ∑ j, c j * ordinary j.val t

/-- Output Laguerre coefficient after modulation of the input packet. -/
def packetCoeff {n : ℕ} (σ : ℝ) (c : Fin (n + 1) → ℂ) (l : ℕ) : ℂ :=
  ∑ j, c j * coeff σ l j.val

/-- The superposition coefficient is the weighted Hermitian integral against
the output basis function. -/
theorem packetCoeff_eq_integral {n : ℕ} (σ : ℝ) (c : Fin (n + 1) → ℂ) (l : ℕ) :
    packetCoeff σ c l = ∫ t : ℝ in Ioi 0, Complex.exp (-((1:ℂ)+I*σ)*t) *
      (starRingEnd ℂ) (ordinary l t) * packet c t := by
  simp_rw [conj_ordinary]
  let w (t : ℝ) := Complex.exp (-((1:ℂ)+I*σ)*t)
  have he (t : ℝ) : w t * ordinary l t * packet c t =
      ∑ j, c j * (w t * ordinary l t * ordinary (j:ℕ) t) := by
    rw [packet, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  change packetCoeff σ c l = ∫ t : ℝ in Ioi 0, w t * ordinary l t * packet c t
  simp_rw [he]
  rw [integral_finsetSum]
  · unfold packetCoeff
    apply Finset.sum_congr rfl; intro j _
    rw [integral_const_mul,coeff_eq_weighted_integral]
  · intro j _
    exact (matrix_integrable σ l (j:ℕ)).const_mul (c j)

private theorem step_control {σ K : ℝ} (hK : 1 + |σ| ≤ K) :
    0 < radiusStep K ∧ radiusStep K ≤ 1 := by
  have hK1 : 1 ≤ K := by linarith [abs_nonneg σ]
  have hpos : 0<K := by linarith
  unfold radiusStep
  exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (K-1)]⟩

theorem packetCoeff_le {σ K : ℝ} (hK : 1 + |σ| ≤ K) {n : ℕ}
    (c : Fin (n + 1) → ℂ) (l : ℕ) :
    ‖packetCoeff σ c l‖ ≤ (4*K*(radiusStep K)⁻¹^n * (1+radiusStep K)⁻¹^l) * ∑ j, ‖c j‖ := by
  have hKpos : 0<K := by linarith [abs_nonneg σ]
  obtain ⟨hd,hdu⟩ := step_control hK
  have hinv := (one_le_inv₀ hd).2 hdu
  calc
    _ ≤ ∑ j, ‖c j * coeff σ l j.val‖ := norm_sum_le _ _
    _ ≤ ∑ j, (4*K*(radiusStep K)⁻¹^n*(1+radiusStep K)⁻¹^l) * ‖c j‖ := by
      apply Finset.sum_le_sum; intro j _
      rw [norm_mul,mul_comm _ ‖c j‖]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (coeff_bound hK l j.val).trans
      rw [div_eq_mul_inv, ← inv_pow]
      have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
      have hpow := pow_le_pow_right₀ hinv hj
      gcongr
    _ = _ := (Finset.mul_sum ..).symm

/-- Geometric squared tail beyond N, uniformly over every vector of
coefficients through degree n. Here d=1/(32K²), q=(1+d)⁻¹. -/
theorem packet_square_tail {σ K : ℝ} (hK : 1 + |σ| ≤ K) (n N : ℕ)
    (c : Fin (n + 1) → ℂ) :
    let d := radiusStep K
    let q := (1+d)⁻¹
    Summable (fun k : ℕ => ‖packetCoeff σ c (N+1+k)‖^2) ∧
      (∑' k : ℕ, ‖packetCoeff σ c (N+1+k)‖^2) ≤
        (4*K*d⁻¹^n*q^(N+1))^2 * ((n:ℝ)+1) * (∑ j, ‖c j‖^2) / (1-q^2) := by
  dsimp only
  let d := radiusStep K
  let q := (1+d)⁻¹
  let B := 4*K*d⁻¹^n*q^(N+1)
  let S := ∑ j, ‖c j‖
  let E := ∑ j, ‖c j‖^2
  let A := B^2 * ((n:ℝ)+1) * E
  have hd : 0<d := (step_control hK).1
  have hKpos : 0<K := by linarith [abs_nonneg σ]
  have hq : 0<q := by dsimp [q]; positivity
  have hq1 : q<1 := inv_lt_one_of_one_lt₀ (by linarith : 1<1+d)
  have hq2 : q^2<1 := by nlinarith [mul_pos (sub_pos.mpr hq1) (add_pos hq zero_lt_one)]
  have hcs : S^2 ≤ E*((n:ℝ)+1) := by
    simpa [S,E] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖c j‖) (fun _ => (1:ℝ))
  have hrow (k : ℕ) : ‖packetCoeff σ c (N+1+k)‖ ≤ (B*q^k)*S := by
    calc
      _ ≤ (4*K*d⁻¹^n*q^(N+1+k))*S := packetCoeff_le hK c _
      _ = _ := by rw [pow_add]; dsimp [B]; ring
  have hdom (k : ℕ) : ‖packetCoeff σ c (N+1+k)‖^2 ≤ A*(q^2)^k := by
    calc
      _ ≤ ((B*q^k)*S)^2 := pow_le_pow_left₀ (norm_nonneg _) (hrow k) 2
      _ = (B*q^k)^2*S^2 := mul_pow _ _ _
      _ ≤ (B*q^k)^2*(E*((n:ℝ)+1)) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by rw [←pow_mul,(Nat.mul_comm 2 k),pow_mul]; dsimp [A]; ring
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg q) hq2).mul_left A
  have hs : Summable (fun k : ℕ => ‖packetCoeff σ c (N+1+k)‖^2) :=
    .of_nonneg_of_le (fun _ => sq_nonneg _) hdom hg.summable
  exact ⟨hs, (hs.tsum_le_tsum hdom hg.summable).trans_eq hg.tsum_eq⟩

end U22V.Laguerre
