/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.LaguerrePacketTail

/-! Exact weighted L2 mass of any accepted finite ordinary Laguerre packet
and a simple global envelope with uniform dependence on its coefficients. -/

@[expose] public section
noncomputable section
namespace U22P
open U22V.Laguerre MeasureTheory Set Complex
open scoped BigOperators ComplexConjugate
/-- The exponentially weighted squared norm of the Laguerre packet. -/
def packetMass {n : ℕ} (c : Fin (n + 1) → ℂ) (t : ℝ) : ℝ :=
  Real.exp (-t)*‖packet c t‖^2

theorem packetMass_total {n : ℕ} (c : Fin (n + 1) → ℂ) :
    ∫ t : ℝ in Ioi 0, packetMass c t = ∑ j, ‖c j‖^2 := by
  let g := fun (i j : Fin (n+1)) (t : ℝ) =>
    conj (c i)*c j*(Complex.exp (-(t:ℂ))*ordinary i t*ordinary j t)
  have gi (i j : Fin (n+1)) : IntegrableOn (g i j) (Ioi 0) := by
    have h := (matrix_integrable 0 i j).const_mul (conj (c i)*c j)
    simpa [g,IntegrableOn] using h
  have ge (i j : Fin (n+1)) : ∫ t in Ioi 0, g i j t =
      conj (c i)*c j*(if i=j then 1 else 0) := by
    rw [show g i j = fun t : ℝ => conj (c i)*c j*(Complex.exp (-(t:ℂ))*ordinary i t*ordinary j t)
        from rfl,
      integral_const_mul, weighted_orthogonality]
    simp [Fin.val_inj]
  have eqn (t : ℝ) : (packetMass c t : ℂ) = ∑ i, ∑ j, g i j t := by
    rw [packetMass,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,packet,map_sum]
    simp_rw [map_mul,conj_ordinary]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    dsimp [g]; ring
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [eqn]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => gi i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => gi _ j),ge]
  simp [←Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- The degree-dependent constant in the pointwise Laguerre mass envelope. -/
def envC (n : ℕ) : ℝ := ((n:ℝ)+1)*(2*(8:ℝ)^n)^2

theorem packetMass_envelope {n : ℕ} (c : Fin (n + 1) → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    packetMass c t ≤ envC n * (∑ i, ‖c i‖^2) * Real.exp ((-1/2)*t) := by
  let M := 2*(8:ℝ)^n*Real.exp (t/4)
  have hm : 0 ≤ M := by dsimp [M]; positivity
  have hnorm (i : Fin (n+1)) : ‖ordinary i t‖ ≤ M := by
    apply (ordinary_norm ht i.val).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega : i.val ≤ n)) (by norm_num)) (Real.exp_pos _).le
  have hh : ‖packet c t‖ ≤ (∑ i, ‖c i‖)*M := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hnorm i) (norm_nonneg _)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c i‖) (fun _ : Fin (n+1) =>
      (1:ℝ))
  simp only [mul_one, one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one] at cs
  have hs : (∑ i, ‖c i‖)^2 ≤ (∑ i, ‖c i‖^2)*((n:ℝ)+1) := by simpa using cs
  have ht' : Real.exp (-t)*(Real.exp (t/4))^2 = Real.exp ((-1/2)*t) := by
    rw [sq,←Real.exp_add,←Real.exp_add]; congr 1; ring
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg
      _)) hm)).mpr hh
  rw [mul_pow] at hsq
  unfold packetMass envC
  calc
    _ ≤ Real.exp (-t) * (((∑ i, ‖c i‖^2)*((n:ℝ)+1)) * M^2) :=
      mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg
          _))) (Real.exp_pos _).le
    _ = _ := by rw [←ht']; dsimp [M]; ring

end U22P
