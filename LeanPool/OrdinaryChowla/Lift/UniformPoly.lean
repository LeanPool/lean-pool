/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Induction
public import LeanPool.OrdinaryChowla.Lift.Output
public import LeanPool.OrdinaryChowla.Lift.Scalar

/-! # Polynomial logarithmic lifting with uniformity over all changing data -/

@[expose] public section

/-! ## Clearing a common denominator before degree descent -/

section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {f : α → ℝ[X]} {E : Edges α} {x : α → ℝ}
  {Y Q h L M T δ : ℝ} {P : Finset ℕ} {k b b₀ : ℕ}

/-- Multiply the polynomial family by the common denominator. -/
def clear (b : ℕ) (f : α → ℝ[X]) := fun a => C (b : ℝ) * f a

theorem clear_degree (hf : ∀ r, (f r).natDegree ≤ k) (b : ℕ) :
    ∀ r, (clear b f r).natDegree ≤ k :=
  fun r => (natDegree_C_mul_le _ _).trans (hf r)

theorem clear_input (hc : Compatible E x f k b₀ Q h L) :
    Compatible E x (clear b₀ f) k 1 Q h L := by
  intro a l p q he
  obtain ⟨m, hm, hcoeff⟩ := hc he
  refine ⟨m, hm, ?_⟩
  intro i hi hik
  have h : edge (clear b₀ f) a l p q = C (b₀ : ℝ) * edge f a l p q := by
    rw [edge, edge, clear, clear, C_mul_comp, C_mul_comp, mul_sub]
  rw [h, taylor_mul, taylor_C, coeff_C_mul, Nat.cast_one, one_mul]
  exact hcoeff i hi hik

theorem clear_output (hb : 0 < b₀) (hy : 0 < Y) (hl : 0 < L) (hm : 0 < M)
    (hr : Result E x (clear b₀ f) P k Y h L M) :
    Result E x f P k Y h L (M * b₀) := by
  obtain ⟨S, b, T, hedge, hb', hle, ht, hf⟩ := hr
  have hnn : |(b₀ : ℝ)| = (b₀ : ℝ) := abs_of_nonneg (Nat.cast_nonneg b₀)
  have hb1 : (1 : ℝ) ≤ b₀ := by exact_mod_cast hb
  have hle' := le_mul_of_one_le_right hm.le hb1
  refine ⟨S, b * b₀, T / b₀, (div_le_div_of_nonneg_left (by positivity) hm hle').trans hedge,
    Nat.mul_pos hb' hb, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  · rw [abs_div, hnn]
    exact ((div_le_self (abs_nonneg _) hb1).trans ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle' hl.le) (by positivity))
  intro a ha
  obtain ⟨c, R, hR, herr⟩ := hf a ha
  refine ⟨c / b₀, R, hR, ?_⟩
  intro t ht'
  specialize herr t ht'
  rw [clear, eval_mul, eval_C] at herr
  rw [Nat.cast_mul, show (f a).eval t -
      (c / b₀ + (integerPart R).eval t / ((b : ℝ) * b₀) + T / b₀ * Real.log (t / (h * x a))) =
      (b₀ * (f a).eval t - (c + (integerPart R).eval t / b + T * Real.log (t / (h * x a)))) / b₀ by
        field_simp, abs_div, hnn]
  exact ((div_le_self (abs_nonneg _) hb1).trans herr).trans
    (mul_le_mul_of_nonneg_right hle' hl.le)

end Poly
end
end Chowla.Lift

end

/-! ## Power margins for a bounded number of density losses -/

section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter

variable {a b N δ A Q : ℝ} {n : ℕ}

/-- A finite loss A/δ^n still leaves an inverse power of the number of primes.
The threshold depends only on the fixed parameters A, a, b, n. -/
theorem eventually_shrink (ha : a * (n : ℝ) < b) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → N ^ (-a) ≤ δ →
      N ^ (-b) ≤ δ ^ n / A := by
  filter_upwards [eventually_gt_atTop 0, Paths.absorb
    (by linarith : -b < -a * (n : ℝ)) A] with N hN h
  intro δ _ hd
  rw [le_div_iff₀ hA, mul_comm]
  rw [Real.rpow_mul_natCast hN.le] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) hd n)

theorem eventually_afford (ha : a * (n : ℝ) < 1) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ δ Q : ℝ, 0 < δ → 0 < Q → N ≤ 3 * Q →
      N ^ (-a) ≤ δ → A / δ ^ n ≤ Q := by
  filter_upwards [eventually_gt_atTop 0, eventually_shrink ha
    (by positivity : 0 < 3 * A)] with N hN h
  intro δ Q hd _ hle hlo
  have h1 := h δ hd hlo
  rw [Real.rpow_neg_one, ← one_div, div_le_div_iff₀ hN (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1, mul_le_mul_of_nonneg_left hle (pow_nonneg hd.le n)]

theorem next_margin (ha : 0 < a) (n : ℕ) :
    0 < min densityGap (a / (n + 1)) ∧ min densityGap (a / (n + 1)) * n < a := by
  have hg : 0 < densityGap := by unfold densityGap; positivity
  have hp : 0 < a / (n + 1) := by positivity
  refine ⟨lt_min hg hp, ?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp
    (min_le_right densityGap (a / (n + 1)))
  linarith [lt_min hg hp]

theorem one_le_loss (hA : 1 ≤ A) (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) :
    1 ≤ A / δ ^ n := (one_le_div (by positivity)).mpr ((pow_le_one₀ hd.le hd').trans hA)

theorem density_pos (hN : 0 < N) (hd : N ^ (-a) ≤ δ) : 0 < δ :=
  (Real.rpow_pos_of_pos hN _).trans_le hd

theorem gap_mono (hN : 1 ≤ N) (ha : a ≤ b) (hd : N ^ (-a) ≤ δ) : N ^ (-b) ≤ δ :=
  (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg ha)).trans hd

end Poly
end
end Chowla.Lift

end

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Filter Chowla.PrimeTwist ErdosGRH
universe u

/-- One application in terms of the cost bound M. -/
theorem eventually_top (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ,
      Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y → ∀ δ : ℝ,
      ((dyadicPrimes Q).card : ℝ) ^ (-densityGap) ≤ δ → δ ≤ 1 →
      Top.{u} Y Q δ (A / δ ^ 1024) k := by
  obtain ⟨A, hA, hs⟩ := scalar.{u} hGRH k hk
  refine ⟨A, hA, ?_⟩
  filter_upwards [hs] with Y hy
  intro Q hq hu δ hd hd' α inst dec ne E x φ H hp he hH hc hφ
  have hh := hy Q hq hu hp he hH hd hd' hc hφ
  unfold Scalar at hh
  rwa [one_div (A / δ ^ 1024), inv_div]

/-- A uniform induction result, including a polynomial allowance on the
input height. -/
def Uniform (k : ℕ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      ∀ δ : ℝ, ((dyadicPrimes Q).card : ℝ) ^ (-a) ≤ δ → δ ≤ 1 →
      Works.{u} k Y Q δ (A / δ ^ n)

theorem uniform_zero (hGRH : GRH.DirichletLNonvanishingRightOfHalf) : Uniform.{u} 0 := by
  obtain ⟨A, hA, hs⟩ := eventually_top.{u} hGRH 1 (by decide)
  refine ⟨A, 1024, densityGap, hA, by unfold densityGap; positivity, ?_⟩
  filter_upwards [hs, eventually_scale hGRH] with Y hy hc
  intro Q hq hu δ hd hd'
  have hδ := density_pos (hc _ hq hu).npos hd
  exact @work_zero.{u} Y Q δ (A / δ ^ 1024) (@hy Q hq hu δ hd hd')
    (one_le_loss hA hδ hd' 1024)

/-- Combined cost for the induction with a uniform polynomial bound. -/
def totalCost (k : ℕ) (A B : ℝ) (n : ℕ) :=
  2 * expense (k + 1) * A ^ 2 * (B * (2 * A) ^ n)

/-- Exponent used to absorb scale losses in the uniform conclusion. -/
def totalPower (n : ℕ) := 1024 * (2 + n)

theorem total_cost_eq {A B δ : ℝ} (k n : ℕ) :
    accumulated k (A / δ ^ 1024) (B / (1 / (2 * (A / δ ^ 1024))) ^ n) =
      totalCost k A B n / δ ^ (totalPower n) := by
  unfold accumulated price totalCost totalPower
  rw [one_div, inv_pow, div_inv_eq_mul, ← mul_div_assoc, div_pow, div_pow,
    pow_mul, pow_add, div_mul_eq_div_div]
  ring

theorem total_cost_ge {A B : ℝ} (k n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    1 ≤ totalCost k A B n := by
  have he := (by norm_num : (1 : ℝ) ≤ 10).trans (expense_lb (k + 1)).1
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) he) (one_le_pow₀ hA))
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by linarith)))

theorem uniform_step (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    {k : ℕ} (ih : Uniform.{u} k) : Uniform.{u} (k + 1) := by
  obtain ⟨B, n, a, hB, ha, hrec⟩ := ih
  obtain ⟨A, hA, hnext⟩ := eventually_top.{u} hGRH (k + 1) (Nat.succ_pos _)
  let b := min densityGap (a / ((1024 : ℕ) + 1 : ℝ))
  have hgap := next_margin ha 1024
  refine ⟨totalCost k A B n, totalPower n, b, total_cost_ge k n hA hB, hgap.1, ?_⟩
  have hA' := zero_lt_one.trans_le hA
  have hshrink := eventually_shrink hgap.2 (by positivity : (0 : ℝ) < 2 * A)
  filter_upwards [hrec, hnext, eventually_scale hGRH, eventually_counts hGRH hshrink]
    with Y hr ht hs hl
  intro Q hq hu δ hd hd'
  have hy := hs _ hq hu
  have hδ := density_pos hy.npos hd
  have h1 := gap_mono (by linarith [hy.n16]) (show b ≤ densityGap from min_le_left _ _) hd
  let M := A / δ ^ 1024
  have hM : 1 ≤ M := one_le_loss hA hδ hd' _
  have hM' : 0 < 1 / (2 * M) := by have := zero_lt_one.trans_le hM; positivity
  have hM'' : 1 / (2 * M) ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2 * M)).mpr (by linarith)
  have h2 : ((dyadicPrimes Q).card : ℝ) ^ (-a) ≤ 1 / (2 * M) := by
    apply (hl Q hq hu δ hδ hd).trans
    unfold M
    exact le_of_eq (by field_simp)
  rw [← total_cost_eq]
  exact @work_step.{u} Y Q δ M (B / (1 / (2 * M)) ^ n) k (by linarith [hy.y16])
    (@ht Q hq hu δ h1 hd') hM (one_le_loss hB hM' hM'' n) (@hr Q hq hu _ h2 hM'')

theorem uniform (hGRH : GRH.DirichletLNonvanishingRightOfHalf) (k : ℕ) : Uniform.{u} k := by
  induction k with
  | zero => exact uniform_zero hGRH
  | succ k ih => exact uniform_step hGRH ih

end

section

open Filter Chowla.PrimeTwist ErdosGRH
universe u

/-- Polynomial lifting estimate with constants uniform over the admissible scales. -/
def UniformResult (k D : ℕ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q ^ 5 * E₀ ≤ h →
        (P.card : ℝ) ^ (-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀ : ℝ) ≤ 1 / δ ^ D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        Result E x f P k Y h E₀ (A / δ ^ n)

theorem uniform_result (hGRH : GRH.DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    UniformResult.{u} k D := by
  obtain ⟨A, n, a, hA, ha, h⟩ := uniform.{u} hGRH k
  let b := min a (1 / ((n : ℝ) + 1))
  have hA0 := zero_lt_one.trans_le hA
  have hb : 0 < b := lt_min ha (by positivity)
  have hb' : b * (n : ℝ) < 1 := by
    have h1 : b ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hcost := eventually_afford hb' hA0
  refine ⟨A, n + D, b, hA, hb, ?_⟩
  filter_upwards [h, eventually_scale hGRH, eventually_counts hGRH hcost]
    with Y hY hs hQ
  intro Q hlo hup P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb₀ hb' hf hc
  have hsc := hs Q hlo hup
  have hq := hp.qpos
  have hδ := density_pos hsc.npos hd
  have hl := zero_lt_one.trans_le hE
  have hd1 := gap_mono (by linarith [hsc.n16]) (show b ≤ a from min_le_left _ _) hd
  have hm : A / δ ^ n ≤ Q := hQ Q hlo hup δ Q hδ hq hsc.count hd
  have ht : Q ^ 4 * (A / δ ^ n * E₀) ≤ h := by
    calc
      _ ≤ Q ^ 4 * (Q * E₀) := by gcongr
      _ = Q ^ 5 * E₀ := by ring
      _ ≤ h := hh
  have hr := hY Q hlo hup δ hd1 hd' hp hsym he hE ht
    (clear_degree hf b₀) (clear_input hc)
  have hM := zero_lt_one.trans_le (one_le_loss hA hδ hd' n)
  apply (clear_output hb₀ hp.ypos hl hM hr).mono hp.ypos hl (by positivity)
  exact (mul_le_mul_of_nonneg_left hb' hM.le).trans (le_of_eq (by
    rw [div_mul_div_comm, mul_one, pow_add]))

end

end Poly
end
end Chowla.Lift
