/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Pair

/-! # Rapid decay for variable-coefficient elliptic systems -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm.Parabolic
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X}
local notation "P" => ℝ × (X →L[ℝ] ℝ)
variable {f g : (ℝ × X) → ℂ} {p : ℝ × (X →L[ℝ] ℝ)} {r : ℝ}
variable {K : Set (ℝ × X)} {A B : (ℝ × (X →L[ℝ] ℝ)) → (ℝ × X) → ℂ}
variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {w : ℝ → X → ℝ} {T : ℝ} {U : Set X}
local notation "Λ" => (Measure.prod (volume : Measure ℝ) ν)

theorem step {a b c : ℂ} {M N : ℝ} {n : ℕ} (h : 1 ≤ r)
    (e : a + r * b + (r : ℂ) ^ 2 * c = 0)
    (l : r ^ n * ‖a‖ ≤ M) (m : r ^ n * ‖b‖ ≤ N) :
    r^(n+1) * ‖c‖ ≤ M + N := by
  have p : 0 < r := by linarith
  have t := norm_add_le a (r*b)
  rw [show a + r*b = -((r : ℂ)^2*c) by exact eq_neg_of_add_eq_zero_left e,
    norm_neg,norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p] at t
  apply le_of_mul_le_mul_left _ p
  have v := mul_le_mul_of_nonneg_left t (pow_nonneg p.le n)
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left m p.le,
    mul_le_mul_of_nonneg_right h (show 0 ≤ M from le_trans (by positivity) l)]

variable [Fintype ι]

theorem rapid (q : ChartEquation ν Y T U w) (k : IsCompact K)
    (j : K ⊆ Ioo 0 T ×ˢ U) (s : ∀ z ∈ K, Spanning Y z.2)
    (n : ℕ) (a : Family K A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ directions X, ∀ r : ℝ, 1 ≤ r →
      r^n * ‖pair ν w A p r‖ ≤ C := by
  induction n generalizing A with
  | zero =>
    obtain ⟨C,c,b⟩ := a.bound q k j
    exact ⟨C,c,fun p i r _ => by simpa using b p i r⟩
  | succ n ih =>
    obtain ⟨B,d,h⟩ := reciprocal k s
    have l := a.mul d
    obtain ⟨M,m,v⟩ := ih (l.adjoint Y)
    obtain ⟨N,t,y⟩ := ih (l.lower Y)
    refine ⟨M+N,add_nonneg m t,?_⟩
    intro p i r u
    have eq : principal Y p * (B p * A p) = A p := by
      funext z
      simp only [Pi.mul_apply,← mul_assoc]
      by_cases x : z ∈ K
      · rw [h p i z x,one_mul]
      rw [image_eq_zero_of_notMem_tsupport (mt (@a.2 p z) x),mul_zero]
    have b := l.identity q k j p r
    unfold pair at b ⊢
    dsimp only at b
    rw [eq] at b
    exact step u b (v p i r u) (y p i r u)

end
end LiYau.VectorForm.Parabolic
