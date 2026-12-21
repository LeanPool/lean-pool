/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzoGuardedRate
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzznAllGatedRivals

/-! Supports the binary-movie formalization, beginning with `opp`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
/-- Complement the Boolean label at each state. -/
def opp (b : X → Bool) (j : X) := !(b j)
omit [DecidableEq X] in
theorem binary_sum (v : X → ℝ) : (∑ i : Inside b,v i)=∑ i,if b i then v i else 0 := by
  rw [←Finset.sum_subtype (Finset.univ.filter (fun j => b j=true)) (by simp) v,Finset.sum_filter]
theorem guard_intensity (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1) (u : ℝ) (hu : 0 < u)
    (guard :
      ∀ (j : Inside (opp b)) (i : Inside b),
        C.π j * g j i ≤ ageRow (priorPass C (opp b)) u j) :
    pastIntensity C b g hg ≤ 1 / u := by
  let R := priorPass C (opp b)
  have swap (i : Inside b) :
    (palmPass C b g hg).a i = ∑ j : Inside (opp b), flux C j i * g j i := by
    rw [binary_sum (opp b) (fun j => flux C j i * g j i)];
    change (∑ j, (if b j then 0 else flux C j i) * g j i) = _
    apply Finset.sum_congr rfl; intro j _; cases he : b j <;> simp [opp, he]
  have row (j : Inside (opp b)) : (∑ e, R.out j e) = ∑ i : Inside b, C.rate j i := by
    rw [binary_sum b (fun i => C.rate j i)]; apply Finset.sum_congr rfl; intro e _
    change (if opp b e then 0 else C.rate j e) = _; cases h : b e <;> simp [opp, h]
  have le : pastIntensity C b g hg ≤ guardGross C (opp b) u := by
    unfold pastIntensity; simp_rw [swap]; rw [Finset.sum_comm]
    unfold guardGross successDensity; simp only [mul_one, ← Finset.mul_sum]
    change _ ≤ ∑ j : Inside (opp b), ageRow R u j * ∑ e, R.out j e
    simp_rw [row, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro i _
    simpa [flux, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right (guard j i) (C.nonneg j i)
  exact le.trans (guard_budget C (opp b) u hu)
theorem guarded_signal_lower {Λ B u s m : ℝ} (hΛ : 1 ≤ Λ) (peak : ∀ i, exits C i ≤ Λ)
    (hu : 0 < u) (hs : 0 < s) (hm : 0 < m) (hl : 2 * s ≤ B) (o : X) (ho : b o = false)
    (i : Inside b) (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
    (guard :
      ∀ (j : Inside (opp b)) (i : Inside b), C.π j * g j i ≤ ageRow (priorPass C (opp b)) u j)
    (a : Inside b → X → ℝ) (ha : ∀ i e, a i e ∈ Icc 0 1)
    (low : u * (∫ t in B - s..B, successDensity (palmPass C b g hg) a t) ≤ u * m * s / 16)
    (high :
      9 * (u * m * s) / 16 ≤ u * (∫ t in B..B + s, successDensity (palmPass C b g hg) a t)) :
    B ^ 2 * m / (2 * s) - (2 / u) * (1 + Real.log Λ) - 3 ≤ dissipation C := by
  have h := required_entropy_from_signal C b g hg hΛ peak hu hs hm hl o ho i a ha low high
  have c := guard_intensity C b g hg u hu guard
  have p : 0 ≤ 1 + Real.log Λ := by linarith [Real.log_nonneg hΛ]
  have hh := mul_le_mul_of_nonneg_right c p
  rw [show 2 / u = 2 * (1 / u) by ring]; linarith
end A62U12.Ideal
