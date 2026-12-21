/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Generator.Derivative
import LeanPool.KPZDirectedLandscape.TASEP.Generator.Rates2
import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs2

/-!
# The finite TASEP forward equation

Commute the finite incoming and outgoing rate sums with the absolutely
convergent Poisson series. The finite count identity identifies the
derivative with the forward rates in Schütz §2 on ordered configurations.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem attemptMassSeries_sub_mul (a b : ℕ → ℝ) (s r : ℝ)
    (ha : Summable fun k => attemptSeriesWeight s k * a k)
    (hb : Summable fun k => attemptSeriesWeight s k * b k) :
    (attemptMassSeries a s - attemptMassSeries b s) * r =
      attemptMassSeries (fun k => (a k - b k) * r) s := by
  unfold attemptMassSeries
  simp_rw [← mul_assoc, mul_sub]
  rw [← mul_sub, mul_assoc, ← ha.tsum_sub hb, tsum_mul_right]

open Classical in
private theorem attemptMassSeries_sum {ι : Type*} (I : Finset ι) (a : ι → ℕ → ℝ)
    (s : ℝ) (ha : ∀ i ∈ I, Summable fun k => attemptSeriesWeight s k * a i k) :
    attemptMassSeries (fun k => ∑ i ∈ I, a i k) s = ∑ i ∈ I, attemptMassSeries (a i) s := by
  unfold attemptMassSeries
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum ha, Finset.mul_sum]

open Classical in
private theorem attemptMassSeries_forward {N : ℕ} [Nonempty (Fin N)]
    (y x : Config N) (s : ℝ) :
    attemptMassSeries (fun k => forwardRates (fun z => attemptCountMass y {z} k) x) s =
      forwardRates (fun z => attemptMassSeries (attemptCountMass y {z}) s) x := by
  classical
  let a (i : Fin N) (k : ℕ) :=
    if attemptLeft x i = x then 0 else attemptCountMass y {attemptLeft x i} k
  let b (i : Fin N) (k : ℕ) :=
    if attempt x i = x then 0 else attemptCountMass y {x} k
  have ha (i : Fin N) : Summable fun k => attemptSeriesWeight s k * a i k := by
    by_cases h : attemptLeft x i = x
    · simp [a, h]
    · simpa only [a, h, ite_false] using
        summable_attemptSeriesWeight_mul _ (norm_attemptCountMass_le_one y {attemptLeft x i}) s
  have hb (i : Fin N) : Summable fun k => attemptSeriesWeight s k * b i k := by
    by_cases h : attempt x i = x
    · simp [b, h]
    · simpa only [b, h, ite_false] using
        summable_attemptSeriesWeight_mul _ (norm_attemptCountMass_le_one y {x}) s
  change attemptMassSeries (fun k => ∑ i : Fin N, (a i k - b i k)) s = _
  rw [attemptMassSeries_sum _ _ _ (fun i _ => by simpa only [mul_sub] using (ha i).sub (hb i))]
  unfold forwardRates
  apply Finset.sum_congr rfl
  intro i _
  have hab := attemptMassSeries_sub_mul (a i) (b i) s 1 (ha i) (hb i)
  simp only [mul_one] at hab
  rw [← hab]
  by_cases h : attemptLeft x i = x <;> by_cases h' : attempt x i = x <;>
    simp [a, b, h, h', attemptMassSeries]

open Classical in
theorem hasDerivAt_law_forward {N : ℕ} (y x : Config N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (law s.toNNReal y).real {x})
      (forwardRates (fun z => (law t.toNNReal y).real {z}) x) t := by
  by_cases hN : 0 < N
  · let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let s := (N : ℝ) * t
    let c := attemptCountMass y ({x} : Set (Config N))
    have hc := norm_attemptCountMass_le_one y ({x} : Set (Config N))
    have hshift := summable_attemptSeriesWeight_mul (fun k => c (k + 1)) (fun k => hc (k + 1)) s
    have hbase := summable_attemptSeriesWeight_mul c hc s
    have h := hasDerivAt_law_attemptMassSeries hN y {x} ht
    change HasDerivAt _ ((attemptMassSeries (fun k => c (k + 1)) s - attemptMassSeries c s) * _) t
      at h
    rw [attemptMassSeries_sub_mul _ _ _ _ hshift hbase] at h
    simp_rw [mul_comm _ (N : ℝ), c, attemptCountMass_forward hN, attemptMassSeries_forward] at h
    convert h using 1
    simp_rw [law_real_eq_attemptMassSeries hN, Real.coe_toNNReal t ht.le]
    rfl
  · have hzero : N = 0 := Nat.eq_zero_of_not_pos hN
    subst N
    have hr : forwardRates (fun z => (law t.toNNReal y).real {z}) x = 0 := by
      unfold forwardRates
      exact Finset.sum_of_isEmpty _
    rw [hr]
    simp_rw [law_of_not_pos hN]
    exact hasDerivAt_const _ _

end KPZDirectedLandscape.TASEP
