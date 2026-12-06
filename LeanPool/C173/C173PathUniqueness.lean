/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PathwiseDrift
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pathwise uniqueness and relabeling for the C173 shifted model

The cubic part of the drift dissipates squared differences. A finite coefficient
bound handles the linear part and the constant fields cancel. Grönwall then
identifies two solutions with the same forcing and initial state.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace C173.Pathwise

variable {ι : Type*} [Fintype ι]

/-- The squared coordinate distance used for the one-sided estimate. -/
noncomputable def differenceEnergy (x x' : ι → ℝ) : ℝ := ∑ i, (x i - x' i) ^ 2

/-- A finite bound on the matrix contribution to energy growth. -/
noncomputable def driftEnergyRate (K : ι → ι → ℝ) : ℝ := 2 * ∑ i, ∑ j, |K i j|

private theorem cubic_difference_nonneg (u v : ℝ) :
    0 ≤ (u - v) * (u ^ 3 - v ^ 3) := by
  have hn : 0 ≤ ((u + v) ^ 2 + u ^ 2 + v ^ 2) / 2 := by positivity
  nlinarith only [mul_nonneg (sq_nonneg (u - v)) hn]

/-- The original quartic drift obeys a one-sided bound on the squared coordinate distance.
The constant is uniform in the two states and in the field. -/
theorem drift_difference_energy_le (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (x x' : ι → ℝ) :
    2 * (∑ i, (x i - x' i) * (drift K g h x i - drift K g h x' i)) ≤
      driftEnergyRate K * differenceEnergy x x' := by
  let d (i : ι) := x i - x' i
  let E := differenceEnergy x x'
  have hd (i : ι) : d i ^ 2 ≤ E :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j)) (Finset.mem_univ i)
  have hpair (i j : ι) : |d i| * |d j| ≤ E := by
    have hs := sq_nonneg (|d i| - |d j|)
    rw [sub_sq, sq_abs, sq_abs] at hs
    linarith only [hs, hd i, hd j]
  have hmatrix (i j : ι) : -2 * d i * (K i j * d j) ≤ (2 * |K i j|) * E := by
    calc
      _ ≤ |-2 * d i * (K i j * d j)| := le_abs_self _
      _ = (2 * |K i j|) * (|d i| * |d j|) := by
        simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpair i j) (by positivity)
  have hK : (∑ i, ∑ j, -2 * d i * (K i j * d j)) ≤ driftEnergyRate K * E := by
    calc
      _ ≤ ∑ i, ∑ j, (2 * |K i j|) * E :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hmatrix i j
      _ = _ := by simp only [driftEnergyRate, Finset.mul_sum, Finset.sum_mul]
  have hgCub : (∑ i, -2 * d i * (g i * (x i ^ 3 - x' i ^ 3))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    dsimp [d]
    nlinarith only [mul_nonneg (hg i) (cubic_difference_nonneg (x i) (x' i))]
  have hdrift (i : ι) : drift K g h x i - drift K g h x' i =
      -(∑ j, K i j * d j) - g i * (x i ^ 3 - x' i ^ 3) := by
    simp only [drift, d, mul_sub, Finset.sum_sub_distrib]
    ring
  calc
    _ = (∑ i, ∑ j, -2 * d i * (K i j * d j)) +
        ∑ i, -2 * d i * (g i * (x i ^ 3 - x' i ^ 3)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdrift i, ← Finset.mul_sum]
      dsimp [d]
      ring
    _ ≤ _ := by linarith only [hK, hgCub]

/-- Two solutions of the shifted coordinate ODE coincide throughout the interval if their
initial state agrees and they are driven by the same additive forcing path. -/
theorem shifted_ode_unique (K : ι → ι → ℝ) (g h : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (z y v : ℝ → ι → ℝ) {a b : ℝ} (h₀ : y a = v a)
    (hy : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s ↦ y s i)
      (drift K g h (y t + z t) i) t)
    (hv : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s ↦ v s i)
      (drift K g h (v t + z t) i) t) : EqOn y v (Icc a b) := by
  let E (t : ℝ) := differenceEnergy (y t) (v t)
  let E' (t : ℝ) := 2 * ∑ i, (y t i - v t i) *
    (drift K g h (y t + z t) i - drift K g h (v t + z t) i)
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt E (E' t) t := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ ((hy t ht i).sub (hv t ht i)).pow 2)
    refine hs.congr_deriv ?_
    dsimp [E']
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcont : ContinuousOn E (Icc a b) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hinit : E a ≤ 0 := by simp [E, differenceEnergy, h₀]
  have hbound (t : ℝ) : E' t ≤ driftEnergyRate K * E t + 0 := by
    simpa only [E, E', differenceEnergy, Pi.add_apply, add_sub_add_comm, sub_self, add_zero] using
      drift_difference_energy_le K g h hg (y t + z t) (v t + z t)
  have hG : ∀ t ∈ Icc a b, E t ≤ gronwallBound 0 (driftEnergyRate K) 0 (t - a) :=
    le_gronwallBound_of_liminf_deriv_right_le hcont
      (fun t ht _ hr ↦ ((hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt).liminf_right_slope_le hr)
      hinit (fun t _ ↦ hbound t)
  intro t ht
  funext i
  have htE : E t ≤ 0 := (hG t ht).trans_eq (gronwallBound_ε0_δ0 _ _)
  have hi : (y t i - v t i) ^ 2 ≤ E t :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (y t j - v t j)) (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hi.trans htE) (sq_nonneg _)))

/-- The physical paths `X = y + z` agree if their initial states and forcing agree. -/
theorem unshifted_ode_unique (K : ι → ι → ℝ) (g h : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (z y v : ℝ → ι → ℝ) {a b : ℝ} (h₀ : y a + z a = v a + z a)
    (hy : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s ↦ y s i)
      (drift K g h (y t + z t) i) t)
    (hv : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s ↦ v s i)
      (drift K g h (v t + z t) i) t) :
    EqOn (fun t ↦ y t + z t) (fun t ↦ v t + z t) (Icc a b) := by
  have h := shifted_ode_unique K g h hg z y v (add_right_cancel h₀) hy hv
  intro t ht
  exact congrArg (· + z t) (h ht)

variable {κ : Type*} [Fintype κ]

/-- Pulling all coordinates and coefficients back along the same bijection preserves the drift. -/
theorem drift_reindex (e : κ ≃ ι) (K : ι → ι → ℝ) (g h x : ι → ℝ) (i : κ) :
    drift (fun j k ↦ K (e j) (e k)) (g ∘ e) (h ∘ e) (x ∘ e) i =
      drift K g h x (e i) := by
  simp only [drift, Function.comp_apply]
  rw [e.sum_comp (fun j ↦ K (e i) j * x j)]

/-- A solution with simultaneously relabeled coefficients, forcing, and initial state
is the relabeling of the original solution and has the same unweighted readout. -/
theorem shifted_ode_reindex_readout (e : κ ≃ ι) (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (z y : ℝ → ι → ℝ) (v : ℝ → κ → ℝ) {a b : ℝ}
    (h₀ : v a = y a ∘ e)
    (hy : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s ↦ y s i)
      (drift K g h (y t + z t) i) t)
    (hv : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s ↦ v s i)
      (drift (fun j k ↦ K (e j) (e k)) (g ∘ e) (h ∘ e) (v t + z t ∘ e) i) t) :
    EqOn v (fun t ↦ y t ∘ e) (Icc a b) ∧
      EqOn (fun t ↦ (Finset.univ : Finset κ).sum (fun j ↦ v t j + z t (e j)))
        (fun t ↦ (Finset.univ : Finset ι).sum (fun i ↦ y t i + z t i)) (Icc a b) := by
  let Ky (i j : κ) := K (e i) (e j)
  let zy (t : ℝ) := z t ∘ e
  let yy (t : ℝ) := y t ∘ e
  have hyy (t : ℝ) (ht : t ∈ Icc a b) (i : κ) : HasDerivAt (fun s ↦ yy s i)
      (drift Ky (g ∘ e) (h ∘ e) (yy t + zy t) i) t := by
    have hreindex : yy t + zy t = (y t + z t) ∘ e := rfl
    rw [hreindex, drift_reindex]
    exact hy t ht (e i)
  have heq : EqOn v yy (Icc a b) :=
    shifted_ode_unique Ky (g ∘ e) (h ∘ e) (fun i ↦ hg (e i)) zy v yy h₀ hv hyy
  refine ⟨heq, ?_⟩
  intro t ht
  change (∑ j : κ, (v t j + z t (e j))) = ∑ i : ι, (y t i + z t i)
  rw [heq ht]
  exact e.sum_comp (fun i ↦ y t i + z t i)

end C173.Pathwise
