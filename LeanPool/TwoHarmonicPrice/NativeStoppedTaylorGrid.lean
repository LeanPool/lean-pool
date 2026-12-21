/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeFreshDriverPair
public import Mathlib.Probability.Independence.Integration

/-! # Exact stopped finite Taylor test of the original native Brownian grid
A bounded stopping index is tested by its predictable alive indicators.
The endpoint stays on the same physical grid. The only error is the
literal Taylor remainder of the original path at adjacent grid dates. -/
@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace C201.AppendixB.Path

/-- Integrability and zero expectation of a signed, genuine past test
times one centered original Brownian driver increment. -/
theorem native_adapted_driver_linear_zero {Ω ι : Type*} [M : MeasurableSpace Ω]
    (P : Measure Ω) (past : MeasurableSpace Ω) (sub : past ≤ M)
    (dW : ι → Ω → ℝ) (k : ι) (A : Ω → ℝ)
    (fresh :
      Indep past ((inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω i => dW i ω)) P)
    (dm : @Measurable Ω ℝ M _ (dW k)) (am : @Measurable Ω ℝ past _ A) (ai : Integrable A P)
    (di : Integrable (dW k) P) (dz : (∫ ω, dW k ω ∂P) = 0) :
    Integrable (fun ω => A ω * dW k ω) P ∧ (∫ ω, A ω * dW k ω ∂P) = 0 := by
  let : MeasurableSpace Ω := M
  let vec (ω : Ω) (i : ι) := dW i ω
  have va :
    @Measurable Ω (ι → ℝ) ((inferInstance : MeasurableSpace (ι → ℝ)).comap vec) _ vec :=
    Measurable.of_comap_le le_rfl
  have right :
    (inferInstance : MeasurableSpace ℝ).comap (dW k) ≤
      (inferInstance : MeasurableSpace (ι → ℝ)).comap vec :=
    ((measurable_pi_apply k).comp va).comap_le
  have ind : IndepFun A (dW k) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le fresh am.comap_le right)
  exact
    ⟨ind.integrable_mul ai di, by
      rw [ind.integral_fun_mul_eq_mul_integral (am.mono sub le_rfl).aestronglyMeasurable
          dm.aestronglyMeasurable,
        dz, mul_zero]⟩

/-- Exact first-order frozen physical row. The mobility projection is the
same rectangular sigma and sqrt(2) normalization as the Hessian cell. -/
def nativePhysicalFrozenLinear {Ω : Type*} (d m : ℕ) (σ : Ω → ℕ → ℕ → ℝ) (dW : ℕ → Ω → ℝ)
    (g : Ω → ℕ → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt 2 * ∑ i ∈ range d, g ω i * frozenNativeNoise m σ dW i ω

/-- An adapted, signed past test times the original physical linear
Taylor term is integrable and centered on the same Brownian sample. -/
theorem native_weighted_frozen_linear_zero {Ω : Type*} [M : MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (past : MeasurableSpace Ω) (sub : past ≤ M) (d m : ℕ)
    (σ : Ω → ℕ → ℕ → ℝ) (dW : ℕ → Ω → ℝ) (g : Ω → ℕ → ℝ) (Z : Ω → ℝ) (C : ℝ)
    (fresh :
      Indep past
        ((inferInstance : MeasurableSpace (Fin m → ℝ)).comap (fun ω (k : Fin m) => dW k ω)) P)
    (dm : ∀ k : Fin m, @Measurable Ω ℝ M _ (dW k)) (di : ∀ k : Fin m, Integrable (dW k) P)
    (dz : ∀ k : Fin m, (∫ ω, dW k ω ∂P) = 0)
    (coefMeas : ∀ i < d, ∀ k < m, @Measurable Ω ℝ past _ (fun ω => (Z ω * g ω i) * σ ω i k))
    (coefBound : ∀ i < d, ∀ k < m, ∀ ω, ‖(Z ω * g ω i) * σ ω i k‖ ≤ C) :
    Integrable (fun ω => Z ω * nativePhysicalFrozenLinear d m σ dW g ω) P ∧
      (∫ ω, Z ω * nativePhysicalFrozenLinear d m σ dW g ω ∂P) = 0 := by
  let : MeasurableSpace Ω := M
  let a (i k : ℕ) (ω : Ω) := (Z ω * g ω i) * σ ω i k
  let f (i k : ℕ) (ω : Ω) := a i k ω * dW k ω
  have ht (i : ℕ) (hi : i < d) (k : ℕ) (hk : k < m) :
    Integrable (f i k) P ∧ (∫ ω, f i k ω ∂P) = 0 := by
    have ai : Integrable (a i k) P :=
      (integrable_const C).mono' ((coefMeas i hi k hk).mono sub le_rfl).aestronglyMeasurable
        (Filter.Eventually.of_forall (coefBound i hi k hk))
    exact
      native_adapted_driver_linear_zero P past sub (fun (j : Fin m) => dW j) ⟨k, hk⟩ (a i k)
        fresh (dm ⟨k, hk⟩) (coefMeas i hi k hk) ai (di ⟨k, hk⟩) (dz ⟨k, hk⟩)
  have eq :
    (fun ω => Z ω * nativePhysicalFrozenLinear d m σ dW g ω) = fun ω =>
      Real.sqrt 2 * ∑ i ∈ range d, ∑ k ∈ range m, f i k ω := by
    funext ω
    dsimp only [nativePhysicalFrozenLinear, frozenNativeNoise]
    rw [mul_left_comm (Z ω), mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro k _
    dsimp only [f, a]
    ring
  rw [eq]
  have hsum (i : ℕ) (hi : i ∈ range d) : Integrable (fun ω => ∑ k ∈ range m, f i k ω) P :=
    integrable_finsetSum _ fun k hk => (ht i (mem_range.mp hi) k (mem_range.mp hk)).1
  refine ⟨(integrable_finsetSum _ hsum).const_mul _, ?_⟩
  have ee (i : ℕ) (hi : i ∈ range d) : (∫ ω, ∑ k ∈ range m, f i k ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun k hk => (ht i (mem_range.mp hi) k (mem_range.mp hk)).1)]
    exact sum_eq_zero fun k hk => (ht i (mem_range.mp hi) k (mem_range.mp hk)).2
  rw [integral_const_mul, integral_finsetSum _ hsum, sum_eq_zero ee, mul_zero]

/-- The exact predictable stopping multiplier, including arbitrary real
signed weight supplied by the original past test. -/
def nativeAliveWeight {Ω : Type*} (H : Ω → ℝ) (N : Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  if k < N ω then H ω else 0

/-- A true stopping index makes the alive coefficient a legitimate past
test; the caller witnesses measurability of the original alive event. -/
theorem native_alive_weight_measurable {Ω : Type*} [MeasurableSpace Ω] (H : Ω → ℝ) (N : Ω → ℕ)
    (k : ℕ) (hm : Measurable H) (alive : MeasurableSet {ω | k < N ω}) :
    Measurable (nativeAliveWeight H N k) := by
  have e : nativeAliveWeight H N k = ({ω | k < N ω} : Set Ω).indicator H := by
    funext ω
    by_cases h : k < N ω <;> simp [nativeAliveWeight, Set.indicator, h]
  rw [e]
  exact hm.indicator alive

private theorem native_stopped_telescope (u : ℕ → ℝ) (n N : ℕ) (H : ℝ) :
    (∑ k ∈ range n, (if k < N then H else 0) * (u (k + 1) - u k)) = H * (u (min n N) - u 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n < N
    · rw [ite_eq_left h, min_eq_left (Nat.le_of_lt h), min_eq_left (by omega : n + 1 ≤ N)]
      ring
    · have e : N ≤ n := by omega
      rw [ite_eq_right h, min_eq_right e, min_eq_right (by omega : N ≤ n + 1), zero_mul,
        add_zero]

/-- Cancel the two tested Brownian terms inside the stopped finite grid.
Here L is the original frozen first-order noise, Q the actual quadratic
cell (including 1/2), V the corresponding mobility contraction, and D the
literal signed drift contraction. Their native probabilistic seats supply
the two tested equalities. The residual on the right is defined by the
actual adjacent endpoint reads, not a fitted observable or limit premise. -/
theorem native_stopped_taylor_grid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (N : Ω → ℕ) (H : Ω → ℝ) (h : ℕ → ℝ) (U D L Q V : ℕ → Ω → ℝ)
    (yInt :
      ∀ k < n, Integrable (fun ω => nativeAliveWeight H N k ω * (U (k + 1) ω - U k ω)) P)
    (dInt : ∀ k < n, Integrable (fun ω => nativeAliveWeight H N k ω * D k ω) P)
    (lInt : ∀ k < n, Integrable (fun ω => nativeAliveWeight H N k ω * L k ω) P)
    (qInt : ∀ k < n, Integrable (fun ω => nativeAliveWeight H N k ω * Q k ω) P)
    (vInt : ∀ k < n, Integrable (fun ω => nativeAliveWeight H N k ω * V k ω) P)
    (linearCenter : ∀ k < n, (∫ ω, nativeAliveWeight H N k ω * L k ω ∂P) = 0)
    (quadraticPay :
      ∀ k < n,
        (∫ ω, nativeAliveWeight H N k ω * Q k ω ∂P) =
          h k * (∫ ω, nativeAliveWeight H N k ω * V k ω ∂P)) :
    (∫ ω, H ω * (U (min n (N ω)) ω - U 0 ω) ∂P) -
        (∑ k ∈ range n, h k * ∫ ω, nativeAliveWeight H N k ω * (D k ω + V k ω) ∂P) =
      ∫ ω,
        ∑ k ∈ range n,
          nativeAliveWeight H N k ω *
            (U (k + 1) ω - U k ω - (h k * D k ω + L k ω + Q k ω)) ∂P := by
  let W k := nativeAliveWeight H N k
  let y k ω := W k ω * (U (k + 1) ω - U k ω)
  let d k ω := W k ω * D k ω
  let l k ω := W k ω * L k ω
  let q k ω := W k ω * Q k ω
  let v k ω := W k ω * V k ω
  let r k ω := y k ω - (h k * d k ω + l k ω + q k ω)
  have f (ω : Ω) : H ω * (U (min n (N ω)) ω - U 0 ω) = ∑ k ∈ range n, y k ω :=
    (native_stopped_telescope (fun i => U i ω) n (N ω) (H ω)).symm
  have rform (k : ℕ) (ω : Ω) :
    W k ω * (U (k + 1) ω - U k ω - (h k * D k ω + L k ω + Q k ω)) = r k ω := by
    dsimp [r, y, d, l, q]
    ring
  have dform (k : ℕ) : (fun ω => W k ω * (D k ω + V k ω)) = fun ω => d k ω + v k ω := by
    funext ω
    exact mul_add _ _ _
  have ri (k : ℕ) (hk : k ∈ range n) : Integrable (r k) P :=
    (yInt k (mem_range.mp hk)).sub
      ((((dInt k (mem_range.mp hk)).const_mul (h k)).add (lInt k (mem_range.mp hk))).add
        (qInt k (mem_range.mp hk)))
  change
    _ - (∑ k ∈ range n, h k * ∫ ω, W k ω * (D k ω + V k ω) ∂P) =
      ∫ ω, ∑ k ∈ range n, W k ω * (U (k + 1) ω - U k ω - (h k * D k ω + L k ω + Q k ω)) ∂P
  simp_rw [f, rform, dform]
  rw [integral_finsetSum _ (fun k hk => yInt k (mem_range.mp hk)), integral_finsetSum _ ri, ←
    sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hkn := mem_range.mp hk
  rw [integral_add (dInt k hkn) (vInt k hkn)]
  symm
  let dh (ω : Ω) := h k * d k ω
  have iy : Integrable (y k) P := yInt k hkn
  have idh : Integrable dh P := (dInt k hkn).const_mul (h k)
  have il : Integrable (l k) P := lInt k hkn
  have iq : Integrable (q k) P := qInt k hkn
  have dhEq : (∫ ω, dh ω ∂P) = h k * ∫ ω, d k ω ∂P := integral_const_mul _ _
  change (∫ ω, (y k - (dh + l k + q k)) ω ∂P) = _
  have e1 :
    (∫ ω, (y k - (dh + l k + q k)) ω ∂P) = (∫ ω, y k ω ∂P) - (∫ ω, (dh + l k + q k) ω ∂P) :=
    integral_sub iy ((idh.add il).add iq)
  have e2 : (∫ ω, (dh + l k + q k) ω ∂P) = (∫ ω, (dh + l k) ω ∂P) + (∫ ω, q k ω ∂P) :=
    integral_add (idh.add il) iq
  have e3 : (∫ ω, (dh + l k) ω ∂P) = (∫ ω, dh ω ∂P) + (∫ ω, l k ω ∂P) := integral_add idh il
  rw [e1, e2, e3, dhEq, show (∫ ω, l k ω ∂P) = 0 from linearCenter k hkn,
    show (∫ ω, q k ω ∂P) = h k * ∫ ω, v k ω ∂P from quadraticPay k hkn]
  change
    (∫ ω, y k ω ∂P) - (h k * (∫ ω, d k ω ∂P) + 0 + h k * ∫ ω, v k ω ∂P) =
      (∫ ω, y k ω ∂P) - h k * ((∫ ω, d k ω ∂P) + ∫ ω, v k ω ∂P)
  ring

end C201.AppendixB.Path
