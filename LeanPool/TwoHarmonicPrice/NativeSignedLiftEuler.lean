/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Piecewise

/-! # Same-driver Euler construction on the original signed real lift
The drift in the original lift is β+sign·v, with β=π⁻¹ div(πM).
The volatility is the actual sqrt(2) σ, with σσᵀ=M. This file constructs
continuous adapted Euler paths using the same given driver and initial
lift. It does not assert their stochastic convergence or identify the
manuscript diffusion law from a finite Euler approximation. -/
@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace C201.AppendixB.Path

/-- One exact same-driver Euler step on the periodic real lift. -/
def nativeSignedLiftEulerStep {d m : Type*} [Fintype m] (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (x : d → ℝ) (h : ℝ) (ΔW : m → ℝ)
    (i : d) : ℝ :=
  x i + h * (β x i + sign.value * v x i) + Real.sqrt 2 * ∑ j, σ x i j * ΔW j

/-- Actual signed Euler node values built recursively from their own
earlier state, not from an externally supplied reference trajectory. -/
def nativeSignedLiftEulerNode {Ω d m : Type*} [Fintype m] (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ) (W : ℝ → Ω → m → ℝ)
    (Y : Ω → d → ℝ) : ℕ → Ω → d → ℝ
  | 0 => Y
  | k + 1 => fun ω =>
    nativeSignedLiftEulerStep sign β v σ (nativeSignedLiftEulerNode sign β v σ T W Y k ω)
      (T (k + 1) - T k) (fun j => W (T (k + 1)) ω j - W (T k) ω j)

/-- Continuous-time cell on the same driver, using the actual own-left
state and a literal W(t)−W(T_k) increment. -/
def nativeSignedLiftEulerSegment {Ω d m : Type*} [Fintype m] (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ) (W : ℝ → Ω → m → ℝ)
    (Y : Ω → d → ℝ) (k : ℕ) (t : ℝ) (ω : Ω) : d → ℝ :=
  nativeSignedLiftEulerStep sign β v σ (nativeSignedLiftEulerNode sign β v σ T W Y k ω)
    (t - T k) (fun j => W t ω j - W (T k) ω j)

/-- Literal left endpoint of a signed Euler segment. -/
theorem native_signed_lift_segment_left {Ω d m : Type*} [Fintype m] (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ) (W : ℝ → Ω → m → ℝ)
    (Y : Ω → d → ℝ) (k : ℕ) (ω : Ω) :
    nativeSignedLiftEulerSegment sign β v σ T W Y k (T k) ω =
      nativeSignedLiftEulerNode sign β v σ T W Y k ω := by
  funext i
  simp [nativeSignedLiftEulerSegment, nativeSignedLiftEulerStep]

/-- Literal right endpoint of that same segment is the next actual node. -/
theorem native_signed_lift_segment_right {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (k : ℕ) (ω : Ω) :
    nativeSignedLiftEulerSegment sign β v σ T W Y k (T (k + 1)) ω =
      nativeSignedLiftEulerNode sign β v σ T W Y (k + 1) ω :=
  rfl

/-- The canonical Euler interpolation, stopped continuously at its last
physical date. No new random variable is used after the original start
and the given whole driver. -/
def nativeSignedLiftEulerPath {Ω d m : Type*} [Fintype m] (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ) (W : ℝ → Ω → m → ℝ)
    (Y : Ω → d → ℝ) : ℕ → ℝ → Ω → d → ℝ
  | 0 => fun _ => Y
  | k + 1 => fun t ω =>
    if t ≤ T k then nativeSignedLiftEulerPath sign β v σ T W Y k t ω
    else nativeSignedLiftEulerSegment sign β v σ T W Y k (min t (T (k + 1))) ω

/-- Path endpoint at the exact sought node, even for repeated physical
dates. Zero elapsed time introduces no motion. -/
theorem native_signed_lift_euler_path_node {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (Tm : Monotone T) (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (k : ℕ) (ω : Ω) :
    nativeSignedLiftEulerPath sign β v σ T W Y k (T k) ω =
      nativeSignedLiftEulerNode sign β v σ T W Y k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : T (k + 1) ≤ T k
    · have e : T (k + 1) = T k := le_antisymm h (Tm (Nat.le_succ k))
      simp only [nativeSignedLiftEulerPath, e, le_rfl, ite_true, ih]
      rw [← native_signed_lift_segment_right, e, native_signed_lift_segment_left]
    · simp only [nativeSignedLiftEulerPath, ite_eq_right h, min_self,
        native_signed_lift_segment_right]

/-- This actual lifted interpolation is continuous when the original
driver paths are continuous. The piecewise attachment uses the original
node matching, not a replacement path or matching in distribution. -/
theorem native_signed_lift_euler_path_continuous {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (Tm : Monotone T) (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (ω : Ω)
    (Hw : ∀ j, Continuous (fun t => W t ω j)) (k : ℕ) :
    Continuous (fun t => nativeSignedLiftEulerPath sign β v σ T W Y k t ω) := by
  induction k with
  | zero => exact continuous_const
  | succ k
    ih =>
    have seg : Continuous (fun t => nativeSignedLiftEulerSegment sign β v σ T W Y k t ω) := by
      apply continuous_pi
      intro i
      unfold nativeSignedLiftEulerSegment nativeSignedLiftEulerStep
      apply Continuous.add
      · exact continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
      · apply continuous_const.mul
        exact
          continuous_finsetSum _ fun j _ => continuous_const.mul ((Hw j).sub continuous_const)
    change
      Continuous
        (fun t =>
          if t ≤ T k then nativeSignedLiftEulerPath sign β v σ T W Y k t ω
          else nativeSignedLiftEulerSegment sign β v σ T W Y k (min t (T (k + 1))) ω)
    apply
      continuous_if_le continuous_id continuous_const ih.continuousOn
        (seg.comp (continuous_id.min continuous_const)).continuousOn
    intro t ht
    change t = T k at ht
    subst t
    change
      nativeSignedLiftEulerPath sign β v σ T W Y k (T k) ω =
        nativeSignedLiftEulerSegment sign β v σ T W Y k (min (T k) (T (k + 1))) ω
    rw [min_eq_left (Tm (Nat.le_succ k)), native_signed_lift_segment_left,
      native_signed_lift_euler_path_node sign β v σ T Tm W Y]

private theorem signed_lift_step_measurable {Ω d m : Type*} [Fintype m] [MeasurableSpace Ω]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ)
    (x : Ω → d → ℝ) (h : ℝ) (ΔW : Ω → m → ℝ) (xm : Measurable x)
    (dm : ∀ j, Measurable (fun ω => ΔW ω j)) (bm : ∀ i, Measurable (β · i))
    (vm : ∀ i, Measurable (v · i)) (sm : ∀ i j, Measurable (fun p => σ p i j)) :
    Measurable (fun ω => nativeSignedLiftEulerStep sign β v σ (x ω) h (ΔW ω)) := by
  apply Measurable.of_eval
  intro i
  unfold nativeSignedLiftEulerStep
  apply Measurable.add
  · exact
      ((measurable_pi_apply i).comp xm).add
        (measurable_const.mul (((bm i).comp xm).add (measurable_const.mul ((vm i).comp xm))))
  · apply measurable_const.mul
    exact measurable_fun_sum _ fun j _ => ((sm i j).comp xm).mul (dm j)

/-- Each original Euler node is measurable at its own physical date in
the actual driver/initial filtration. -/
theorem native_signed_lift_euler_node_adapted {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (Tm : Monotone T) (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (F : ℝ → MeasurableSpace Ω)
    (Fm : Monotone F) (Ym : @Measurable Ω (d → ℝ) (F (T 0)) _ Y)
    (Wm : ∀ t j, @Measurable Ω ℝ (F t) _ (fun ω => W t ω j)) (bm : ∀ i, Measurable (β · i))
    (vm : ∀ i, Measurable (v · i)) (sm : ∀ i j, Measurable (fun p => σ p i j)) (k : ℕ) :
    @Measurable Ω (d → ℝ) (F (T k)) _ (nativeSignedLiftEulerNode sign β v σ T W Y k) := by
  induction k with
  | zero => exact Ym
  | succ k ih =>
    let : MeasurableSpace Ω := F (T (k + 1))
    have late := Fm (Tm (Nat.le_succ k))
    exact
      signed_lift_step_measurable sign β v σ _ _ _ (ih.mono late le_rfl)
        (fun j => (Wm (T (k + 1)) j).sub ((Wm (T k) j).mono late le_rfl)) bm vm sm

/-- The actual interpolation is adapted on the physical horizon, including
when the last segment is clipped at its original endpoint. -/
theorem native_signed_lift_euler_path_adapted {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (Tm : Monotone T) (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (F : ℝ → MeasurableSpace Ω)
    (Fm : Monotone F) (Ym : @Measurable Ω (d → ℝ) (F (T 0)) _ Y)
    (Wm : ∀ t j, @Measurable Ω ℝ (F t) _ (fun ω => W t ω j)) (bm : ∀ i, Measurable (β · i))
    (vm : ∀ i, Measurable (v · i)) (sm : ∀ i j, Measurable (fun p => σ p i j)) (k : ℕ) {t : ℝ}
    (ht : T 0 ≤ t) :
    @Measurable Ω (d → ℝ) (F t) _ (nativeSignedLiftEulerPath sign β v σ T W Y k t) := by
  induction k with
  | zero => exact Ym.mono (Fm ht) le_rfl
  | succ k ih =>
    by_cases hk : t ≤ T k
    · simpa only [nativeSignedLiftEulerPath, ite_eq_left hk] using ih
    · have left : F (T k) ≤ F t := Fm (le_of_lt (lt_of_not_ge hk))
      have right : F (min t (T (k + 1))) ≤ F t := Fm (min_le_left _ _)
      let : MeasurableSpace Ω := F t
      have hn :=
        native_signed_lift_euler_node_adapted sign β v σ T Tm W Y F Fm Ym Wm bm vm sm k
      have h :=
        signed_lift_step_measurable sign β v σ _ (min t (T (k + 1)) - T k)
          (fun ω j => W (min t (T (k + 1))) ω j - W (T k) ω j) (hn.mono left le_rfl)
          (fun j =>
            ((Wm (min t (T (k + 1))) j).mono right le_rfl).sub
              ((Wm (T k) j).mono left le_rfl))
          bm vm sm
      simpa only [nativeSignedLiftEulerPath, ite_eq_right hk,
        nativeSignedLiftEulerSegment] using h

/-- The actual signed lift respects a period-lattice shift. With the same
original driver, starting from the other lift representative translates
every Euler state by that same lattice vector, leaving quotient coordinates
unchanged. -/
theorem native_signed_lift_euler_period_translate {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (p : d → ℝ) (hb : ∀ x, β (x + p) = β x)
    (hv : ∀ x, v (x + p) = v x) (hs : ∀ x, σ (x + p) = σ x) (k : ℕ) (ω : Ω) :
    nativeSignedLiftEulerNode sign β v σ T W (fun ω => Y ω + p) k ω =
      nativeSignedLiftEulerNode sign β v σ T W Y k ω + p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [nativeSignedLiftEulerNode, ih]
    funext i
    simp only [nativeSignedLiftEulerStep, hb, hv, hs, Pi.add_apply]
    ring

/-- Every completed Euler state is its own initial lift plus the literal
signed drift-duration sum and the same original Brownian increment sum.
The original own-left state is retained in both coefficients. -/
theorem native_signed_lift_euler_node_integral_form {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (n : ℕ) (ω : Ω) (i : d) :
    let X := fun k => nativeSignedLiftEulerNode sign β v σ T W Y k ω
    X n i =
      Y ω i +
        ∑ k ∈ range n,
          ((T (k + 1) - T k) * (β (X k) i + sign.value * v (X k) i) +
            Real.sqrt 2 * ∑ j, σ (X k) i j * (W (T (k + 1)) ω j - W (T k) ω j)) := by
  let X k := nativeSignedLiftEulerNode sign β v σ T W Y k ω
  let inc k :=
    (T (k + 1) - T k) * (β (X k) i + sign.value * v (X k) i) +
      Real.sqrt 2 * ∑ j, σ (X k) i j * (W (T (k + 1)) ω j - W (T k) ω j)
  change X n i = Y ω i + ∑ k ∈ range n, inc k
  induction n with
  | zero => simp [X, nativeSignedLiftEulerNode]
  | succ k
    ih =>
    have e : X (k + 1) i = X k i + inc k := by
      simp only [X, nativeSignedLiftEulerNode, nativeSignedLiftEulerStep, inc]
      ring
    rw [e, ih, sum_range_succ]
    ring

end C201.AppendixB.Path
