/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedEulerOwnLeft
public import LeanPool.TwoHarmonicPrice.NativeUniformWindowGridLaw
public import LeanPool.TwoHarmonicPrice.NativeSignedEulerPhysicalWeakMax

/-! # First-passage bounds for the original signed Euler pair on shared physical dates -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped MeasureTheory

namespace C201.AppendixB.Path

/-- Two actual signed Euler interpolants on one Wiener sample, observed over
one physical refinement. The crossing probability at any observation date
is charged by actual frozen coefficient differences at their own old
states, not by terminal state differences or the number of observations. -/
theorem native_signed_euler_pair_observed_weak_max {Ω d m : Type*} [M : MeasurableSpace Ω]
    [Fintype m] (P : Measure Ω) [IsProbabilityMeasure P] {a b : ℝ}
    (F : ℝ → MeasurableSpace Ω) (W : ℝ → Ω → m → ℝ) (Fm : Monotone F)
    (Wm : ∀ t j, @Measurable Ω ℝ (F t) _ (fun ω => W t ω j))
    (wd : NativeWindowDriverWitness (a := a) (b := b) P (fun t => F t) (fun t => W t))
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ)
    (Y : Ω → d → ℝ) (Ym : @Measurable Ω (d → ℝ) (F a) _ Y) (βm : ∀ i, Measurable (β · i))
    (vm : ∀ i, Measurable (v · i)) (sm : ∀ i j, Measurable (fun z => σ z i j)) (Tx Ty : ℕ → ℝ)
    (r : ℕ → Icc a b) (Txm : Monotone Tx) (Tym : Monotone Ty) (rm : Monotone r)
    (x0 : Tx 0 = a) (y0 : Ty 0 = a) (r0 : (r 0 : ℝ) = a) (nx ny n : ℕ) (lx ly : ℕ → ℕ)
    (pxl : ∀ k, Tx (lx k) ≤ r k) (pyl : ∀ k, Ty (ly k) ≤ r k)
    (pxr : ∀ k < n, lx k < nx ∧ (r (k + 1) : ℝ) ≤ Tx (lx k + 1))
    (pyr : ∀ k < n, ly k < ny ∧ (r (k + 1) : ℝ) ≤ Ty (ly k + 1)) (C : ℝ) (C0 : 0 ≤ C)
    (bb : ∀ z i, ‖β z i + sign.value * v z i‖ ≤ C) (sb : ∀ z i j, ‖σ z i j‖ ≤ C) (i : d)
    (e : ℝ) (ep : 0 < e) :
    let X := nativeSignedLiftEulerPath sign β v σ Tx W Y nx
    let U := nativeSignedLiftEulerPath sign β v σ Ty W Y ny
    let A k := nativeSignedLiftEulerNode sign β v σ Tx W Y (lx k)
    let B k := nativeSignedLiftEulerNode sign β v σ Ty W Y (ly k)
    let h k := (r (k + 1) : ℝ) - (r k : ℝ)
    let drift z := β z i + sign.value * v z i
    e * P.real {ω | ∃ k ≤ n, e ≤ (X (r k) ω i - U (r k) ω i) ^ 2} ≤
      4 *
        ((∑ k ∈ range n, h k) *
            (∑ k ∈ range n, h k * ∫ ω, (drift (A k ω) - drift (B k ω)) ^ 2 ∂P) +
          ∑ k ∈ range n,
            h k * ∫ ω, ∑ j, (Real.sqrt 2 * (σ (A k ω) i j - σ (B k ω) i j)) ^ 2 ∂P) := by
  classical
  let X := nativeSignedLiftEulerPath sign β v σ Tx W Y nx
  let U := nativeSignedLiftEulerPath sign β v σ Ty W Y ny
  let A k := nativeSignedLiftEulerNode sign β v σ Tx W Y (lx k)
  let B k := nativeSignedLiftEulerNode sign β v σ Ty W Y (ly k)
  let h k := (r (k + 1) : ℝ) - (r k : ℝ)
  let drift z := β z i + sign.value * v z i
  let D k ω := drift (A k ω) - drift (B k ω)
  let c k j ω := Real.sqrt 2 * (σ (A k ω) i j - σ (B k ω) i j)
  let dW k j ω := W (r (k + 1)) ω j - W (r k) ω j
  let G k := F (r k)
  have gm : Monotone G := fun k l kl => Fm (rm kl)
  have sub (k : ℕ) : G k ≤ M := wd.pastLe (r k)
  have Am (k : ℕ) : @Measurable Ω (d → ℝ) (G k) _ (A k) :=
    (native_signed_lift_euler_node_adapted sign β v σ Tx Txm W Y F Fm (x0.symm ▸ Ym) Wm βm vm
          sm (lx k)).mono
      (Fm (pxl k)) le_rfl
  have Bm (k : ℕ) : @Measurable Ω (d → ℝ) (G k) _ (B k) :=
    (native_signed_lift_euler_node_adapted sign β v σ Ty Tym W Y F Fm (y0.symm ▸ Ym) Wm βm vm
          sm (ly k)).mono
      (Fm (pyl k)) le_rfl
  have cm (k : ℕ) (j : m) : @Measurable Ω ℝ (G k) _ (c k j) :=
    (((sm i j).comp (Am k)).sub ((sm i j).comp (Bm k))).const_mul _
  have cb (k : ℕ) (j : m) (ω : Ω) : ‖c k j ω‖ ≤ Real.sqrt 2 * (C + C) := by
    change ‖Real.sqrt 2 * _‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (sb _ i j) (sb _ i j)))
        (Real.sqrt_nonneg _)
  have dm : Measurable drift := (βm i).add ((vm i).const_mul _)
  have Dm (k : ℕ) : Measurable (D k) :=
    ((dm.comp (Am k)).sub (dm.comp (Bm k))).mono (sub k) le_rfl
  have Di (k : ℕ) : Integrable (fun ω => (D k ω) ^ 2) P := by
    refine (integrable_const ((C + C) ^ 2)).mono' ((Dm k).pow_const 2).aestronglyMeasurable ?_
    exact
      Filter.Eventually.of_forall fun ω => by
        rw [norm_pow]
        exact
          pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (add_le_add (bb _ i) (bb _ i))) 2
  have st (k : ℕ) := rm (Nat.le_succ k)
  have nn (k : ℕ) : 0 ≤ h k := sub_nonneg.mpr (st k)
  have wm (k : ℕ) (j : m) : @Measurable Ω ℝ (G (k + 1)) _ (dW k j) :=
    (Wm (r (k + 1)) j).sub ((Wm (r k) j).mono (gm (Nat.le_succ k)) le_rfl)
  have est :=
    native_adapted_drift_noise_weak_max P G gm sub c dW _ h (by positivity) nn cm cb wm
      (fun k => wd.fresh _ _ (st k)) (fun k => wd.axes _ _ (st k))
      (fun k => wd.oneInt _ _ (st k)) (fun k => wd.mean _ _ (st k))
      (fun k => wd.twoInt _ _ (st k)) (fun k => wd.second _ _ (st k)) n e ep D Dm Di
  have start (T : ℕ → ℝ) (tm : Monotone T) (t0 : T 0 = a) (N : ℕ) (ω : Ω) :
    nativeSignedLiftEulerPath sign β v σ T W Y N a ω = Y ω := by
    induction N with
    | zero => rfl
    | succ k ih =>
      simpa only [nativeSignedLiftEulerPath,
        ite_eq_left (t0 ▸ tm (Nat.zero_le k) : a ≤ T k)] using ih
  have cell (T : ℕ → ℝ) (tm : Monotone T) (N l k : ℕ) (lN : l < N) (left : T l ≤ (r k : ℝ))
    (right : (r (k + 1) : ℝ) ≤ T (l + 1)) (ω : Ω) :
    let V := nativeSignedLiftEulerPath sign β v σ T W Y N
    let J := nativeSignedLiftEulerNode sign β v σ T W Y l ω
    V (r (k + 1)) ω i - V (r k) ω i = h k * drift J + Real.sqrt 2 * ∑ j, σ J i j * dW k j ω := by
    dsimp only
    rw [native_signed_lift_euler_path_on_cell sign β v σ T tm W Y N l lN _ (left.trans (st k))
        right,
      native_signed_lift_euler_path_on_cell sign β v σ T tm W Y N l lN _ left
        ((show (r k : ℝ) ≤ (r (k + 1) : ℝ) from st k).trans right)]
    simp only [nativeSignedLiftEulerSegment, nativeSignedLiftEulerStep, dW, drift, h, mul_sub,
      sum_sub_distrib]
    ring
  have eq (k : ℕ) (kn : k ≤ n) (ω : Ω) :
    X (r k) ω i - U (r k) ω i =
      (∑ l ∈ range k, h l * D l ω) + nativeAdaptedCurrent c dW k ω := by
    induction k with
    | zero => simp [X, U, r0, start Tx Txm x0, start Ty Tym y0, nativeAdaptedCurrent]
    | succ k ih =>
      have kn' : k < n := kn
      have ex := cell Tx Txm nx (lx k) k (pxr k kn').1 (pxl k) (pxr k kn').2 ω
      have ey := cell Ty Tym ny (ly k) k (pyr k kn').1 (pyl k) (pyr k kn').2 ω
      change
        X (r (k + 1)) ω i - X (r k) ω i =
          h k * drift (A k ω) + Real.sqrt 2 * ∑ j, σ (A k ω) i j * dW k j ω at ex
      change
        U (r (k + 1)) ω i - U (r k) ω i =
          h k * drift (B k ω) + Real.sqrt 2 * ∑ j, σ (B k ω) i j * dW k j ω at ey
      have dif :
        nativeAdaptedCell (c k) (dW k) ω =
          Real.sqrt 2 * ((∑ j, σ (A k ω) i j * dW k j ω) - ∑ j, σ (B k ω) i j * dW k j ω) := by
        simp only [nativeAdaptedCell, c, mul_assoc, sub_mul, mul_sub, sum_sub_distrib,
          mul_sum]
      rw [sum_range_succ]
      change _ = _ + ((∑ l ∈ range (k + 1), nativeAdaptedCell (c l) (dW l) ω))
      rw [sum_range_succ, dif]
      change _ = _ + (nativeAdaptedCurrent c dW k ω + _)
      dsimp only [D]
      linarith only [ex, ey, ih kn'.le]
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) ?_) ep.le) est
  intro ω hit
  obtain ⟨k, kn, hi⟩ := hit
  exact ⟨k, kn, (eq k kn ω) ▸ hi⟩
end C201.AppendixB.Path
