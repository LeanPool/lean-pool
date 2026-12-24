/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedEulerStability

/-! # Physical cell readback and own-left energy of the signed Euler lift -/
@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace C201.AppendixB.Path

/-- Squared Euclidean distance on the original finite real lift. -/
def nativeLiftSquareDistance {d : Type*} [Fintype d] (x y : d → ℝ) : ℝ :=
  ∑ i, (x i - y i) ^ 2

/-- Read the actual interpolation as its own Euler segment on a closed
physical cell. The statement includes clock ties and both endpoints. -/
theorem native_signed_lift_euler_path_on_cell {Ω d m : Type*} [Fintype m]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ)
    (Tm : Monotone T) (W : ℝ → Ω → m → ℝ) (Y : Ω → d → ℝ) (N j : ℕ) (jn : j < N) (t : ℝ)
    (left : T j ≤ t) (right : t ≤ T (j + 1)) :
    nativeSignedLiftEulerPath sign β v σ T W Y N t =
      nativeSignedLiftEulerSegment sign β v σ T W Y j t := by
  induction N with
  | zero => omega
  | succ n ih =>
    funext ω
    by_cases earlier : j < n
    · have ht : t ≤ T n := right.trans (Tm (by omega))
      simpa only [nativeSignedLiftEulerPath, ite_eq_left ht] using congrFun (ih earlier) ω
    · have last : j = n := by omega
      subst j
      by_cases ht : t ≤ T n
      · have eq : t = T n := le_antisymm ht left
        subst t
        simp only [nativeSignedLiftEulerPath, ite_eq_left ht,
          native_signed_lift_euler_path_node sign β v σ T Tm W Y,
          native_signed_lift_segment_left]
      · simp only [nativeSignedLiftEulerPath, ite_eq_right ht, min_eq_left right]

private theorem integrable_of_native_cap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {f : Ω → ℝ} {C : ℝ} (fm : Measurable f) (cap : ∀ ω, ‖f ω‖ ≤ C) :
    Integrable f P :=
  (integrable_const C).mono' fm.aestronglyMeasurable (Filter.Eventually.of_forall cap)

private theorem native_cap_square {x C : ℝ} (cap : ‖x‖ ≤ C) : ‖x ^ 2‖ ≤ C ^ 2 := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) cap 2

/-- Exact own-left energy on the original driver: the drift pays lag
squared and the full rectangular noise pays twice the lag. The initial
lift cancels pointwise, so no moment of it is needed. -/
theorem native_signed_lift_euler_own_left_square {Ω d m : Type*}
    [M : MeasurableSpace Ω] [Fintype d] [Fintype m] (P : Measure Ω) [IsFiniteMeasure P]
    (F : MeasurableSpace Ω) (sub : F ≤ M)
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ)
    (σ : (d → ℝ) → d → m → ℝ) (T : ℕ → ℝ) (W : ℝ → Ω → m → ℝ)
    (Y : Ω → d → ℝ) (j : ℕ) (t Bcap Acap : ℝ) (_B0 : 0 ≤ Bcap) (A0 : 0 ≤ Acap)
    (node : @Measurable Ω (d → ℝ) F _ (nativeSignedLiftEulerNode sign β v σ T W Y j))
    (bm : ∀ i, Measurable (fun z => nativeLiftSignedDrift sign β v z i))
    (sm : ∀ i l, Measurable (fun z => σ z i l))
    (bb : ∀ z i, ‖nativeLiftSignedDrift sign β v z i‖ ≤ Bcap)
    (sb : ∀ z i l, ‖σ z i l‖ ≤ Acap)
    (dm : ∀ l, @Measurable Ω ℝ M _ (fun ω => W t ω l - W (T j) ω l))
    (fresh : Indep F ((inferInstance : MeasurableSpace (m → ℝ)).comap
      (fun ω l => W t ω l - W (T j) ω l)) P)
    (axes : iIndepFun (fun l ω => W t ω l - W (T j) ω l) P)
    (di : ∀ l, Integrable (fun ω => W t ω l - W (T j) ω l) P)
    (dz : ∀ l, (∫ ω, W t ω l - W (T j) ω l ∂P) = 0)
    (ds : ∀ l, Integrable (fun ω => (W t ω l - W (T j) ω l) ^ 2) P)
    (dv : ∀ l, (∫ ω, (W t ω l - W (T j) ω l) ^ 2 ∂P) = t - T j) :
    let J := nativeSignedLiftEulerNode sign β v σ T W Y j
    let E ω := nativeLiftSquareDistance (nativeSignedLiftEulerSegment sign β v σ T W Y j t ω) (J ω)
    Integrable E P ∧ (∫ ω, E ω ∂P) =
      (t-T j)^2 * (∫ ω, ∑ i, (nativeLiftSignedDrift sign β v (J ω) i)^2 ∂P) +
      2*(t-T j) * (∫ ω, ∑ i, ∑ l, (σ (J ω) i l)^2 ∂P) := by
  classical
  let : MeasurableSpace Ω := M
  let J := nativeSignedLiftEulerNode sign β v σ T W Y j
  let B i ω := nativeLiftSignedDrift sign β v (J ω) i
  let A i l ω := σ (J ω) i l
  let h := t - T j
  let dW l ω := W t ω l - W (T j) ω l
  let Z i ω := h * B i ω
  let Q i := nativeAdaptedCell (A i) dW
  let R i ω := Z i ω + Real.sqrt 2 * Q i ω
  have BP (i : d) : @Measurable Ω ℝ F _ (B i) := (bm i).comp node
  have AP (i : d) (l : m) : @Measurable Ω ℝ F _ (A i l) := (sm i l).comp node
  have BI (i : d) : Integrable (B i) P :=
    integrable_of_native_cap P ((BP i).mono sub le_rfl) (fun ω => bb (J ω) i)
  have B2 (i : d) : Integrable (fun ω => (B i ω)^2) P :=
    integrable_of_native_cap P (((BP i).mono sub le_rfl).pow_const 2)
      (fun ω => native_cap_square (bb (J ω) i))
  have A2 (i : d) : Integrable (fun ω => ∑ l, (A i l ω)^2) P :=
    integrable_finsetSum _ fun l _ =>
      integrable_of_native_cap P (((AP i l).mono sub le_rfl).pow_const 2)
        (fun ω => native_cap_square (sb (J ω) i l))
  have coeff (i : d) (l : m) (ω : Ω) : ‖A i l ω‖ ≤ Acap := sb (J ω) i l
  have row (i : d) : Integrable (fun ω => (R i ω)^2) P ∧
      (∫ ω, (R i ω)^2 ∂P) =
        h^2 * (∫ ω, (B i ω)^2 ∂P) + 2*h * (∫ ω, ∑ l, (A i l ω)^2 ∂P) := by
    have zm : @Measurable Ω ℝ F _ (Z i) := measurable_const.mul (BP i)
    have cross := native_adapted_cell_test_zero P F sub (A i) dW (Z i) Acap
      (AP i) zm ((BI i).const_mul h) (coeff i) dm fresh di dz
    have noise := native_adapted_cell_square P F sub (A i) dW Acap h A0
      (AP i) (coeff i) dm fresh axes di dz ds dv
    let f ω := h^2 * (B i ω)^2
    let g ω := (2 * Real.sqrt 2) * (Z i ω * Q i ω)
    let k ω := 2 * (Q i ω)^2
    have fi : Integrable f P := (B2 i).const_mul _
    have gi : Integrable g P := cross.1.const_mul _
    have ki : Integrable k P := noise.1.const_mul _
    have eq : (fun ω => (R i ω)^2) = fun ω => f ω + g ω + k ω := by
      funext ω
      have root_sq : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      dsimp only [R, f, g, k, Z]
      calc
        _ = h^2 * (B i ω)^2 + (2 * Real.sqrt 2) * (h * B i ω * Q i ω) +
            (Real.sqrt 2)^2 * (Q i ω)^2 := by ring
        _ = _ := by rw [root_sq]
    have ge : (∫ ω, g ω ∂P) = 0 := by
      change (∫ ω, (2 * Real.sqrt 2) * (Z i ω * nativeAdaptedCell (A i) dW ω) ∂P) = 0
      rw [integral_const_mul, cross.2, mul_zero]
    have ke : (∫ ω, k ω ∂P) = 2*h * (∫ ω, ∑ l, (A i l ω)^2 ∂P) := by
      change (∫ ω, 2 * (nativeAdaptedCell (A i) dW ω)^2 ∂P) = _
      rw [integral_const_mul, noise.2, mul_assoc]
    have fe : (∫ ω, f ω ∂P) = h^2 * (∫ ω, (B i ω)^2 ∂P) := integral_const_mul _ _
    have e1 : (∫ ω, f ω + g ω + k ω ∂P) =
        (∫ ω, f ω + g ω ∂P) + (∫ ω, k ω ∂P) := integral_add (fi.add gi) ki
    have e2 : (∫ ω, f ω + g ω ∂P) = (∫ ω, f ω ∂P) + (∫ ω, g ω ∂P) :=
      integral_add fi gi
    rw [eq]
    exact ⟨(fi.add gi).add ki, by rw [e1, e2, fe, ge, add_zero, ke]⟩
  have expanded (ω : Ω) : nativeLiftSquareDistance
      (nativeSignedLiftEulerSegment sign β v σ T W Y j t ω) (J ω) =
      ∑ i, (R i ω)^2 := by
    unfold nativeLiftSquareDistance
    apply sum_congr rfl
    intro i _
    simp only [nativeSignedLiftEulerSegment, nativeSignedLiftEulerStep,
      R, Z, Q, h, A, B, dW, J, nativeLiftSignedDrift, nativeAdaptedCell]
    ring
  let E ω := nativeLiftSquareDistance
    (nativeSignedLiftEulerSegment sign β v σ T W Y j t ω) (J ω)
  change Integrable E P ∧ (∫ ω, E ω ∂P) =
    h^2 * (∫ ω, ∑ i, (B i ω)^2 ∂P) +
    2*h * (∫ ω, ∑ i, ∑ l, (A i l ω)^2 ∂P)
  have sumEnergy : E = fun ω => ∑ i, (R i ω)^2 := funext expanded
  rw [sumEnergy]
  refine ⟨integrable_finsetSum _ (fun i _ => (row i).1), ?_⟩
  calc
    (∫ ω, ∑ i, (R i ω)^2 ∂P) = ∑ i, ∫ ω, (R i ω)^2 ∂P :=
      integral_finsetSum _ fun i _ => (row i).1
    _ = ∑ i, (h^2 * (∫ ω, (B i ω)^2 ∂P) +
        2*h * (∫ ω, ∑ l, (A i l ω)^2 ∂P)) := sum_congr rfl fun i _ => (row i).2
    _ = h^2 * (∫ ω, ∑ i, (B i ω)^2 ∂P) +
        2*h * (∫ ω, ∑ i, ∑ l, (A i l ω)^2 ∂P) := by
      rw [sum_add_distrib, integral_finsetSum _ (fun i _ => B2 i),
        integral_finsetSum _ (fun i _ => A2 i), mul_sum, mul_sum]

/-- Bound the exact lag-squared plus lag energy by lag times a uniform
constant over a bounded physical horizon. -/
theorem native_euler_own_left_linear_bound {Ω d m : Type*} [MeasurableSpace Ω] [Fintype d]
    [Fintype m] (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → ℝ) (B : Ω → d → ℝ)
    (A : Ω → d → m → ℝ) (h H C : ℝ) (h0 : 0 ≤ h) (hH : h ≤ H) (C0 : 0 ≤ C)
    (bm : ∀ i, Measurable (fun ω => B ω i)) (am : ∀ i l, Measurable (fun ω => A ω i l))
    (bb : ∀ ω i, ‖B ω i‖ ≤ C) (ab : ∀ ω i l, ‖A ω i l‖ ≤ C)
    (energy :
      (∫ ω, E ω ∂P) =
        h ^ 2 * (∫ ω, ∑ i, (B ω i) ^ 2 ∂P) + 2 * h * (∫ ω, ∑ i, ∑ l, (A ω i l) ^ 2 ∂P)) :
    (∫ ω, E ω ∂P) ≤
      h *
        ((Fintype.card d : ℝ) * C ^ 2 * H +
          2 * (Fintype.card d : ℝ) * (Fintype.card m : ℝ) * C ^ 2) := by
  let D := (Fintype.card d : ℝ) * C ^ 2
  let V := (Fintype.card d : ℝ) * ((Fintype.card m : ℝ) * C ^ 2)
  have dInt : Integrable (fun ω => ∑ i, (B ω i) ^ 2) P :=
    integrable_finsetSum _ fun i _ =>
      integrable_of_native_cap P ((bm i).pow_const 2) (fun ω => native_cap_square (bb ω i))
  have vInt : Integrable (fun ω => ∑ i, ∑ l, (A ω i l) ^ 2) P :=
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun l _ =>
        integrable_of_native_cap P ((am i l).pow_const 2)
          (fun ω => native_cap_square (ab ω i l))
  have square {x : ℝ} (hx : ‖x‖ ≤ C) : x ^ 2 ≤ C ^ 2 := by
    rw [Real.norm_eq_abs] at hx
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) C0).mpr hx
  have driftCap (ω : Ω) : (∑ i, (B ω i) ^ 2) ≤ D :=
    (sum_le_sum fun i (_ : i ∈ univ) => square (bb ω i)).trans_eq (by simp [D, nsmul_eq_mul])
  have noiseCap (ω : Ω) : (∑ i, ∑ l, (A ω i l) ^ 2) ≤ V := by
    calc
      _ ≤ ∑ i : d, (Fintype.card m : ℝ) * C ^ 2 := by
        apply sum_le_sum
        intro i _
        exact
          (sum_le_sum fun l (_ : l ∈ univ) => square (ab ω i l)).trans_eq
            (by simp [nsmul_eq_mul])
      _ = _ := by simp [V, nsmul_eq_mul]
  have bd : (∫ ω, ∑ i, (B ω i) ^ 2 ∂P) ≤ D := by
    simpa using integral_mono dInt (integrable_const D) driftCap
  have bv : (∫ ω, ∑ i, ∑ l, (A ω i l) ^ 2 ∂P) ≤ V := by
    simpa using integral_mono vInt (integrable_const V) noiseCap
  have driftLag : h ^ 2 * (∫ ω, ∑ i, (B ω i) ^ 2 ∂P) ≤ h * (D * H) := by
    calc
      _ ≤ h ^ 2 * D := mul_le_mul_of_nonneg_left bd (sq_nonneg h)
      _ = h * (D * h) := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hH (by dsimp only [D]; positivity)) h0
  rw [energy]
  exact
    (add_le_add driftLag (mul_le_mul_of_nonneg_left bv (by positivity))).trans_eq
      (by
        dsimp only [D, V]
        ring)

end C201.AppendixB.Path
