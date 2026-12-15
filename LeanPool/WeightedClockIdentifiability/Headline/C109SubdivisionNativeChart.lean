/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109SubdivisionTransfer

/-! The physical native A, B, current, potential and oriented Z entries
on the carried controls extend continuously to the preceding positive core. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence
open C109SubdivisionGraph C109SubdivisionCoordinates C109SubdivisionBlock
open C109SubdivisionTransfer C109PhysicalReadout
open CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PhysicalRankOne
open CXS6106n.ActualRankOneOrigin CXS6106n.ConnectedEdgeResponse

namespace C109SubdivisionNativeChart

noncomputable section

variable {n : ℕ}

private theorem signed_D (left : Bool) (i : Path n) (f r : Control n → ℝ) :
    (marked left i f r).D = diagonal (sign left i) * D n f r := by
  ext e v
  rw [Matrix.diagonal_mul]
  rfl

private theorem signed_U (left : Bool) (i : Path n) (f r : Control n → ℝ) :
    (marked left i f r).U = U n * diagonal (sign left i) := by
  ext v e
  rw [Matrix.mul_diagonal]
  exact mul_comm _ _

private theorem sign_cancel (left : Bool) (i : Path n) (e k : Control n) (z : ℝ) :
    sign left i e * sign left i k * (sign left i e * sign left i k * z) = z := by
  calc
    _ = (sign left i e * sign left i e) * (sign left i k * sign left i k) * z := by ring
    _ = _ := by rw [sign_sq,sign_sq,one_mul,one_mul]

private theorem sign_cancel' (left : Bool) (i : Path n) (e : Control n) (z : ℝ) :
    sign left i e * (sign left i e * z) = z := by
  rw [← mul_assoc,sign_sq,one_mul]

private theorem initial_B (left : Bool) (i : Path n) (f r : Control n → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (e k : Control n) :
    C109MarkedChart.B (marked left i f r) 0 e k =
      sign left i e * sign left i k * B (isolated n f r hf hr) e k := by
  let D' := D n f r
  let U' := U n
  let S' := killed (generator n f r)
  have h := C109MarkedChart.B_zero (marked left i f r)
    (old_incidence left i f r) (old_rates left i f r)
  rw [old_killed,signed_D,signed_U] at h
  have hu := congrFun (congrFun h e) k
  rw [← Matrix.mul_assoc (diagonal (sign left i) * D' * S'⁻¹) U' (diagonal (sign left i)),
    Matrix.mul_diagonal, Matrix.mul_assoc (diagonal (sign left i)),
    Matrix.mul_assoc (diagonal (sign left i)),
    Matrix.diagonal_mul] at hu
  change _ = sign left i e * sign left i k * (D' * S'⁻¹ * U') e k
  rw [hu, Matrix.mul_assoc D']
  ring

private theorem initial_h (left : Bool) (i : Path n) (f r : Control n → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (e : Control n) :
    C109MarkedChart.potential (marked left i f r) 0 e =
      sign left i e * h (isolated n f r hf hr) e := by
  have hq := C109MarkedChart.potential_zero (marked left i f r) (old_incidence left i f r)
  rw [old_killed,signed_U,← Matrix.vecMul_vecMul] at hq
  have he := congrFun hq e
  rw [Matrix.vecMul_diagonal] at he
  change _ = _ * (returnTime (killed (generator n f r)) ᵥ* U n) e
  rw [he]
  exact mul_comm _ _

private theorem initial_j (left : Bool) (i : Path n) (f r : Control n → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (e : Control n) :
    C109MarkedChart.current (marked left i f r) 0 e =
      sign left i e * j (isolated n f r hf hr) e := by
  let S' := killed (generator n f r)
  let a' := injections (generator n f r)
  have hq := C109MarkedChart.current_zero (marked left i f r) (old_rates left i f r)
  rw [old_killed,signed_D,Matrix.mul_assoc,← Matrix.mulVec_mulVec] at hq
  have he := congrFun hq e
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec_diagonal] at he
  change _ = sign left i e * (-(normalizer S' a')⁻¹ *
    (rootRate (coreTail n) (coreHead n) f r e + ((D n f r * S'⁻¹) *ᵥ a') e))
  rw [he]
  change -(normalizer S' a')⁻¹ *
    (sign left i e * rootRate (coreTail n) (coreHead n) f r e +
      sign left i e * ((D n f r * S'⁻¹) *ᵥ a') e) = _
  ring

private theorem initial_units (left : Bool) (i : Path n) (f r : Control n → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) :
    let M := marked left i f r
    (C109MarkedChart.S M).det ≠ 0 ∧ normalizer (C109MarkedChart.S M) M.inj ≠ 0 := by
  dsimp only
  rw [old_killed]
  have hc := C109EnergyModel.graph_connected n
  have h := CXS61.PartialStationarity.connected_determinants (generator n f r)
    (rateGenerator_column_sum (coreTail n) (coreHead n) f r)
    (rateGenerator_offdiag_nonpos (coreTail n) (coreHead n) f r
      (fun e ↦ (hf e).le) (fun e ↦ (hr e).le))
    (positive_paths (coreTail n) (coreHead n) f r hf hr hc)
  exact ⟨h.2.1,ne_of_gt h.2.2⟩

/-- The full response entry in the original orientation of the two carried controls. -/
def A (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ) (e k : Control n) : ℝ :=
  sign left i e * sign left i k * C109MarkedChart.A (marked left i f r) ε e k

/-- The killed-generator transfer entry in the original control orientations. -/
def B (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ) (e k : Control n) : ℝ :=
  sign left i e * sign left i k * C109MarkedChart.B (marked left i f r) ε e k

/-- The stationary current in the original orientation of the carried edge. -/
def j (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ) (e : Control n) : ℝ :=
  sign left i e * C109MarkedChart.current (marked left i f r) ε e

/-- The return-time difference in the original orientation of the carried edge. -/
def h (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ) (e : Control n) : ℝ :=
  sign left i e * C109MarkedChart.potential (marked left i f r) ε e

/-- The transfer entry divided by the row current and column return-time difference. -/
def Z (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ) (e k : Control n) : ℝ :=
  B left i f r ε e k / (j left i f r ε e * h left i f r ε k)

theorem values_zero (left : Bool) (i : Path n) (f r : Control n → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (e k : Control n) :
    let x := isolated n f r hf hr
    A left i f r 0 e k = C109PhysicalReadout.A x e k ∧
      B left i f r 0 e k = C109PhysicalReadout.B x e k ∧
      j left i f r 0 e = C109PhysicalReadout.j x e ∧
      h left i f r 0 k = C109PhysicalReadout.h x k ∧
      Z left i f r 0 e k = C109PhysicalReadout.Z x e k := by
  let x := isolated n f r hf hr
  have hB := initial_B left i f r hf hr e k
  have hj := initial_j left i f r hf hr e
  have hh := initial_h left i f r hf hr k
  have hB' : B left i f r 0 e k = C109PhysicalReadout.B x e k := by
    rw [B,hB]
    exact sign_cancel left i e k _
  have hj' : j left i f r 0 e = C109PhysicalReadout.j x e := by
    rw [j,hj]
    exact sign_cancel' left i e _
  have hh' : h left i f r 0 k = C109PhysicalReadout.h x k := by
    rw [h,hh]
    exact sign_cancel' left i k _
  refine ⟨?_,hB',hj',hh',?_⟩
  · rw [A,C109MarkedChart.A,physical_pair x]
    simp only [Matrix.add_apply,Matrix.vecMulVec_apply]
    rw [hB,hj,hh]
    calc
      _ = sign left i e * sign left i k *
          (sign left i e * sign left i k *
            (C109PhysicalReadout.B x e k +
              C109PhysicalReadout.j x e * C109PhysicalReadout.h x k)) := by ring
      _ = _ := sign_cancel left i e k _
  · rw [Z,hB',hj',hh']
    rfl

theorem values_positive (left : Bool) (i : Path n) (x : Model n (n + 3) (Control n))
    (ε : ℝ) (he : 0 < ε) (e k : Control n) :
    let y := enlarged left i x ε he
    let g := edgeMap left i
    A left i x.f x.r ε e k = C109PhysicalReadout.A y (g e) (g k) ∧
      B left i x.f x.r ε e k = C109PhysicalReadout.B y (g e) (g k) ∧
      j left i x.f x.r ε e = C109PhysicalReadout.j y (g e) ∧
      h left i x.f x.r ε k = C109PhysicalReadout.h y (g k) ∧
      Z left i x.f x.r ε e k = C109PhysicalReadout.Z y (g e) (g k) := by
  let y := enlarged left i x ε he
  let g := edgeMap left i
  have hB := new_B left i x ε he e k
  have hj := new_j left i x ε he e
  have hh := new_h left i x ε he k
  have hB' : B left i x.f x.r ε e k = C109PhysicalReadout.B y (g e) (g k) := by
    rw [B,hB]
    exact sign_cancel left i e k _
  have hj' : j left i x.f x.r ε e = C109PhysicalReadout.j y (g e) := by
    rw [j,hj]
    exact sign_cancel' left i e _
  have hh' : h left i x.f x.r ε k = C109PhysicalReadout.h y (g k) := by
    rw [h,hh]
    exact sign_cancel' left i k _
  refine ⟨?_,hB',hj',hh',?_⟩
  · rw [A,C109MarkedChart.A,physical_pair y]
    simp only [Matrix.add_apply,Matrix.vecMulVec_apply]
    rw [hB,hj,hh]
    calc
      _ = sign left i e * sign left i k *
          (sign left i e * sign left i k *
            (C109PhysicalReadout.B y (g e) (g k) +
              C109PhysicalReadout.j y (g e) * C109PhysicalReadout.h y (g k))) := by ring
      _ = _ := sign_cancel left i e k _
  · rw [Z,hB',hj',hh']
    rfl

/-- All five transported functions have their stated continuous extension
at zero scale. The normalized entries use only their two nonzero brackets. -/
theorem continuous_at_zero (left : Bool) (i : Path n) (f r : Control n → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (e k : Control n) :
    ContinuousAt (fun ε ↦ A left i f r ε e k) 0 ∧
      ContinuousAt (fun ε ↦ B left i f r ε e k) 0 ∧
      ContinuousAt (fun ε ↦ j left i f r ε e) 0 ∧
      ContinuousAt (fun ε ↦ h left i f r ε k) 0 ∧
      (j left i f r 0 e ≠ 0 → h left i f r 0 k ≠ 0 →
        ContinuousAt (fun ε ↦ Z left i f r ε e k) 0) := by
  let M := marked left i f r
  obtain ⟨hd,ht⟩ := initial_units left i f r hf hr
  have hA : ContinuousAt (fun ε ↦ A left i f r ε e k) 0 :=
    continuousAt_const.mul (C109MarkedChart.A_continuous M hd ht e k)
  have hB : ContinuousAt (fun ε ↦ B left i f r ε e k) 0 :=
    continuousAt_const.mul (C109MarkedChart.B_continuous M hd e k)
  have hj : ContinuousAt (fun ε ↦ j left i f r ε e) 0 :=
    continuousAt_const.mul (C109MarkedChart.current_continuous M hd ht e)
  have hh : ContinuousAt (fun ε ↦ h left i f r ε k) 0 :=
    continuousAt_const.mul (C109MarkedChart.potential_continuous M hd k)
  exact ⟨hA,hB,hj,hh,fun hj0 hh0 ↦ hB.div (hj.mul hh) (mul_ne_zero hj0 hh0)⟩

end

end C109SubdivisionNativeChart

end
