/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109SubdivisionRoots

/-! Relate the exact physical transfer, current and potential of each
carried control to the continuous regularized chart. -/

@[expose] public section

open Matrix C109CycleReduction C109ControlledOrigin C109IsolatedIncidence
open C109SubdivisionGraph C109SubdivisionCoordinates C109SubdivisionBlock C109SubdivisionRoots
open C109SubdivisionMatrix C109PhysicalReadout
open CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PhysicalRankOne
open CXS6106n.ActualRankOneOrigin CXS6106n.ConnectedEdgeResponse

namespace C109SubdivisionTransfer

noncomputable section

variable {n : ℕ}

/-- The isolated physical model with arbitrary strictly positive rates. -/
def isolated (n : ℕ) (f r : Control n → ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) :
    Model n (n + 3) (Control n) :=
  { C109EnergyModel.seed n with f := f, r := r, hf := hf, hr := hr }

/-- The isolated positive model obtained by inserting a vertex into the marked edge. -/
def enlarged (left : Bool) (i : Path n) (x : Model n (n + 3) (Control n))
    (ε : ℝ) (he : 0 < ε) : Model (n + 1) (n + 4) (Control (n + 1)) :=
  isolated (n + 1) (forward left i x.f ε) (reverse left i x.r ε)
    (forward_positive left i x.f ε x.hf he) (reverse_positive left i x.r ε x.hr he)

/-- All carried incidence columns, in retained and transient coordinates. -/
theorem incidence_coords (left : Bool) (i : Path n) (f r : Control n → ℝ) :
    C109MarkedChart.newIncidence (marked left i f r) =
      (U (n + 1)).submatrix (hidden i) (edgeMap left i) * diagonal (sign left i) := by
  ext v e
  rw [Matrix.mul_diagonal,Matrix.submatrix_apply]
  by_cases hm : e = path i
  · subst e
    have h₀ := (incidence_split left i v).1
    change (if left then (-1 : ℝ) else 1) *
      U (n + 1) (hidden i v) (edgeMap left i (path i)) = _ at h₀
    rw [mul_comm]
    have hs : sign left i (path i) = (if left then (-1 : ℝ) else 1) := by simp [sign]
    rw [hs,h₀]
    rcases v with v | v <;> simp [C109MarkedChart.newIncidence,C109MarkedChart.col,
      C109MarkedChart.source,marked]
  · rw [incidence_unchanged left i e hm]
    rcases v with v | v <;> simp [C109MarkedChart.newIncidence,C109MarkedChart.col,
      C109MarkedChart.source,marked,sign,hm]

theorem rates_coords (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ) :
    C109MarkedChart.newRates (marked left i f r) ε =
      diagonal (sign left i) *
        (D (n + 1) (forward left i f ε) (reverse left i r ε)).submatrix
          (edgeMap left i) (hidden i) := by
  ext e v
  rw [Matrix.diagonal_mul,Matrix.submatrix_apply]
  by_cases hm : e = path i
  · subst e
    have h₀ := (rates_split left i f r ε v).1
    change (if left then (-1 : ℝ) else 1) *
      D (n + 1) (forward left i f ε) (reverse left i r ε)
        (edgeMap left i (path i)) (hidden i v) = _ at h₀
    have hs : sign left i (path i) = (if left then (-1 : ℝ) else 1) := by simp [sign]
    rw [hs,h₀]
    rcases v with v | v <;> simp [C109MarkedChart.newRates,marked]
  · rw [rates_unchanged left i e hm]
    rcases v with v | v <;> simp [C109MarkedChart.newRates,marked,sign,hm]

private theorem new_units (left : Bool) (i : Path n) (f r : Control n → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (ε : ℝ) (he : 0 < ε) :
    let M := marked left i f r
    IsUnit (subdivided M.S₀ M.u M.v ε M.a M.b).det ∧
      IsUnit (effective M.S₀ M.u M.v ε M.a M.b).det ∧ 1 + ε * M.a ≠ 0 := by
  let M := marked left i f r
  have ha : 0 < M.a := by
    change 0 < localA left i f r
    cases left <;> simp [localA,hf,hr]
  have hd : 1 + ε * M.a ≠ 0 := by positivity
  have ht := (physical_prerequisites (coreTail (n + 1)) (coreHead (n + 1))
    (forward left i f ε) (reverse left i r ε) (forward_positive left i f ε hf he)
    (reverse_positive left i r ε hr he) (C109EnergyModel.graph_connected (n + 1))).2.1
  have hu : IsUnit (subdivided M.S₀ M.u M.v ε M.a M.b).det := by
    rw [← new_killed left i f r ε, Matrix.det_submatrix_equiv_self]
    exact isUnit_iff_ne_zero.mpr ht
  have hv := hu
  rw [subdivision_det _ _ _ _ _ _ (ne_of_gt he) hd, isUnit_iff_ne_zero] at hv
  exact ⟨hu,isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hv).2,hd⟩

/-- Physical numerator entries differ only by the two orientation signs. -/
theorem new_B (left : Bool) (i : Path n) (x : Model n (n + 3) (Control n))
    (ε : ℝ) (he : 0 < ε) (e k : Control n) :
    C109MarkedChart.B (marked left i x.f x.r) ε e k =
      sign left i e * sign left i k *
        B (enlarged left i x ε he) (edgeMap left i e) (edgeMap left i k) := by
  let f := x.f
  let r := x.r
  let M := marked left i f r
  let D' := D (n + 1) (forward left i f ε) (reverse left i r ε)
  let U' := U (n + 1)
  let S' := killed (generator (n + 1) (forward left i f ε) (reverse left i r ε))
  let g := edgeMap left i
  let v := hidden i
  obtain ⟨hn,hs,hd⟩ := new_units left i f r x.hf x.hr ε he
  have hh : C109MarkedChart.B M ε =
      diagonal (sign left i) * ((D' * S'⁻¹ * U').submatrix g g) * diagonal (sign left i) := by
    rw [C109MarkedChart.B_actual M ε (ne_of_gt he) hd hn hs, rates_coords, incidence_coords,
      ← new_killed left i f r ε, Matrix.inv_submatrix_equiv]
    rw [Matrix.submatrix_mul _ _ g v g v.bijective, Matrix.submatrix_mul _ _ g v v v.bijective]
    simp only [Matrix.mul_assoc]
    rfl
  have ht := congrFun (congrFun hh e) k
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.submatrix_apply] at ht
  change C109MarkedChart.B M ε e k =
    sign left i e * sign left i k * (D' * S'⁻¹ * U') (g e) (g k)
  rw [ht]
  ring

private theorem returnTime_reindex {H J : Type*} [Fintype H] [Fintype J]
    [DecidableEq H] [DecidableEq J] (S : Matrix J J ℝ) (v : H ≃ J) :
    returnTime (S.submatrix v v) = returnTime S ∘ v := by
  funext j
  unfold returnTime
  rw [Matrix.inv_submatrix_equiv]
  exact v.sum_comp (fun i ↦ S⁻¹ i (v j))

theorem new_h (left : Bool) (i : Path n) (x : Model n (n + 3) (Control n))
    (ε : ℝ) (he : 0 < ε) (e : Control n) :
    C109MarkedChart.potential (marked left i x.f x.r) ε e =
      sign left i e * h (enlarged left i x ε he) (edgeMap left i e) := by
  let f := x.f
  let r := x.r
  let M := marked left i f r
  let U' := U (n + 1)
  let S' := killed (generator (n + 1) (forward left i f ε) (reverse left i r ε))
  let g := edgeMap left i
  let v := hidden i
  obtain ⟨hn,hs,hd⟩ := new_units left i f r x.hf x.hr ε he
  have hh : C109MarkedChart.potential M ε =
      ((returnTime S' ᵥ* U') ∘ g) ᵥ* diagonal (sign left i) := by
    rw [C109MarkedChart.potential_actual M ε (ne_of_gt he) hd hn hs,
      incidence_coords, ← new_killed left i f r ε, returnTime_reindex, ← Matrix.vecMul_vecMul,
      Matrix.submatrix_vecMul_equiv]
    have hv : ((returnTime S' ∘ v) ∘ v.symm) = returnTime S' :=
      funext fun j ↦ congrArg (returnTime S') (v.apply_symm_apply j)
    rw [hv]
  have ht := congrFun hh e
  rw [Matrix.vecMul_diagonal] at ht
  change C109MarkedChart.potential M ε e =
    sign left i e * (returnTime S' ᵥ* U') (g e)
  rw [ht]
  exact mul_comm _ _

private theorem normalizer_reindex {H J : Type*} [Fintype H] [Fintype J]
    [DecidableEq H] [DecidableEq J] (S : Matrix J J ℝ) (v : H ≃ J) (a : J → ℝ) :
    normalizer (S.submatrix v v) (a ∘ v) = normalizer S a := by
  unfold normalizer injectionSolve
  rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv]
  have hv : (a ∘ v) ∘ v.symm = a := funext fun j ↦ congrArg a (v.apply_symm_apply j)
  rw [hv]
  exact congrArg (1 + ·) (v.sum_comp (S⁻¹ *ᵥ a))

theorem new_j (left : Bool) (i : Path n) (x : Model n (n + 3) (Control n))
    (ε : ℝ) (he : 0 < ε) (e : Control n) :
    C109MarkedChart.current (marked left i x.f x.r) ε e =
      sign left i e * j (enlarged left i x ε he) (edgeMap left i e) := by
  let f := x.f
  let r := x.r
  let M := marked left i f r
  let f' := forward left i f ε
  let r' := reverse left i r ε
  let D' := D (n + 1) f' r'
  let S' := killed (generator (n + 1) f' r')
  let a' := injections (generator (n + 1) f' r')
  let g := edgeMap left i
  let v := hidden i
  obtain ⟨hn,hs,hd⟩ := new_units left i f r x.hf x.hr ε he
  have ha : a' ∘ v = Sum.elim M.inj (fun _ ↦ 0) := injection_coordinates left i f r ε
  have hm : (C109MarkedChart.newRates M ε * (subdivided M.S₀ M.u M.v ε M.a M.b)⁻¹) *ᵥ
      Sum.elim M.inj (fun _ ↦ 0) =
      diagonal (sign left i) *ᵥ (((D' * S'⁻¹) *ᵥ a') ∘ g) := by
    rw [rates_coords, ← new_killed left i f r ε, Matrix.inv_submatrix_equiv,
      Matrix.mul_assoc, ← Matrix.submatrix_mul _ _ g v v v.bijective, ← Matrix.mulVec_mulVec]
    rw [← ha, Matrix.submatrix_mulVec_equiv]
    have hv : (a' ∘ v) ∘ v.symm = a' := funext fun k ↦ congrArg a' (v.apply_symm_apply k)
    rw [hv]
  have hh := C109MarkedChart.current_actual M ε (ne_of_gt he) hd hn hs
  dsimp only at hh
  rw [hm, ← ha, ← new_killed left i f r ε, normalizer_reindex] at hh
  have hh' := congrFun hh e
  change C109MarkedChart.current M ε e =
    sign left i e * (-(normalizer S' a')⁻¹ *
      (rootRate (coreTail (n + 1)) (coreHead (n + 1)) f' r' (g e) + ((D' * S'⁻¹) *ᵥ a') (g e)))
  rw [hh']
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec_diagonal, Function.comp_apply]
  rw [carried_root]
  unfold M marked
  simp only
  ring

end

end C109SubdivisionTransfer

end
