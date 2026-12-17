/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.C19GreenSlices
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # C19Green Symmetry -/

@[expose] public section

namespace LeanEinstein

noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Filter Topology MeasureTheory Set

/-- Exchange one transverse axis with the third coordinate axis. -/
def c19AxisSwap (a : Fin 2) : Equiv.Perm (Fin 3) := Equiv.swap a.castSucc 2

/-- Site obtained by exchanging the selected transverse and axial coordinates. -/
def c19SwapSite (a : Fin 2) (i : CubicSite) : CubicSite := fun j => i (c19AxisSwap a j)

private def c19SwapDirection (a : Fin 2) : C19Neighbor → C19Neighbor :=
  if a = 0 then ![4,5,2,3,0,1,14,16,15,17,10,12,11,13,6,8,7,9]
  else ![0,1,4,5,2,3,10,11,12,13,6,7,8,9,14,16,15,17]

private theorem c19_swap_direction_involutive (a : Fin 2) :
    Function.Involutive (c19SwapDirection a) := by
  intro n
  fin_cases a <;> fin_cases n <;> decide

private theorem c19_swap_coord (a : Fin 2) (j : Fin 3) (n : C19Neighbor) :
    c19Coord j (c19SwapDirection a n) = c19Coord (c19AxisSwap a j) n := by
  fin_cases a <;> fin_cases j <;> fin_cases n <;> decide

private theorem c19_swap_weight (a : Fin 2) (n : C19Neighbor) :
    normalizedWeight (c19SwapDirection a n) = normalizedWeight n := by
  fin_cases a <;> fin_cases n <;> rfl

theorem c19_swap_laplacian (a : Fin 2) (u : CubicSite → ℝ) (i : CubicSite) :
    radialLaplacian infiniteGeometry (u ∘ c19SwapSite a) i =
      radialLaplacian infiniteGeometry u (c19SwapSite a i) := by
  have hStep (d : C19Neighbor) : c19SwapSite a (infiniteGeometry.neighbor i d) =
      infiniteGeometry.neighbor (c19SwapSite a i) (c19SwapDirection a d) := by
    funext j
    change i (c19AxisSwap a j)+c19Coord (c19AxisSwap a j) d =
      i (c19AxisSwap a j)+c19Coord j (c19SwapDirection a d)
    rw [c19_swap_coord]
  unfold radialLaplacian
  let e : C19Neighbor ≃ C19Neighbor :=
    ⟨c19SwapDirection a,c19SwapDirection a,c19_swap_direction_involutive a,
      c19_swap_direction_involutive a⟩
  exact Fintype.sum_equiv e _ _
    (fun d => by
      change normalizedWeight d*(u (c19SwapSite a i) -
        u (c19SwapSite a (infiniteGeometry.neighbor i d))) =
        normalizedWeight (c19SwapDirection a d)*(u (c19SwapSite a i) -
          u (infiniteGeometry.neighbor (c19SwapSite a i) (c19SwapDirection a d)))
      rw [hStep,c19_swap_weight])

theorem c19_swap_normal (a : Fin 2) (i : CubicSite) :
    c19SwapSite a i 2 = i a.castSucc := by
  fin_cases a <;> rfl

theorem c19_swap_radius (a : Fin 2) (i : CubicSite) :
    latticeRadius (c19SwapSite a i) = latticeRadius i := by
  unfold latticeRadius
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  congr 1
  exact Fintype.sum_equiv (c19AxisSwap a) _ _ (fun _ => rfl)

private theorem c19_shifted_kernel_bounded (shift : ℝ) (hShift : 0 ≤ shift) :
    ∃ M : ℝ, ∀ i, |c19ShiftedSliceKernel shift i| ≤ M := by
  let B : ℝ := (∫ p : ℝ × ℝ in c19FrequencySquare, Real.pi/‖p‖)/(2*Real.pi)^2
  refine ⟨B,fun i => ?_⟩
  have hSet : MeasurableSet c19FrequencySquare := measurableSet_Icc.prod measurableSet_Icc
  unfold c19ShiftedSliceKernel B
  rw [abs_div,abs_of_nonneg (sq_nonneg (2*Real.pi)),← Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (c19_shifted_slice_wave_integrable shift hShift i).norm
    c19_frequency_pole_integrable
  filter_upwards [ae_restrict_mem hSet,ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ × ℝ))]
    with p hp h0
  exact c19_shifted_slice_wave_bound shift hShift p hp h0 i

/-- The positive scalar shift is an auxiliary inverse regularization.
    The native action is unchanged. -/
private theorem c19_shifted_harmonic_zero (shift : ℝ) (hShift : 0 < shift) (u : CubicSite → ℝ)
    (hb : ∃ B : ℝ, ∀ i, |u i| ≤ B)
    (he : ∀ i, radialLaplacian infiniteGeometry u i + shift * u i = 0) (i : CubicSite) :
    u i = 0 := by
  let S : Set ℝ := range (fun i => |u i|)
  let M : ℝ := sSup S
  have hS : S.Nonempty := ⟨|u 0|,0,rfl⟩
  obtain ⟨B,hB⟩ := hb
  have hbdd : BddAbove S := ⟨B,fun x hx => by obtain ⟨j,rfl⟩ := hx; exact hB j⟩
  have hLe (j : CubicSite) : |u j| ≤ M := le_csSup hbdd ⟨j,rfl⟩
  have hM₀ : 0 ≤ M := (abs_nonneg (u 0)).trans (hLe 0)
  have hW : (∑ d : C19Neighbor, normalizedWeight d/4) = 1 := by
    norm_num [Fin.sum_univ_succ, normalizedWeight, c19Weight, LeanDirac.c19Weight]
  have hAvg (j : CubicSite) : |c19Average infiniteGeometry u j| ≤ M := by
    unfold c19Average
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ = ∑ d : C19Neighbor, (normalizedWeight d/4)*|u (infiniteGeometry.neighbor j d)| := by
        apply Finset.sum_congr rfl
        intro d _
        have hNonneg : 0 ≤ normalizedWeight d/4 := by
          unfold normalizedWeight
          positivity [c19_weight_positive d]
        rw [abs_mul,abs_of_nonneg hNonneg]
      _ ≤ ∑ d : C19Neighbor, (normalizedWeight d/4)*M := by
        apply Finset.sum_le_sum
        intro d _
        exact mul_le_mul_of_nonneg_left (hLe _) (by
          unfold normalizedWeight
          positivity [c19_weight_positive d])
      _ = M := by rw [← Finset.sum_mul,hW,one_mul]
  have hDom (j : CubicSite) : |u j| ≤ 4*M/(4+shift) := by
    have e := he j
    rw [c19_radial_laplacian_of_average] at e
    have he' : (4+shift)*u j = 4*c19Average infiniteGeometry u j := by linarith only [e]
    apply (le_div_iff₀ (by positivity : 0 < 4+shift)).2
    have h := congrArg abs he'
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4+shift),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at h
    nlinarith [hAvg j]
  have hSup : M ≤ 4*M/(4+shift) := csSup_le hS
    (fun x hx => by obtain ⟨j,rfl⟩ := hx; exact hDom j)
  have hZero : M = 0 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4+shift)).1 hSup
    by_contra! hn
    have hPositive := mul_pos (lt_of_le_of_ne hM₀ (Ne.symm hn)) hShift
    nlinarith only [h,hPositive]
  exact abs_eq_zero.mp (le_antisymm ((hLe i).trans_eq hZero) (abs_nonneg _))

private theorem c19_shifted_kernel_limit (i : CubicSite) :
    Tendsto (fun shift => c19ShiftedSliceKernel shift i) (𝓝[>] (0:ℝ)) (𝓝 (c19SliceKernel i)) := by
  let μ := volume.restrict c19FrequencySquare
  have hSet : MeasurableSet c19FrequencySquare := measurableSet_Icc.prod measurableSet_Icc
  have hOk : ∀ᵐ p : ℝ × ℝ ∂μ, p ∈ c19FrequencySquare ∧ p ≠ 0 := by
    filter_upwards [ae_restrict_mem hSet,ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ × ℝ))]
      with p hp h0
    exact ⟨hp,h0⟩
  have hShift : ∀ᶠ shift : ℝ in 𝓝[>] (0:ℝ), 0 < shift := self_mem_nhdsWithin
  have hBound : ∀ᶠ shift in 𝓝[>] (0:ℝ), ∀ᵐ p : ℝ × ℝ ∂μ,
      ‖c19ShiftedSliceWave shift p i‖ ≤ Real.pi/‖p‖ := by
    filter_upwards [hShift] with shift hShift
    exact hOk.mono fun p hp => c19_shifted_slice_wave_bound shift hShift.le p hp.1 hp.2 i
  have hLim : ∀ᵐ p : ℝ × ℝ ∂μ,
      Tendsto (fun shift => c19ShiftedSliceWave shift p i) (𝓝[>] (0:ℝ))
        (𝓝 (c19SliceWave p i)) := by
    filter_upwards [hOk] with p hp
    have hz : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! h
      exact hp.2 (Prod.ext h.1 h.2)
    let a := c19SliceDiagonal p.1 p.2
    let b := c19SliceAdjacent p.1 p.2
    have hGap : |b| < a := c19_slice_gap _ _ (abs_le.mpr hp.1.1) (abs_le.mpr hp.1.2) hz
    have hd := lattice_slice_discriminant_pos hGap
    have ha := (abs_nonneg b).trans_lt hGap
    have hA : Tendsto (fun shift : ℝ => a+shift) (𝓝[>] (0:ℝ)) (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add
        ((continuousAt_id (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    have hD : Tendsto (fun shift => latticeSliceDiscriminant (a+shift) b) (𝓝[>] (0:ℝ))
        (𝓝 (latticeSliceDiscriminant a b)) := (hA.pow 2 |>.sub_const (b^2)).sqrt
    have hR : Tendsto (fun shift => latticeSliceRoot (a+shift) b) (𝓝[>] (0:ℝ))
        (𝓝 (latticeSliceRoot a b)) := tendsto_const_nhds.div (hA.add hD) ((add_pos ha hd).ne')
    have hw := ((hR.pow (i 2).natAbs).div hD hd.ne').const_mul
      (Real.cos ((i 0 : ℝ)*p.1)*Real.cos ((i 1 : ℝ)*p.2))
    simpa only [c19SliceWave,c19ShiftedSliceWave,c19ShiftedFrequencySlice,latticeSliceGreen,
      add_zero,Pi.div_apply] using hw
  exact (tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => Real.pi/‖p‖)
    (Eventually.of_forall fun shift => (c19_shifted_wave_measurable shift i).aestronglyMeasurable)
    hBound c19_frequency_pole_integrable hLim).div_const ((2*Real.pi)^2)

theorem c19_slice_kernel_swap (a : Fin 2) (i : CubicSite) :
    c19SliceKernel (c19SwapSite a i) = c19SliceKernel i := by
  have he (shift : ℝ) (hShift : 0 < shift) (j : CubicSite) :
      c19ShiftedSliceKernel shift (c19SwapSite a j) = c19ShiftedSliceKernel shift j := by
    let v := c19ShiftedSliceKernel shift
    let u := fun j => v (c19SwapSite a j)-v j
    obtain ⟨M,hM⟩ := c19_shifted_kernel_bounded shift hShift.le
    have hBound : ∃ B : ℝ, ∀ j, |u j| ≤ B :=
      ⟨M+M,fun j => (abs_sub _ _).trans (add_le_add (hM _) (hM _))⟩
    have hEq (k : CubicSite) : radialLaplacian infiniteGeometry u k+shift*u k = 0 := by
      have hZero : c19SwapSite a k = 0 ↔ k = 0 := by
        constructor
        · intro h
          funext b
          simpa [c19SwapSite] using congrFun h ((c19AxisSwap a).symm b)
        · rintro rfl
          rfl
      have h1 := c19_shifted_slice_kernel_fundamental shift hShift.le (c19SwapSite a k)
      have h2 := c19_shifted_slice_kernel_fundamental shift hShift.le k
      simp only [hZero] at h1
      change radialLaplacian infiniteGeometry (fun j => (v ∘ c19SwapSite a) j-v j) k +
        shift*(v (c19SwapSite a k)-v k) = 0
      rw [c19_radial_sub,c19_swap_laplacian]
      linarith only [h1,h2]
    exact sub_eq_zero.mp (c19_shifted_harmonic_zero shift hShift u hBound hEq j)
  have hShift : ∀ᶠ shift : ℝ in 𝓝[>] (0:ℝ), 0 < shift := self_mem_nhdsWithin
  exact (tendsto_nhds_unique (c19_shifted_kernel_limit i)
    ((c19_shifted_kernel_limit (c19SwapSite a i)).congr'
      (hShift.mono fun shift hShift => he shift hShift i))).symm

end
end LeanEinstein
