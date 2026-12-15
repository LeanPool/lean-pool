/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.C19Green
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # C19Green Slices -/

@[expose] public section

namespace LeanEinstein

noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Filter Topology MeasureTheory Set

/-- Diagonal and adjacent-slice coefficients of the C19 Fourier operator. -/
def c19SliceDiagonal (x y : ℝ) : ℝ :=
  (2/3)*(6-Real.cos x-Real.cos y-Real.cos x*Real.cos y)

/-- Coefficient coupling adjacent axial slices at fixed transverse frequencies. -/
def c19SliceAdjacent (x y : ℝ) : ℝ :=
  (2/3)*(1+Real.cos x+Real.cos y)

private theorem sum_c19_offsets (f : ℤ → ℤ → ℤ → ℝ) :
    (∑ n : C19Neighbor, normalizedWeight n * f (c19Coord 0 n) (c19Coord 1 n) (c19Coord 2 n)) =
      1/3 * (f 1 0 0 + f (-1) 0 0 + f 0 1 0 + f 0 (-1) 0 + f 0 0 1 + f 0 0 (-1)) +
      1/6 * (f (-1) (-1) 0 + f (-1) 1 0 + f 1 (-1) 0 + f 1 1 0 +
        f (-1) 0 (-1) + f (-1) 0 1 + f 1 0 (-1) + f 1 0 1 +
        f 0 (-1) (-1) + f 0 (-1) 1 + f 0 1 (-1) + f 0 1 1) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  change 2/6 * f 1 0 0 + 2/6 * f (-1) 0 0 + 2/6 * f 0 1 0 +
    2/6 * f 0 (-1) 0 + 2/6 * f 0 0 1 + 2/6 * f 0 0 (-1) +
    1/6 * f (-1) (-1) 0 + 1/6 * f (-1) 1 0 + 1/6 * f 1 (-1) 0 +
    1/6 * f 1 1 0 + 1/6 * f (-1) 0 (-1) + 1/6 * f (-1) 0 1 +
    1/6 * f 1 0 (-1) + 1/6 * f 1 0 1 + 1/6 * f 0 (-1) (-1) +
    1/6 * f 0 (-1) 1 + 1/6 * f 0 1 (-1) + 1/6 * f 0 1 1 = _
  ring

theorem c19_radial_symbol_slice (k : V2.LatticeMomentum) :
    c19RadialSymbol k = c19SliceDiagonal (k 0) (k 1) -
      c19SliceAdjacent (k 0) (k 1)*Real.cos (k 2) := by
  unfold c19RadialSymbol c19SliceDiagonal c19SliceAdjacent V2.c19PhaseAngle
  simp only [Fin.sum_univ_three]
  rw [sum_c19_offsets (fun a b c => 1 - Real.cos (k 0 * a + k 1 * b + k 2 * c))]
  simp only [Int.cast_neg, Int.cast_zero, Int.cast_one, mul_zero, mul_one, mul_neg,
    zero_add, add_zero, Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

theorem c19_slice_gap (x y : ℝ) (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (hz : x ≠ 0 ∨ y ≠ 0) :
    |c19SliceAdjacent x y| < c19SliceDiagonal x y := by
  have h (z : ℝ) (hz' : |z| ≤ Real.pi) :
      0 < c19RadialSymbol ![x,y,z] := by
    apply c19_radial_symbol_pos
    · intro e
      rcases hz with h | h
      · exact h (congrFun e 0)
      · exact h (congrFun e 1)
    · intro a
      fin_cases a <;> assumption
  have h₀ := h 0 (by simp [Real.pi_pos.le])
  have hπ := h Real.pi (by simp)
  rw [c19_radial_symbol_slice] at h₀ hπ
  change 0 < c19SliceDiagonal x y - c19SliceAdjacent x y*Real.cos 0 at h₀
  change 0 < c19SliceDiagonal x y - c19SliceAdjacent x y*Real.cos Real.pi at hπ
  rw [Real.cos_zero, mul_one] at h₀
  rw [Real.cos_pi, mul_neg_one, sub_neg_eq_add] at hπ
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The bounded root of the adjacent-slice recurrence. The argument `b`
    is signed, so this formula also covers momenta with negative coupling. -/
def latticeSliceDiscriminant (a b : ℝ) : ℝ := Real.sqrt (a^2-b^2)

/-- Root used for the decaying solution of the axial slice recurrence. -/
def latticeSliceRoot (a b : ℝ) : ℝ := b/(a+latticeSliceDiscriminant a b)

/-- Axial Green sequence obtained from the slice root and discriminant. -/
def latticeSliceGreen (a b : ℝ) (n : ℤ) : ℝ :=
  (latticeSliceRoot a b) ^ n.natAbs / latticeSliceDiscriminant a b

theorem lattice_slice_discriminant_pos {a b : ℝ} (hab : |b| < a) :
    0 < latticeSliceDiscriminant a b := by
  apply Real.sqrt_pos.2
  nlinarith [abs_nonneg b, sq_abs b, mul_pos (sub_pos.mpr hab)
    (add_pos_of_nonneg_of_pos (abs_nonneg b) ((abs_nonneg b).trans_lt hab))]

theorem lattice_slice_root_abs_lt_one {a b : ℝ} (hab : |b| < a) :
    |latticeSliceRoot a b| < 1 := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hd := lattice_slice_discriminant_pos hab
  rw [latticeSliceRoot, abs_div, abs_of_pos (add_pos ha hd), div_lt_one (add_pos ha hd)]
  linarith

/-- The exact one-dimensional inverse after taking the two tangential
    Fourier transforms, with the source normalization at slice zero. -/
theorem lattice_slice_green_recurrence {a b : ℝ} (hab : |b| < a) (n : ℤ) :
    a*latticeSliceGreen a b n -
      b/2*(latticeSliceGreen a b (n+1)+latticeSliceGreen a b (n-1)) =
      if n = 0 then 1 else 0 := by
  let d := latticeSliceDiscriminant a b
  let r := latticeSliceRoot a b
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hd : 0 < d := lattice_slice_discriminant_pos hab
  have den : 0 < a+d := add_pos ha hd
  have hd₂ : d^2 = a^2-b^2 := Real.sq_sqrt (by
    nlinarith [abs_nonneg b, sq_abs b, mul_pos (sub_pos.mpr hab)
      (add_pos_of_nonneg_of_pos (abs_nonneg b) ha)])
  have hm : b*r = a-d := by
    change b*(b/(a+d)) = a-d
    field_simp [den.ne']
    nlinarith only [hd₂]
  have hr : (a+d)*r = b := by
    change (a+d)*(b/(a+d)) = b
    field_simp [den.ne']
  have hpoly : a*r-b/2*(r^2+1) = 0 := by
    linear_combination (r*hm-hr)/(-2)
  change a*(r^n.natAbs/d)-b/2*(r^(n+1).natAbs/d+r^(n-1).natAbs/d) = _
  by_cases hn : n = 0
  · subst n
    norm_num
    field_simp [hd.ne']
    linarith only [hm]
  rw [ite_eq_right hn]
  have hP (k : ℕ) : a*(r^(k+1)/d)-b/2*(r^(k+2)/d+r^k/d) = 0 := by
    rw [pow_succ r (k+1), pow_succ r k]
    linear_combination (r^k/d)*hpoly
  have hInt (k : ℕ) (h : n = (k : ℤ)+1 ∨ n = -((k : ℤ)+1)) :
      a*(r^n.natAbs/d)-b/2*(r^(n+1).natAbs/d+r^(n-1).natAbs/d) = 0 := by
    rcases h with h | h
    · have hn₀ : n.natAbs = k+1 := by omega
      have hn₁ : (n+1).natAbs = k+2 := by omega
      have hn₂ : (n-1).natAbs = k := by omega
      simpa only [hn₀, hn₁, hn₂] using hP k
    · have hn₀ : n.natAbs = k+1 := by omega
      have hn₁ : (n+1).natAbs = k := by omega
      have hn₂ : (n-1).natAbs = k+2 := by omega
      simpa only [hn₀, hn₁, hn₂, add_comm (r^k/d)] using hP k
  have hN : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  apply hInt k
  have h := Int.natAbs_eq n
  rw [hk] at h
  push_cast at h
  exact h

private theorem c19_one_sub_cos_bound {x : ℝ} (hx : |x| ≤ Real.pi) :
    2*(x/Real.pi)^2 ≤ 1-Real.cos x := by
  have h : |x/2| ≤ Real.pi/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hs := Real.mul_abs_le_abs_sin h
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  have he : 2/Real.pi*(|x|/2) = |x/Real.pi| := by
    rw [abs_div,abs_of_pos Real.pi_pos]
    ring
  rw [he] at hs
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,sq_abs] at hSq
  have hCos : Real.cos x = Real.cos (x/2)^2-Real.sin (x/2)^2 := by
    conv_lhs => rw [show x = 2*(x/2) by ring, Real.cos_two_mul']
  rw [hCos]
  linarith only [hSq,Real.sin_sq_add_cos_sq (x/2)]

/-- The global bound at all transverse frequencies supplies both an
    integrable pole and a uniform majorant after rescaling the slices. -/
theorem c19_slice_discriminant_lower (x y : ℝ) (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) :
    max |x| |y| / Real.pi ≤
      latticeSliceDiscriminant (c19SliceDiagonal x y) (c19SliceAdjacent x y) := by
  let a := c19SliceDiagonal x y
  let b := c19SliceAdjacent x y
  let d := latticeSliceDiscriminant a b
  have hPlus : 4 ≤ a+b := by
    have h := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (abs_nonneg (Real.cos x))
    rw [← abs_mul, mul_one] at h
    have h' := (le_abs_self _).trans (h.trans (Real.abs_cos_le_one x))
    dsimp [a,b,c19SliceDiagonal,c19SliceAdjacent]
    linarith
  have hMinus : (2/3 : ℝ)*((1-Real.cos x)+(1-Real.cos y)) ≤ a-b := by
    have h := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one x))
      (by linarith [Real.neg_one_le_cos y] : 0 ≤ 1+Real.cos y)
    dsimp [a,b,c19SliceDiagonal,c19SliceAdjacent]
    linarith [Real.cos_le_one y]
  have hNonneg : 0 ≤ a-b := le_trans (by
    linarith [Real.cos_le_one x, Real.cos_le_one y]) hMinus
  have hD₂ : 4*(a-b) ≤ a^2-b^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hPlus hNonneg]
  have hd : d^2 = a^2-b^2 := Real.sq_sqrt ((mul_nonneg (by norm_num) hNonneg).trans hD₂)
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  rw [← max_div_div_right Real.pi_pos.le]
  apply max_le
  · have hh := c19_one_sub_cos_bound hx
    rw [show (x/Real.pi)^2 = (|x|/Real.pi)^2 by
      simp only [div_pow,sq_abs]] at hh
    apply nonneg_le_nonneg_of_sq_le_sq hd₀
    nlinarith only [hd,hD₂,hMinus,hh,Real.cos_le_one y,sq_nonneg (|x|/Real.pi)]
  · have hh := c19_one_sub_cos_bound hy
    rw [show (y/Real.pi)^2 = (|y|/Real.pi)^2 by
      simp only [div_pow,sq_abs]] at hh
    apply nonneg_le_nonneg_of_sq_le_sq hd₀
    nlinarith only [hd,hD₂,hMinus,hh,Real.cos_le_one x,sq_nonneg (|y|/Real.pi)]

theorem c19_slice_root_majorant (x y : ℝ) (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (hz : x ≠ 0 ∨ y ≠ 0) :
    |latticeSliceRoot (c19SliceDiagonal x y) (c19SliceAdjacent x y)| ≤
      Real.exp (-(max |x| |y| / (12*Real.pi))) := by
  let a := c19SliceDiagonal x y
  let b := c19SliceAdjacent x y
  let d := latticeSliceDiscriminant a b
  have hGap : |b| < a := c19_slice_gap x y hx hy hz
  have ha : 0 < a := (abs_nonneg b).trans_lt hGap
  have hd : 0 < d := lattice_slice_discriminant_pos hGap
  have ha₆ : a ≤ 6 := by
    have hh := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (abs_nonneg (Real.cos x))
    rw [← abs_mul,mul_one] at hh
    have hh' := (neg_le_neg (hh.trans (Real.abs_cos_le_one x))).trans (neg_abs_le _)
    dsimp [a,c19SliceDiagonal]
    linarith [Real.neg_one_le_cos x,Real.neg_one_le_cos y]
  have hda : d ≤ a := by
    change Real.sqrt (a^2-b^2) ≤ a
    exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg b))).trans_eq (Real.sqrt_sq ha.le)
  have hden : 0 < a+d := add_pos ha hd
  have hBound : max |x| |y|/(12*Real.pi) ≤ d/(a+d) := by
    have hh := c19_slice_discriminant_lower x y hx hy
    calc
      _ = (max |x| |y|/Real.pi)/12 := by ring
      _ ≤ d/12 := by exact div_le_div_of_nonneg_right hh (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_left hd.le hden (by linarith)
  change |latticeSliceRoot a b| ≤ _
  rw [latticeSliceRoot, abs_div, abs_of_pos hden]
  have hFirst : |b|/(a+d) ≤ 1-d/(a+d) := by
    apply (le_sub_iff_add_le).2
    rw [← add_div, div_le_one hden]
    linarith
  exact hFirst.trans ((by linarith : 1-d/(a+d) ≤ -(max |x| |y|/(12*Real.pi))+1).trans
    (Real.add_one_le_exp _))

/-- Closed frequency interval from −π to π. -/
def c19FrequencyInterval : Set ℝ := Icc (-Real.pi) Real.pi

/-- Product of the two transverse frequency intervals. -/
def c19FrequencySquare : Set (ℝ × ℝ) := c19FrequencyInterval ×ˢ c19FrequencyInterval

/-- Axial Green sequence at a given transverse frequency and diagonal shift. -/
def c19ShiftedFrequencySlice (shift : ℝ) (p : ℝ × ℝ) (n : ℤ) : ℝ :=
  latticeSliceGreen (c19SliceDiagonal p.1 p.2+shift) (c19SliceAdjacent p.1 p.2) n

/-- Axial frequency slice at zero shift. -/
abbrev c19FrequencySlice := c19ShiftedFrequencySlice 0

/-- Transverse cosine factors multiplied by the shifted axial Green sequence. -/
def c19ShiftedSliceWave (shift : ℝ) (p : ℝ × ℝ) (i : CubicSite) : ℝ :=
  Real.cos ((i 0 : ℝ)*p.1)*Real.cos ((i 1 : ℝ)*p.2)*c19ShiftedFrequencySlice shift p (i 2)

/-- Slice wave for the unshifted radial operator. -/
abbrev c19SliceWave := c19ShiftedSliceWave 0

theorem c19_frequency_pole_integrable :
    IntegrableOn (fun p : ℝ × ℝ => Real.pi/‖p‖) c19FrequencySquare := by
  have hCom : IsCompact c19FrequencySquare := isCompact_Icc.prod isCompact_Icc
  have hDim : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod]; simp
  have hf : Measurable (fun p : ℝ × ℝ => Real.pi/‖p‖) := by fun_prop
  apply (locallyIntegrable_of_norm_le_rpow (μ := volume)
    (E := ℝ × ℝ) (C := Real.pi) (α := 1) (by omega) (by norm_num [hDim])
    (f := fun p => Real.pi/‖p‖) ?_ hf.aestronglyMeasurable).integrableOn_isCompact hCom
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [Real.pi_pos]),Real.rpow_neg_one,
      div_eq_mul_inv]

theorem c19_shifted_slice_wave_bound (shift : ℝ) (hShift : 0 ≤ shift) (p : ℝ × ℝ)
    (hp : p ∈ c19FrequencySquare) (hp₀ : p ≠ 0) (i : CubicSite) :
    ‖c19ShiftedSliceWave shift p i‖ ≤ Real.pi/‖p‖ := by
  have hx : |p.1| ≤ Real.pi := abs_le.mpr hp.1
  have hy : |p.2| ≤ Real.pi := abs_le.mpr hp.2
  have hz : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! hn
    exact hp₀ (Prod.ext hn.1 hn.2)
  let a := c19SliceDiagonal p.1 p.2
  let b := c19SliceAdjacent p.1 p.2
  have hGap : |b| < a := c19_slice_gap p.1 p.2 hx hy hz
  have hGapshift : |b| < a+shift := hGap.trans_le (le_add_of_nonneg_right hShift)
  have hD := lattice_slice_discriminant_pos hGapshift
  have hW := lattice_slice_root_abs_lt_one hGapshift
  have hProd : |Real.cos ((i 0 : ℝ)*p.1) * Real.cos ((i 1 : ℝ)*p.2)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (Real.abs_cos_le_one _)
  have hR : 0 < ‖p‖ := norm_pos_iff.mpr hp₀
  have hLower := c19_slice_discriminant_lower p.1 p.2 hx hy
  have hDmono : latticeSliceDiscriminant a b ≤ latticeSliceDiscriminant (a+shift) b := by
    apply Real.sqrt_le_sqrt
    have ha : 0 ≤ a := (abs_nonneg b).trans hGap.le
    nlinarith only [ha,hShift,mul_nonneg ha hShift,sq_nonneg shift]
  rw [Real.norm_eq_abs,c19ShiftedSliceWave,c19ShiftedFrequencySlice,latticeSliceGreen,abs_mul,
    abs_div,abs_pow]
  change _ * (|latticeSliceRoot (a+shift) b|^(i 2).natAbs /
    |latticeSliceDiscriminant (a+shift) b|) ≤ _
  rw [abs_of_pos hD]
  calc
    _ ≤ 1*(1/latticeSliceDiscriminant (a+shift) b) := by
      apply mul_le_mul hProd _ (div_nonneg (pow_nonneg (abs_nonneg _) _) hD.le) (by norm_num)
      exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hW.le) hD.le
    _ ≤ _ := by
      rw [one_mul,div_le_div_iff₀ hD hR,one_mul]
      have hb := hLower.trans hDmono
      rw [div_le_iff₀ Real.pi_pos] at hb
      simpa only [Prod.norm_def,Real.norm_eq_abs,mul_comm] using hb

theorem c19_shifted_wave_measurable (shift : ℝ) (i : CubicSite) :
    Measurable (fun p => c19ShiftedSliceWave shift p i) := by
  unfold c19ShiftedSliceWave c19ShiftedFrequencySlice latticeSliceGreen latticeSliceRoot
    latticeSliceDiscriminant c19SliceDiagonal c19SliceAdjacent
  fun_prop

theorem c19_shifted_slice_wave_integrable (shift : ℝ) (hShift : 0 ≤ shift) (i : CubicSite) :
    IntegrableOn (fun p => c19ShiftedSliceWave shift p i) c19FrequencySquare := by
  have hSet : MeasurableSet c19FrequencySquare := measurableSet_Icc.prod measurableSet_Icc
  apply c19_frequency_pole_integrable.mono' (c19_shifted_wave_measurable shift
    i).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hSet,ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ × ℝ))]
    with p hp h0
  exact c19_shifted_slice_wave_bound shift hShift p hp h0 i

private theorem c19_shifted_slice_wave_radial (shift : ℝ) (p : ℝ × ℝ) (i : CubicSite) :
    radialLaplacian infiniteGeometry (c19ShiftedSliceWave shift p) i + shift*c19ShiftedSliceWave
      shift p i =
      Real.cos ((i 0 : ℝ)*p.1)*Real.cos ((i 1 : ℝ)*p.2) *
      ((c19SliceDiagonal p.1 p.2+shift)*c19ShiftedFrequencySlice shift p (i 2) -
        c19SliceAdjacent p.1 p.2/2 *
          (c19ShiftedFrequencySlice shift p (i 2+1)+c19ShiftedFrequencySlice shift p (i 2-1))) := by
  unfold radialLaplacian
  erw [sum_c19_offsets (fun a b c => c19ShiftedSliceWave shift p i -
    Real.cos (((i 0 + a : ℤ) : ℝ) * p.1) * Real.cos (((i 1 + b : ℤ) : ℝ) * p.2) *
      c19ShiftedFrequencySlice shift p (i 2 + c))]
  unfold c19ShiftedSliceWave c19SliceDiagonal c19SliceAdjacent
  simp only [Int.cast_add, Int.cast_neg, Int.cast_one, add_zero, add_mul,
    one_mul, neg_mul, Real.cos_add, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
  ring

/-- Partial Fourier inversion of the exact radial operator. -/
def c19ShiftedSliceKernel (shift : ℝ) (i : CubicSite) : ℝ :=
  (∫ p in c19FrequencySquare, c19ShiftedSliceWave shift p i)/(2*Real.pi)^2

/-- Unshifted kernel obtained by transverse Fourier inversion. -/
abbrev c19SliceKernel := c19ShiftedSliceKernel 0

private theorem c19_frequency_integral_cos (n : ℤ) :
    (∫ x in c19FrequencyInterval, Real.cos ((n : ℝ)*x)) =
      if n = 0 then 2*Real.pi else 0 := by
  have hSide : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hSet : Icc (-Real.pi) Real.pi =ᵐ[volume] Ioc (-Real.pi) Real.pi := by
    exact Ioc_ae_eq_Icc.symm
  rw [c19FrequencyInterval,setIntegral_congr_set hSet,← intervalIntegral.integral_of_le hSide]
  by_cases hn : n = 0
  · subst n
    norm_num
    ring
  · rw [ite_eq_right hn]
    have hDer (x : ℝ) : HasDerivAt
        (fun y => Real.sin ((n : ℝ)*y)/(n : ℝ)) (Real.cos ((n : ℝ)*x)) x := by
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      convert ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul (n : ℝ))).div_const
        (n : ℝ) using 1
      · rfl
      · simp only [id_eq]
        field_simp [hnR]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDer x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [mul_neg,Real.sin_neg,Real.sin_int_mul_pi]
    simp

theorem c19_shifted_slice_kernel_fundamental (shift : ℝ) (hShift : 0 ≤ shift) (i : CubicSite) :
    radialLaplacian infiniteGeometry (c19ShiftedSliceKernel shift) i +
      shift*c19ShiftedSliceKernel shift i =
      if i = 0 then 1 else 0 := by
  classical
  let μ := volume.restrict c19FrequencySquare
  let c : ℝ := ((2*Real.pi)^2)⁻¹
  let u := c19ShiftedSliceWave shift
  have hInt (j : CubicSite) : Integrable (fun p => u p j) μ :=
    c19_shifted_slice_wave_integrable shift hShift j
  have hMove : radialLaplacian infiniteGeometry (c19ShiftedSliceKernel shift) i =
      c * ∫ p, radialLaplacian infiniteGeometry (u p) i ∂μ := by
    let b (n : C19Neighbor) (p : ℝ × ℝ) :=
      normalizedWeight n*(u p i-u p (infiniteGeometry.neighbor i n))
    have hB (n : C19Neighbor) : Integrable (b n) μ := by
      simpa only [b,Pi.sub_apply] using
        ((hInt i).sub (hInt (infiniteGeometry.neighbor i n))).const_mul (normalizedWeight n)
    unfold radialLaplacian c19ShiftedSliceKernel
    change _ = c * ∫ p, ∑ n : C19Neighbor, b n p ∂μ
    rw [integral_finsetSum _ (fun n _ => hB n),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by
      unfold b
      rw [integral_const_mul,integral_sub (hInt i) (hInt (infiniteGeometry.neighbor i n))]
      dsimp [c,μ]
      ring
  rw [hMove]
  have hAdd : c*(∫ p, radialLaplacian infiniteGeometry (u p) i ∂μ) + shift*c19ShiftedSliceKernel
    shift i =
      c*∫ p, radialLaplacian infiniteGeometry (u p) i + shift*u p i ∂μ := by
    have hIntK : Integrable (fun p => radialLaplacian infiniteGeometry (u p) i) μ := by
      have hB (d : C19Neighbor) : Integrable (fun p => normalizedWeight d*
          (u p i-u p (infiniteGeometry.neighbor i d))) μ := by
        simpa only [Pi.sub_apply] using
          ((hInt i).sub (hInt (infiniteGeometry.neighbor i d))).const_mul (normalizedWeight d)
      exact integrable_finsetSum _ (fun d _ => hB d)
    rw [integral_add hIntK ((hInt i).const_mul shift),integral_const_mul]
    change c*(∫ p, radialLaplacian infiniteGeometry (u p) i ∂μ) +
      shift*((∫ p, u p i ∂μ)/(2*Real.pi)^2) = _
    unfold c
    ring
  rw [hAdd]
  have hEq : (fun p => radialLaplacian infiniteGeometry (u p) i + shift*u p i) =ᵐ[μ]
      (fun p : ℝ × ℝ => Real.cos ((i 0 : ℝ)*p.1)*Real.cos ((i 1 : ℝ)*p.2)*
        (if i 2 = 0 then 1 else 0)) := by
    have hSquare : MeasurableSet c19FrequencySquare := measurableSet_Icc.prod measurableSet_Icc
    have hNonzero : ∀ᵐ p : ℝ × ℝ ∂μ, p ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
    filter_upwards [ae_restrict_mem hSquare,hNonzero] with p hp hn
    have hz : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! h
      exact hn (Prod.ext h.1 h.2)
    unfold u
    rw [c19_shifted_slice_wave_radial]
    congr 1
    exact lattice_slice_green_recurrence
      ((c19_slice_gap p.1 p.2 (abs_le.mpr hp.1) (abs_le.mpr hp.2) hz).trans_le
        (le_add_of_nonneg_right hShift)) _
  rw [integral_congr_ae hEq,integral_mul_const]
  change c * ((∫ p in c19FrequencySquare, Real.cos ((i 0 : ℝ)*p.1)*Real.cos ((i 1 : ℝ)*p.2)) *
    (if i 2 = 0 then 1 else 0)) = _
  rw [c19FrequencySquare,Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x => Real.cos ((i 0 : ℝ)*x))
      (fun x => Real.cos ((i 1 : ℝ)*x)),
    c19_frequency_integral_cos,c19_frequency_integral_cos]
  have hZero : i = 0 ↔ i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 0 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩
    · intro h
      funext a
      fin_cases a
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  by_cases h₀ : i 0 = 0 <;> by_cases h₁ : i 1 = 0 <;> by_cases h₂ : i 2 = 0 <;>
    simp [c,hZero,h₀,h₁,h₂]
  field_simp [Real.pi_ne_zero]

theorem c19_slice_kernel_fundamental (i : CubicSite) :
    radialLaplacian infiniteGeometry c19SliceKernel i = if i = 0 then 1 else 0 := by
  simpa only [zero_mul,add_zero] using c19_shifted_slice_kernel_fundamental 0 le_rfl i

end
end LeanEinstein
