/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126TraceNormProducts
public import LeanPool.CyclicCompressionKMS.C126TypedCyclicPhysicalRealization
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Jordan decomposition and a common mixture

The trace norm is C126TraceNormCore.traceNorm, the sum of singular
values. Physical density means a PSD matrix of complex trace one.
-/

@[expose] public section

noncomputable section
namespace C126QuantumJordanMixture
open Matrix C126TraceNormCore C126TraceNormProducts
open C126TypedCyclicPhysicalRealization
open scoped BigOperators ComplexOrder MatrixOrder
attribute [local instance] Classical.propDecidable

variable {A : Type} [Fintype A]

/-- Apply a real scalar function in the actual Hermitian eigenbasis. -/
def spectralMap {X : Matrix A A ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    Matrix A A ℂ := by
  classical
  exact Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
    (Matrix.diagonal (fun i => (f (hX.eigenvalues i) : ℂ)))

lemma spectralMap_id {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    spectralMap hX id = X := by
  classical
  exact hX.spectral_theorem.symm

lemma spectralMap_add {X : Matrix A A ℂ} (hX : X.IsHermitian)
    (f g : ℝ → ℝ) :
    spectralMap hX (fun x => f x + g x) = spectralMap hX f + spectralMap hX g := by
  classical
  simp only [spectralMap, Complex.ofReal_add, ← Matrix.diagonal_add, map_add]

lemma spectralMap_sub {X : Matrix A A ℂ} (hX : X.IsHermitian)
    (f g : ℝ → ℝ) :
    spectralMap hX (fun x => f x - g x) = spectralMap hX f - spectralMap hX g := by
  classical
  simp only [spectralMap, Complex.ofReal_sub, ← Matrix.diagonal_sub, map_sub]

lemma spectralMap_mul {X : Matrix A A ℂ} (hX : X.IsHermitian)
    (f g : ℝ → ℝ) :
    spectralMap hX (fun x => f x * g x) = spectralMap hX f * spectralMap hX g := by
  classical
  simp only [spectralMap, Complex.ofReal_mul, ← Matrix.diagonal_mul_diagonal, map_mul]

/-- Positivity is proved by a nonnegative actual diagonal and matrix conjugation. -/
lemma spectralMap_posSemidef {X : Matrix A A ℂ} (hX : X.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) : (spectralMap hX f).PosSemidef := by
  classical
  have hd : (Matrix.diagonal (fun i => (f (hX.eigenvalues i) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hf _))
  simpa only [spectralMap, Unitary.conjStarAlgAut_apply,
    Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      hd.mul_mul_conjTranspose_same (hX.eigenvectorUnitary : Matrix A A ℂ)

/-- Complex trace, retaining its exact real normalization. -/
lemma trace_spectralMap {X : Matrix A A ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    Matrix.trace (spectralMap hX f) = ((∑ i, f (hX.eigenvalues i) : ℝ) : ℂ) := by
  classical
  rw [spectralMap, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp

/-- The full spectral absolute-value matrix, including all zero eigenspaces. -/
def absolutePart {X : Matrix A A ℂ} (hX : X.IsHermitian) : Matrix A A ℂ :=
  spectralMap hX abs

lemma absolutePart_posSemidef {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    (absolutePart hX).PosSemidef :=
  spectralMap_posSemidef hX abs abs_nonneg

/-- The load-bearing identification is proved, not a premise: the spectral
absolute value squares to the actual Gram matrix. -/
lemma absolutePart_mul_self {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    absolutePart hX * absolutePart hX = Xᴴ * X := by
  classical
  calc
    absolutePart hX * absolutePart hX = spectralMap hX (fun x => |x| * |x|) :=
      (spectralMap_mul hX abs abs).symm
    _ = spectralMap hX (fun x => x * x) := by
      congr 1
      funext x
      exact abs_mul_abs_self x
    _ = spectralMap hX id * spectralMap hX id := spectralMap_mul hX id id
    _ = Xᴴ * X := by simp only [spectralMap_id, hX.eq]

/-- Positive-root uniqueness identifies the actual spectral matrix with the
same Gram square root used by the accepted singular-value traceNorm proof. -/
lemma sqrt_gram_eq_absolutePart {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    CFC.sqrt (Xᴴ * X) = absolutePart hX :=
  CFC.sqrt_unique (absolutePart_mul_self hX) (absolutePart_posSemidef hX).nonneg

/-- SAME accepted sum-of-singular-values norm; no reordered-spectrum premise. -/
theorem traceNorm_eq_sum_abs_eigenvalues {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    traceNorm X = ∑ i, |hX.eigenvalues i| := by
  classical
  rw [traceNorm_eq_trace_sqrt, sqrt_gram_eq_absolutePart hX]
  change (Matrix.trace (spectralMap hX abs)).re = _
  rw [trace_spectralMap, Complex.ofReal_re]

/-- Actual Jordan positive and negative parts in one common eigenbasis. -/
def positivePart {X : Matrix A A ℂ} (hX : X.IsHermitian) : Matrix A A ℂ :=
  spectralMap hX (fun x => max x 0)

/-- The positive semidefinite negative part obtained by replacing each eigenvalue with its negation
clipped below at zero. -/
def negativePart {X : Matrix A A ℂ} (hX : X.IsHermitian) : Matrix A A ℂ :=
  spectralMap hX (fun x => max (-x) 0)

lemma positivePart_posSemidef {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    (positivePart hX).PosSemidef :=
  spectralMap_posSemidef hX _ (fun x => le_max_right x 0)

lemma negativePart_posSemidef {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    (negativePart hX).PosSemidef :=
  spectralMap_posSemidef hX _ (fun x => le_max_right (-x) 0)

lemma max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
    ring

lemma abs_eq_max_add_max_neg (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hx', max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
    ring

lemma max_mul_max_neg (x : ℝ) : max x 0 * max (-x) 0 = 0 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right (neg_nonpos.mpr hx), mul_zero]
  · rw [max_eq_right (le_of_not_ge hx), zero_mul]

/-- Exact full-matrix Jordan difference, with no support/rank assumption. -/
theorem positivePart_sub_negativePart {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    positivePart hX - negativePart hX = X := by
  classical
  change spectralMap hX (fun x => max x 0) - spectralMap hX (fun x => max (-x) 0) = X
  rw [← spectralMap_sub]
  have hf : (fun x : ℝ => max x 0 - max (-x) 0) = id := by
    funext x
    exact max_sub_max_neg x
  rw [hf, spectralMap_id]

/-- The parts have disjoint spectral support, including at eigenvalue zero. -/
theorem positivePart_mul_negativePart {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    positivePart hX * negativePart hX = 0 := by
  classical
  change spectralMap hX (fun x => max x 0) * spectralMap hX (fun x => max (-x) 0) = 0
  rw [← spectralMap_mul]
  have hf : (fun x : ℝ => max x 0 * max (-x) 0) = fun _ => 0 := by
    funext x
    exact max_mul_max_neg x
  rw [hf]
  simp [spectralMap]

/-- The norm is exactly the sum of the two real Jordan traces. -/
theorem traceNorm_eq_parts_traces {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    traceNorm X = (Matrix.trace (positivePart hX)).re +
      (Matrix.trace (negativePart hX)).re := by
  classical
  rw [traceNorm_eq_sum_abs_eigenvalues hX]
  change _ = (Matrix.trace (spectralMap hX (fun x => max x 0))).re +
    (Matrix.trace (spectralMap hX (fun x => max (-x) 0))).re
  rw [trace_spectralMap, trace_spectralMap, Complex.ofReal_re, Complex.ofReal_re,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => abs_eq_max_add_max_neg _)

/-- Tracelessness gives EQUAL complex traces, both exactly the SAME norm/2. -/
theorem traceless_parts_traces {X : Matrix A A ℂ} (hX : X.IsHermitian)
    (htr : Matrix.trace X = 0) :
    Matrix.trace (positivePart hX) = ((traceNorm X / 2 : ℝ) : ℂ) ∧
    Matrix.trace (negativePart hX) = ((traceNorm X / 2 : ℝ) : ℂ) := by
  classical
  have hp : Matrix.trace (positivePart hX) =
      ((∑ i, max (hX.eigenvalues i) 0 : ℝ) : ℂ) := trace_spectralMap hX _
  have hn : Matrix.trace (negativePart hX) =
      ((∑ i, max (-hX.eigenvalues i) 0 : ℝ) : ℂ) := trace_spectralMap hX _
  have hd : (∑ i, max (hX.eigenvalues i) 0) -
      (∑ i, max (-hX.eigenvalues i) 0) = 0 := by
    have hh : Matrix.trace (positivePart hX) - Matrix.trace (negativePart hX) = 0 := by
      rw [← Matrix.trace_sub, positivePart_sub_negativePart, htr]
    have hh' := congrArg Complex.re hh
    simpa only [hp, hn, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] using hh'
  have hs := traceNorm_eq_parts_traces hX
  rw [hp, hn, Complex.ofReal_re, Complex.ofReal_re] at hs
  constructor
  · rw [hp]
    congr 1
    linarith
  · rw [hn]
    congr 1
    linarith

/-- Zero-distance branch, obtained from the proved actual norm identity. -/
theorem traceNorm_eq_zero_iff_of_isHermitian {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    traceNorm X = 0 ↔ X = 0 := by
  classical
  constructor
  · intro hzero
    have hs : (∑ i, |hX.eigenvalues i|) = 0 := by
      rwa [traceNorm_eq_sum_abs_eigenvalues hX] at hzero
    apply hX.eigenvalues_eq_zero_iff.mp
    funext i
    have hi : |hX.eigenvalues i| ≤ ∑ j, |hX.eigenvalues j| :=
      Finset.single_le_sum (f := fun j : A => |hX.eigenvalues j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hi0 : |hX.eigenvalues i| = 0 := le_antisymm (by simpa [hs] using hi) (abs_nonneg _)
    exact abs_eq_zero.mp hi0
  · intro hzero
    rw [hzero]
    exact traceNorm_zero

lemma trace_real_smul (r : ℝ) (X : Matrix A A ℂ) :
    Matrix.trace (r • X) = (r : ℂ) * Matrix.trace X := by
  rw [Matrix.trace_smul]
  exact Complex.real_smul

/-- Exact normalization of an actual PSD part; t is a positive REAL trace. -/
lemma density_normalize_part (P : Matrix A A ℂ) (t : ℝ) (ht : 0 < t)
    (hP : P.PosSemidef) (htrace : Matrix.trace P = (t : ℂ)) :
    Density (t⁻¹ • P) := by
  refine ⟨hP.smul (inv_nonneg.mpr ht.le), ?_⟩
  rw [trace_real_smul, htrace, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (by exact_mod_cast ht.ne')

/-- No new distance convention: state distance is the SAME traceNorm/2. -/
theorem state_half_traceNorm_zero_iff (X Y : Matrix A A ℂ)
    (hX : Density X) (hY : Density Y) :
    traceNorm (X - Y) / 2 = 0 ↔ X = Y := by
  have hH : (X - Y).IsHermitian := hX.1.isHermitian.sub hY.1.isHermitian
  constructor
  · intro hzero
    apply sub_eq_zero.mp
    apply (traceNorm_eq_zero_iff_of_isHermitian hH).mp
    linarith
  · intro hEq
    subst Y
    rw [sub_self]
    exact div_eq_zero_iff.mpr (Or.inl (traceNorm_zero (A := A)))

/-- The normalized-state range needed to instantiate a delta≤1 entropy bound. -/
theorem state_half_traceNorm_le_one (X Y : Matrix A A ℂ)
    (hX : Density X) (hY : Density Y) :
    traceNorm (X - Y) / 2 ≤ 1 := by
  have hx : traceNorm X = 1 := by
    rw [traceNorm_positive_trace X hX.1]
    change (Matrix.trace X).re = 1
    rw [hX.2]
    norm_num
  have hy : traceNorm Y = 1 := by
    rw [traceNorm_positive_trace Y hY.1]
    change (Matrix.trace Y).re = 1
    rw [hY.2]
    norm_num
  have hn : traceNorm (-Y) = 1 := (traceNorm_neg Y).trans hy
  have hb : traceNorm (X - Y) ≤ 1 + 1 := by
    calc
      traceNorm (X - Y) = traceNorm (X + -Y) := rfl
      _ ≤ traceNorm X + traceNorm (-Y) := traceNorm_add_le X (-Y)
      _ = 1 + 1 := congrArg₂ (fun a b : ℝ => a + b) hx hn
  linarith

/-- Actual density Jordan parts and ONE actual common state. All scalar actions
are REAL, exactly as in NextTargets.mix. With p=t/(1+t), the two last equations
equal mix p etaMinus X and mix p etaPlus Y by unfolding and add_comm.
There is no entropy/AFW premise and no hidden spectral/norm premise. -/
theorem state_common_mixture (X Y : Matrix A A ℂ) (hX : Density X) (hY : Density Y)
    (ht : 0 < traceNorm (X - Y) / 2) :
    let t := traceNorm (X - Y) / 2
    let p := t / (1 + t)
    ∃ etaPlus etaMinus Omega : Matrix A A ℂ,
      Density etaPlus ∧ Density etaMinus ∧ Density Omega ∧
      t • etaPlus = positivePart (hX.1.isHermitian.sub hY.1.isHermitian) ∧
      t • etaMinus = negativePart (hX.1.isHermitian.sub hY.1.isHermitian) ∧
      X - Y = t • etaPlus - t • etaMinus ∧
      Omega = (1 + t)⁻¹ • (X + t • etaMinus) ∧
      Omega = (1 + t)⁻¹ • (Y + t • etaPlus) ∧
      Omega = (1 - p) • X + p • etaMinus ∧
      Omega = (1 - p) • Y + p • etaPlus ∧
      0 < p ∧ p < 1 := by
  classical
  let t : ℝ := traceNorm (X - Y) / 2
  let p : ℝ := t / (1 + t)
  have ht' : 0 < t := ht
  have hden : 0 < 1 + t := by linarith
  have hH : (X - Y).IsHermitian := hX.1.isHermitian.sub hY.1.isHermitian
  have htr : Matrix.trace (X - Y) = 0 := by rw [Matrix.trace_sub, hX.2, hY.2]; ring
  have hparts := traceless_parts_traces hH htr
  let P := positivePart hH
  let N := negativePart hH
  let etaPlus : Matrix A A ℂ := t⁻¹ • P
  let etaMinus : Matrix A A ℂ := t⁻¹ • N
  let Omega : Matrix A A ℂ := (1 + t)⁻¹ • (X + N)
  have hP : P.PosSemidef := positivePart_posSemidef hH
  have hN : N.PosSemidef := negativePart_posSemidef hH
  have htP : Matrix.trace P = (t : ℂ) := hparts.1
  have htN : Matrix.trace N = (t : ℂ) := hparts.2
  have hplus : Density etaPlus := density_normalize_part P t ht' hP htP
  have hminus : Density etaMinus := density_normalize_part N t ht' hN htN
  have hp_cancel : t • etaPlus = P := by
    dsimp only [etaPlus]
    rw [smul_smul, mul_inv_cancel₀ ht'.ne', one_smul]
  have hn_cancel : t • etaMinus = N := by
    dsimp only [etaMinus]
    rw [smul_smul, mul_inv_cancel₀ ht'.ne', one_smul]
  have hd : P - N = X - Y := positivePart_sub_negativePart hH
  have hjoin : X + N = Y + P := by
    calc
      X + N = ((X - Y) + Y) + N := by abel
      _ = ((P - N) + Y) + N := by rw [← hd]
      _ = Y + P := by abel
  have hOmega : Density Omega := by
    refine ⟨(hX.1.add hN).smul (inv_nonneg.mpr hden.le), ?_⟩
    change Matrix.trace ((1 + t)⁻¹ • (X + N)) = 1
    rw [trace_real_smul, Matrix.trace_add, hX.2, htN]
    have hdenC : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast hden.ne'
    rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
    exact inv_mul_cancel₀ hdenC
  have hleft : Omega = (1 + t)⁻¹ • (X + t • etaMinus) := by
    rw [hn_cancel]
  have hright : Omega = (1 + t)⁻¹ • (Y + t • etaPlus) := by
    rw [hp_cancel]
    exact congrArg ((1 + t)⁻¹ • ·) hjoin
  have hcoeff : 1 - p = (1 + t)⁻¹ := by
    dsimp only [p]
    field_simp [hden.ne']
    ring
  have hpc : (1 + t)⁻¹ * t = p := by
    dsimp only [p]
    rw [div_eq_mul_inv]
    exact mul_comm _ _
  refine ⟨etaPlus, etaMinus, Omega, hplus, hminus, hOmega, hp_cancel, hn_cancel, ?_, hleft,
    hright, ?_, ?_, ?_, ?_⟩
  · rw [hp_cancel, hn_cancel]
    exact hd.symm
  · rw [hleft, smul_add, smul_smul, hpc, hcoeff]
  · rw [hright, smul_add, smul_smul, hpc, hcoeff]
  · exact div_pos ht' hden
  · change t / (1 + t) < 1
    exact (div_lt_one hden).mpr (by linarith)

end C126QuantumJordanMixture
