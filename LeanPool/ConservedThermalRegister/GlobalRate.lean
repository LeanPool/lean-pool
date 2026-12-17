/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.GlobalPoincare

/-! # Positive normalized array gap for the actual readout kernel -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open Jump
open scoped ENNReal NNReal
/-- Exact coefficient in the comparison in units of one signed proposal tick. -/
def tickBound (L : ℕ) (T : ℝ) (w₀ : ℝ≥0∞) : ℝ≥0∞ :=
  ((4 * ENNReal.ofReal (hardyFactor (tailR T))) * (15872 : ℝ≥0∞) ^ L)⁻¹ *
    (w₀ * 2⁻¹ * ee (-(225 * L) / (2 * T)))
/-- A positive rate clipped to one only to make the subsequent lazy contraction a probability.
-/
def rate (L : ℕ) (T : ℝ) (w₀ : ℝ≥0∞) : ℝ≥0 :=
  (min 1 (tickBound L T w₀)).toNNReal
private theorem rate_coe (L : ℕ) (T : ℝ) (w₀ : ℝ≥0∞) :
    (rate L T w₀ : ℝ≥0∞) = min 1 (tickBound L T w₀) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
/--
Both required bounds for a nondegenerate polynomial clock; no restriction on number of patches.
-/
theorem rate_bounds (L : ℕ) (T : ℝ) {w₀ : ℝ≥0∞} (wpos : 0 < w₀) :
    0 < rate L T w₀ ∧ (rate L T w₀ : ℝ) ≤ 1 :=
  by
  have h : 0 < tickBound L T w₀ := by
    unfold tickBound
    apply ENNReal.mul_pos
    · exact (ENNReal.inv_pos.mpr (by finiteness)).ne'
    · exact
        mul_ne_zero (mul_ne_zero wpos.ne' (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0))
          ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hp : 0 < ((rate L T w₀ : ℝ≥0) : ℝ≥0∞) := by rw [rate_coe]; exact lt_min (by norm_num) h
  have hb : ((rate L T w₀ : ℝ≥0) : ℝ≥0∞) ≤ 1 := by rw [rate_coe]; exact min_le_left _ _
  exact ⟨by exact_mod_cast hp, by exact_mod_cast hb⟩

/--
Native global-kernel gap in the format used by the variance-dissipation and Poisson clock proof.
-/
theorem global_gap {J : Type*} [Finite J] {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T : ℝ}
    (hT : 0 < T) (w : PMF (Label (design d m) ⊕ J))
    (extra : J → Fin (lengthSum (design d m)) → ℤ) (w₀ : ℝ≥0∞) (lower : ∀ i, w₀ ≤ w (.inl i))
    (f : (Fin (lengthSum (design d m)) → ℤ) → ℝ) :
    (rate (5 * (1 + d / m)) T w₀ : ℝ≥0∞) * spread (gibbsProduct u T) f ≤
      jumpEnergy (gibbsProduct u T) (nativeK u T w (Sum.elim (col _) extra)) f :=
  by
  let L := 5 * (1 + d / m)
  let A := (4 * ENNReal.ofReal (hardyFactor (tailR T))) * (15872 : ℝ≥0∞) ^ L
  have pos : 0 < hardyFactor (tailR T) :=
    hardy_pos (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hT : -1 / T < 0))
  have A0 : A ≠ 0 := by dsimp [A]; positivity [ENNReal.ofReal_pos.mpr pos]
  have At : A ≠ ∞ := by dsimp [A]; finiteness
  have h := global_kernel_bound hm hd u hT w extra w₀ lower f
  have z := mul_le_mul_right h A⁻¹
  change A⁻¹ * (_ * _) ≤ A⁻¹ * (A * _) at z
  rw [← mul_assoc A⁻¹ A _, ENNReal.inv_mul_cancel A0 At, one_mul] at z
  calc
    _ ≤ tickBound L T w₀ * _ :=
      mul_le_mul_left
        (show (rate L T w₀ : ℝ≥0∞) ≤ tickBound L T w₀ by
          rw [rate_coe]
          exact min_le_right _ _)
        _
    _ ≤ _ := by simpa only [tickBound, L, A, mul_assoc] using z

/-- All intra-patch proposal labels plus both genuine crossing triples per interface. -/
abbrev Bank (d m : ℕ) :=
  Label (design d m) ⊕ Crossing (design d m)
/-- Actual attempted raw increment associated with a complete-bank label. -/
def bankCol (d m : ℕ) : Bank d m → Fin (lengthSum (design d m)) → ℤ :=
  Sum.elim (col _) (crossingCol _)
/-- Signed physical Gibbs-Metropolis kernel at equal attempt frequencies. -/
def bankKernel {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u T : ℝ) :=
  haveI : Nonempty (Bank d m) := Fintype.card_pos_iff.mp (by rw [(bank_card hm hd).1]; omega)
  nativeK u T (equalColumns (Bank d m)) (bankCol d m)

/-- All actual moves are present, with normalized weight reciprocal to an explicit
linear-sized bank. This is a fully instantiated native variational spectral gap. -/
theorem bank_gap {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T : ℝ} (hT : 0 < T)
    (f : (Fin (lengthSum (design d m)) → ℤ) → ℝ) :
    (rate (5 * (1 + d / m)) T ((d + 3 * (design d m).length : ℕ) : ℝ≥0∞)⁻¹ : ℝ≥0∞) *
        spread (gibbsProduct u T) f ≤
      jumpEnergy (gibbsProduct u T) (bankKernel hm hd u T) f :=
  by
  have : Nonempty (Bank d m) := Fintype.card_pos_iff.mp (by rw [(bank_card hm hd).1]; omega)
  exact
    global_gap hm hd u hT (equalColumns (Bank d m)) (crossingCol _) _
      (fun i => by simp [equalColumns, PMF.ofFintype_apply, (bank_card hm hd).1]) f
end C200.Physical.Patch.Array
