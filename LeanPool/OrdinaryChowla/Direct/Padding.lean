/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Lattices.PhysicalSubboxResidueSlice
public import LeanPool.OrdinaryChowla.Progressions.Geometry.FiniteSupportCutoffTransfer

/-! # From cyclic detection to detection on a cut interval

The correlation uses the uniform measure of the full interval even when
the test has a shorter support. Move the cut to the zero-extended input,
then remove it inside the cyclic Gowers norm.
-/

@[expose] public section
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {N M a b : ℕ} [NeZero N] [NeZero M]

/-- The only loss in the pairing is the density of the original interval
inside the padded group. The indicator is transferred to the first slot. -/
theorem norm_padded_correlation (hMN : M ≤ N) (hab : a ≤ b) (hb : b ≤ M)
    (v u : ℤ → ℂ) :
    ‖finiteCorrelation Finset.univ
      (fun y : ZMod N =>
        imageExtension (integerCyclicMap N) (Finset.Ico 0 (M : ℤ)) v y *
        finiteIndicator (cyclicInterval (a : ZMod N) (b - a)) y)
      (fun y => u y.val)‖ =
    ((M : ℝ) / N) * ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ := by
  let Q := Finset.Ico 0 (M : ℤ)
  let I := cyclicInterval (a : ZMod N) (b - a)
  let J := Finset.Ico (a : ℤ) (b : ℤ)
  let φ := integerCyclicMap N
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hcard : Q.card = M := by simp [Q]
  have hpair : (𝔼 x ∈ Q, v x * (finiteIndicator I (φ x) * star (u (φ x).val))) =
      finiteCorrelation Q v (fun x => u x * finiteIndicator J x) := by
    apply Finset.expect_congr rfl
    intro x hx
    obtain ⟨hx0, hxm⟩ := Finset.mem_Ico.mp hx
    have hval : ((φ x).val : ℤ) = x := by
      change (((x : ZMod N).val : ℕ) : ℤ) = x
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hx0 (by omega)]
    have hmem : φ x ∈ I ↔ x ∈ J := by
      rw [mem_cyclicInterval_representatives a b hab (hb.trans hMN), Finset.mem_Ico]
      omega
    rw [hval]
    by_cases hxJ : x ∈ J <;> simp [finiteIndicator, hmem, hxJ]
  have he := expect_imageExtension_mul φ Q hQ v
    (fun y => finiteIndicator I y * star (u y.val))
  rw [hpair, hcard, ZMod.card] at he
  unfold finiteCorrelation
  simp only [mul_assoc]
  rw [he, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rfl

/-- Quantitative detector transfer for an arbitrary word. The loss in
the output is polynomial in the cyclic lower bound, with exponent
depending only on the Gowers order. -/
theorem interval_cut_of_cyclic (s : ℕ) (hMN : 2 * M ≤ N) (hab : a ≤ b) (hb : b ≤ M)
    (v u : ℤ → ℂ) (hv : ∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1)
    {ρ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : ρ ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖)
    (hdet : ∀ f : ZMod N → ℂ, (∀ y, ‖f y‖ ≤ 1) →
      ((M : ℝ) / N) * ρ ≤ ‖finiteCorrelation Finset.univ f (fun y => u y.val)‖ →
      η ≤ gowersNorm (s + 2) f) :
    (η / 2) ^ (2 ^ (s + 2) + 1) / 4 ≤
      finiteSupportGowersNorm (s + 2) (Finset.Ico 0 (M : ℤ)) v := by
  let Q := Finset.Ico 0 (M : ℤ)
  let I := cyclicInterval (a : ZMod N) (b - a)
  let φ := integerCyclicMap N
  let g := imageExtension φ Q v
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hφ : ReflectsPairSums φ (Q : Set ℤ) :=
    integerInterval_reflectsPairSums N 0 M (by omega)
  have hg (y : ZMod N) : ‖g y‖ ≤ 1 := imageExtension_norm_le_one φ Q v hφ.injOn hv y
  have hcut : η ≤ gowersNorm (s + 2) (fun y => g y * finiteIndicator I y) := by
    apply hdet
    · intro y
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one I y)).trans (hg y)
    · rw [norm_padded_correlation (by omega : M ≤ N) hab hb v u]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
  exact (gowersNorm_transfer_cyclicInterval s g hg (a : ZMod N) (b - a) hη hη1 hcut).trans
    (gowersNorm_imageExtension_le_finiteSupport (s + 1) φ Q hQ hφ v)

end Chowla.Direct
