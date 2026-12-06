/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Cyclic Fourier phases for C174

The finite-ring sample points, Fourier transform and support shifts use the
same complex character. Each cyclic interval has unwrapped offsets.
-/

open scoped BigOperators Matrix

@[expose] public section

noncomputable section

namespace C174Fourier

variable {N r : ℕ} [NeZero N]

/-- The positive Fourier sample node at a momentum. -/
def node (m : Fin N) : ℂ := ZMod.stdAddChar (ZMod.finEquiv N m)

/-- Embed an unwrapped offset into the cyclic interval with the given anchor. -/
def siteAt (j : Fin N) (s : Fin r) : Fin N :=
  (ZMod.finEquiv N).symm (ZMod.finEquiv N j + (s.val : ZMod N))

/-- The positive Fourier phase, with the wave number indexed first. -/
def posPhase (m x : Fin N) : ℂ := ZMod.stdAddChar (ZMod.finEquiv N m * ZMod.finEquiv N x)

/-- The negative Fourier phase in the modal annihilator. -/
def negPhase (m x : Fin N) : ℂ := star (posPhase m x)

/-- Normalization in both directions of the finite-ring Fourier transform. -/
def scale (N : ℕ) : ℂ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹

theorem node_injective : Function.Injective (node : Fin N → ℂ) :=
  ZMod.injective_stdAddChar.comp (ZMod.finEquiv N).injective

@[simp] theorem norm_node (m : Fin N) : ‖node m‖ = 1 := by
  simp [node, ZMod.stdAddChar_apply]

@[simp] theorem norm_posPhase (m x : Fin N) : ‖posPhase m x‖ = 1 := by
  simp [posPhase, ZMod.stdAddChar_apply]

@[simp] theorem norm_negPhase (m x : Fin N) : ‖negPhase m x‖ = 1 := by
  simp [negPhase]

theorem siteAt_injective (hr : r ≤ N) (j : Fin N) :
    Function.Injective (siteAt j : Fin r → Fin N) := by
  intro s t h
  apply Fin.ext
  have hCast := add_left_cancel ((ZMod.finEquiv N).symm.injective h)
  have hs : s.val < N := lt_of_lt_of_le s.isLt hr
  have ht : t.val < N := lt_of_lt_of_le t.isLt hr
  simpa only [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht] using
    congrArg (ZMod.val (n := N)) hCast

theorem posPhase_comm (m x : Fin N) : posPhase m x = posPhase x m := by
  simp only [posPhase, mul_comm]

theorem negPhase_comm (m x : Fin N) : negPhase m x = negPhase x m := by
  unfold negPhase
  rw [posPhase_comm m x]

theorem posPhase_siteAt (m j : Fin N) (s : Fin r) :
    posPhase m (siteAt j s) = posPhase m j * node m ^ s.val := by
  unfold posPhase siteAt node
  rw [RingEquiv.apply_symm_apply, mul_add, AddChar.map_add_eq_mul, mul_comm _ (s.val : ZMod N),
    ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

theorem negPhase_siteAt (m j : Fin N) (s : Fin r) :
    negPhase m (siteAt j s) = negPhase m j * star (node m ^ s.val) := by
  simp only [negPhase, posPhase_siteAt, star_mul, mul_comm]

theorem negPhase_zmod (m x : Fin N) :
    negPhase m x = ZMod.stdAddChar (-(ZMod.finEquiv N m * ZMod.finEquiv N x)) := by
  unfold negPhase posPhase
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (norm_posPhase m x)).symm

/-- The character used for `node` gives exactly the manuscript's wave numbers. -/
theorem node_eq_exp (m : Fin N) :
    node m = Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ)) := by
  have h : ZMod.finEquiv N m = (m.val : ZMod N) := by
    cases N with
    | zero => exact Fin.elim0 m
    | succ n => exact (Fin.natCast_eq_mk m.isLt).symm
  rw [node, h, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]

@[simp] theorem star_scale (N : ℕ) : star (scale N) = scale N := by
  simp [scale]

theorem scale_mul_scale (N : ℕ) : scale N * scale N = (N : ℂ)⁻¹ := by
  rw [scale, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
    Complex.ofReal_natCast]

private theorem sum_character (q : ZMod N) :
    ∑ x : ZMod N, ZMod.stdAddChar (q * x) = if q = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

theorem phase_orthogonal (m n : Fin N) :
    ∑ x : Fin N, negPhase m x * posPhase n x = if m = n then (N : ℂ) else 0 := by
  calc
    _ = ∑ x : ZMod N, ZMod.stdAddChar ((ZMod.finEquiv N n - ZMod.finEquiv N m) * x) := by
      apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
      intro x
      rw [negPhase_zmod, posPhase, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]
      exact congrArg (ZMod.stdAddChar : ZMod N → ℂ) (add_comm _ _)
    _ = _ := by
      rw [sum_character]
      by_cases h : m = n
      · subst n
        simp
      · have h' : ZMod.finEquiv N n - ZMod.finEquiv N m ≠ 0 := fun hz =>
          h ((ZMod.finEquiv N).injective (sub_eq_zero.mp hz)).symm
        simp only [h', h, ↓reduceIte]

/-- Entry of the unitary transform from modal to site annihilators. -/
def kernel (x m : Fin N) : ℂ := scale N * posPhase m x

theorem kernel_orthogonal (m n : Fin N) :
    ∑ x : Fin N, kernel x m * star (kernel x n) = if m = n then 1 else 0 := by
  calc
    _ = (scale N * scale N) *
        ∑ x : Fin N, negPhase n x * posPhase m x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [kernel, star_mul, star_scale, negPhase]
      ring
    _ = _ := by
      rw [scale_mul_scale, phase_orthogonal]
      by_cases h : m = n
      · subst n
        simp [NeZero.ne (N : ℂ)]
      · simp [h, Ne.symm h]

theorem kernel_comm (m n : Fin N) : kernel m n = kernel n m := by
  unfold kernel
  rw [posPhase_comm n m]

section Transform

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The site operators written in terms of the modal annihilators. -/
def siteAnn (a : Fin N → E) (x : Fin N) : E := ∑ m, kernel x m • a m

/-- The manuscript's normalized Fourier transform (8). -/
def annMode (c : Fin N → E) (m : Fin N) : E := ∑ x, star (kernel x m) • c x

theorem siteAnn_eq (a : Fin N → E) (x : Fin N) :
    siteAnn a x = scale N • ∑ m, posPhase m x • a m := by
  simp only [siteAnn, Finset.smul_sum, kernel, mul_smul]

theorem annMode_eq (c : Fin N → E) (m : Fin N) :
    annMode c m = scale N • ∑ x, negPhase m x • c x := by
  simp only [annMode, Finset.smul_sum, kernel, star_mul, star_scale, negPhase, mul_comm,
    mul_smul]

omit [NeZero N] in
private theorem sum_mix_mix {u v : Fin N → Fin N → ℂ}
    (h : ∀ i k, ∑ j, u i j * v j k = if i = k then 1 else 0)
    (a : Fin N → E) (i : Fin N) :
    (∑ j, u i j • ∑ k, v j k • a k) = a i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul]
  simp

@[simp] theorem annMode_siteAnn (a : Fin N → E) (m : Fin N) :
    annMode (siteAnn a) m = a m := by
  apply sum_mix_mix (u := fun i j => star (kernel j i)) (v := kernel)
  intro i k
  simpa only [mul_comm, eq_comm] using (kernel_orthogonal k i)

@[simp] theorem siteAnn_annMode (c : Fin N → E) (x : Fin N) :
    siteAnn (annMode c) x = c x := by
  apply sum_mix_mix (u := kernel) (v := fun j k => star (kernel k j))
  intro i k
  simp_rw [kernel_comm i, kernel_comm k]
  exact kernel_orthogonal i k

end Transform

end C174Fourier

end

end
