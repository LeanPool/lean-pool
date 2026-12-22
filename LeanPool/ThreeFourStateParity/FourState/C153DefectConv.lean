/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153FirstD8
/-! # Convolution, series and differences on the existing physical integer masses -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.FastDefect

open IntegerSmoothing FastSmoothing SlowParity

theorem norm_coord_le (f : Mass) (x : ℤ) : ‖f x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) f x

theorem mass_hasSum_norm (f : Mass) :
    HasSum (fun a : ℤ ↦ ‖f a‖) ‖f‖ := by
  simpa using lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) f

theorem mass_atom_hasSum (f : Mass) :
    HasSum (fun a : ℤ ↦ f a • atom a) f := by
  have hn : Summable (fun a : ℤ ↦ ‖f a • atom a‖) := by
    simpa only [norm_smul, norm_atom, mul_one] using (mass_hasSum_norm f).summable
  have he : (∑' a : ℤ, f a • atom a) = f := by
    ext x
    let E := lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 1 x
    change E (∑' a : ℤ, f a • atom a) = f x
    rw [E.map_tsum hn.of_norm]
    change (∑' a : ℤ, f a * atom a x) = _
    rw [tsum_eq_single x]
    · simp
    · intro a ha
      simp [ne_comm.mp ha]
  have hs := hn.of_norm.hasSum
  rw [he] at hs
  exact hs

theorem conv_shift_right (f g : Mass) (a : ℤ) :
    conv f (shift a g) = shift a (conv f g) := by
  ext x
  rw [conv_apply, shift_apply, conv_apply]
  apply tsum_congr
  intro k
  rw [shift_apply, show x - k - a = x - a - k by omega]

theorem conv_shift_left (f g : Mass) (a : ℤ) :
    conv (shift a f) g = shift a (conv f g) := by
  rw [conv_comm (shift a f), conv_shift_right, conv_comm f]

theorem conv_assoc (f g h : Mass) : conv (conv f g) h = conv f (conv g h) := by
  have hab := ((mass_atom_hasSum f).mapL (convFixedRight g)).mapL (convFixedRight h)
  have hba := (mass_atom_hasSum f).mapL (convFixedRight (conv g h))
  simp only [map_smul, convFixedRight_apply, conv_atom_left, conv_shift_left] at hab hba
  exact hab.unique hba

theorem conv_zero_left (g : Mass) : conv 0 g = 0 := (convFixedRight g).map_zero

theorem conv_zero_right (f : Mass) : conv f 0 = 0 := by rw [conv_comm, conv_zero_left]

theorem conv_add_left (f g h : Mass) : conv (f + g) h = conv f h + conv g h :=
  (convFixedRight h).map_add _ _

theorem conv_add_right (f g h : Mass) : conv f (g + h) = conv f g + conv f h := by
  rw [conv_comm f, conv_add_left, conv_comm g, conv_comm h]

theorem conv_sub_left (f g h : Mass) : conv (f - g) h = conv f h - conv g h :=
  (convFixedRight h).map_sub _ _

theorem conv_sub_right (f g h : Mass) : conv f (g - h) = conv f g - conv f h := by
  rw [conv_comm f, conv_sub_left, conv_comm g, conv_comm h]

theorem conv_smul_left (r : ℝ) (f g : Mass) : conv (r • f) g = r • conv f g :=
  (convFixedRight g).map_smul _ _

theorem conv_smul_right (r : ℝ) (f g : Mass) : conv f (r • g) = r • conv f g := by
  rw [conv_comm f, conv_smul_left, conv_comm g]

@[simp] theorem conv_atom_zero_left (f : Mass) : conv (atom 0) f = f := by
  rw [conv_atom_left, shift_zero]

@[simp] theorem conv_atom_zero_right (f : Mass) : conv f (atom 0) = f := by
  rw [conv_comm, conv_atom_zero_left]

theorem conv_sum_left {ι : Type*} (s : Finset ι) (f : ι → Mass) (g : Mass) :
    conv (∑ i ∈ s, f i) g = ∑ i ∈ s, conv (f i) g :=
  map_sum (convFixedRight g) f s

theorem conv_sum_right {ι : Type*} (s : Finset ι) (f : ι → Mass) (g : Mass) :
    conv g (∑ i ∈ s, f i) = ∑ i ∈ s, conv g (f i) := by
  simpa only [conv_comm g] using conv_sum_left s f g

/-- A convolution product has the actual two-index weighted series when the
two input families are absolutely summable. -/
theorem hasSum_conv_prod {ι κ : Type*} {f : ι → Mass} {g : κ → Mass} {a b : Mass}
    (hf : HasSum f a) (hg : HasSum g b)
    (hnf : Summable (fun i ↦ ‖f i‖)) (hng : Summable (fun j ↦ ‖g j‖)) :
    HasSum (fun j : ι × κ ↦ conv (f j.1) (g j.2)) (conv a b) := by
  have hS : Summable (fun j : ι × κ ↦ ‖conv (f j.1) (g j.2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_conv_le _ _)
      (hnf.mul_of_nonneg hng (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  have hfib (i : ι) : HasSum (fun j ↦ conv (f i) (g j)) (conv (f i) b) := by
    simpa only [convFixedRight_apply, conv_comm (f i)] using
      hg.mapL (convFixedRight (f i))
  have htotal : HasSum (fun i ↦ conv (f i) b) (conv a b) := hf.mapL (convFixedRight b)
  exact ((HasSum.prod_fiberwise hS.of_norm.hasSum hfib).unique htotal) ▸ hS.of_norm.hasSum

/-- Arbitrary translation as a continuous linear operator on the literal ℓ¹ mass. -/
def shiftLinear (a : ℤ) : Mass →L[ℝ] Mass :=
  LinearMap.mkContinuous
    { toFun := shift a
      map_add' f g := by ext x; rfl
      map_smul' c f := by ext x; rfl }
    1 (fun f ↦ by change ‖shift a f‖ ≤ 1 * ‖f‖; rw [norm_shift, one_mul])

@[simp] theorem shiftLinear_apply (a : ℤ) (f : Mass) : shiftLinear a f = shift a f := rfl

theorem shift_sum {ι : Type*} (s : Finset ι) (f : ι → Mass) (a : ℤ) :
    shift a (∑ i ∈ s, f i) = ∑ i ∈ s, shift a (f i) :=
  map_sum (shiftLinear a) f s

theorem shift_smul (a : ℤ) (r : ℝ) (f : Mass) :
    shift a (r • f) = r • shift a f := (shiftLinear a).map_smul _ _

theorem shift_atom (a b : ℤ) : shift a (atom b) = atom (a + b) := by
  rw [← conv_atom_left, conv_atom_add]

/-- The unit forward difference as a continuous linear operator. -/
def diffLinear : Mass →L[ℝ] Mass := shiftLinear 1 - ContinuousLinearMap.id ℝ Mass

@[simp] theorem diffLinear_apply (f : Mass) : diffLinear f = diff f := rfl

theorem diff_smul (r : ℝ) (f : Mass) : diff (r • f) = r • diff f := diffLinear.map_smul _ _

/-- The usual convolution powers, with the unit atom as the zero power. -/
def convPower (f : Mass) : ℕ → Mass
  | 0 => atom 0
  | n + 1 => conv (convPower f n) f

theorem norm_convPower_le {f : Mass} (hf : ‖f‖ ≤ 1) (n : ℕ) : ‖convPower f n‖ ≤ 1 := by
  induction n with
  | zero => simp [convPower]
  | succ n ih =>
    refine (norm_conv_le _ _).trans ?_
    exact (mul_le_mul ih hf (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

end C153.FastDefect
