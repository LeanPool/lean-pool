/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.
-- This file extracts the shared geometric-mean definitions.

module

public import LeanPool.YuHalfStability.YuHalf.Kernel.Check0
public import LeanPool.YuHalfStability.QStab.Stage1.Compression

/-!
# Geometric means of the noise averages

These are the normalized kernel averages used in the dimension induction.
The monotone Boolean dual exchanges the two averages and negates the expectation.
-/

@[expose] public section

namespace YuHalf.Duality

open YuHalf.Kernel

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-! ## Normalized Kernel Functionals `y_gm` and `z_gm` on `(ι → Bool) → ℝ` -/

/-- `y(f) = E[G((1 + T_{1-2d} f)/2)] / s(d)` for `f : (ι → Bool) → ℝ`. -/
noncomputable def yGm (d : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  QStab.E (fun x => GKern ((1 + QStab.T (1 - 2 * d) f x) / 2)) / sReal d

/-- `z(f) = E[G((1 - T_{1-2d} f)/2)] / s(d)` for `f : (ι → Bool) → ℝ`. -/
noncomputable def zGm (d : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  QStab.E (fun x => GKern ((1 - QStab.T (1 - 2 * d) f x) / 2)) / sReal d

/-- Monotone Boolean dual `f^*(x) = -f(-x)` on `(ι → Bool) → ℝ`. -/
noncomputable def fDual (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  -f (fun j => !x j)

omit [Fintype ι] [DecidableEq ι] in
theorem isBoolean_fDual {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) :
    QStab.IsBoolean (fDual f) := by
  intro x
  unfold fDual
  rcases hf (fun j => !x j) with h | h <;> rw [h] <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem monotone_fDual {f : (ι → Bool) → ℝ} (hm : Monotone f) :
    Monotone (fDual f) := by
  intro x y hxy
  unfold fDual
  apply neg_le_neg
  apply hm
  intro j
  have hj := hxy j
  cases hx : x j <;> cases hy : y j <;> simp_all

omit [Fintype ι] [DecidableEq ι] in
private theorem fDual_fDual (f : (ι → Bool) → ℝ) : fDual (fDual f) = f := by
  funext x
  unfold fDual
  simp

omit [Fintype ι] [DecidableEq ι] in
private theorem reflectMask_allTrue (x : ι → Bool) :
    QStab.reflectMask (fun _ => true) x = (fun j => !x j) := by
  funext j
  simp [QStab.reflectMask]

private theorem T_fDual (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    QStab.T ρ (fDual f) x = -QStab.T ρ f (fun j => !x j) := by
  have hf : fDual f = fun y => (-1 : ℝ) * f (QStab.reflectMask (fun _ => true) y) := by
    funext y
    unfold fDual
    rw [reflectMask_allTrue]
    ring
  rw [hf, QStab.T_smul, QStab.T_comp_reflectMask, reflectMask_allTrue]
  ring

theorem E_fDual (f : (ι → Bool) → ℝ) : QStab.E (fDual f) = -QStab.E f := by
  have hf : fDual f = fun x => (-1 : ℝ) * f (fun j => !x j) := by
    funext x; unfold fDual; ring
  rw [hf, QStab.E_smul, QStab.E_comp_not]
  ring

theorem y_gm_fDual (d : ℝ) (f : (ι → Bool) → ℝ) : yGm d (fDual f) = zGm d f := by
  unfold yGm zGm
  have hfg : (fun x => GKern ((1 + QStab.T (1 - 2 * d) (fDual f) x) / 2)) =
      fun x => GKern ((1 - QStab.T (1 - 2 * d) f (fun j => !x j)) / 2) := by
    funext x
    rw [T_fDual]
    exact congrArg GKern (by ring)
  rw [hfg, QStab.E_comp_not (fun z => GKern ((1 - QStab.T (1 - 2 * d) f z) / 2))]

theorem z_gm_fDual (d : ℝ) (f : (ι → Bool) → ℝ) : zGm d (fDual f) = yGm d f := by
  rw [← y_gm_fDual, fDual_fDual]

/-- The noise average, rescaled to a probability, lies in the unit interval. -/
theorem noiseProbability_mem {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (x : ι → Bool) :
    0 ≤ (1 + QStab.T (1 - 2 * d) f x) / 2 ∧ (1 + QStab.T (1 - 2 * d) f x) / 2 ≤ 1 := by
  have hρ : |1 - 2 * d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hT := abs_le.mp (QStab.abs_T_le_one hρ (QStab.Compression.isBounded_of_isBoolean hf) x)
  exact ⟨by linarith, by linarith⟩

theorem y_gm_nonneg {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) : 0 ≤ yGm d f := by
  unfold yGm
  have hs : 0 < sReal d := s_real_pos hd0 (by linarith)
  refine div_nonneg ?_ hs.le
  rw [← QStab.E_const (ι := ι) 0]
  exact QStab.E_mono fun x =>
    G_kern_nonneg (noiseProbability_mem hd0 hd1 hf x).1 (noiseProbability_mem hd0 hd1 hf x).2

theorem z_gm_nonneg {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) : 0 ≤ zGm d f := by
  rw [← y_gm_fDual]
  exact y_gm_nonneg hd0 hd1 (isBoolean_fDual hf)

/-- Exact identity relating `(y_gm + z_gm) / 2` to `QStab.E (Spec.D ∘ T_{1-2d} f)` (Proposition 4.18(1)).
-/
theorem yz_avg_eq_D {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) :
    QStab.E (fun x => QStab.Spec.D (QStab.T (1 - 2 * d) f x)) - QStab.Spec.D (1 - 2 * d) =
      (sReal d / 2) * ((yGm d f + zGm d f) / 2 - 1) := by
  have hs : 0 < sReal d := s_real_pos hd0 (by linarith)
  have hD_eq : ∀ t : ℝ, QStab.Spec.D t = YuHalf.Spec.D t := fun _ => rfl
  have hpt : (fun x => QStab.Spec.D (QStab.T (1 - 2 * d) f x)) =
      fun x => (1 : ℝ) +
        (1 / 4 : ℝ) * GKern ((1 + QStab.T (1 - 2 * d) f x) / 2) +
        (1 / 4 : ℝ) * GKern ((1 - QStab.T (1 - 2 * d) f x) / 2) := by
    funext x
    rw [hD_eq]
    set u := QStab.T (1 - 2 * d) f x
    set p := (1 + u) / 2
    obtain ⟨hp0, hp1⟩ := noiseProbability_mem hd0 hd1 hf x
    have hu : u = 2 * p - 1 := by dsimp [p]; ring
    have h1mp : 1 - p = (1 - u) / 2 := by dsimp [p]; ring
    have hDu : YuHalf.Spec.D u = 1 + bKern p / 2 := by
      rw [hu]; exact D_spec_eq_b_kern hp0 hp1
    have hsym := G_kern_add_symm p
    rw [h1mp] at hsym
    rw [hDu]
    linarith
  have hD_rho : QStab.Spec.D (1 - 2 * d) = 1 + sReal d / 2 := by
    rw [hD_eq]
    have harg : 1 - 2 * d = 2 * (1 - d) - 1 := by ring
    rw [harg, D_spec_eq_b_kern (by linarith) (by linarith), b_kern_symm]
    rfl
  rw [hpt, QStab.E_add, QStab.E_add, QStab.E_const, QStab.E_smul, QStab.E_smul, hD_rho]
  unfold yGm zGm
  field_simp [hs.ne']
  ring

/-- AM–GM lower bound `((y + z)/2) ≥ √(y z)` for `y, z ≥ 0`. -/
theorem sqrt_yz_le_avg {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (y * z) ≤ (y + z) / 2 := by
  have hsq : 0 ≤ (Real.sqrt y - Real.sqrt z) ^ 2 := sq_nonneg _
  rw [Real.sqrt_mul hy]
  have hy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have hz2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz
  linarith

end YuHalf.Duality
