/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Iterate

/-! # Uniform localization under varying differentiation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
open Subelliptic.Localizer (Near Uniform)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}

/-- The diagonal product lift of a field at the indicated parameter. -/
def shift (V : Fields E) (r : ℝ) := Localizer.shift (V.val r)
/-- The first-variable product lift of a field at the indicated parameter. -/
def left (V : Fields E) (r : ℝ) := Localizer.left (V.val r)
/-- The derivative of the varying kernel in the prescribed field at fixed scale. -/
def derivK (V : ℝ → (B) → (B)) (a : A) (r : ℝ) (z : B) :=
  fderiv ℝ (a r) z (V r z)
/-- The derivative of the varying kernel along the diagonal field. -/
def diag (V : Fields E) (a : A) := derivK (shift V) a
/-- The rescaled derivative of the varying kernel in the first variable. -/
def scaled (V : Fields E) (a : A) (r : ℝ) (z : B) := r⁻¹ * derivK (left V) a r z

/-- Uniform near-diagonal control for derivatives up to the indicated order in the varying
system. -/
def Jet (K : TopologicalSpace.Compacts E) : ℕ → (A) → Prop
  | 0,a => Uniform K a
  | n+1,a => Uniform K a ∧ ∀ V, Jet K n (diag V a) ∧ Jet K n (scaled V a)

/-- The varying system has near-diagonal derivative estimates at every order. -/
def Regular (K : TopologicalSpace.Compacts E) (a : A) := ∀ n, Jet K n a

theorem Jet.uniform (h : Jet K n a) : Uniform K a := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Jet.down (h : Jet K (n + 1) a) : Jet K n a := by
  induction n generalizing a with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun v => ⟨ih (h.2 v).1,ih (h.2 v).2⟩⟩

theorem Jet.add (h : Jet K n a) (j : Jet K n b) : Jet K n (a+b) := by
  induction n generalizing a b with
  | zero => exact h.uniform.add j.uniform
  | succ n ih =>
    refine ⟨h.uniform.add j.uniform,fun V => ?_⟩
    have d (r) := (h.uniform.1 r).differentiable (by simp)
    have c (r) := (j.uniform.1 r).differentiable (by simp)
    have e (W : ℝ → (B) → (B)) : derivK W (a+b) = derivK W a + derivK W b := by
      funext r z
      simp only [derivK,Pi.add_apply,fderiv_add (d r z) (c r z)]
      rfl
    have l : scaled V (a+b) = scaled V a + scaled V b := by
      funext r z
      simp only [scaled,e,Pi.add_apply,mul_add]
    rw [diag,e,l]
    exact ⟨ih (h.2 V).1 (j.2 V).1,ih (h.2 V).2 (j.2 V).2⟩

theorem Jet.mul (h : Jet K n a) (j : Jet K n b) : Jet K n (a*b) := by
  induction n generalizing a b with
  | zero => exact h.uniform.mul j.uniform
  | succ n ih =>
    refine ⟨h.uniform.mul j.uniform,fun V => ?_⟩
    have d (r) := (h.uniform.1 r).differentiable (by simp)
    have c (r) := (j.uniform.1 r).differentiable (by simp)
    have e (W : ℝ → (B) → (B)) : derivK W (a*b) = a * derivK W b + b * derivK W a := by
      funext r z
      simp only [derivK,Pi.mul_apply,Pi.add_apply,fderiv_mul (d r z) (c r z)]
      rfl
    have l : scaled V (a*b) = a * scaled V b + b * scaled V a := by
      funext r z
      simp only [scaled,e,Pi.mul_apply,Pi.add_apply]
      ring
    rw [diag,e,l]
    exact ⟨(ih h.down (j.2 V).1).add (ih j.down (h.2 V).1),
      (ih h.down (j.2 V).2).add (ih j.down (h.2 V).2)⟩

theorem Jet.scalar {q : ℝ → ℝ} (p : ∀ r ≥ 1, |q r| ≤ 1) :
    Jet K n (fun r _ => q r) := by
  induction n generalizing q with
  | zero => exact ⟨fun _ => contDiff_const,1,one_pos.le,fun r h _ _ => p r h⟩
  | succ n ih =>
    refine ⟨⟨fun _ => contDiff_const,1,one_pos.le,fun r h _ _ => p r h⟩,fun V => ?_⟩
    have t := ih (q := fun _ => 0) (by simp)
    unfold diag scaled derivK
    simpa using And.intro t t

theorem Jet.smooth (c : Family a) : Jet K n a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨M,p⟩ := c.bound ⟨_,K.isCompact.prod K.isCompact⟩
    exact ⟨c.smooth,|M|,abs_nonneg _,fun r _ z h => (p r z ⟨h.1,h.2.1⟩).trans (le_abs_self _)⟩
  | succ n ih =>
    refine ⟨(ih c).uniform,fun V => ?_⟩
    have d := V.property.pre (G:=E × E) contDiff_fst
    have g : Family (shift V) := d.pair (V.property.pre contDiff_snd)
    have h : Family (left V) := d.pair (Family.const (h:=fun _ => 0) contDiff_const)
    have m : ∀ r : ℝ, 1 ≤ r → |r⁻¹| ≤ 1 := fun r j => by
      rw [abs_of_pos (by exact inv_pos.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ j
    exact ⟨ih (c.deriv.apply g),(Jet.scalar m).mul (ih (c.deriv.apply h))⟩

end
end LiYau.Varying
