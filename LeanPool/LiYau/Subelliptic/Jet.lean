/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Iterate

/-! # Kernel estimates under simultaneous and scaled differentiation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer

/-- The diagonal lift of a vector field to both variables of the kernel. -/
def shift (V : VF E) (z : B) : B := (V.val z.1,V.val z.2)
/-- The lift of a vector field to the first kernel variable. -/
def left (V : VF E) (z : B) : B := (V.val z.1,0)
/-- The lift of a vector field to the second kernel variable. -/
def right (V : VF E) (z : B) : B := (0,V.val z.2)
/-- The derivative of the kernel at fixed scale in the given product-space direction. -/
def derivK (V : (B) → (B)) (a : A) (r : ℝ) (z : B) := fderiv ℝ (a r) z (V z)
/-- The kernel derivative in the diagonal direction. -/
def diag (V : VF E) (a : A) := derivK (shift V) a
/-- The first-variable kernel derivative divided by the scale. -/
def scaled (V : VF E) (a : A) (r : ℝ) (z : B) := r⁻¹ * derivK (left V) a r z

/-- Pairs in the compact set whose separation is at most the inverse scale. -/
def Near (K : TopologicalSpace.Compacts E) (r : ℝ) (z : B) :=
  z.1 ∈ K ∧ z.2 ∈ K ∧ r * ‖z.1 - z.2‖ ≤ 1

/-- Smoothness and a uniform bound on the near-diagonal region for scales at least one. -/
def Uniform (K : TopologicalSpace.Compacts E) (a : A) :=
  (∀ r, ContDiff ℝ ∞ (a r)) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ r ≥ 1, ∀ z, Near K r z → |a r z| ≤ M

/-- The near-diagonal estimates for iterated diagonal and scaled first-variable derivatives. -/
def Jet (K : TopologicalSpace.Compacts E) : ℕ → (A) → Prop
  | 0,a => Uniform K a
  | n+1,a => Uniform K a ∧ ∀ V, Jet K n (diag V a) ∧ Jet K n (scaled V a)

/-- Uniform near-diagonal derivative control at every order. -/
def Regular (K : TopologicalSpace.Compacts E) (a : A) := ∀ n, Jet K n a

theorem Jet.uniform (h : Jet K n a) : Uniform K a := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Jet.down (h : Jet K (n + 1) a) : Jet K n a := by
  induction n generalizing a with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun v => ⟨ih (h.2 v).1,ih (h.2 v).2⟩⟩

theorem Uniform.add (h : Uniform K a) (j : Uniform K b) : Uniform K (a+b) := by
  obtain ⟨c,M,m,p⟩ := h
  obtain ⟨d,N,l,q⟩ := j
  exact ⟨fun r => (c r).add (d r),M+N,by positivity,fun r t z i =>
    (abs_add_le _ _).trans (add_le_add (p r t z i) (q r t z i))⟩

theorem Uniform.mul (h : Uniform K a) (j : Uniform K b) : Uniform K (a*b) := by
  obtain ⟨c,M,m,p⟩ := h
  obtain ⟨d,N,l,q⟩ := j
  refine ⟨fun r => (c r).mul (d r),M*N,by positivity,fun r t z i => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
  exact mul_le_mul (p r t z i) (q r t z i) (abs_nonneg _) m


theorem Jet.add (h : Jet K n a) (j : Jet K n b) : Jet K n (a+b) := by
  induction n generalizing a b with
  | zero => exact h.uniform.add j.uniform
  | succ n ih =>
    refine ⟨h.uniform.add j.uniform,fun V => ?_⟩
    have d (r) := (h.uniform.1 r).differentiable (by simp)
    have c (r) := (j.uniform.1 r).differentiable (by simp)
    have e (W : (B) → (B)) : derivK W (a+b) = derivK W a + derivK W b := by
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
    have e (W : (B) → (B)) : derivK W (a*b) = a * derivK W b + b * derivK W a := by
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


theorem Jet.smooth {g : (B) → ℝ} (c : ContDiff ℝ ∞ g) :
    Jet K n (fun _ => g) := by
  obtain ⟨M,p⟩ :=
    (K.isCompact.prod K.isCompact).exists_bound_of_continuousOn c.continuous.continuousOn
  have t : Uniform K (fun _ => g) :=
    ⟨fun _ => c,|M|,abs_nonneg _,fun _ _ z h => (p z ⟨h.1,h.2.1⟩).trans (le_abs_self _)⟩
  clear p M
  induction n generalizing g with
  | zero => exact t
  | succ n ih =>
    refine ⟨t,fun V => ?_⟩
    have d (W : (B) → (B)) (m : ContDiff ℝ ∞ W) :
        Jet K n (derivK W (fun _ => g)) := by
      have l : ContDiff ℝ ∞ (fun z => fderiv ℝ g z (W z)) :=
        (c.fderiv_right (by simp)).clm_apply m
      obtain ⟨R,b⟩ :=
        (K.isCompact.prod K.isCompact).exists_bound_of_continuousOn l.continuous.continuousOn
      exact ih l ⟨fun _ => l,|R|,abs_nonneg _,fun _ _ z h =>
        (b z ⟨h.1,h.2.1⟩).trans (le_abs_self _)⟩
    have b := V.property
    have a : ∀ r : ℝ, 1 ≤ r → |r⁻¹| ≤ 1 := fun r j => by
      rw [abs_of_pos (by exact inv_pos.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ j
    exact ⟨d (shift V) ((b.comp contDiff_fst).prodMk (b.comp contDiff_snd)),
      (Jet.scalar a).mul (d (left V) ((b.comp contDiff_fst).prodMk contDiff_const))⟩

end Localizer
end
end LiYau.Subelliptic
