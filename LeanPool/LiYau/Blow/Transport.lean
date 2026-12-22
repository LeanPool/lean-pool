/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Scale
public import LeanPool.LiYau.Blow.Travel
public import LeanPool.LiYau.Rotation.Compatible
public import LeanPool.LiYau.Lie.AdPolynomial
public import LeanPool.LiYau.Lie.Nilshadow

/-! # Adjoint actions of long arcs in a rotating nilpotent model -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
open Weighted LiYau.Rotation
variable {N : ℕ} {L R : E →L[ℝ] E →L[ℝ] E} (W : Weights (layers L N))
variable {F G : ℝ → E → X} {J M K : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E} {u : E} {ρ C D : ℝ}

open NormedSpace
open Large (Line)
variable {U Y : Submodule ℝ E} {O : E →L[ℝ] E →L[ℝ] E}
local notation "adG" => adjointDerivative I X
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [Fintype ι]

theorem line_inverse (h : Line v γ) (t : ℝ) :
    Ad I (γ t)⁻¹ = exp ((-t) • bracketOp v) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  have e : Ad I (γ t)⁻¹ * Ad I (γ t) = 1 := by
    ext w
    change Ad I (γ t)⁻¹ (Ad I (γ t) w) = w
    rw [← Ad_mul,inv_mul_cancel,Ad_one]
    rfl
  rw [h.ad_exp] at e
  have z := congrArg (· * exp ((-t) • bracketOp v)) e
  rwa [mul_assoc,neg_smul,← exp_add_of_commute (Commute.neg_right (Commute.refl _)),
    add_neg_cancel,NormedSpace.exp_zero,mul_one,one_mul,← neg_smul] at z

/-- The exponential of the rescaled lowering action for a fixed direction and time. -/
def drift (v : E) (t r : ℝ) : Op := exp (t • down W v r)

theorem drift_scale (nil : tower L (N + 1) = ⊥) (v : E) (t : ℝ) (p : r ≠ 0) (w : E) :
    exp ((r⁻¹*t) • L v) (scale W r w) = scale W r (drift W v t r w) := by
  have d := transport_exp (f:=fun s : ℝ => exp (s • L v)) convex_univ isOpen_univ
    (mem_univ _) (mem_univ (r⁻¹*t)) (intertwines W nil v p)
    (by simp) (fun s _ => hasDerivAt_exp_smul_const _ _)
  rw [smul_smul,mul_comm r⁻¹,mul_assoc,inv_mul_cancel₀ p,mul_one,mul_comm t r⁻¹] at d
  exact DFunLike.congr_fun d w

theorem drift_cont (v : E) (t : ℝ) : Continuous (drift W v t) :=
  by
    let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
    exact exp_continuous.comp ((down_continuous W v).const_smul t)

theorem drift_inv (v : E) (t r : ℝ) : drift W v t r * drift W v (-t) r = 1 := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  unfold drift
  rw [neg_smul,← exp_add_of_commute (Commute.neg_right (Commute.refl _)),
    add_neg_cancel,NormedSpace.exp_zero]


/-- The weighted dilation composed with the exponential of the correction at `a`. -/
def frame (R : E →L[ℝ] E →L[ℝ] E) (r : ℝ) (a : E) : Op :=
  exp (R a) * scale W r

theorem frame_apply (R : E →L[ℝ] E →L[ℝ] E) (r : ℝ) (a w : E) :
    frame W R r a w = exp (R a) (scale W r w) := rfl

/-- Adjoint transport between the frames at `a` and `b` with preservation of the specified
directions. -/
def Carry (I : ModelWithCorners ℝ E H)
    (R : E →L[ℝ] E →L[ℝ] E) (Y : Submodule ℝ E)
    (r : ℝ) (x : X) (a b : E) (A : Op) : Prop :=
  ∀ w, scale W r w ∈ Y → scale W r (A w) ∈ Y ∧
    Ad I x (frame W R r a w) = frame W R r b (A w)

/-- Adjoint transport by a fixed translation in the frame parameter for every base point. -/
def Shift (I : ModelWithCorners ℝ E H)
    (R : E →L[ℝ] E →L[ℝ] E) (U : Submodule ℝ E)
    (r : ℝ) (x : X) (b : E) (A : Op) : Prop :=
  (∀ w, scale W r w ∈ U → scale W r (A w) ∈ U) ∧
    ∀ a w, Ad I x (frame W R r a w) = frame W R r (a+b) (A w)

variable {W : Weights (layers L N)} {a₁ a₂ a₃ b₁ b₂ : E}

omit [I.Boundaryless] in
theorem Carry.mul (h : Carry W I R Y r x a₂ a₃ A) (k : Carry W I R Y r y a₁ a₂ B) :
    Carry W I R Y r (x*y) a₁ a₃ (A*B) := by
  intro w j
  obtain ⟨m,n⟩ := k w j
  rw [Ad_mul,n]
  exact h _ m

omit [I.Boundaryless] in
theorem Shift.mul (h : Shift W I R U r x b₁ A) (k : Shift W I R U r y b₂ B) :
    Shift W I R U r (x*y) (b₂+b₁) (A*B) := by
  refine ⟨fun w j => h.1 _ (k.1 _ j),fun a w => ?_⟩
  rw [Ad_mul,k.2,h.2,add_assoc]
  rfl

omit [I.Boundaryless] in
theorem Shift.carry (h : Shift W I R U r x b₁ A) (m : Compatible (adjointDerivative I X) O R U Y)
    (a : E) : Carry W I R U r x a a A := by
  intro w j
  have p := h.1 w j
  refine ⟨p,?_⟩
  rw [h.2,frame_apply,frame_apply,m.fix _ p,m.fix _ p]

end Blow
end
end LiYau.Horizontal
