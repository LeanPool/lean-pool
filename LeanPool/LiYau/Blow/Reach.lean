/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.WordLine

/-! # Addition of attainable derivatives in each of two rotating frames -/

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

variable {α β : ℝ → E} {D₁ : ℝ × E → E →L[ℝ] E}

variable {W : Weights (layers L N)}

/-- An operator reached at the origin by words for every base curve `α`. -/
def IdealReach (V : ι → GroupLieAlgebra I X) (W : Weights (layers L N))
    (R : E →L[ℝ] E →L[ℝ] E) (Y : Submodule ℝ E) (A : Op) : Prop :=
  ∃ J M, Limit J M ∧ J (0,0) = A ∧ ∀ α, ∃ F, Word V W R Y α F J M

/-- A scaled word with zero base curve whose adjoint also satisfies the shift condition. -/
def CartanWord (V : ι → GroupLieAlgebra I X) (W : Weights (layers L N))
    (R : E →L[ℝ] E →L[ℝ] E) (U : Submodule ℝ E)
    (F : ℝ → E → X) (J M : ℝ × E → (Op)) : Prop :=
  Word V W R U 0 F J M ∧ ∀ᶠ z : ℝ × E in 𝓝 (0,0), 0 < z.1 →
    ∃ b, Shift W I R U z.1 (F z.1 z.2)⁻¹ b (M z)

/-- An operator realized at the origin by a Cartan word with continuous limiting data. -/
def CartanReach (V : ι → GroupLieAlgebra I X) (W : Weights (layers L N))
    (R : E →L[ℝ] E →L[ℝ] E) (U : Submodule ℝ E) (A : Op) : Prop :=
  ∃ F J M, Limit J M ∧ J (0,0) = A ∧ CartanWord V W R U F J M

omit [I.Boundaryless]

theorem IdealReach.add (i : IdealReach V W R Y A) (j : IdealReach V W R Y B) :
    IdealReach V W R Y (A+B) := by
  obtain ⟨J,M,h,e,f⟩ := i
  obtain ⟨K,D,k,d,g⟩ := j
  refine ⟨_,_,h.mul k,by rw [k.adj_zero,one_mul,e,d],fun α => ?_⟩
  obtain ⟨F,u⟩ := f α
  obtain ⟨G,v⟩ := g α
  exact ⟨_,u.mul v⟩

theorem CartanReach.add (i : CartanReach V W R U A) (j : CartanReach V W R U B) :
    CartanReach V W R U (A+B) := by
  obtain ⟨F,J,M,h,e,f,s⟩ := i
  obtain ⟨G,K,D,k,d,g,l⟩ := j
  refine ⟨_,_,_,h.mul k,by rw [k.adj_zero,one_mul,e,d],f.mul g,?_⟩
  filter_upwards [s,l] with z u v p
  obtain ⟨a,y⟩ := u p
  obtain ⟨b,w⟩ := v p
  rw [mul_inv_rev]
  exact ⟨_,w.mul y⟩

theorem IdealReach.conjugate (i : IdealReach V W R Y A) (v : E) (t : ℝ)
    (k : ∀ β : ℝ → E, ∃ α : ℝ → E, ∃ γ : ℝ → X, Cheap V γ ∧
      ∀ r, 0 < r → Carry W I R Y r (γ r) (α r) (β r) (drift W v t r) ∧
      Carry W I R Y r (γ r)⁻¹ (β r) (α r) (drift W v (-t) r)) :
    IdealReach V W R Y (drift W v t 0 * A) := by
  obtain ⟨J,M,h,e,f⟩ := i
  refine ⟨_,_,h.conjugate W v t,by rw [e],fun β => ?_⟩
  obtain ⟨α,γ,c,q⟩ := k β
  obtain ⟨F,l⟩ := f α
  exact ⟨_,l.conjugate c v t q⟩

theorem CartanReach.conjugate (i : CartanReach V W R U A) (v : E) (t : ℝ)
    (m : Compatible (adjointDerivative I X) O R U Y) (c : Cheap V γ)
    (k : ∀ r, 0 < r → ∃ a b, Shift W I R U r (γ r) a (drift W v t r) ∧
      Shift W I R U r (γ r)⁻¹ b (drift W v (-t) r)) :
    CartanReach V W R U (drift W v t 0 * A) := by
  obtain ⟨F,J,M,h,e,f,l⟩ := i
  refine ⟨_,_,_,h.conjugate W v t,by rw [e],f.conjugate c v t ?_,?_⟩
  · intro r p
    obtain ⟨a,b,y,z⟩ := k r p
    exact ⟨y.carry m _,z.carry m _⟩
  filter_upwards [l] with z j p
  obtain ⟨a,b,y,w⟩ := k _ p
  obtain ⟨s,u⟩ := j p
  have g : (Horizontal.conjugate (γ z.1) (F z.1 z.2))⁻¹ =
      γ z.1 * ((F z.1 z.2)⁻¹ * (γ z.1)⁻¹) := by simp [Horizontal.conjugate,mul_assoc]
  rw [g]
  exact ⟨_,y.mul (u.mul w)⟩

end Blow
end
end LiYau.Horizontal
