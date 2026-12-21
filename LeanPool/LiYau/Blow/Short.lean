/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LeviNet
public import LeanPool.LiYau.Blow.Leaf

/-! # Short words in prescribed directions with a continuous body differential -/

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
variable {U Y : Submodule ℝ E}
local notation "adG" => adjointDerivative I X
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {α β : ℝ → E} {D₁ : ℝ × E → E →L[ℝ] E}


variable {D₀ : Type*} [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  {q : E →L[ℝ] D₀} {j : D₀ →L[ℝ] E} {C₀ : E →L[ℝ] D₀}

open LiYau.Levi

variable {Z : Subgroup X} {S : Submodule ℝ E}
/-- Realizability of an operator as the center derivative of a smooth chart valued in the
subgroup. -/
def Short (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [Group X] (S : Submodule ℝ E) (Z : Subgroup X) (A : Op) :=
  ∃ (P : E → X) (J : E → (Op)), P 0 = 1 ∧ ContMDiff 𝓘(ℝ,E) I 1 P ∧ Continuous J ∧ J 0 = A ∧
    (∀ v, Body I P v (J v)) ∧ (∀ v, P v ∈ Z) ∧ (∀ v w, J v w ∈ S)

omit [Fintype ι]

theorem short (A : Op) (b : ∀ x : X, ∀ w ∈ S, Ad I x w ∈ S)
    (a : ∀ v, A v ∈ S)
    (l : ∀ v γ, Line ((T).symm (A v)) γ → ∀ t, γ t ∈ Z) :
    Short I S Z A := by
  let D := Module.finBasis ℝ E
  let f (i) := (D.coord i).toContinuousLinearMap
  have g (s : Finset κ) : Short I S Z (∑ i ∈ s, (f i).smulRight (A (D i))) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1,fun _ => 0,rfl,contMDiff_const,continuous_const,by simp,
        fun v => body_const v _,fun _ => Z.one_mem,fun _ _ => S.zero_mem⟩
    | @insert i s p ih =>
      obtain ⟨P,J,j,c,m,e,h,k,y⟩ := ih
      obtain ⟨γ,w⟩ := Large.line_exists ((T).symm (A (D i)))
      let G (x : E) := γ (f i x)
      have t : ContMDiff 𝓘(ℝ,E) I 1 G := fun x =>
        (w.regular _).comp x (f i).contDiff.contMDiff.contMDiffAt
      have u (v) : Body I G v ((f i).smulRight (A (D i))) := by
        simpa [G] using! (Moves.body (p:=v) (f i) 1 (w.2 _))
      let K (v) := (Ad I (P v)⁻¹).comp ((f i).smulRight (A (D i))) + J v
      refine ⟨fun v => G v * P v,K,by simp [G,j,w.1],t.mul c,?_,?_,fun v => (u v).mul (h v),
        fun v => Z.mul_mem (l _ _ w _) (k v),
        fun v x => S.add_mem (b _ _ (S.smul_mem _ (a _))) (y _ _)⟩
      · have d : Continuous (fun v => Ad I (P v)⁻¹) :=
          (smooth_Ad I).continuous.comp c.inv.continuous
        exact (d.clm_comp continuous_const).add m
      unfold K
      rw [j,inv_one,Ad_one,e,Finset.sum_insert p]
      rfl
  have e : (∑ i, (f i).smulRight (A (D i))) = A := by
    ext x
    conv => rhs; rw [← D.sum_repr x,map_sum]
    simp [f,Module.Basis.coord_apply]
  exact e ▸ g Finset.univ

theorem transverse (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless] :
    ∃ (P : E → X) (J : E → (Op)), P 0 = 1 ∧ ContMDiff 𝓘(ℝ,E) I 1 P ∧
      Continuous J ∧ J 0 = 1 ∧ ∀ v, Body I P v (J v) := by
  obtain ⟨P,J,e,c,m,i,h,_⟩ := short (I:=I) (X:=X) (S:=⊤) (Z:=⊤) 1
    (fun _ _ _ => by trivial) (fun _ => by trivial) (fun _ _ _ _ => by trivial)
  exact ⟨P,J,e,c,m,i,h⟩

end Blow
end
end LiYau.Horizontal
