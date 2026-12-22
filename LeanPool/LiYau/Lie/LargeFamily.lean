/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LargeScale
public import LeanPool.LiYau.Lie.GlobalFlow
public import LeanPool.LiYau.Lie.FamilyConjugate

/-! # Globally defined families with a regular normalized differential at infinity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Large
open Weighted
variable {N : ℕ} (W : Weights (layers V N))
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}

/-- A scaled chart family with controlled derivative and adjoint data near the origin. -/
structure Family (W : Weights (layers V N)) (F : ℝ → E → X)
    (J M : ℝ × E → (Op)) : Prop where
  center : ∀ᶠ r in 𝓝 (0:ℝ), F r 0 = 1
  regular : ∀ r u, ContMDiffAt 𝓘(ℝ,E) I 1 (F r) u
  diff : ContinuousAt J (0,0)
  adj : ContinuousAt M (0,0)
  adj_zero : M (0,0) = 1
  law : ∀ᶠ z : ℝ × E in 𝓝 (0,0), z.1 ≠ 0 →
    Body I (F z.1) z.2 (scale W z.1 * J z) ∧
    Ad I (F z.1 z.2)⁻¹ * scale W z.1 = scale W z.1 * M z

variable {W : Weights (layers V N)}

omit [Fintype ι] [I.Boundaryless] in
theorem Family.one (W : Weights (layers V N)) :
    Family W (fun _ _ => 1) (fun _ => 0) (fun _ => 1) := by
  refine ⟨Eventually.of_forall fun _ => rfl,fun _ _ => contMDiffAt_const,continuousAt_const,
    continuousAt_const,rfl,Eventually.of_forall fun z _ => ?_⟩
  simp only [inv_one,Ad_one,mul_zero,mul_one]
  exact ⟨body_const z.2 (1 : X), one_mul _⟩

omit [Fintype ι] [I.Boundaryless] in
theorem Family.mul {J M K L : ℝ × E → E →L[ℝ] E} (h : Family W F J M) (k : Family W G K L) :
    Family W (fun r u => F r u * G r u) (fun z => L z * J z + K z) (fun z => L z * M z) := by
  refine ⟨?_,fun r u => (h.regular r u).mul (k.regular r u),(k.adj.mul h.diff).add k.diff,
    k.adj.mul h.adj,by rw [h.adj_zero,k.adj_zero,one_mul],?_⟩
  · filter_upwards [h.center,k.center] with r i l
    rw [i,l,one_mul]
  filter_upwards [h.law,k.law] with z i l p
  obtain ⟨a,b⟩ := i p
  obtain ⟨c,d⟩ := l p
  constructor
  · rw [mul_add,← mul_assoc,← d,mul_assoc]
    exact a.mul c
  rw [mul_inv_rev]
  have e : Ad I ((G z.1 z.2)⁻¹ * (F z.1 z.2)⁻¹) =
      Ad I (G z.1 z.2)⁻¹ * Ad I (F z.1 z.2)⁻¹ := by
    ext v;exact Ad_mul _ _ _
  rw [e,mul_assoc,b,← mul_assoc,d,mul_assoc]

omit [I.Boundaryless] [Fintype ι] in
theorem Family.conjugate (h : Family W F J M)
    (A B : ℝ → E →L[ℝ] E)
    (a₀ : ContinuousAt A 0) (b₀ : ContinuousAt B 0) (i : A 0 * B 0 = 1)
    (c : ∀ᶠ r in 𝓝 0, r ≠ 0 → Ad I (γ r) * scale W r = scale W r * A r ∧
      Ad I (γ r)⁻¹ * scale W r = scale W r * B r) :
    Family W (fun r u => Horizontal.conjugate (γ r) (F r u)) (fun z => A z.1 * J z)
      (fun z => A z.1 * (M z * B z.1)) := by
  have l₀ : ContinuousAt (fun z : ℝ × E => A z.1) (0,0) := a₀.comp (f:=Prod.fst)
    (x:=((0:ℝ),(0:E))) continuousAt_fst
  have m₀ : ContinuousAt (fun z : ℝ × E => B z.1) (0,0) := b₀.comp (f:=Prod.fst)
    (x:=((0:ℝ),(0:E))) continuousAt_fst
  refine ⟨?_,fun r u => ((conjugate_diff (I:=I) (γ r)) _).comp _ (h.regular r u),l₀.mul h.diff,
    l₀.mul (h.adj.mul m₀),by rw [h.adj_zero,one_mul,i],?_⟩
  · filter_upwards [h.center] with r j
    simp [Horizontal.conjugate,j]
  filter_upwards [h.law,(continuousAt_fst (p:=((0:ℝ),(0:E)))).eventually c] with z k j p
  obtain ⟨l,m⟩ := k p
  obtain ⟨d,e⟩ := j p
  constructor
  · rw [← mul_assoc,← d,mul_assoc]
    exact l.conjugate _
  have g : (Horizontal.conjugate (γ z.1) (F z.1 z.2))⁻¹ =
      γ z.1 * ((F z.1 z.2)⁻¹ * (γ z.1)⁻¹) := by simp [Horizontal.conjugate,mul_assoc]
  have a (x y : X) : Ad I (x*y) = Ad I x * Ad I y := by ext w; exact Ad_mul ..
  rw [g,a,a,mul_assoc,mul_assoc,e,← mul_assoc (Ad I (F z.1 z.2)⁻¹),m,
    mul_assoc,← mul_assoc,d,mul_assoc]

end Large
end Horizontal
end
end LiYau
