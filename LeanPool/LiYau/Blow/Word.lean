/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Arc
public import LeanPool.LiYau.Lie.LargeFamily

/-! # Rotating words with controlled cost and normalized derivatives -/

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

/-- A scaled family of horizontal words with controlled travel cost and body and adjoint laws. -/
structure Word (V : ι → GroupLieAlgebra I X) (W : Weights (layers L N))
    (R : E →L[ℝ] E →L[ℝ] E) (Y : Submodule ℝ E) (α : ℝ → E)
    (F : ℝ → E → X) (J M : ℝ × E → (Op)) : Prop where
  center : ∀ᶠ r in 𝓝 (0:ℝ), F r 0 = 1
  regular : ∀ r u, ContMDiffAt 𝓘(ℝ,E) I 1 (F r) u
  cost : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ × E in 𝓝 (0,0), 0 < z.1 →
      ∃ s ≤ C*z.1⁻¹, Travel V 1 (F z.1 z.2) s
  law : ∀ᶠ z : ℝ × E in 𝓝 (0,0), 0 < z.1 →
    (∀ w, scale W z.1 (J z w) ∈ Y) ∧
    Body I (F z.1) z.2 (frame W R z.1 (α z.1) * J z) ∧
    Carry W I R Y z.1 (F z.1 z.2)⁻¹ (α z.1) (α z.1) (M z)

/-- Continuity of the body and adjoint data at the origin, with identity adjoint limit. -/
structure Limit (J M : ℝ × E → (Op)) : Prop where
  diff : ContinuousAt J (0,0)
  adj : ContinuousAt M (0,0)
  adj_zero : M (0,0) = 1

variable {W : Weights (layers L N)}
omit [I.Boundaryless]

theorem Word.product_cost (h : Word V W R Y α F J M) {U : Submodule ℝ E}
    (k : Word V W R U β G K D₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ × E in 𝓝 (0,0), 0 < z.1 →
      ∃ s ≤ C*z.1⁻¹, Travel V 1 (F z.1 z.2 * G z.1 z.2) s := by
  obtain ⟨c,q,j⟩ := h.cost
  obtain ⟨b,p,l⟩ := k.cost
  refine ⟨c+b,by positivity,?_⟩
  filter_upwards [j,l] with z i t a
  obtain ⟨s,w,f⟩ := i a
  obtain ⟨r,y,g⟩ := t a
  exact ⟨_,by rw [add_mul]; exact add_le_add w y,path_product f g⟩

omit [Fintype ι] [LieGroup I ∞ X] in
theorem Carry.frame {a b : E} (h : Carry W I R Y r x a b A)
    (k : ∀ w, scale W r (B w) ∈ Y) :
    Ad I x * (Blow.frame W R r a * B) = Blow.frame W R r b * (A * B) := by
  ext w
  exact (h _ (k w)).2

theorem Word.mul (h : Word V W R Y α F J M) (k : Word V W R Y α G K D₁) :
    Word V W R Y α (fun r u => F r u * G r u) (fun z => D₁ z * J z + K z)
      (fun z => D₁ z * M z) := by
  refine ⟨?_,fun r u => (h.regular r u).mul (k.regular r u),h.product_cost k,?_⟩
  · filter_upwards [h.center,k.center] with r i l
    rw [i,l,one_mul]
  filter_upwards [h.law,k.law] with z i l p
  obtain ⟨a,b,c⟩ := i p
  obtain ⟨d,e,f⟩ := l p
  refine ⟨fun w => ?_,?_,?_⟩
  · change scale W z.1 (D₁ z (J z w) + K z w) ∈ Y
    rw [map_add]
    exact Y.add_mem (f _ (a w)).1 (d w)
  · rw [mul_add,← f.frame a]
    exact b.mul e
  rw [mul_inv_rev]
  exact f.mul c

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem Limit.mul (h : Limit J M) (k : Limit K D₁) :
    Limit (fun z => D₁ z * J z + K z) (fun z => D₁ z * M z) :=
  ⟨(k.adj.mul h.diff).add k.diff,k.adj.mul h.adj,by rw [h.adj_zero,k.adj_zero,one_mul]⟩


/-- A family of group elements reachable from the identity at inverse-scale travel cost. -/
def Cheap (V : ι → GroupLieAlgebra I X) (γ : ℝ → X) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → ∃ s ≤ D*r⁻¹, Travel V 1 (γ r) s


theorem Word.conjugate (h : Word V W R Y α F J M) (q : Cheap V γ)
    (v : E) (t : ℝ)
    (c : ∀ r, 0 < r → Carry W I R Y r (γ r) (α r) (β r) (drift W v t r) ∧
      Carry W I R Y r (γ r)⁻¹ (β r) (α r) (drift W v (-t) r)) :
    Word V W R Y β (fun r u => Horizontal.conjugate (γ r) (F r u))
      (fun z => drift W v t z.1 * J z)
      (fun z => drift W v t z.1 * (M z * drift W v (-t) z.1)) := by
  refine ⟨?_,fun r u => ((conjugate_diff (I:=I) (γ r)) _).comp _ (h.regular r u),?_,?_⟩
  · filter_upwards [h.center] with r j
    simp [Horizontal.conjugate,j]
  · obtain ⟨D,d,l⟩ := q
    obtain ⟨C,p,e⟩ := h.cost
    refine ⟨D+C+D,by positivity,?_⟩
    filter_upwards [e,(continuousAt_fst (p:=((0:ℝ),(0:E)))).eventually l] with z i j a
    obtain ⟨s,w,f⟩ := i a
    obtain ⟨r,y,g⟩ := j a
    exact ⟨_,by rw [add_mul,add_mul]; exact add_le_add (add_le_add y w) y,g.conjugate f⟩
  filter_upwards [h.law] with z k p
  obtain ⟨l,m,n⟩ := k p
  obtain ⟨d,e⟩ := c _ p
  refine ⟨fun w => (d _ (l w)).1,?_,?_⟩
  · rw [← d.frame l]
    exact m.conjugate _
  have g : (Horizontal.conjugate (γ z.1) (F z.1 z.2))⁻¹ =
      γ z.1 * ((F z.1 z.2)⁻¹ * (γ z.1)⁻¹) := by simp [Horizontal.conjugate,mul_assoc]
  rw [g]
  exact d.mul (n.mul e)

omit [Fintype ι] in
theorem Limit.conjugate (W : Weights (layers L N)) (h : Limit J M) (v : E) (t : ℝ) :
    Limit (fun z => drift W v t z.1 * J z)
      (fun z => drift W v t z.1 * (M z * drift W v (-t) z.1)) := by
  have c := ((drift_cont W v t).comp (continuous_fst (Y:=E))).continuousAt (x:=(0,0))
  have d := ((drift_cont W v (-t)).comp (continuous_fst (Y:=E))).continuousAt (x:=(0,0))
  exact ⟨c.mul h.diff,c.mul (h.adj.mul d),by rw [h.adj_zero,one_mul,drift_inv]⟩

end Blow
end
end LiYau.Horizontal
