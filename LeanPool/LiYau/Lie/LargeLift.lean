/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LocalSection
public import LeanPool.LiYau.PathContinue

/-! # Quantitative endpoint lifting in a normalized frame -/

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

variable {P : E → X} {Q : X → E} {u : E} {ρ C : ℝ}


omit [Fintype ι] [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
theorem field_inj (x : X) (v w : GroupLieAlgebra I X)
    (e : mulInvariantVectorField v x = mulInvariantVectorField w x) : v = w := by
  have a := congrArg (mfderiv I I (x⁻¹ * ·) x) e
  rw [frame_left,frame_left] at a
  have j (y : X) (h : y = 1) (k : mulInvariantVectorField v y = mulInvariantVectorField w y) :
      v = w := by
    subst y
    unfold mulInvariantVectorField at k
    rw [show (fun z : X => 1*z) = id by ext; simp,mfderiv_id] at k
    exact k
  exact j _ (inv_mul_cancel _) a

omit [FiniteDimensional ℝ E] [LieGroup I ∞ X] in
theorem cast_field (x y : X) (e : x = y) (v : GroupLieAlgebra I X) :
    tangentSpaceCast I x y (mulInvariantVectorField v x) = mulInvariantVectorField v y := by
  subst y
  rfl

/-- A curve velocity represented by the image of a vector of norm at most `C` under `L`. -/
def Speed (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X] [Group X]
    (γ : ℝ → X) (s : ℝ) (L : Op) (C : ℝ) : Prop :=
  ∃ v : E, ‖v‖ ≤ C ∧ mfderiv 𝓘(ℝ, ℝ) I γ s (1:ℝ) =
    mulInvariantVectorField ((tangentSpaceCastModel I (1:X)).symm (L v)) (γ s)

omit [FiniteDimensional ℝ E] in
/-- Lift a path velocity through a local inverse and identify its frame coordinates. -/
theorem lift_velocity {initialMap chartMap : Op} {v : E}
    (k : Body I P (Q (γ s)) chartMap)
    (l : MDifferentiableAt I 𝓘(ℝ, E) Q (γ s)) (d : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s)
    (e : P ∘ (Q ∘ γ) =ᶠ[𝓝 s] γ)
    (he : mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) =
      mulInvariantVectorField ((T).symm (initialMap v)) (γ s)) :
    ∃ w, HasDerivAt (Q ∘ γ) w s ∧ initialMap v = chartMap w := by
  have a := (l.comp s d).hasMFDerivAt.hasFDerivAt
  have B := body_comp (φ:=Q ∘ γ) (z:=s) k a
  have g := B.2 (1:ℝ)
  rw [e.mfderiv_eq] at g
  let direction : TangentSpace 𝓘(ℝ, ℝ) s := (1 : ℝ)
  change tangentSpaceCast I (γ s) ((P ∘ Q ∘ γ) s) (mfderiv 𝓘(ℝ, ℝ) I γ s direction) =
    mulInvariantVectorField
      ((T).symm (chartMap (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Q ∘ γ) s direction))) ((P ∘ Q ∘ γ) s) at g
  have velocity : mfderiv 𝓘(ℝ, ℝ) I γ s direction = _ := he
  rw [velocity] at g
  have g := (cast_field _ _ e.eq_of_nhds.symm ((T).symm (initialMap v))).symm.trans g
  have f := (T).symm.injective (field_inj _ _ _ g)
  let linearDerivative : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Q ∘ γ) s
  let w : E := linearDerivative 1
  have derivative : HasDerivAt (Q ∘ γ) w s := by
    rw [hasDerivAt_iff_hasFDerivAt]
    change HasFDerivAt (Q ∘ γ) (ContinuousLinearMap.toSpanSingleton ℝ (linearDerivative 1)) s
    rw [ContinuousLinearMap.toSpanSingleton_apply_map_one]
    exact a
  exact ⟨w, derivative, f⟩

theorem lift_speed (p : r ≠ 0) (j : ‖A - 1‖ < 1 / 8)
    (k : Body I P (Q (γ s)) (scale W r * A))
    (l : MDifferentiableAt I 𝓘(ℝ, E) Q (γ s)) (d : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s)
    (e : P ∘ (Q ∘ γ) =ᶠ[𝓝 s] γ)
    (b : Speed I γ s (scale W r) C) :
    ∃ w, HasDerivAt (Q ∘ γ) w s ∧ ‖w‖ ≤ 2*C := by
  obtain ⟨v,hv,he⟩ := b
  obtain ⟨w, derivative, equality⟩ := lift_velocity k l d e he
  change scale W r v = scale W r (A w) at equality
  have y := congrArg (scale W r⁻¹) equality
  rw [cancel' W p, cancel' W p] at y
  refine ⟨w, derivative, ?_⟩
  apply (almost_id j _).1.trans
  rw [← y]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

/-- A chart at the identity whose body derivative is `L` times a factor close to the identity. -/
structure Chart (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [Group X] (P : E → X) (L : Op) (ρ : ℝ) : Prop where
  center : P 0 = 1
  smooth : ∀ u, ContMDiffAt 𝓘(ℝ,E) I 1 P u
  bounds : ∀ u, ‖u‖ < ρ → ∃ A : Op, ‖A-1‖ < 1/8 ∧ Body I P u (L * A)

theorem cover_path (p : r ≠ 0) (l : Chart I P (scale W r) ρ) (ht : 0 ≤ t)
    (m : 0 ≤ C) (c : ContinuousOn γ (Icc 0 t)) (i : P u = γ 0) (b : ‖u‖ + 2 * C * t < ρ)
    (q : ∀ s ∈ Ioo 0 t, MDifferentiableAt 𝓘(ℝ, ℝ) I γ s ∧ Speed I γ s (scale W r) C) :
    ∃ v, P v = γ t ∧ ‖v‖ ≤ ‖u‖ + 2 * C * t := by
  apply continue_lift ht (by positivity) c
    (continuous_iff_continuousAt.mpr fun x => (l.smooth x).continuousAt) i b
  intro v hv
  obtain ⟨A,j,h⟩ := l.bounds v hv
  obtain ⟨Q,a,g⟩ := section_at (l.smooth v) h (frame_inj W p j)
  have f := g.self_of_nhds.2.continuousAt.tendsto
  rw [a] at f
  refine ⟨Q,a,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr g,
    f.eventually (ball_mem_nhds v (show 0 < ρ-‖v‖ by linarith))] with x hx hy
  refine ⟨hx.self_of_nhds.1,hx.self_of_nhds.2.continuousAt,?_⟩
  intro s hs he
  subst x
  have w : ‖Q (γ s)‖ < ρ := by
    have this : dist (Q (γ s)) v < ρ-‖v‖ := hy
    rw [dist_eq_norm] at this
    linarith [norm_le_norm_sub_add (Q (γ s)) v]
  obtain ⟨B,d,z⟩ := l.bounds _ w
  exact lift_speed W p d z hx.self_of_nhds.2 (q s hs).1
    (((q s hs).1.continuousAt.eventually hx).mono fun _ h₀ => h₀.1) (q s hs).2

end Large
end Horizontal
end
end LiYau
