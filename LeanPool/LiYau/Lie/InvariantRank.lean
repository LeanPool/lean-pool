/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LargeLift
public import LeanPool.LiYau.Lie.Hormander
public import LeanPool.LiYau.Lie.SmoothFlow
public import LeanPool.LiYau.Vector.BracketSpan

/-! # From Lie algebra generation to full bracket rank at every point -/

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
variable [I.Boundaryless] [FiniteDimensional ℝ E]
open FormData.IsDirichlet
omit [Fintype ι]
local notation "T" => tangentSpaceCastModel I (1:X)

open VectorForm (Field Word)
local notation "𝔤" => GroupLieAlgebra I X

/-- The smooth left-invariant vector fields associated to the Lie algebra generators. -/
def invariant (V : ι → GroupLieAlgebra I X) : ι → Field I X :=
  fun i => ⟨mulInvariantVectorField (V i), Integration.field_smooth _⟩

local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
/-- Evaluate a bracket word on the corresponding Lie algebra generators. -/
def algebra (V : ι → GroupLieAlgebra I X) : Word ι → GroupLieAlgebra I X
  | .leaf i => V i
  | .bracket u w => ⁅algebra V u, algebra V w⁆

omit [I.Boundaryless] in
theorem word_eval (V : ι → GroupLieAlgebra I X) (w : Word ι) :
    (w.eval (invariant V)).val = mulInvariantVectorField (algebra V w) := by
  induction w with
  | leaf => rfl
  | bracket u w i j =>
    change VectorField.mlieBracket I (u.eval (invariant V)).val (w.eval (invariant V)).val = _
    rw [i,j]
    exact (mulInvariantVectorField_mlieBracket _ _).symm

theorem Hormander.algebra_span (h : Hormander V) :
    Submodule.span ℝ (range (algebra V)) = ⊤ := by
  let L := Submodule.span ℝ (range (algebra V))
  let S := L.comap (T).symm.toLinearEquiv.toLinearMap
  have b (i : ι) (v : 𝔤) (j : v ∈ L) : ⁅V i,v⁆ ∈ L := by
    induction j using Submodule.span_induction with
    | mem w j =>
      obtain ⟨u,rfl⟩ := j
      exact Submodule.subset_span (mem_range_self (f:=algebra V) (.bracket (.leaf i) u))
    | zero => simp
    | add x y _ _ j k => rw [lie_add]; exact L.add_mem j k
    | smul a x _ j => rw [lie_smul]; exact L.smul_mem a j
  have e : S = ⊤ := by
    apply h.generates
    · intro i
      change (T).symm (T (V i)) ∈ L
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact Submodule.subset_span (mem_range_self (f:=algebra V) (.leaf i))
    intro i w j
    obtain ⟨v,rfl⟩ := (T).surjective w
    change (T).symm (T v) ∈ L at j
    change (T).symm (infinitesimal (V i) (T v)) ∈ L
    rw [Bracket.infinitesimal_eq_bracket,ContinuousLinearEquiv.symm_apply_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply] at j
    exact b _ _ j
  apply top_unique
  intro v _
  have j : T v ∈ S := by rw [e]; trivial
  change (T).symm (T v) ∈ L at j
  rwa [ContinuousLinearEquiv.symm_apply_apply] at j

theorem Hormander.bracket_rank (h : Hormander V) (x : X) :
    VectorForm.BracketRank (invariant V) x := by
  let A := (mfderiv I I (x * ·) (1:X)).toLinearMap
  have b : Function.Injective A := fun v w => Large.field_inj x v w
  have c := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A) rfl).mp b
  rw [VectorForm.bracketRank_iff]
  simp_rw [word_eval]
  change Submodule.span ℝ (range (A ∘ algebra V)) = ⊤
  rw [range_comp,← Submodule.map_span,h.algebra_span,Submodule.map_top,LinearMap.range_eq_top]
  exact c

end Horizontal
end
end LiYau
