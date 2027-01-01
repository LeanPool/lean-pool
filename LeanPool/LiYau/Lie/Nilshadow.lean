/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Cartan
public import LeanPool.LiYau.Rotation.Assemble

/-! # A nilshadow for solvable Lie groups of polynomial growth -/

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
local notation "T" => tangentSpaceCastModel I (1:X)
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
local notation "𝔤" => GroupLieAlgebra I X
open LieAlgebra Rotation

variable [IsSolvable (GroupLieAlgebra I X)]

theorem nilshadow (t : adFlag I X (Module.finrank ℝ E) = ⊤) :
    ∃ U R, Modification (adjointDerivative I X) R U (lowering I X) ∧
      (∀ u ∈ U, ∀ v ∈ U, adjointDerivative I X u v ∈ U) ∧
      ∀ v : E, ∀ n : ℕ, ∀ w ∈ adFlag I X (n+1),
        (adjointDerivative I X v - R v) w ∈ adFlag I X n := by
  obtain ⟨U,h,s,z⟩ := solvable_supplement (I:=I) (X:=X)
  let b := Module.finBasis ℝ U
  choose S D e p k using fun i => ad_split t (b i)
  have f (i) (v) (j : v ∈ U) : S i v = 0 := by
    obtain ⟨n,l⟩ := (z (b i) (b i).property v j).2
    exact (e i).kernel v l
  have a (i) := ((e i).derivation (ad_derivation I X (b i))).1
  have c (i j) : Commute (S i) (S j) :=
    (e j).centralizer ((a i).commutes (f i _ (b j).property))
  have m (i) (v) : S i v ∈ lowering I X := by
    obtain ⟨x,l,y,r,rfl⟩ := Submodule.mem_sup.mp
      (show v ∈ U ⊔ lowering I X by rw [h];trivial)
    rw [map_add,f i x l,zero_add]
    exact ((e i).stable (U:=lowering I X) (fun _ => lowering_ideal _)).1 y r
  have j (i) (n) (w) (d : w ∈ adFlag I X (n+1)) :
      (adjointDerivative I X (b i) - S i) w ∈ adFlag I X n := by
    rw [(e i).sum,add_sub_cancel_left]
    exact k i n w d
  obtain ⟨R,g,l⟩ := assemble h b s (adFlag I X) (fun _ r => r) S p c a f m j
  exact ⟨U,R,g,fun u i v d => (z u i v d).1,l⟩

variable [MeasurableSpace X] [BorelSpace X]
  [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem Hormander.polynomial_nilshadow [PreconnectedSpace X] (h : Hormander V) (μ : Measure X)
    [μ.IsHaarMeasure] :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 →
      ∃ U R, Modification (adjointDerivative I X) R U (lowering I X) ∧
        let L := shadow (adjointDerivative I X) R
        (∀ v w, L v w = - L w v) ∧ (∀ v, Derivation L (L v)) ∧
        ∀ xs : List E, xs.length = Module.finrank ℝ E + 1 → (xs.map L).prod = 0 := by
  have a := h.polynomial_flag μ
  intro _ p
  obtain ⟨U,R,g,_,l⟩ := nilshadow (a p)
  exact ⟨U,R,g,shadow_skew (adjoint_skew I X) R,g.jacobi (adjoint_skew I X) (ad_derivation I X),
    g.nil _ rfl (a p) l⟩

end Horizontal
end
end LiYau
