/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SpaceTimeTest

/-! # Local square integrability and the formal adjoint on space-time tests -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable {J L : Set ℝ} {O U : Set X} {u w : ℝ → X → ℝ}
include B

variable {T : ℝ} {K : Set (ℝ × X)}

omit B [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] [μ.Regular] [SecondCountableTopology X] in
theorem weak_square_on (oU : IsOpen U) (p : 0 < T) (h : (form μ V).Weak (Ioo 0 T) U u)
    (k : IsCompact K) (i : K ⊆ Ioo 0 T ×ˢ U) :
    MemLp u.uncurry 2 (((volume : Measure ℝ).prod μ).restrict K) := by
  obtain ⟨a,d,m,n,l,s,g,y⟩ := test_window p (k.image continuous_fst)
    (by rintro _ ⟨q,hq,rfl⟩; exact (i hq).1)
  obtain ⟨O,o,e,dO,z⟩ := exists_open_between_and_isCompact_closure (k.image continuous_snd) oU
    (by rintro _ ⟨q,hq,rfl⟩; exact (i hq).2)
  apply (h.square isCompact_Icc ordConnected_Icc l o z dO).mono_measure
  apply Measure.restrict_mono _ le_rfl
  intro q hq
  have v := y (mem_image_of_mem Prod.fst hq)
  exact ⟨⟨s.le.trans v.1,v.2.trans g.le⟩,e (mem_image_of_mem Prod.snd hq)⟩

omit B [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] [μ.Regular] [SecondCountableTopology X] in
theorem weak_square (p : 0 < T) (h : (form μ V).Weak (Ioo 0 T) univ u)
    (k : IsCompact K) (i : K ⊆ Ioo 0 T ×ˢ univ) :
    MemLp u.uncurry 2 (((volume : Measure ℝ).prod μ).restrict K) :=
  weak_square_on isOpen_univ p h k i

/-- The sum of the test function's time derivative and its horizontal generator. -/
def adjointTest (V : ι → Field I X) (A : ι → X → ℝ) (w : ℝ → X → ℝ) (q : ℝ × X) :=
  dt w q.1 q.2 + laplace V A (w q.1) q.2

omit B [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] in
theorem adjoint_support : Function.support (adjointTest V A w) ⊆ tsupport w.uncurry := by
  rintro ⟨s,y⟩ h
  by_contra z
  have l : w s =ᶠ[𝓝 y] 0 :=
    ((continuous_const.prodMk continuous_id).tendsto y).eventually
      (notMem_tsupport_iff_eventuallyEq.mp z)
  have g : laplace V A (w s) y = 0 := by
    rw [laplace_congr V A l]
    exact laplace_off _ _ (by simp)
  exact h (by simp [adjointTest,dt_off z,g])

omit [BorelSpace X] [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [μ.Regular] [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem adjoint_continuous (c : ContMDiff P S ∞ w.uncurry) :
    Continuous (adjointTest V A w) := by
  have q (s : ℝ) (y : X) : Joint I w s y := Eventually.of_forall c
  have b : Continuous (dt w).uncurry :=
    continuous_iff_continuousAt.mpr fun ⟨s,y⟩ => (q s y).dt.self_of_nhds.continuousAt
  apply b.add
  apply continuous_finsetSum
  intro i _
  have g : Continuous (diff (V i) w).uncurry := continuous_iff_continuousAt.mpr
    fun ⟨s,y⟩ => ((q s y).diff _).self_of_nhds.continuousAt
  have h : Continuous (diff (V i) (diff (V i) w)).uncurry := continuous_iff_continuousAt.mpr
    fun ⟨s,y⟩ => (((q s y).diff _).diff _).self_of_nhds.continuousAt
  exact h.sub (((B i).1.comp continuous_snd).mul g)

end VectorForm
end
end LiYau
