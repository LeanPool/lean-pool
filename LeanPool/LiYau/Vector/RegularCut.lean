/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Laplacian
public import LeanPool.LiYau.Vector.ACIntrinsic
public import LeanPool.LiYau.Vector.Weak
public import LeanPool.LiYau.Form.IntrinsicEnergy
public import LeanPool.LiYau.Form.Multiplier
public import LeanPool.LiYau.Form.Caloric

/-! # Localized time smoothness in the horizontal energy norm without metric completeness -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  {t s R r b δ M α C : ℝ} {u w : ℝ → X → ℝ} {x y z : X} {D : Set (ℝ × X)}
  {γ : ℝ → X} {a : ι → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)

open scoped NNReal
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [LocallyCompactSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ E]
  [μ.Regular] [μ.IsOpenPosMeasure] [I.Boundaryless]
  {L : Set ℝ} {U : Set X} (B : ∀ i, Adjoint μ (V i) (A i))
  (d : SubunitDistance V)
include B d

theorem Caloric.cut (c : Caloric V A u (L ×ˢ U)) (o : IsOpen L)
    {χ : X → ℝ} {k : ℝ≥0} (p : LipschitzWith k χ) (l : HasCompactSupport χ)
    (j : tsupport χ ⊆ U) :
    ∃ g : ℝ → Space μ V, ContDiffOn ℝ ∞ g L ∧
      ∀ t ∈ L, ∀ᵐ x ∂μ, (form μ V).j (g t) x = χ x * u t x := by
  let D := adjointsOf B
  let h := dirichlet μ V D
  have q := h.intrinsic_compatible (dominant D) (d.intrinsic D)
  obtain ⟨C,m⟩ := l.exists_bound_of_continuous p.continuous
  obtain ⟨M,a,_⟩ := q.multiplier h p (M:=C) (fun x => by simpa using m x)
  have f (t : ℝ) (i : t ∈ L) :
      ∃ g : ℝ → Space μ V, ContDiff ℝ ∞ g ∧
        ∀ᶠ s in 𝓝 t, ∀ᵐ x ∂μ, (form μ V).j (g s) x = χ x * u s x := by
    obtain ⟨r,y,e⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds i)
    obtain ⟨w,K,b,v,z,n,_⟩ := c.extend ((isCompact_closedBall t r).prod l.isCompact) (prod_mono e j)
    obtain ⟨g,G,u'⟩ := form_path μ V b v z
    refine ⟨M ∘ g,M.contDiff.comp G,?_⟩
    filter_upwards [closedBall_mem_nhds t y] with s hs
    filter_upwards [a (g s),u' s] with x hx h'
    refine hx.trans ?_
    erw [h']
    by_cases w : x ∈ tsupport χ
    · exact congrArg (χ x * ·) (n (show (s,x) ∈ closedBall t r ×ˢ tsupport χ from ⟨hs,w⟩))
    simp [image_eq_zero_of_notMem_tsupport w]
  choose! g b v using f
  refine ⟨fun s => g s s,fun t i => ?_,fun t i => (v t i).self_of_nhds⟩
  apply ContDiffAt.contDiffWithinAt
  apply (b t i).contDiffAt.congr_of_eventuallyEq
  filter_upwards [o.mem_nhds i,v t i] with s j y
  apply h.injective
  apply Lp.ext
  filter_upwards [(v s j).self_of_nhds,y] with x a b
  exact a.trans b.symm


theorem Caloric.regular (c : Caloric V A u (L ×ˢ U)) (o : IsOpen L) (j : IsOpen U) :
    (form μ V).RegularOn L U u (dt u) := by
  let f : ℕ → ℝ → X → ℝ := Nat.rec u (fun _ => dt)
  have a (k : ℕ) : Caloric V A (f k) (L ×ˢ U) := by
    induction k with
    | zero => exact c
    | succ k i => exact i.time
  exact ⟨c.weak B o j,⟨f,rfl,rfl,fun k =>
    ⟨(a k).continuous,fun _ i _ l => ((a k).joint ⟨i,l⟩).time⟩⟩,
    fun _ _ p l i => c.cut B d o p l i⟩

end
end LiYau.VectorForm
