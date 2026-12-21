/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeakSlice

/-! # Equivalence of the classical and weak heat equations for smooth functions -/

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

omit [SigmaFinite μ] in
theorem weak_equation (h : (form μ V).Weak L U u) (o : IsOpen L) (j : IsOpen U)
    (c : ∀ s ∈ L, ∀ y ∈ U, Joint I u s y) (i : t ∈ L) (p : x ∈ U) :
    dt u t x = laplace V A (u t) x := by
  obtain ⟨J,a,b,d,k⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=t)) o (singleton_subset_iff.mpr i)
  obtain ⟨O,l,m,n,r⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=x)) j (singleton_subset_iff.mpr p)
  have it := b (mem_singleton _)
  have ix := m (mem_singleton _)
  obtain ⟨w,K,g,y,z,e⟩ := extend_smooth (T:=closure J ×ˢ closure O) (I:=I) (u:=u)
    (fun q hq => c _ (d hq.1) _ (n hq.2)) (k.prod r)
  obtain ⟨f,s,v⟩ := form_path μ V g y z
  have E' (u' : ℝ) (i' : u' ∈ J) : ⇑((form μ V).j (f u')) =ᵐ[μ.restrict O] u u' := by
    filter_upwards [ae_restrict_of_ae (v u'),ae_restrict_mem l.measurableSet] with w' h' r'
    exact h'.trans (e (u',w') ⟨subset_closure i',subset_closure r'⟩).self_of_nhds
  have q := (h.restrict a j (subset_closure.trans d) Subset.rfl).slice_identity
    (hV).locality a l r n s.contDiffOn E' t it
  have Y (y : X) : Joint I w t y := Eventually.of_forall g
  have P' := slice_generator B (show CMDiff ∞ (w t) from fun y => (Y y).space)
    (HasCompactSupport.of_support_subset_isCompact y
      (fun y hy => by_contra fun m => hy (z t y m)))
    (v t) (form_path_deriv g y z s v t) (show CMDiff ∞ (dt w t) from
      fun y => (Y y).dt.space).continuous l q ix
  have E₀ := e (t,x) ⟨subset_closure it,subset_closure ix⟩
  have W : (fun r => w r x) =ᶠ[𝓝 t] fun r => u r x :=
    ((continuous_id.prodMk continuous_const).tendsto t).eventually E₀
  have F : w t =ᶠ[𝓝 x] u t :=
    ((continuous_const.prodMk continuous_id).tendsto x).eventually E₀
  rw [dt,← W.deriv_eq,← laplace_congr _ _ F]
  exact P'

omit [SigmaFinite μ] in
theorem caloric_iff (o : IsOpen L) (j : IsOpen U) :
    Caloric V A u (L ×ˢ U) ↔ (form μ V).Weak L U u ∧
      ∀ s ∈ L, ∀ y ∈ U, Joint I u s y := by
  constructor
  · exact fun h => ⟨h.weak B o j,fun _ i _ p => h.joint ⟨i,p⟩⟩
  rintro ⟨h,c⟩ q i
  filter_upwards [(o.prod j).mem_nhds i] with z hz
  exact ⟨(c _ hz.1 _ hz.2).self_of_nhds,weak_equation B h o j c hz.1 hz.2⟩

end VectorForm
end
end LiYau
