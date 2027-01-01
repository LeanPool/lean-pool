/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.KernelExistence
public import LeanPool.LiYau.Vector.Version
public import LeanPool.LiYau.Form.KernelWeak

/-! # Time slices of smooth representatives of weak solutions -/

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
variable [I.Boundaryless]
include B

/-- The regularity input needed from parabolic hypoellipticity, restricted
to finite strips. No pointwise equation or kernel is required. -/
def WeakRegular (μ : Measure X) (V : ι → Field I X) :=
  ∀ T > 0, ∀ u, (form μ V).Weak (Ioo 0 T) univ u →
    ∃ w, (∀ᵐ s ∂volume, s ∈ Ioo (0:ℝ) T → w s =ᵐ[μ] u s) ∧
      ∀ s ∈ Ioo 0 T, ∀ y, Joint I w s y

omit B [MetricSpace X] [I.Boundaryless] [μ.IsOpenPosMeasure] [SigmaFinite μ] [μ.Regular]
    [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [IsManifold I ∞ X] in
theorem continuous_slice {L : Set ℝ} (o : IsOpen L) (i : t ∈ L)
    {w : ℝ → X → ℝ} {a : ℝ → Lp ℝ 2 μ} (c : Continuous a)
    (b : ∀ x, ContinuousAt (fun s => w s x) t)
    (j : ∀ᵐ s ∂volume, s ∈ L → w s =ᵐ[μ] ⇑(a s)) :
    ⇑(a t) =ᵐ[μ] w t := by
  obtain ⟨v,h,l⟩ := mem_closure_iff_seq_limit.mp (Measure.dense_of_ae j t)
  obtain ⟨n,k,r⟩ := (tendstoInMeasure_of_tendsto_Lp ((c.tendsto _).comp l)).exists_seq_tendsto_ae
  have E' (m : ℕ) : ∀ᵐ x ∂μ, v (n m) ∈ L → w (v (n m)) x = a (v (n m)) x := by
    by_cases q : v (n m) ∈ L
    · exact (h _ q).mono fun _ e _ => e
    simp [q]
  filter_upwards [r,ae_all_iff.mpr E'] with y hy hz
  apply tendsto_nhds_unique hy
  have m := l.comp k.tendsto_atTop
  apply ((b y).tendsto.comp m).congr'
  filter_upwards [m.eventually (o.mem_nhds i)] with n hn
  exact hz n hn

omit [I.Boundaryless] [μ.IsOpenPosMeasure] [SigmaFinite μ] in
theorem WeakRegular.heat (q : WeakRegular μ V) (j : 0 < t) (v : Lp ℝ 2 μ) :
    ∃ f : X → ℝ, CMDiff ∞ f ∧ ⇑((hV).heat t v) =ᵐ[μ] f := by
  obtain ⟨u,h,r,_⟩ := (hV).heat_weak v
  obtain ⟨w,a,c⟩ := q (t+1) (by linarith) u
    (h.restrict isOpen_Ioo isOpen_univ Ioo_subset_Ioi_self Subset.rfl)
  have i : t ∈ Ioo 0 (t+1) := ⟨j,by linarith⟩
  refine ⟨w t,fun x => (c t i x).space,continuous_slice isOpen_Ioo i
    ((hV).heat_continuous v) (fun x => (c t i x).time.continuousAt) ?_⟩
  exact a.mono fun s hs k => (hs k).trans (r s).symm

end VectorForm
end
end LiYau
