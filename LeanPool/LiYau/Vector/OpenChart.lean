/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.OpenGlue
public import LeanPool.LiYau.Parabolic.Hormander

/-! # Smooth representatives on open subsets under the local bracket condition -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ]
local notation "τ" => (volume : Measure ℝ)
local notation "Ω" => (Measure.prod τ μ)
local notation "Λ" => (Measure.prod τ ν)
local notation "S₀" => (Set.prod (univ : Set ℝ) e.source)
local notation "T₀" => (Set.prod (univ : Set ℝ) e.target)
local notation "J" => 𝓘(ℝ,E)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "P" => ModelWithCorners.prod S I
local notation "Q" => ModelWithCorners.prod S J
variable {ι : Type*} [Fintype ι] {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ, E) E}
  {A : ι → X → ℝ} {w : ℝ → E → ℝ} {v u : ℝ → X → ℝ} {T : ℝ}



variable [μ.IsOpenPosMeasure] [Nontrivial E] {U : Set X} {L : Set ℝ}

omit [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [Fintype ι] in
theorem SmoothDensity.chart_in [Finite ι] (h : SmoothDensity I μ ν)
    (V : ι → Field I X) (o : IsOpen U) {x : X} (i : x ∈ U) :
    ∃ (F : OpenPartialHomeomorph X E) (Y : ι → Field J E),
      DensityChart I μ ν F (fun _ => 1) ∧ x ∈ F.source ∧ F.source ⊆ U ∧ ChartFields V Y F := by
  obtain ⟨F,H',l⟩ := h.volume_chart x
  obtain ⟨e,Y,d,j,a⟩ := H'.fields l V
  have v := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source j))
  have b := v.eventually (o.mem_nhds (show e.symm (e x) ∈ U by rwa [e.left_inv j]))
  obtain ⟨W,m,p,w⟩ := _root_.mem_nhds_iff.mp
    (Eventually.and (e.open_target.mem_nhds (e.map_source j)) b)
  let R := (OpenPartialHomeomorph.refl E).restrOpen W p
  have s : R.source ⊆ e.target := fun _ j => (m j.2).1
  have t : DensityChart I μ ν (e.trans R) (fun _ => 1) :=
    d.flatten R s contDiff_id (fun _ _ => contDiffAt_id) fun z _ => by
      change (fderiv ℝ id z).det = 1
      rw [fderiv_id]
      exact map_one (LinearMap.det : (E →ₗ[ℝ] E) →* ℝ)
  refine ⟨_,Y,t,⟨j,mem_univ _,w⟩,?_,fun y k => a _ k.1⟩
  intro y k
  have g : e.symm (e y) ∈ U := (m k.2.2).2
  rwa [e.left_inv k.1] at g

theorem SmoothDensity.regular_on (h : SmoothDensity I μ ν)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (o : IsOpen U) (l : ∀ x ∈ U, BracketRank V x) (t : 0 < T)
    (p : DistributionalOn μ V A T U u) :
    ∃ v : ℝ → X → ℝ, (∀ᵐ z ∂Ω, z ∈ Ioo 0 T ×ˢ U → v z.1 z.2 = u z.1 z.2) ∧
      ∀ z ∈ Ioo 0 T ×ˢ U, ContMDiffAt P S ∞ v.uncurry z := by
  apply open_glue
  intro z hz
  obtain ⟨e,Y,d,i,r,a⟩ := h.chart_in V o hz.2
  have rank (z) (j : z ∈ e.target) : BracketRank Y z := by
    have k := d.rank a (e.map_target j) (l _ (r (e.map_target j)))
    rwa [e.right_inv j] at k
  obtain ⟨w,m,c⟩ := hormander ν ι Y _ e.open_target rank T t _ (d.equation_on r a b p)
  refine ⟨Ioo 0 T ×ˢ e.source,isOpen_Ioo.prod e.open_source,⟨hz.1,i⟩,prod_mono_right r,
    fun t y => w t (e y),?_,?_⟩
  · have l := d.chart_fwd.quasiMeasurePreserving.ae (ae_restrict_of_ae m)
    unfold Filter.EventuallyEq
    rw [ae_restrict_iff' (isOpen_Ioo.prod e.open_source).measurableSet]
    have ms : MeasurableSet (Set.prod (univ : Set ℝ) e.source) :=
      (isOpen_univ.prod e.open_source).measurableSet
    rw [ae_restrict_iff' ms] at l
    filter_upwards [l] with z k j
    have q := k ⟨mem_univ _,j.2⟩
    rw [chartFwd_eq j.2] at q
    simpa [e.left_inv j.2] using! q ⟨j.1,e.map_source j.2⟩
  intro z j
  have f : ContMDiffAt P Q ∞ (fun z : ℝ × X => (z.1,e z.2)) z :=
    contMDiffAt_fst.prodMk ((d.forward _ j.2).comp _ contMDiffAt_snd)
  exact (c _ ⟨j.1,e.map_source j.2⟩).comp _ f

end
end LiYau.VectorForm
