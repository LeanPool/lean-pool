/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Symbol
public import LeanPool.LiYau.Vector.Elliptic

/-! # The action of smooth Lie brackets on real functions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}

open VectorField
local notation "J" => 𝓘(ℝ,E)
local notation "S" => 𝓘(ℝ,ℝ)

omit [Fintype ι] in
theorem euclidean_action [FiniteDimensional ℝ E] (u w : Field J E) {g : E → ℝ} {y : E}
  (c : ContDiffAt ℝ ∞ g y) :
    horizontal (lie u w) g y =
      horizontal u (horizontal w g) y - horizontal w (horizontal u g) y := by
  have a (v : Field J E) : DifferentiableAt ℝ (fun z => (v.val z : E)) y :=
    (contMDiff_vectorSpace_iff_contDiff.mp v.property).differentiable (by simp) y
  let U (z : E) : E := u.val z
  let W (z : E) : E := w.val z
  unfold horizontal
  change mvfderiv J g y (mlieBracket J u.val w.val y) =
    mvfderiv J (fun z => mvfderiv J g z (w.val z)) y (u.val y) -
      mvfderiv J (fun z => mvfderiv J g z (u.val z)) y (w.val y)
  simp only [mvfderiv_eq_fderiv, ← mlieBracketWithin_univ,
    mlieBracketWithin_eq_lieBracketWithin]
  change fderiv ℝ g y (lieBracketWithin ℝ U W univ y) =
    fderiv ℝ (fun z => fderiv ℝ g z (W z)) y (U y) -
      fderiv ℝ (fun z => fderiv ℝ g z (U z)) y (W y)
  rw [lieBracketWithin_univ]
  exact fderiv_apply_lieBracket c (by simp) (a u) (a w)

variable [MeasurableSpace X] [MeasurableSpace E] {μ : Measure X} {ν : Measure E}
  {e : OpenPartialHomeomorph X E} {ρ : E → ℝ} {Y : ι → Field 𝓘(ℝ, E) E}

omit [Fintype ι] in
theorem DensityChart.push_lie [FiniteDimensional ℝ E] (h : DensityChart I μ ν e ρ)
    (a : ChartFields V Y e) (i j : ι) :
    ChartFields (fun _ : Unit => lie (V i) (V j)) (fun _ => lie (Y i) (Y j)) e := by
  intro x l _
  have t := h.word a (.bracket (.leaf i) (.leaf j)) l
  rw [mpullback_apply,(h.invertible l).inverse_apply_eq] at t
  exact t.symm

omit [Fintype ι] in
theorem DensityChart.action [FiniteDimensional ℝ E] (h : DensityChart I μ ν e (fun _ => 1))
    (a : ChartFields V Y e) (i j : ι) {z : E} (l : z ∈ e.target) (c : CMDiff ∞ f) :
    horizontal (lie (V i) (V j)) f (e.symm z) =
      horizontal (V i) (horizontal (V j) f) (e.symm z) -
      horizontal (V j) (horizontal (V i) f) (e.symm z) := by
  have t (i j : ι) : horizontal (Y i) (horizontal (Y j) (f ∘ e.symm)) z =
      horizontal (V i) (horizontal (V j) f) (e.symm z) := by
    refine Eq.trans (horizontal_congr (Y i) ?_) (h.pull_test a l (VectorForm.smooth (V j) c _) i)
    filter_upwards [e.open_target.mem_nhds l] with y m
    exact h.pull_test a m (c _) j
  rw [← t i j,← t j i,← h.pull_test (h.push_lie a i j) l (c _) ()]
  exact euclidean_action _ _ (contMDiffAt_iff_contDiffAt.mp ((c _).comp _ (h.inverse _ l)))


variable [BorelSpace X] [BorelSpace E] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X] [ν.IsAddHaarMeasure] [I.Boundaryless] [Nontrivial E]

omit [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [I.Boundaryless]
  [Fintype ι] in
theorem SmoothDensity.action (s : SmoothDensity I μ ν) (u w : Field I X) (c : CMDiff ∞ f)
    (x : X) :
    horizontal (lie u w) f x =
      horizontal u (horizontal w f) x - horizontal w (horizontal u f) x := by
  obtain ⟨_,h,m⟩ := s.volume_chart x
  obtain ⟨e,_,d,j,a⟩ := h.fields m (fun b : Bool => if b then u else w)
  have l := d.action a true false (e.map_source j) c
  simpa [e.left_inv j] using l

end
end LiYau.VectorForm
