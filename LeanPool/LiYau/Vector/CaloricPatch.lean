/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.PatchInterior
public import LeanPool.LiYau.Vector.CaloricLinear

/-! # Time translation, adjustment by a constant and patching of solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  {t s R : ℝ} {u w : ℝ → X → ℝ} {x y : X} {D T : Set (ℝ × X)}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)

theorem Caloric.translate (c : Caloric V A u (travelCylinder V t y R)) (r : ℝ) :
    Caloric V A (fun s => u (s+(t-r))) (travelCylinder V r y R) := by
  let L : ℝ × X → ℝ × X := fun z => (z.1+(t-r),z.2)
  have l : ContMDiff P P ∞ L :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  intro q i
  have j : L q ∈ travelCylinder V t y R :=
    ⟨⟨by dsimp [L]; linarith [i.1.1],by dsimp [L]; linarith [i.1.2]⟩,i.2⟩
  filter_upwards [(l.continuous.tendsto q).eventually (c _ j).eventually_nhds]
    with ⟨s,z⟩ h
  have b : Joint I u (s+(t-r)) z := h.mono fun _ hz => hz.1
  have a : ContMDiffAt P S ∞ u.uncurry (L (s,z)) := b.self_of_nhds
  refine ⟨a.comp (s,z) (l (s,z)),?_⟩
  have e := (b.time.comp s ((hasDerivAt_id' s).add_const (t-r))).deriv
  rw [mul_one] at e
  exact e.trans h.self_of_nhds.2

theorem Caloric.plus (c : Caloric V A u D) (a : ℝ) :
    Caloric V A (fun t x => u t x + a) D := by
  have d : Caloric V A (fun _ _ => (1:ℝ)) D := by
    intro q _
    refine Eventually.of_forall fun z => ⟨contMDiffAt_const,?_⟩
    have e (i : ι) : horizontal (V i) (fun _ => 1) = fun _ => 0 := by
      ext; simp [horizontal,mvfderiv_const]
    simp [dt,laplace,e,horizontal,mvfderiv_const]
  simpa only [mul_one] using c.linear d a

theorem horizontal_plus (v : Field I X) {f : X → ℝ} (c : CMDiffAt ∞ f y) (a : ℝ) :
    horizontal v (fun z => f z + a) y = horizontal v f y := by
  simpa [horizontal,mvfderiv_const] using
    horizontal_linear v c (contMDiffAt_const (c:=(1:ℝ))) a

theorem Caloric.patch (c : Caloric V A u D) (o : IsOpen D)
    (e : ∀ q ∈ D, w q.1 q.2 = u q.1 q.2) : Caloric V A w D := by
  intro q i
  filter_upwards [o.mem_nhds i,c q i] with z j k
  have h : w.uncurry =ᶠ[𝓝 z] u.uncurry :=
    (o.eventually_mem j).mono (fun y m => e y m)
  refine ⟨k.1.congr_of_eventuallyEq h,?_⟩
  have t : (fun s => w s z.2) =ᶠ[𝓝 z.1] fun s => u s z.2 :=
    h.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto z.1)
  have x : w z.1 =ᶠ[𝓝 z.2] u z.1 :=
    h.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto z.2)
  exact t.deriv_eq.trans (k.2.trans (laplace_congr V A x).symm)

theorem Caloric.positive_open (c : Caloric V A u D) (n : ∀ q ∈ D, 0 < u q.1 q.2)
    (o : IsOpen T) (s : D ⊆ T) :
    ∃ B, IsOpen B ∧ D ⊆ B ∧ B ⊆ T ∧ Caloric V A u B ∧ ∀ q ∈ B, 0 < u q.1 q.2 := by
  let B := {q : ℝ × X | q ∈ T ∧ 0 < u q.1 q.2 ∧ ContMDiffAt P S ∞ u.uncurry q ∧
    dt u q.1 q.2 = laplace V A (u q.1) q.2}
  refine ⟨interior B,isOpen_interior,fun q i => mem_interior_iff_mem_nhds.mpr ?_,
    fun _ j => (interior_subset j).1,fun q j => ?_,fun _ j => (interior_subset j).2.1⟩
  · exact (o.eventually_mem (s i)).and
      (((c q i).self_of_nhds.1.continuousAt.eventually (lt_mem_nhds (n q i))).and (c q i))
  exact (isOpen_interior.eventually_mem j).mono fun _ m => (interior_subset m).2.2

end
end LiYau.VectorForm
