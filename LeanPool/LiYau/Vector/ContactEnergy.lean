/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Local
public import LeanPool.LiYau.Vector.Approx
public import LeanPool.LiYau.Form.Active

/-! # From smooth upper tests to the local unit energy constraint -/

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
  [μ.Regular] (D : HasAdjoints μ V)
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D
open LiYau.Envelope
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}
  {K T U : Set X} {L : ι → ℝ}

theorem admissible_smooth_on (c : CMDiff ∞ f) (j : ∀ x ∈ U, horizontalPair V f f x ≤ 1)
    (o : IsOpen U) : (hV).AdmissibleOn dV U f := by
  refine ⟨c.continuous.continuousOn,?_,?_⟩
  · intro x _
    obtain ⟨ψ,W,e,k,u,l,y⟩ := HorizontalForm.smooth_bump I (isCompact_singleton (x:=x))
    obtain ⟨a,r⟩ := smooth_mem μ V (e.mul c) k.mul_right
    refine ⟨W,u,l (mem_singleton x),a,?_⟩
    have t : ⇑((form μ V).j a) =ᵐ[μ] ψ*f := r none
    filter_upwards [t] with z hz h
    rw [hz,Pi.mul_apply,show ψ z = 1 from y h,one_mul]
  filter_upwards [ae_restrict_of_ae (gamma_smooth D c),ae_restrict_mem o.measurableSet]
    with x hx hy
  exact hx.trans_le (j x hy)

theorem contact_on (c : CMDiff ∞ φ) (k : IsCompact K) (m : K.Nonempty)
    (t : IsCompact T) (s : T ⊆ interior K) (i : InjOn φ K)
    (l : ∀ x ∈ K, ∀ y ∈ K, ∀ j, ‖push φ (V j) x - push φ (V j) y‖ ≤ L j * ‖φ x - φ y‖)
    (b : Continuous f) (p : Contact V f) : (hV).AdmissibleOn dV (interior T) f := by
  apply (hV).admissible_relaxed dV t isOpen_interior interior_subset b.continuousOn
  intro r pr
  obtain ⟨n,a,j,g,e,u⟩ := branch_approx c k m t s i l b p pr
  refine ⟨fun x => branch f (cost φ) n x (a x),?_,fun x hx => e _ (interior_subset hx)⟩
  let G := scaled φ f n (1+r)
  have w : 0 < 1 + r := by linarith
  apply (hV).admissible_active dV (φ:=fun x y => G y x)
    (P:=fun x y => horizontalPair V (G y) (G y) x < 1)
    k ((branch_continuous b (cost_cont c.continuous) n).div_const _) j
  · intro x y hy
    exact div_le_div_of_nonneg_right (g x hy) w.le
  · intro x hx y hy q
    have eq : branch f (cost φ) n x (a x) = branch f (cost φ) n x y :=
      (div_left_inj₀ w.ne').mp q
    have d : IsMaxOn (branch f (cost φ) n x) K y := fun z hz => (g x hz).trans_eq eq
    exact ((scaled_cont c V f n (1+r)).tendsto (x,y)).eventually
      (gt_mem_nhds (u _ (interior_subset hx) _ hy d))
  · intro y _ W o z
    exact admissible_smooth_on D (scaled_smooth c f n y (1+r)) (fun x hx => (z x hx).le) o

end VectorForm
end
end LiYau
