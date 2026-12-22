/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Envelope
public import LeanPool.LiYau.Symbol.Gamma
public import LeanPool.LiYau.Form.Active

/-! # Local energy control from smooth upper tests for a diffusion symbol -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {D : FormData μ F} {h : D.IsDirichlet}
open FormData FormData.IsDirichlet
variable {A}

namespace IsClosure
variable (p : A.IsClosure h)
include p
variable [SigmaFinite μ]
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
open LiYau.Envelope
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {φ : X → G} {K T : Set X} {L : ℝ}

theorem contact_on (c : CMDiff ∞ φ) (k : IsCompact K) (m : K.Nonempty)
    (t : IsCompact T) (s : T ⊆ interior K) (i : InjOn φ K)
    (l : ∀ x ∈ K, ∀ y ∈ K, ∀ u : G, √(A.coordForm φ x u u) ≤
      √(A.coordForm φ y u u) + L * ‖u‖ * ‖φ x-φ y‖)
    (b : Continuous f) (test : A.Contact f) : h.AdmissibleOn p.dominant (interior T) f := by
  apply h.admissible_relaxed p.dominant t isOpen_interior interior_subset b.continuousOn
  intro r pr
  obtain ⟨n,a,j,g,e,u⟩ := branch_approx c k m t s i l b test pr
  refine ⟨fun x => branch f (cost φ) n x (a x),?_,fun x hx => e _ (interior_subset hx)⟩
  let G := scaled φ f n (1+r)
  have w : 0 < 1 + r := by linarith
  apply h.admissible_active p.dominant (φ:=fun x y => G y x)
    (P:=fun x y => A.pair (G y) (G y) x < 1)
    k ((branch_continuous b (cost_cont c.continuous) n).div_const _) j
  · intro x y hy
    exact div_le_div_of_nonneg_right (g x hy) w.le
  · intro x hx y hy q
    have eq : branch f (cost φ) n x (a x) = branch f (cost φ) n x y :=
      (div_left_inj₀ w.ne').mp q
    have d : IsMaxOn (branch f (cost φ) n x) K y := fun z hz => (g x hz).trans_eq eq
    exact ((scaled_continuous A c f n (1+r)).tendsto (x,y)).eventually
      (gt_mem_nhds (u _ (interior_subset hx) _ hy d))
  · intro y _ W o z
    exact p.smooth_on (scaled_smooth c f n y (1+r)) (fun x hx => (z x hx).le) o

theorem contact_admissible [I.Boundaryless] (b : Continuous f) (test : A.Contact f) :
    h.Admissible p.dominant f := by
  apply h.admissible_patch p.dominant
  intro x
  obtain ⟨φ,K,L,c,k,m,i,l⟩ := A.coord_patch x toEuclidean
  obtain ⟨T,t,h,s⟩ := exists_compact_subset isOpen_interior m
  exact ⟨interior T,isOpen_interior,h,p.contact_on c k ⟨x,interior_subset m⟩ t s i l b test⟩

end IsClosure
end DiffusionSymbol
end
end LiYau
