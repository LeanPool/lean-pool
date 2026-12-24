/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BoundedKernel
public import LeanPool.LiYau.Vector.HeatCaloric
public import LeanPool.LiYau.Parabolic.MassGradient

/-! # The causal heat kernel as a Euclidean fundamental solution -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X] [Fintype ι]
local notation "F" => 𝓓_{K}(ℝ × X, ℝ)
local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure]
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable {p : ℝ → X → X → ℝ}

/-- The weak fundamental-solution identity with a point source at time zero. -/
def Pole (ν : Measure X) (Y : ι → Field J X) (p : ℝ → X → X → ℝ) :=
  ∀ x : X, ∀ K : TopologicalSpace.Compacts (D), ∀ f : 𝓓_{K}(ℝ × X, ℝ),
    (∫ z in K, causal p x z * Localizer.adj temporal (spatial Y) (correction Y) f z
      ∂(Measure.prod (volume : Measure ℝ) ν)) =
      -f (0,x)

/-- Integrability and a total mass bound for the causal kernel over each time slab. -/
def SlabMass (ν : Measure X) (p : ℝ → X → X → ℝ) :=
  ∀ x, ∀ a b : ℝ, a ≤ b →
    IntegrableOn (causal p x) (Icc a b ×ˢ univ) (Measure.prod (volume : Measure ℝ) ν) ∧
    (∫ z in Icc a b ×ˢ univ, ‖causal p x z‖ ∂(Measure.prod (volume : Measure ℝ) ν)) ≤ b - a

theorem bounded_evolution (ν : Measure X) [ν.IsAddHaarMeasure] [Nontrivial X]
    (c : BoundedSystem Y) (b : ∀ x, BracketRank Y x) :
    ∃ p, SmoothKernel J p ∧ (∀ t > 0, ∀ x y, 0 < p t x y) ∧
      (∀ t > 0, ∀ x y, p t x y = p t y x) ∧ SlabMass ν p ∧ Pole ν Y p ∧
      (∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
        ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x, |(∫ y, p t x y * f y ∂ν) - f x| ≤ C * t) ∧
      (∀ s t : ℝ, 0 < t → t < s → ∀ x, p s x x ≤ p t x x) ∧
      (∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
        Caloric Y (euclideanCorrection Y) (fun s x => ∫ y, p s x y * f y ∂ν) (Ioi 0 ×ˢ univ)) ∧
      ∀ x, Caloric Y (euclideanCorrection Y) (fun s => p s x) (Ioi 0 ×ˢ univ) := by
  let a := euclidean_accessible ν b
  obtain ⟨p,K,h⟩ := c.kernel ν b a
  let m := a.metric
  let W : ι → Field J X := fun i => ⟨(Y i).val,(Y i).property⟩
  have B : ∀ i, Adjoint ν (W i) (euclideanCorrection Y i) := euclideanCorrection_adjoint ν Y
  have q : WeakRegular ν W := ((hormander ν ι).global b).weak_regular
    (euclideanCorrection_adjoint ν Y)
  refine ⟨p,h,K.pos,K.symm,causal_mass B K,?_,fun _ => heat_initial B K,
    fun _ _ i j => diagonal_monotone B K i j,fun _ => heat_caloric B K q,kernel_caloric B K h.rows⟩
  intro x L f
  have d : ContMDiff Q S ∞ (f : (D) → ℝ) := by
    intro z
    have r : ContMDiffAt Q 𝓘(ℝ,ℝ × X) ∞ id z :=
      (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,contMDiffAt_snd⟩
    exact (contMDiffAt_iff_contDiffAt.mpr f.contDiff.contDiffAt).comp z r
  have t := fundamental B K (w:=Function.curry f) d f.hasCompactSupport x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (L : Set (D))) (fun z i => by
    rw [Pi.mul_apply,Function.notMem_support.mp (mt (fun u => f.tsupport_subset
      (adjoint_support u)) i),zero_mul])] at t
  refine Eq.trans (setIntegral_congr_fun L.isCompact.measurableSet ?_) t
  intro z _
  exact (mul_comm _ _).trans (congrArg (· * causal p x z) (test_real Y f z).symm)

theorem bounded_pole (ν : Measure X) [ν.IsAddHaarMeasure] [Nontrivial X]
    (c : BoundedSystem Y) (b : ∀ x, BracketRank Y x) :
    ∃ p, SmoothKernel J p ∧ (∀ t > 0, ∀ x y, 0 < p t x y) ∧
      (∀ t > 0, ∀ x y, p t x y = p t y x) ∧ SlabMass ν p ∧ Pole ν Y p ∧
      (∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
        ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x, |(∫ y, p t x y * f y ∂ν) - f x| ≤ C * t) ∧
      ∀ x, Caloric Y (euclideanCorrection Y) (fun s => p s x) (Ioi 0 ×ˢ univ) := by
  obtain ⟨p,h,i,j,m,e,g,_,_,l⟩ := bounded_evolution ν c b
  exact ⟨p,h,i,j,m,e,g,l⟩

end
end LiYau.VectorForm.Parabolic
