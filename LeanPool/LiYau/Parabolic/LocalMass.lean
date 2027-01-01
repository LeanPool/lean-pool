/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.LocalTest
public import LeanPool.LiYau.Subelliptic.MassJet

/-! # Interior L¹ estimates for caloric functions on open Euclidean domains -/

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
variable [MeasurableSpace X] [BorelSpace X] (μ : Measure (ℝ × X)) [μ.IsAddHaarMeasure]

theorem caloric_test (o : IsOpen O) (c : Caloric Y (euclideanCorrection Y) w O)
    (j : (K : Set (D)) ⊆ O) :
    Localizer.Weak K μ w.uncurry temporal (spatial Y) (correction Y) := by
  intro f
  obtain ⟨L,h,g,e,m⟩ := local_test o c j
  let v : 𝓓_{L}(ℝ × X, ℝ) := ⟨f,f.contDiff,fun z i =>
    image_eq_zero_of_notMem_tsupport (mt (fun u => h (f.tsupport_subset u)) i)⟩
  have y (z : D) (i : z ∉ K) : v z = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (fun u => f.tsupport_subset u) i)
  have a : ∀ z, v z * ((∑ i, second Y i g z) - δ temporal g z) = 0 := by
    intro z
    by_cases i : z ∈ K
    · rw [m z i,sub_self,mul_zero]
    rw [y z i,zero_mul]
  have b := test_identity μ Y v g
  simp_rw [a,integral_zero] at b
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=(K : Set (D))) (fun z i => by
    rw [← test_real]
    have r : z ∉ tsupport (Function.curry v).uncurry :=
      mt (fun u => f.tsupport_subset u) i
    rw [Function.notMem_support.mp (mt (fun u => adjoint_support u) r),mul_zero])] at b
  refine Eq.trans (setIntegral_congr_fun K.isCompact.measurableSet ?_) b
  intro z i
  exact congrArg (fun r => r * Localizer.adj temporal (spatial Y) (correction Y) f z) (e i).symm

theorem interior_mass (o : IsOpen O) (b : ∀ z ∈ O, BracketRank Y z.2)
    {U : Set (ℝ × X)} (k : IsCompact U) (i : U ⊆ O) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w, Caloric Y (euclideanCorrection Y) w O →
      IntegrableOn w.uncurry O μ →
      ∀ z ∈ U, ‖iteratedFDeriv ℝ n w.uncurry z‖ ≤ C * ∫ y in O, ‖w.uncurry y‖ ∂μ := by
  obtain ⟨C,p,h⟩ := Localizer.interior_jet o (T:=temporal) (X:=spatial Y)
    (fun _ j => rank fun z l => b _ (j l)) μ (correction Y) k i n
  exact ⟨C,p,fun w c m => h _ m c.continuous (fun _ j => caloric_test μ o c j)⟩

end
end LiYau.VectorForm.Parabolic
