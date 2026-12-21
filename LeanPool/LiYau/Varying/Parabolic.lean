/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Haar
public import LeanPool.LiYau.Parabolic.LocalMass

/-! # Interior estimates uniform over smooth families of Hörmander heat operators -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, E) E} {A : Set P} {O U : Set (ℝ × E)}
local notation "D" => ℝ × E

theorem correction_smooth (c : ∀ i, ContDiff ℝ ∞ (fun z : P × E => ((Y z.1 i).val z.2 : E)))
    (i : ι) : ContDiff ℝ ∞ (fun z : P × E => euclideanCorrection (Y z.1) i z.2) := by
  let B := Module.finBasis ℝ E
  let F (j : Fin (Module.finrank ℝ E)) (p : P) :=
    VectorForm.coeff (coordinateWord (Y p) (.leaf i)) j
  have g (j) : ContDiff ℝ ∞ (F j).uncurry :=
    (B.coord j).toContinuousLinearMap.contDiff.comp (c i)
  exact (ContDiff.sum (s:=Finset.univ) fun j _ =>
    (partial_space (f:=F j) (g j)).clm_apply (contDiff_const (c:=B j))).neg

variable [Fintype ι] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure]

theorem parabolic (o : IsOpen O) (u : IsCompact U) (v : U ⊆ O)
    (k : IsCompact A) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × E => ((Y z.1 i).val z.2 : E)))
    (b : ∀ p ∈ A, ∀ z ∈ O, BracketRank (Y p) z.2) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ A, ∀ w, Caloric (Y p) (euclideanCorrection (Y p)) w O →
      IntegrableOn w.uncurry O μ →
      ∀ z ∈ U, ‖iteratedFDeriv ℝ n w.uncurry z‖ ≤ C * ∫ y in O, ‖w.uncurry y‖ ∂μ := by
  have x (i : ι) : ContDiff ℝ ∞ (fun z : P × (ℝ × E) => (spatial (Y z.1) i).val z.2) :=
    contDiff_const.prodMk ((c i).comp (f:=fun z : P × (ℝ × E) => (z.1,z.2.2)) (by fun_prop))
  have a (i : ι) : ContDiff ℝ ∞ (fun z : P × (ℝ × E) => (correction (Y z.1) i).val z.2) :=
    (correction_smooth c i).comp (f:=fun z : P × (ℝ × E) => (z.1,z.2.2)) (by fun_prop)
  obtain ⟨C,j,h⟩ := compact_estimate μ (T:=fun _ => Parabolic.temporal) (X:=fun p => spatial (Y p))
    (q:=fun p => correction (Y p)) o u v k contDiff_const x a
    (fun p l _ m => rank fun z i => b p l z (m i)) n
  refine ⟨C+1,by positivity,fun p l w r i z hz => ?_⟩
  have s := h p l _ i r.continuous (fun _ m => caloric_test μ o r m) z hz
  simp only [Real.norm_eq_abs]
  exact s.trans (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => abs_nonneg _))

end
end LiYau.Varying
