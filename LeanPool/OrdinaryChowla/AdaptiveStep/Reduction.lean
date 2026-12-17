/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.AdaptiveStep.Assembly
public import LeanPool.OrdinaryChowla.AdaptiveStep.Inputs
public import LeanPool.OrdinaryChowla.StepDrop.Progression

/-! # Quantitative reduction to one refiltered nilsequence

The factorization theorem is used with one variable and one observable.
The top subspace of the resulting rational model acts trivially on the
observable, because it lies in the kernel of the vertical frequency. -/

@[expose] public noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem invariance (T : D.Niltest wt)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (η : L →ₗ[ℚ] ℚ)
    (hvert : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup (s + 1) →
      ∀ x, T.observable (z • x) =
        CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
          T.observable x)
    (hη : ∀ x ∈ piece D.filtration W (s + 1), realifyFunctional η x = 0) :
    ∀ z : D.RealGroup, z.coord ∈ piece D.filtration W (s + 1) →
      ∀ x : D.Space, T.observable (z • x) = T.observable x := by
  intro z hz x
  have hm : z ∈ D.filtration.realification.subgroup (s + 1) :=
    Submodule.baseChange_mono ℝ (D.filtration.gradedRefiltrationLayer_le W (s + 1)) hz
  rw [hvert z hm x, hη z.coord hz, AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

theorem refilter_of_inputs (hfactor : Factorization.{u} (s + 1)) (hmodel : Models.{u}) :
    ∃ C : ℕ, 2 ≤ C ∧ Refiltration.{u} s C := by
  obtain ⟨a, ha, hfactor⟩ := hfactor
  obtain ⟨b, hb, hmodel⟩ := hmodel
  obtain ⟨C, hC, hbound⟩ := compose a b
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D w hw T η n p H hp hT hη hvert hH hn hbias
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have hH' : 0 < H := (Real.exp_pos _).trans_le hH
  have hn' : 0 < n := by
    exact_mod_cast (mul_pos (Real.exp_pos _) hH').trans_le hn
  let q := (p + a) ^ a
  have hpq : p ≤ q := growth ha hp'
  have hq := hp'.trans hpq
  have hc := hbound p hp'
  have hqC : q ≤ (p + C) ^ C := (growth hb hq).trans hc
  have hside : Real.exp q ≤ H := (Real.exp_le_exp.mpr hqC).trans hH
  have hone : (Fintype.card Unit : ℝ) ≤ p := by simpa using hp
  obtain ⟨W, v, m, κ, X, Y, Z, hv, _, hheight, hzero, hm, hm', hκ, he, hX, hZ, hY₀, _, hY, _⟩ :=
    hfactor D w hw T (fun _ : Unit => T) (fun _ => rfl) (fun _ => η)
      p hp' hT.1 hone hone (fun _ => hT) (fun _ => hη) (fun _ => hvert)
      (fun _ => 0) (fun _ _ => n) (fun _ _ => hn') (fun _ => hbias)
      (fun _ => H) (fun _ => hside) (fun _ _ => hn)
  have hd : (Fintype.card (Fin d) : ℝ) ≤ q := by
    simpa only [Fintype.card_fin] using hT.1.1.trans hpq
  obtain ⟨E, hE, _, hcost, hemb⟩ := hmodel D w hw W v hv hq (hT.1.mono D hpq) hd hheight
  have houter : Outer D H q X Z := ⟨hX, m, hm, hm', hZ⟩
  exact assemble D T W E hE (hcost.mono E hc) (fun i j => (hemb i j).trans hc)
    (invariance D T W η hvert (hzero ())) X Y Z κ hκ (houter.mono D hH' hqC)
    hY₀ hY he

end Chowla.AdaptiveStep
