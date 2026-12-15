/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174FockKernel
public import LeanPool.FiniteRingFermionSupport.C174FourierBath
public import LeanPool.FiniteRingFermionSupport.C174FourierSupport

/-! Site support and modal derivatives in the same finite-ring Fock representation. -/

open scoped BigOperators Matrix

@[expose] public section

noncomputable section

namespace C174Fock

open C174CARSupport C174Fourier

variable {N : ℕ} [NeZero N]

/-- The physical site annihilator in the Fock basis of momentum occupations. -/
def siteLadder (x : Fin N) : Op N := siteAnn ann x

/-- Shorter cyclic intervals embed into the permitted length at the same anchor. -/
theorem cyclicLocalAlgebra_mono {q r : ℕ} (hqr : q ≤ r) (j : Fin N) :
    localAlgebra siteLadder (Set.range (siteAt j : Fin q → Fin N)) ≤
      localAlgebra siteLadder (Set.range (siteAt j : Fin r → Fin N)) := by
  apply StarAlgebra.adjoin_mono
  rintro g ⟨x, ⟨s, rfl⟩, rfl⟩
  exact ⟨siteAt j s, ⟨s.castLE hqr, rfl⟩, rfl⟩

theorem linearLoss_mem_cyclicSupport {r : ℕ} (j : Fin N) (w : Fin r → ℂ) :
    (∑ s, w s • siteLadder (siteAt j s)) ∈
      localAlgebra siteLadder (Set.range (siteAt j : Fin r → Fin N)) :=
  sum_mem fun s _ => SMulMemClass.smul_mem (w s) (ann_mem_localAlgebra siteLadder ⟨s, rfl⟩)

theorem linearGain_mem_cyclicSupport {r : ℕ} (j : Fin N) (w : Fin r → ℂ) :
    (∑ s, w s • star (siteLadder (siteAt j s))) ∈
      localAlgebra siteLadder (Set.range (siteAt j : Fin r → Fin N)) :=
  sum_mem fun s _ => SMulMemClass.smul_mem (w s) (cre_mem_localAlgebra siteLadder ⟨s, rfl⟩)

theorem parityConj_siteLadder (x : Fin N) :
    parityConj (parity N) (siteLadder x) = -(siteLadder x) := by
  simp only [siteLadder, siteAnn, parityConj_sum, parityConj_smul, ann, parityConj_ladder,
    smul_neg, Finset.sum_neg_distrib]

theorem siteLadder_offsiteCAR (x y : Fin N) (hxy : x ≠ y) :
    siteLadder x * siteLadder y + siteLadder y * siteLadder x = 0 ∧
    star (siteLadder x) * siteLadder y + siteLadder y * star (siteLadder x) = 0 := by
  refine ⟨siteAnn_anticommute ann car_ann_ann x y, ?_⟩
  have hCAR (m n : Fin N) : ann m * (ann n)ᴴ + (ann n)ᴴ * ann m =
      if m = n then 1 else 0 := by
    simpa only [ann_conjTranspose] using car_ann_cre m n
  change star (siteAnn ann x) * siteAnn ann y + siteAnn ann y * star (siteAnn ann x) = 0
  rw [add_comm]
  simpa only [Matrix.star_eq_conjTranspose, ite_eq_right hxy.symm] using
    siteAnn_mixed_anticommute ann hCAR y x

/-- All graded derivatives of a local jump vanish outside its stated CAR support. -/
theorem siteDerivatives_zero_outside
    {S : Set (Fin N)} {x : Fin N} (hx : x ∉ S) {V : Op N}
    (hV : V ∈ localAlgebra siteLadder S) :
    gradedDerivative false (siteLadder x) (evenPart (parity N) V) = 0 ∧
    gradedDerivative false (star (siteLadder x)) (evenPart (parity N) V) = 0 ∧
    gradedDerivative true (siteLadder x) (oddPart (parity N) V) = 0 ∧
    gradedDerivative true (star (siteLadder x)) (oddPart (parity N) V) = 0 :=
  outsideFockDerivatives_zero hx parityConj_siteLadder siteLadder_offsiteCAR hV

private theorem ann_eq_siteSum (m : Fin N) :
    ann m = ∑ x, star (kernel x m) • siteLadder x :=
  (annMode_siteAnn ann m).symm

private theorem cre_eq_siteSum (m : Fin N) :
    cre m = ∑ x, kernel x m • star (siteLadder x) := by
  have h := congrArg Matrix.conjTranspose (ann_eq_siteSum m)
  simpa only [ann_conjTranspose, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    star_star, Matrix.star_eq_conjTranspose] using h

theorem modalAnnDerivative_eq_siteSum (odd : Bool) (m : Fin N) (V : Op N) :
    gradedDerivative odd (ann m) V =
      ∑ x, star (kernel x m) • gradedDerivative odd (siteLadder x) V := by
  rw [ann_eq_siteSum m, gradedDerivative_sum_generator]
  simp only [gradedDerivative_smul_generator]

theorem modalCreDerivative_eq_siteSum (odd : Bool) (m : Fin N) (V : Op N) :
    gradedDerivative odd (cre m) V =
      ∑ x, kernel x m • gradedDerivative odd (star (siteLadder x)) V := by
  rw [cre_eq_siteSum m, gradedDerivative_sum_generator]
  simp only [gradedDerivative_smul_generator]

/-- The annihilation derivative is the negative-phase filter of the unwrapped support,
times the common anchor phase and Fourier normalization. -/
theorem modalAnnDerivative_eq_cyclicSum {r : ℕ} (hr : r ≤ N)
    (odd : Bool) (m j : Fin N) (V : Op N)
    (hzero : ∀ x ∉ Set.range (siteAt j : Fin r → Fin N),
      gradedDerivative odd (siteLadder x) V = 0) :
    gradedDerivative odd (ann m) V = (scale N * negPhase m j) •
      ∑ s : Fin r, star (node m ^ s.val) • gradedDerivative odd (siteLadder (siteAt j s)) V := by
  rw [modalAnnDerivative_eq_siteSum]
  have hkernel (x : Fin N) : star (kernel x m) = scale N * negPhase m x := by
    simp only [kernel, star_mul, star_scale, negPhase]
    exact mul_comm _ _
  have hs := supported_negPhase_sum hr j m (fun x => gradedDerivative odd (siteLadder x) V)
    (fun x hx => hzero x (fun ⟨s, hs⟩ => hx s hs))
  simp only [hkernel, mul_smul, ← Finset.smul_sum]
  rw [hs]

/-- The creation derivative has the conjugated Fourier phase on the same unwrapped support. -/
theorem modalCreDerivative_eq_cyclicSum {r : ℕ} (hr : r ≤ N)
    (odd : Bool) (m j : Fin N) (V : Op N)
    (hzero : ∀ x ∉ Set.range (siteAt j : Fin r → Fin N),
      gradedDerivative odd (star (siteLadder x)) V = 0) :
    gradedDerivative odd (cre m) V = (scale N * posPhase m j) •
      ∑ s : Fin r, node m ^ s.val • gradedDerivative odd (star (siteLadder (siteAt j s))) V := by
  rw [modalCreDerivative_eq_siteSum]
  have hs :=
    supported_posPhase_sum hr j m (fun x => gradedDerivative odd (star (siteLadder x)) V)
      (fun x hx => hzero x (fun ⟨s, hs⟩ => hx s hs))
  simp only [kernel, mul_smul, ← Finset.smul_sum]
  rw [hs]

/-- Vanishing of both parity-resolved site derivatives on every site implies a scalar jump. -/
theorem scalar_of_zero_siteDerivatives (V : Op N)
    (hEvenAnn : ∀ x, gradedDerivative false (siteLadder x) (evenPart (parity N) V) = 0)
    (hEvenCre : ∀ x, gradedDerivative false (star (siteLadder x)) (evenPart (parity N) V) = 0)
    (hOddAnn : ∀ x, gradedDerivative true (siteLadder x) (oddPart (parity N) V) = 0)
    (hOddCre : ∀ x, gradedDerivative true (star (siteLadder x)) (oddPart (parity N) V) = 0) :
    ∃ z : ℂ, V = z • (1 : Op N) := by
  apply scalar_of_zero_gradedDerivatives V
  · intro m
    simp only [modalAnnDerivative_eq_siteSum, hEvenAnn, smul_zero, Finset.sum_const_zero]
  · intro m
    simp only [modalCreDerivative_eq_siteSum, hEvenCre, smul_zero, Finset.sum_const_zero]
  · intro m
    simp only [modalAnnDerivative_eq_siteSum, hOddAnn, smul_zero, Finset.sum_const_zero]
  · intro m
    simp only [modalCreDerivative_eq_siteSum, hOddCre, smul_zero, Finset.sum_const_zero]

end C174Fock
