/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173GibbsJointCertificate
public import LeanPool.C173.C173GroupWords
public import LeanPool.C173.C173OrbitFiberTransport
public import LeanPool.C173.C173PhysicalProjectors
public import LeanPool.C173.C173SharedCalibration
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Tower

/-! The same observable word supplies Eq. (17) in both aligned C173 models. -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory MvPolynomial C173CollectiveCommutator C173OperatorWords
open C173FiberInvariants C173EulerProjectors C173PhysicalProjectors

namespace C173.JointWords

open GroupWords (shift physicalEval wordComm generatorLetter Realizes)
open SharedCalibration (gibbsWordExpectation)
open OrbitFiberTransport (Labels Fiber assembly orbitPolynomial probes)

variable {ι : Type*}

private def multiplierAlg : Poly ι →ₐ[ℝ] Op ι := Algebra.lsmul ℝ ℝ (Poly ι)

private theorem multiplierAlg_eq_mulOp (p : Poly ι) : multiplierAlg p = mulOp p := by
  apply LinearMap.ext
  intro x
  rfl

/-- A polynomial pair is in this algebra if one shared word realizes its two multipliers. -/
private def pairedMultipliers (e e' : ObservablePolynomial →ₐ[ℝ] Op ι) :
    Subalgebra ℝ (Poly ι × Poly ι) where
  carrier := {p | ∃ w, e w = multiplierAlg p.1 ∧ e' w = multiplierAlg p.2}
  zero_mem' := ⟨0, by change e 0 = multiplierAlg 0; rw [map_zero, map_zero],
    by change e' 0 = multiplierAlg 0; rw [map_zero, map_zero]⟩
  one_mem' := ⟨1, by change e 1 = multiplierAlg 1; rw [map_one, map_one],
    by change e' 1 = multiplierAlg 1; rw [map_one, map_one]⟩
  add_mem' := by
    rintro p q ⟨w, hw, hw'⟩ ⟨v, hv, hv'⟩
    refine ⟨w + v, ?_, ?_⟩
    · change e (w + v) = multiplierAlg (p.1 + q.1)
      rw [map_add, map_add, hw, hv]
    · change e' (w + v) = multiplierAlg (p.2 + q.2)
      rw [map_add, map_add, hw', hv']
  mul_mem' := by
    rintro p q ⟨w, hw, hw'⟩ ⟨v, hv, hv'⟩
    refine ⟨w * v, ?_, ?_⟩
    · change e (w * v) = multiplierAlg (p.1 * q.1)
      rw [map_mul, map_mul, hw, hv]
    · change e' (w * v) = multiplierAlg (p.2 * q.2)
      rw [map_mul, map_mul, hw', hv']
  algebraMap_mem' r := by
    refine ⟨algebraMap ℝ ObservablePolynomial r, ?_, ?_⟩
    · change e (algebraMap ℝ ObservablePolynomial r) =
        multiplierAlg (algebraMap ℝ (Poly ι) r)
      rw [AlgHom.commutes, AlgHom.commutes]
    · change e' (algebraMap ℝ ObservablePolynomial r) =
        multiplierAlg (algebraMap ℝ (Poly ι) r)
      rw [AlgHom.commutes, AlgHom.commutes]

private theorem mem_pairedMultipliers (e e' : ObservablePolynomial →ₐ[ℝ] Op ι) (p q : Poly ι) :
    (p, q) ∈ pairedMultipliers e e' ↔ ∃ w, e w = mulOp p ∧ e' w = mulOp q := by
  change (∃ w, e w = multiplierAlg p ∧ e' w = multiplierAlg q) ↔ _
  simp only [multiplierAlg_eq_mulOp]

private def wordAdj (J : ObservablePolynomial) : Module.End ℝ ObservablePolynomial where
  toFun := wordComm J
  map_add' u v := by
    simp only [wordComm, mul_add, add_mul]
    abel
  map_smul' r w := by
    simp only [wordComm, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

variable [Fintype ι]

private theorem aeval_wordAdj (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ)
    (J w : ObservablePolynomial) (p : Polynomial ℝ) :
    physicalEval T K g h (Polynomial.aeval (wordAdj J) p w) =
      Polynomial.aeval (ad (physicalEval T K g h J)) p (physicalEval T K g h w) := by
  let e := physicalEval T K g h
  have hs : Function.Semiconj e (wordAdj J) (ad (e J)) := by
    intro z
    exact GroupWords.eval_wordComm T K g h J z
  change e (Polynomial.aeval (wordAdj J) p w) = Polynomial.aeval (ad (e J)) p (e w)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      pow_apply_eq_iterate, map_smul]
    rw [hs.iterate_right n w]

private def signatureWord (T : ℝ) (J : ObservablePolynomial) (d : ℤ) : ObservablePolynomial :=
  (2 * T) • Polynomial.aeval (wordAdj J) (projectorPolynomial T d) generatorLetter

private theorem eval_signatureWord (T c : ℝ) (g : ι → ℝ)
    (w : ObservablePolynomial) (hw : Realizes T g c w (weightedQuadratic fun _ => 1))
    (K : ι → ι → ℝ) (h : ι → ℝ) (hK : ∀ i j, K i j = K j i) (hc : shift T K g = c)
    (d : ℤ) :
    physicalEval T K g h (signatureWord T (wordComm generatorLetter w) d) =
      (2 * T) • physicalProjector T K g h d (physicalOp T (ScalarExtractor.force K g h)) := by
  have hJ : physicalEval T K g h (wordComm generatorLetter w) = physicalJ T K g h := by
    rw [GroupWords.eval_wordComm, GroupWords.eval_generatorLetter, hw K h hK hc]
    rfl
  rw [signatureWord, map_smul, aeval_wordAdj, hJ, GroupWords.eval_generatorLetter]
  rfl

private def diagonalCoefficients (g : ι → ℝ) :
    MvPolynomial (Σ b : Labels g, Fiber g b) ℝ →ₐ[ℝ] Poly ι × Poly ι :=
  (rename (assembly g)).prod (rename (assembly g))

private theorem substitute_pair (g h a b : ι → ℝ) (K A B : ι → ι → ℝ) :
    eval₂Hom (diagonalCoefficients g).toRingHom (fun j => (probes g a A j, probes g b B j))
        (orbitPolynomial g h K) =
      (jointCertificate g h a K A, jointCertificate g h b K B) := by
  apply Prod.ext
  · exact (map_eval₂Hom (diagonalCoefficients g).toRingHom
      (fun j => (probes g a A j, probes g b B j)) (RingHom.fst (Poly ι) (Poly ι))
      (orbitPolynomial g h K)).trans (OrbitFiberTransport.orbitPolynomial_substitute g h a K A)
  · exact (map_eval₂Hom (diagonalCoefficients g).toRingHom
      (fun j => (probes g a A j, probes g b B j)) (RingHom.snd (Poly ι) (Poly ι))
      (orbitPolynomial g h K)).trans (OrbitFiberTransport.orbitPolynomial_substitute g h b K B)

/-- One common word equals the fixed-source Eq. (17) certificate evaluated on
the source signatures and on the target signatures, respectively. -/
theorem exists_jointCertificate_word (T : ℝ) (hT : 0 < T) (g h h' : ι → ℝ)
    (K K' : ι → ι → ℝ) (hg : ∀ i, 0 < g i)
    (hK : ∀ i j, K i j = K j i) (hK' : ∀ i j, K' i j = K' j i)
    (c : ℝ) (hc : shift T K g = c) (hc' : shift T K' g = c) :
    ∃ w, physicalEval T K g h w = mulOp (jointCertificate g h h K K) ∧
      physicalEval T K' g h' w = mulOp (jointCertificate g h h' K K') := by
  classical
  let e := physicalEval T K g h
  let e' := physicalEval T K' g h'
  let S := pairedMultipliers e e'
  have hGen : fiberPowerAlgebra (Fiber g) ≤ S.comap (diagonalCoefficients g) := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨b, k⟩, rfl⟩
    let p := rename (assembly g) (fiberPower (ι := Fiber g) b k)
    change (p, p) ∈ S
    have hp : p = GroupMultipliers.groupPower (GroupWords.strengthFiber g b.val) k := by
      exact OrbitFiberTransport.rename_fiberPower_eq_filtered_sum g b k
    rw [hp]
    apply (mem_pairedMultipliers e e' _ _).2
    obtain ⟨w, hw⟩ := GroupWords.exists_fiberPower_word T hT g hg c b.val b.property k
    exact ⟨w, hw K h hK hc, hw K' h' hK' hc'⟩
  let q := orbitPolynomial g h K
  have hCoeffs (d : Fin 2 →₀ ℕ) : diagonalCoefficients g (q.coeff d) ∈ S := by
    change q.coeff d ∈ S.comap (diagonalCoefficients g)
    exact hGen (OrbitFiberTransport.orbitPolynomial_coeff_mem g h K d)
  obtain ⟨w, hw⟩ := GroupWords.exists_radialQuadratic_word T hT g hg c
  let J := wordComm generatorLetter w
  let v (k : Fin 2) := (probes g h K k, probes g h' K' k)
  have hv (k : Fin 2) : v k ∈ S := by
    change (probes g h K k, probes g h' K' k) ∈ pairedMultipliers e e'
    apply (mem_pairedMultipliers e e' _ _).2
    by_cases hk : k = 0
    · refine ⟨signatureWord T J 4, ?_, ?_⟩
      · change physicalEval T K g h (signatureWord T (wordComm generatorLetter w) 4) =
          mulOp (probes g h K k)
        rw [eval_signatureWord T c g w hw K h hK hc, probes, ite_eq_left hk]
        exact physical_project_quarticSignature T hT.ne' K g h hK
      · change physicalEval T K' g h' (signatureWord T (wordComm generatorLetter w) 4) =
          mulOp (probes g h' K' k)
        rw [eval_signatureWord T c g w hw K' h' hK' hc', probes, ite_eq_left hk]
        exact physical_project_quarticSignature T hT.ne' K' g h' hK'
    · refine ⟨signatureWord T J 3, ?_, ?_⟩
      · change physicalEval T K g h (signatureWord T (wordComm generatorLetter w) 3) =
          mulOp (probes g h K k)
        rw [eval_signatureWord T c g w hw K h hK hc, probes, ite_eq_right hk]
        exact physical_project_fieldSignature T hT.ne' K g h hK
      · change physicalEval T K' g h' (signatureWord T (wordComm generatorLetter w) 3) =
          mulOp (probes g h' K' k)
        rw [eval_signatureWord T c g w hw K' h' hK' hc', probes, ite_eq_right hk]
        exact physical_project_fieldSignature T hT.ne' K' g h' hK'
  have hsub : eval₂Hom (diagonalCoefficients g).toRingHom v q ∈ S :=
    MvPolynomial.eval₂_mem (fun d _ => hCoeffs d) hv
  change eval₂Hom (diagonalCoefficients g).toRingHom
    (fun j => (probes g h K j, probes g h' K' j)) (orbitPolynomial g h K) ∈ S at hsub
  rw [substitute_pair g h h h' K K K'] at hsub
  exact (mem_pairedMultipliers e e' _ _).mp hsub

private theorem gibbsWordExpectation_square {n : ℕ} (g h : Fin n → ℝ)
    (K : Fin n → Fin n → ℝ) (T : ℝ) (w : ObservablePolynomial) (p : Poly (Fin n))
    (hw : physicalEval T K g h w = mulOp p) :
    gibbsWordExpectation g h K T (w ^ 2) =
      ∫ x, (eval x p) ^ 2 ∂gibbsMeasure g h K T := by
  have hp : (mulOp p ^ 2) 1 = p ^ 2 := by
    rw [pow_two, pow_two, mul_apply_eq_comp]
    change p * (p * 1) = p * p
    rw [mul_one]
  change (∫ x, eval x (physicalEval T K g h (w ^ 2) 1) ∂gibbsMeasure g h K T) = _
  rw [map_pow, hw, hp]
  simp only [map_pow]

/-- The identical word evaluated in the source and target gives zero target
squared-certificate expectation and one common strength-preserving relabeling. -/
theorem jointPermutation_of_sharedWordExpectations {n : ℕ}
    (g h h' : Fin n → ℝ) (K K' : Fin n → Fin n → ℝ) (hg : ∀ i, 0 < g i)
    {T : ℝ} (hT : 0 < T) (hK : ∀ i j, K i j = K j i) (hK' : ∀ i j, K' i j = K' j i)
    (hshift : C173.SmallBall.extractedShift g K T = C173.SmallBall.extractedShift g K' T)
    (hWords : ∀ w, gibbsWordExpectation g h K T w = gibbsWordExpectation g h' K' T w) :
    (∫ x, (eval x (jointCertificate g h h' K K')) ^ 2 ∂gibbsMeasure g h' K' T) = 0 ∧
      ∃ σ : Equiv.Perm (Fin n), (∀ i, g (σ i) = g i) ∧
        (∀ i j, K' i j = K (σ i) (σ j)) ∧ (∀ i, h' i = h (σ i)) := by
  obtain ⟨w, hw, hw'⟩ := exists_jointCertificate_word T hT g h h' K K' hg hK hK'
    (shift T K g) rfl hshift.symm
  have heq := hWords (w ^ 2)
  rw [gibbsWordExpectation_square g h K T w _ hw,
    gibbsWordExpectation_square g h' K' T w _ hw'] at heq
  have hself : jointCertificate g h h K K = 0 :=
    (jointCertificate_eq_zero_iff g h h K K (fun i => (hg i).ne')).mpr
      ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have hzero : (∫ x, (eval x (jointCertificate g h h' K K')) ^ 2 ∂gibbsMeasure g h' K' T) = 0 := by
    rw [hself] at heq
    simpa using heq.symm
  refine ⟨hzero, ?_⟩
  let := isOpenPosMeasure_gibbsMeasure g h' K' hg hT
  have hint := integrable_gibbsPolynomial g h' K' hg hT (jointCertificate g h h' K K' ^ 2)
  have hint' :
      Integrable (fun x => (eval x (jointCertificate g h h' K K')) ^ 2)
        (gibbsMeasure g h' K' T) := by
    simpa only [map_pow] using hint
  exact (jointCertificate_integral_zero_iff g h h' K K' (fun i => (hg i).ne')
    (gibbsMeasure g h' K' T) hint').mp hzero

end C173.JointWords
