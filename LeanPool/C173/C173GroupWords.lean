/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173CubicExtractor
public import LeanPool.C173.C173GeneralWords
public import LeanPool.C173.C173GroupMultipliers
public import LeanPool.C173.C173StrengthRecovery
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring

/-! Finite common words for C173's quartic-strength fibers. -/

@[expose] public section

open MvPolynomial C173CollectiveCommutator C173OperatorWords

namespace C173.GroupWords

noncomputable section

variable {ι : Type*} [Fintype ι]

open ScalarExtractor (force rowSum)
open GroupMultipliers (groupPower weightedPower)

/-- The generator letter in an observable polynomial. -/
def generatorLetter : ObservablePolynomial :=
  MonoidAlgebra.of ℝ (FreeMonoid Bool) (FreeMonoid.of false)

/-- The readout multiplier letter in an observable polynomial. -/
def readoutLetter : ObservablePolynomial :=
  MonoidAlgebra.of ℝ (FreeMonoid Bool) (FreeMonoid.of true)

/-- Commutator in the free algebra on the two observable letters. -/
def wordComm (p q : ObservablePolynomial) : ObservablePolynomial := p * q - q * p

/-- Evaluating a common word at the actual untransformed generator and readout. -/
def physicalEval (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) :
    ObservablePolynomial →ₐ[ℝ] Op ι :=
  evalObservablePolynomial (physicalOp T (force K g h)) (mulOp readout)

variable (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ)

@[simp] theorem eval_generatorLetter :
    physicalEval T K g h generatorLetter = physicalOp T (force K g h) := by
  rw [physicalEval, generatorLetter, evalObservablePolynomial_letter]
  simp

@[simp] theorem eval_readoutLetter :
    physicalEval T K g h readoutLetter = mulOp readout := by
  rw [physicalEval, readoutLetter, evalObservablePolynomial_letter]
  simp

/-- Evaluation preserves commutators with their manuscript order. -/
theorem eval_wordComm (p q : ObservablePolynomial) :
    physicalEval T K g h (wordComm p q) =
      comm (physicalEval T K g h p) (physicalEval T K g h q) := by
  unfold wordComm C173CollectiveCommutator.comm
  rw [map_sub, map_mul, map_mul]
  rfl

/-- The scalar term in Eq. (10), independent of the field. -/
def shift : ℝ := 2 * T ^ 3 / 15 * ∑ i, g i * rowSum K i

/-- The positive squared coefficients in Eq. (10), for positive temperature and strengths. -/
def strengths (T : ℝ) (g : ι → ℝ) (i : ι) : ℝ := T ^ 3 * g i ^ 2

/-- The calibrated word `E` in Eq. (10), independent of all unknown model parameters. -/
def extractorWord : ObservablePolynomial :=
  let A := wordComm generatorLetter readoutLetter
  (-(1 : ℝ) / 1440) • wordComm A (wordComm A (wordComm A (wordComm generatorLetter A)))

/-- Exact Eq. (10) evaluation of the shared word `E`. -/
theorem eval_extractorWord (hK : ∀ i j, K i j = K j i) :
    physicalEval T K g h extractorWord =
      mulOp (weightedQuadratic (strengths T g) + C (shift T K g)) := by
  simpa only [extractorWord, map_smul, eval_wordComm, eval_generatorLetter, eval_readoutLetter,
    strengths, shift, weightedQuadratic] using PhysicalExtractor.physical_E T K g h hK

variable {T K g h}

/-- A single word realizes a multiplier in every symmetric model with the
specified common temperature, strength vector and shift from Eq. (10). -/
def Realizes (T : ℝ) (g : ι → ℝ) (c : ℝ) (w : ObservablePolynomial) (p : Poly ι) : Prop :=
  ∀ (K : ι → ι → ℝ) (h : ι → ℝ), (∀ i j, K i j = K j i) → shift T K g = c →
    physicalEval T K g h w = mulOp p

omit [Fintype ι] in
private def linearMul : Poly ι →ₗ[ℝ] Op ι where
  toFun := mulOp
  map_add' f g := by
    apply LinearMap.ext
    intro p
    exact add_mul f g p
  map_smul' r f := by
    apply LinearMap.ext
    intro p
    change (r • f) * p = r • (f * p)
    rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]

omit [Fintype ι] in
private theorem linearMul_apply (p : Poly ι) : linearMul p = mulOp p := rfl

private def quadraticWord (T c : ℝ) : ℕ → ObservablePolynomial
  | 0 => extractorWord - algebraMap ℝ ObservablePolynomial c
  | k + 1 => (-8 * T)⁻¹ • wordComm (wordComm generatorLetter extractorWord) (quadraticWord T c k)

private theorem eval_quadraticWord (T : ℝ) (hT : T ≠ 0) (g : ι → ℝ) (c : ℝ) (k : ℕ) :
    Realizes T g c (quadraticWord T c k)
      (weightedQuadratic (fun i ↦ strengths T g i ^ (k + 1))) := by
  intro K h hK hc
  induction k with
  | zero =>
    rw [quadraticWord, map_sub, eval_extractorWord T K g h hK, hc, AlgHom.commutes]
    apply LinearMap.ext
    intro p
    change (weightedQuadratic (strengths T g) + C c) * p - c • p =
      weightedQuadratic (fun i ↦ strengths T g i ^ (0 + 1)) * p
    simp only [Nat.zero_add, pow_one, add_mul, C_mul', add_sub_cancel_right]
  | succ k ih =>
    simp only [quadraticWord, map_smul, eval_wordComm, eval_generatorLetter,
      eval_extractorWord T K g h hK, ih]
    exact GroupMultipliers.physical_A2_update T hT (force K g h)
      (shift T K g) (strengths T g) (k + 1)

private theorem realizes_sum {α : Type*} {c : ℝ} (s : Finset α)
    (w : α → ObservablePolynomial) (p : α → Poly ι)
    (hs : ∀ a ∈ s, Realizes T g c (w a) (p a)) :
    Realizes T g c (∑ a ∈ s, w a) (∑ a ∈ s, p a) := by
  intro K h hK hc
  rw [map_sum, ← linearMul_apply, map_sum]
  exact Finset.sum_congr rfl fun a ha ↦ hs a ha K h hK hc

private theorem realizes_smul {c r : ℝ} {w : ObservablePolynomial} {p : Poly ι}
    (hp : Realizes T g c w p) : Realizes T g c (r • w) (r • p) := by
  intro K h hK hc
  rw [map_smul, hp K h hK hc, ← linearMul_apply (r • p), map_smul]
  rfl

/-- The actual set of sites at strength `u`; duplicate strengths share one fiber. -/
def strengthFiber (g : ι → ℝ) (u : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i ↦ g i = u)

private theorem mem_strengthFiber (u : ℝ) (i : ι) : i ∈ strengthFiber g u ↔ g i = u := by
  classical
  simp [strengthFiber]

omit [Fintype ι] in
private theorem quad_indicator (T : ℝ) (hT : 0 < T) (g : ι → ℝ) (hg : ∀ i, 0 < g i)
    (u : ℝ) (hu : 0 < u) (i : ι) :
    strengths T g i = T ^ 3 * u ^ 2 ↔ g i = u := by
  constructor
  · intro hi
    exact (sq_eq_sq₀ (hg i).le hu.le).mp (mul_left_cancel₀ (pow_pos hT 3).ne' hi)
  · intro hi
    simp only [strengths, hi]

/-- One common word gives the quadratic power sum on a specified nonempty strength fiber. -/
theorem exists_groupQuadratic_word (T : ℝ) (hT : 0 < T) (g : ι → ℝ) (hg : ∀ i, 0 < g i)
    (c u : ℝ) (hu : u ∈ Finset.univ.image g) :
    ∃ w, Realizes T g c w (groupPower (strengthFiber g u) 2) := by
  classical
  let a := strengths T g
  let s := Finset.univ.image a
  have hu' : T ^ 3 * u ^ 2 ∈ s := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp only [a, strengths, hi]⟩
  have hup : 0 < u := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hg i
  obtain ⟨coeff, hcoeff⟩ :=
    exists_groupPowerCoefficients s hu' (mul_ne_zero (pow_ne_zero 3 hT.ne') (pow_ne_zero 2 hup.ne'))
  have heq :
      groupPower (strengthFiber g u) 2 =
        ∑ k ∈ Finset.range s.card, coeff k • weightedQuadratic (fun i ↦ a i ^ (k + 1)) := by
    apply MvPolynomial.funext
    intro x
    simp only [groupPower, strengthFiber, Finset.sum_filter, map_sum, apply_ite, map_zero,
      eval_X, map_pow,
      Algebra.smul_def, MvPolynomial.algebraMap_eq, weightedQuadratic, map_mul, eval_C]
    simp_rw [← quad_indicator T hT g hg u hup]
    exact sum_group_eq_power_combination a (fun i ↦ x i ^ 2) s
      (fun i ↦ Finset.mem_image_of_mem a (Finset.mem_univ i)) hcoeff
  rw [heq]
  refine ⟨_, realizes_sum _ (fun k ↦ coeff k • quadraticWord T c k) _ ?_⟩
  intro k _
  exact realizes_smul (eval_quadraticWord T hT.ne' g c k)

/-- Summing the disjoint quadratic words gives the unweighted radial quadratic. -/
theorem exists_radialQuadratic_word (T : ℝ) (hT : 0 < T) (g : ι → ℝ) (hg : ∀ i, 0 < g i)
    (c : ℝ) :
    ∃ w, Realizes T g c w (weightedQuadratic fun _ ↦ 1) := by
  classical
  let s := Finset.univ.image g
  choose ws hws using fun u : s ↦ exists_groupQuadratic_word T hT g hg c u u.property
  let w : ℝ → ObservablePolynomial := fun u ↦ if hu : u ∈ s then ws ⟨u, hu⟩ else 0
  have hr : (∑ u ∈ s, groupPower (strengthFiber g u) 2) = weightedQuadratic (fun _ ↦ 1) := by
    simp only [groupPower, strengthFiber, Finset.sum_filter, weightedQuadratic, C_1, one_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (g i)]
    · simp
    · intro u _ hi
      simp only [ite_eq_right hi.symm]
    · intro h
      exact (h (Finset.mem_image_of_mem g (Finset.mem_univ i))).elim
  refine ⟨∑ u ∈ s, w u, hr ▸ realizes_sum s w _ ?_⟩
  intro u hu
  simpa only [w, dite_eq_left hu] using hws ⟨u, hu⟩

private def quadraticDerivativeWord (T : ℝ) : ObservablePolynomial :=
  let A := wordComm generatorLetter readoutLetter
  (4 * T ^ 2)⁻¹ • wordComm A (wordComm A (wordComm generatorLetter A))

private theorem eval_quadraticDerivativeWord (T : ℝ) (hT : T ≠ 0)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hK : ∀ i j, K i j = K j i) :
    physicalEval T K g h (quadraticDerivativeWord T) =
      mulOp (ScalarExtractor.collective
        (ScalarExtractor.collective (ScalarExtractor.b T K g h))) := by
  simpa only [quadraticDerivativeWord, map_smul, eval_wordComm, eval_generatorLetter,
    eval_readoutLetter] using CubicExtractor.physical_F T hT K g h hK

/-- The cubic extractor (A3) is one common word once the radial quadratic is available. -/
theorem exists_cubic_word (T : ℝ) (hT : 0 < T) (g : ι → ℝ) (hg : ∀ i, 0 < g i) (c : ℝ) :
    ∃ w, Realizes T g c w (weightedPower 3 (fun i ↦ g i ^ 2)) := by
  obtain ⟨q, hq⟩ := exists_radialQuadratic_word T hT g hg c
  let J := wordComm generatorLetter q
  let F := quadraticDerivativeWord T
  refine ⟨(5760 * T ^ 2)⁻¹ • wordComm J (wordComm J F + (4 * T) • F), ?_⟩
  intro K h hK hc
  simp only [J, F, map_smul, map_add, eval_wordComm, eval_generatorLetter, hq K h hK hc,
    eval_quadraticDerivativeWord T hT.ne' K g h hK]
  have hw := CubicExtractor.physical_W3 T hT.ne' K g h hK
  dsimp only at hw
  rw [CubicExtractor.physical_F T hT.ne' K g h hK] at hw
  exact hw

/-- Each power sum of one known strength fiber admits a single word that works
across all symmetric models sharing the calibrated data. -/
theorem exists_fiberPower_word (T : ℝ) (hT : 0 < T) (g : ι → ℝ) (hg : ∀ i, 0 < g i)
    (c u : ℝ) (hu : u ∈ Finset.univ.image g) (n : ℕ) :
    ∃ w, Realizes T g c w (groupPower (strengthFiber g u) n) := by
  let S := strengthFiber g u
  change ∃ w, Realizes T g c w (groupPower S n)
  obtain ⟨q, hq⟩ := exists_groupQuadratic_word T hT g hg c u hu
  have hup : 0 < u := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hg i
  obtain ⟨w, hw⟩ := exists_cubic_word T hT g hg c
  let w3 := (-12 * T * u ^ 2)⁻¹ • wordComm (wordComm generatorLetter q) w
  have hw3 : Realizes T g c w3 (groupPower S 3) := by
    intro K h hK hc
    simp only [w3, map_smul, eval_wordComm, eval_generatorLetter, hq K h hK hc, hw K h hK hc]
    exact GroupMultipliers.physical_A4_cubic T hT.ne' (force K g h) S g u hup.ne'
      (fun i hi ↦ (mem_strengthFiber (g := g) u i).mp hi)
  have hhigh (k : ℕ) : ∃ w, Realizes T g c w (groupPower S (k + 3)) := by
    induction k with
    | zero => exact ⟨w3, hw3⟩
    | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨(-6 * T * ((k + 3 : ℕ) : ℝ))⁻¹ • wordComm (wordComm generatorLetter w3) z, ?_⟩
      intro K h hK hc
      simp only [map_smul, eval_wordComm, eval_generatorLetter, hw3 K h hK hc, hz K h hK hc]
      have hp := GroupMultipliers.physical_A4_higher T hT.ne' (force K g h) S (k + 3) (by omega)
      exact hp
  match n with
  | 0 =>
    refine ⟨algebraMap ℝ ObservablePolynomial (S.card : ℝ), ?_⟩
    intro K h hK hc
    rw [AlgHom.commutes]
    apply LinearMap.ext
    intro p
    change (S.card : ℝ) • p = groupPower S 0 * p
    simp only [groupPower, pow_zero, Finset.sum_const, mul_one, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, map_natCast]
    rfl
  | 1 =>
    refine ⟨(-4 * T)⁻¹ • wordComm (wordComm generatorLetter readoutLetter) q, ?_⟩
    intro K h hK hc
    simpa only [map_smul, eval_wordComm, eval_generatorLetter, eval_readoutLetter, hq K h hK hc]
      using GroupMultipliers.physical_A4_linear T hT.ne' (force K g h) S
  | 2 => exact ⟨q, hq⟩
  | k + 3 => exact hhigh k

end

end C173.GroupWords
