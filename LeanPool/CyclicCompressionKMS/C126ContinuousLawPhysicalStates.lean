/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ContinuousExpectationBridge
public import LeanPool.CyclicCompressionKMS.C126TypedCyclicPhysicalRealization
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Genuine continuous-law density states for the accepted actual cyclic protocol.
The integral is used only on integrable entries. No positivity of the arbitrary
algebraic extension outside that domain is assumed. -/

@[expose] public section

noncomputable section
namespace C126ContinuousLawPhysicalStates
open MeasureTheory C126TypedCyclicDraft C126ContinuousExpectationBridge
open C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {Q : Type} [MeasurableSpace Q] (mu : Measure Q)

/-- Finite quadratic forms commute with the genuine entrywise integral. -/
theorem entrywiseIntegral_quadratic {A : Type} [Fintype A]
    (X : Q → Mat A) (hX : ∀ a b, Integrable (fun q => X q a b) mu)
    (x : A → ℂ) :
    star x ⬝ᵥ (Matrix.of (entrywiseIntegral mu X) *ᵥ x) =
      ∫ q, star x ⬝ᵥ (Matrix.of (X q) *ᵥ x) ∂mu := by
  have hi (a b : A) : Integrable (fun q => star (x a) * (X q a b * x b)) mu :=
    ((hX a b).mul_const (x b)).const_mul (star (x a))
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum]
  symm
  rw [integral_finsetSum Finset.univ (fun a _ =>
    integrable_finsetSum Finset.univ (fun b _ => hi a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum Finset.univ (fun b _ => hi a b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_const_mul, integral_mul_const]
  rfl

/-- Actual Matrix.PosSemidef is preserved, without a global-positive-E premise. -/
theorem entrywiseIntegral_posSemidef {A : Type} [Finite A]
    (X : Q → Mat A) (hX : ∀ a b, Integrable (fun q => X q a b) mu)
    (hPSD : ∀ q, (Matrix.of (X q)).PosSemidef) :
    (Matrix.of (entrywiseIntegral mu X)).PosSemidef := by
  let _ : Fintype A := Fintype.ofFinite A
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro a b
    change star (∫ q, X q b a ∂mu) = ∫ q, X q a b ∂mu
    change (starRingEnd ℂ) (∫ q, X q b a ∂mu) = ∫ q, X q a b ∂mu
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun q => (hPSD q).isHermitian.apply a b)
  · intro x
    rw [entrywiseIntegral_quadratic mu X hX x]
    exact integral_nonneg (fun q => (hPSD q).dotProduct_mulVec_nonneg x)

theorem tr_entrywiseIntegral {A : Type} [Fintype A]
    (X : Q → Mat A) (hX : ∀ a b, Integrable (fun q => X q a b) mu) :
    tr (entrywiseIntegral mu X) = ∫ q, tr (X q) ∂mu := by
  exact (integral_finsetSum Finset.univ (fun a _ => hX a a)).symm

theorem entrywiseIntegral_density [IsProbabilityMeasure mu] {A : Type} [Fintype A]
    (X : Q → Mat A) (hX : ∀ a b, Integrable (fun q => X q a b) mu)
    (hD : ∀ q, Density (Matrix.of (X q))) :
    Density (Matrix.of (entrywiseIntegral mu X)) := by
  refine ⟨entrywiseIntegral_posSemidef mu X hX (fun q => (hD q).1), ?_⟩
  change tr (entrywiseIntegral mu X) = 1
  rw [tr_entrywiseIntegral mu X hX]
  have ht : (fun q => tr (X q)) = (fun _ => (1 : ℂ)) := funext (fun q => (hD q).2)
  rw [ht]
  simp

omit [MeasurableSpace Q] in
theorem tensor_posSemidef {A B : Type}
    (X : Mat A) (Y : Mat B)
    (hX : (Matrix.of X).PosSemidef) (hY : (Matrix.of Y).PosSemidef) :
    (Matrix.of (tensor X Y)).PosSemidef := by
  exact hX.kronecker hY

omit [MeasurableSpace Q] in
theorem power_density {A : Type} [Fintype A] (X : Mat A)
    (hX : Density (Matrix.of X)) (k : ℕ) : Density (Matrix.of (power X k)) := by
  refine ⟨?_, tr_power X hX.2 k⟩
  induction k with
  | zero =>
    have h : Matrix.of (power X 0) = Matrix.vecMulVec (fun _ : PUnit => (1 : ℂ))
        (star (fun _ : PUnit => (1 : ℂ))) := by
      ext a b
      change (1 : ℂ) = 1 * star (1 : ℂ)
      simp
    rw [h]
    exact Matrix.posSemidef_vecMulVec_self_star _
  | succ k ih => exact tensor_posSemidef X (power X k) hX.1 ih

omit [MeasurableSpace Q] in
theorem tensor_density {A B : Type} [Fintype A] [Fintype B]
    (X : Mat A) (Y : Mat B) (hX : Density (Matrix.of X)) (hY : Density (Matrix.of Y)) :
    Density (Matrix.of (tensor X Y)) := by
  refine ⟨tensor_posSemidef X Y hX.1 hY.1, ?_⟩
  change tr (tensor X Y) = 1
  have htX : tr X = 1 := hX.2
  have htY : tr Y = 1 := hY.2
  rw [tr_tensor, htX, htY, one_mul]

omit [MeasurableSpace Q] in
theorem atom_density {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Mat T)
    (hrho : Density (Matrix.of rho)) (htheta : Density (Matrix.of theta))
    (m : ℕ) (j : Fin (m + 1)) : Density (Matrix.of (atom rho theta m j)) :=
  tensor_density (power rho j.val) (power theta (m - j.val))
    (power_density rho hrho j.val) (power_density theta htheta (m - j.val))

omit [MeasurableSpace Q] in
theorem jointDiagonal_posSemidef {J A : Type} [Finite J] [Finite A]
    {B : J → Type} [∀ j, Finite (B j)] (Y : ∀ j, Mat (A × B j))
    (hY : ∀ j, (Matrix.of (Y j)).PosSemidef) :
    (Matrix.of (jointDiagonal Y)).PosSemidef := by
  let _ : Fintype J := Fintype.ofFinite J
  let _ : Fintype A := Fintype.ofFinite A
  let _ : ∀ j, Fintype (B j) := fun j => Fintype.ofFinite (B j)
  rw [jointDiagonal_raw_eq_sum_place]
  apply Matrix.posSemidef_sum
  intro j _
  exact (hY j).mul_mul_conjTranspose_same (includeSector A B j)

omit [MeasurableSpace Q] in
theorem diagonal_posSemidef {J : Type} [Finite J]
    {B : J → Type} [∀ j, Finite (B j)] (Y : ∀ j, Mat (B j))
    (hY : ∀ j, (Matrix.of (Y j)).PosSemidef) :
    (Matrix.of (diagonal Y)).PosSemidef := by
  let Z : ∀ j, Mat (PUnit × B j) := fun j u v => Y j u.2 v.2
  have hZ : ∀ j, (Matrix.of (Z j)).PosSemidef :=
    fun j => (hY j).submatrix Prod.snd
  have hd := (jointDiagonal_posSemidef Z hZ).submatrix (fun x => (PUnit.unit, x))
  convert hd using 1
  ext ⟨j,x⟩ ⟨k,y⟩
  simp [Z, diagonal, jointDiagonal, Matrix.submatrix_apply]

omit [MeasurableSpace Q] in
theorem tr_diagonal {J : Type} [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)] (Y : ∀ j, Mat (B j)) :
    tr (diagonal Y) = ∑ j, tr (Y j) := by
  classical
  simp [tr, diagonal, Fintype.sum_sigma]

omit [MeasurableSpace Q] in
theorem tr_jointDiagonal {J A : Type} [Fintype J] [Fintype A]
    {B : J → Type} [∀ j, Fintype (B j)] (Y : ∀ j, Mat (A × B j)) :
    tr (jointDiagonal Y) = ∑ j, tr (Y j) := by
  classical
  simp only [tr, jointDiagonal, Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [dite_true]
  rw [Finset.sum_comm]

omit [MeasurableSpace Q] in
theorem normalized_diagonal_density {J : Type} [Fintype J] [Nonempty J]
    {B : J → Type} [∀ j, Fintype (B j)] (Y : ∀ j, Mat (B j))
    (hY : ∀ j, Density (Matrix.of (Y j))) :
    Density (Matrix.of (fun x y => (Fintype.card J : ℂ)⁻¹ * diagonal Y x y)) := by
  have hn : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · have hc : 0 ≤ ((Fintype.card J : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
    have he : ((Fintype.card J : ℝ)⁻¹ • Matrix.of (diagonal Y)) =
        Matrix.of (fun x y => (Fintype.card J : ℂ)⁻¹ * diagonal Y x y) := by
      ext x y
      simp [Matrix.of_apply, Complex.real_smul]
    rw [← he]
    exact (diagonal_posSemidef Y (fun j => (hY j).1)).smul hc
  · change tr (fun x y => (Fintype.card J : ℂ)⁻¹ * diagonal Y x y) = 1
    simp only [tr, ← Finset.mul_sum]
    change (Fintype.card J : ℂ)⁻¹ * tr (diagonal Y) = 1
    rw [tr_diagonal]
    simp only [show (fun j => tr (Y j)) = (fun _ => (1 : ℂ)) from funext (fun j => (hY j).2)]
    simp [hn]

omit [MeasurableSpace Q] in
theorem normalized_jointDiagonal_density {J A : Type} [Fintype J] [Nonempty J] [Fintype A]
    {B : J → Type} [∀ j, Fintype (B j)] (Y : ∀ j, Mat (A × B j))
    (hY : ∀ j, Density (Matrix.of (Y j))) :
    Density (Matrix.of (fun x y => (Fintype.card J : ℂ)⁻¹ * jointDiagonal Y x y)) := by
  have hn : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · have hc : 0 ≤ ((Fintype.card J : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
    have he : ((Fintype.card J : ℝ)⁻¹ • Matrix.of (jointDiagonal Y)) =
        Matrix.of (fun x y => (Fintype.card J : ℂ)⁻¹ * jointDiagonal Y x y) := by
      ext x y
      simp [Matrix.of_apply, Complex.real_smul]
    rw [← he]
    exact (jointDiagonal_posSemidef Y (fun j => (hY j).1)).smul hc
  · change tr (fun x y => (Fintype.card J : ℂ)⁻¹ * jointDiagonal Y x y) = 1
    simp only [tr, ← Finset.mul_sum]
    change (Fintype.card J : ℂ)⁻¹ * tr (jointDiagonal Y) = 1
    rw [tr_jointDiagonal]
    simp only [show (fun j => tr (Y j)) = (fun _ => (1 : ℂ)) from funext (fun j => (hY j).2)]
    simp [hn]

theorem lawTau_density [IsProbabilityMeasure mu] {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (m : ℕ) (hAtom : ∀ j a b, Integrable (fun q => atom rho (theta q) m j a b) mu) :
    Density (Matrix.of (lawTau mu rho theta m)) := by
  unfold lawTau
  convert normalized_diagonal_density
      (fun j => entrywiseIntegral mu (fun q => atom rho (theta q) m j))
      (fun j => entrywiseIntegral_density mu _ (hAtom j)
        (fun q => atom_density rho (theta q) hrho (htheta q) m j)) using 1
  simp only [Fintype.card_fin]

theorem lawOmega_density [IsProbabilityMeasure mu] {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (m : ℕ) (hJoint : ∀ j a b, Integrable
      (fun q => tensor (theta q) (atom rho (theta q) m j) a b) mu) :
    Density (Matrix.of (lawOmega mu rho theta m)) := by
  unfold lawOmega
  convert normalized_jointDiagonal_density
      (fun j => entrywiseIntegral mu (fun q => tensor (theta q) (atom rho (theta q) m j)))
      (fun j => entrywiseIntegral_density mu _ (hJoint j)
        (fun q => tensor_density (theta q) (atom rho (theta q) m j) (htheta q)
          (atom_density rho (theta q) hrho (htheta q) m j))) using 1
  simp only [Fintype.card_fin]

section CompactLaw
variable [TopologicalSpace Q] [CompactSpace Q] [OpensMeasurableSpace Q]
  [IsProbabilityMeasure mu]

/-- Every genuine continuous-law tensor moment is a density matrix,
including the zero-copy tensor unit. -/
theorem compact_continuous_moment_density {A : Type} [Fintype A]
    (theta : Q → Mat A) (hc : ∀ a b, Continuous (fun q => theta q a b))
    (htheta : ∀ q, Density (Matrix.of (theta q))) (k : ℕ) :
    Density (Matrix.of (entrywiseIntegral mu (fun q => power (theta q) k))) := by
  exact entrywiseIntegral_density mu _
    (fun a b => integrable_of_compact_continuous mu _
      (continuous_power_entry theta hc k a b))
    (fun q => power_density (theta q) (htheta q) k)

theorem compact_law_states {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q))) (m : ℕ) :
    Density (Matrix.of (lawTau mu rho theta m)) ∧
      Density (Matrix.of (lawOmega mu rho theta m)) ∧
      Density (Matrix.of (entrywiseIntegral mu theta)) ∧
      Density (Matrix.of (tensor rho (lawTau mu rho theta m))) := by
  obtain ⟨hTheta, _, hAtom, hJoint⟩ :=
    compact_continuous_all_entry_integrability mu rho theta hc m
  have hTau := lawTau_density mu rho theta hrho htheta m hAtom
  exact ⟨hTau, lawOmega_density mu rho theta hrho htheta m hJoint,
    entrywiseIntegral_density mu theta hTheta htheta,
    tensor_density rho (lawTau mu rho theta m) hrho hTau⟩

/-- The genuine law states join the actual finite Kraus CPTP realization and
whole catalyst return. All upstream hypotheses are genuine all-input Kraus
representation, completeness and the true n-copy law equation; none is a
selected output/return or desired-state conclusion. m=0 is included. -/
theorem compact_continuous_physical_protocol {S T R : Type}
    [Fintype S] [Fintype T] [Fintype R]
    (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (m : ℕ) (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hRep : Represents V F) (hComplete : Complete V)
    (hLaw : F (power rho (m + 1)) =
      entrywiseIntegral mu (fun q => power (theta q) (m + 1))) :
    (∀ (W : Type) [Fintype W],
      ∀ (Z : Rect (W × (S × Cat S T m)) (W × (S × Cat S T m))),
        Density Z →
        Density (amplify (fun X => Matrix.of (actualCyclicMap m F (Matrix.of.symm X))) Z)) ∧
    Complete (physicalKraus m V) ∧
      Density (Matrix.of (lawTau mu rho theta m)) ∧
      Density (Matrix.of (lawOmega mu rho theta m)) ∧
      Density (Matrix.of (entrywiseIntegral mu theta)) ∧
      Density (Matrix.of (tensor rho (lawTau mu rho theta m))) ∧
      physicalCyclicMap m V (Matrix.of (tensor rho (lawTau mu rho theta m))) =
        Matrix.of (lawOmega mu rho theta m) ∧
      actualCyclicMap m F (tensor rho (lawTau mu rho theta m)) =
        lawOmega mu rho theta m ∧
      leftTrace (actualCyclicMap m F (tensor rho (lawTau mu rho theta m))) =
        lawTau mu rho theta m ∧
      rightTrace (actualCyclicMap m F (tensor rho (lawTau mu rho theta m))) =
        entrywiseIntegral mu theta := by
  obtain ⟨hTau, hOmega, hMean, hInput⟩ := compact_law_states mu rho theta hc hrho htheta m
  obtain ⟨hOut, hReturn, hEmit⟩ := compact_continuous_law_realized_actual_endpoints
    mu rho theta hc hrho.2 (fun q => (htheta q).2) m F hLaw
  refine ⟨?_, physicalKraus_complete m V hComplete, hTau, hOmega, hMean, hInput,
    ?_, hOut, hReturn, hEmit⟩
  · intro W _ Z hZ
    exact actualCyclicMap_amplified_density m V F hRep hComplete Z hZ
  · rw [physicalCyclicMap_eq_actualCyclicMap m V F hRep]
    simp only [Equiv.symm_apply_apply, hOut]

end CompactLaw
end C126ContinuousLawPhysicalStates



-- END. Root alone adopts.
