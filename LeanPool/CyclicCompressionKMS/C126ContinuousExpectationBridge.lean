/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126TypedCyclicActualReturn
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Private focused scalar probability-realization proof. Root alone adopts.
No final LVE or canonical adoption is claimed. No totalized integral is asserted globally additive.
The actual integral is linear only on its integrable-function submodule;
LinearMap.exists_extend then supplies an algebraic extension. No positivity
on nonintegrable functions, trace-norm theorem, physical channel theorem,
or upstream F existence is claimed here.
-/

@[expose] public section

noncomputable section

namespace C126ContinuousExpectationBridge

open MeasureTheory
open C126TypedCyclicDraft

variable {Q : Type} [MeasurableSpace Q] (mu : Measure Q)

/-- The complex submodule of functions integrable against the given measure. -/
def integrableFunctions : Submodule ℂ (Q → ℂ) where
  carrier := {f | Integrable f mu}
  zero_mem' := integrable_zero Q ℂ mu
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c _ hf => hf.smul c

/-- Bochner integration restricted to the submodule of integrable functions. -/
def integralOnIntegrable : integrableFunctions mu →ₗ[ℂ] ℂ where
  toFun f := ∫ q, f.val q ∂mu
  map_add' f g := by
    change (∫ q, f.val q + g.val q ∂mu) =
      (∫ q, f.val q ∂mu) + (∫ q, g.val q ∂mu)
    exact integral_add f.property g.property
  map_smul' c f := by
    change (∫ q, c • f.val q ∂mu) = c • (∫ q, f.val q ∂mu)
    exact integral_smul c f.val

/-- A genuine existence construction, not an assumed global integral API. -/
theorem exists_integral_extension :
    ∃ E : (Q → ℂ) →ₗ[ℂ] ℂ,
      ∀ f : Q → ℂ, Integrable f mu → E f = ∫ q, f q ∂mu := by
  obtain ⟨E, hE⟩ := LinearMap.exists_extend (integralOnIntegrable mu)
  refine ⟨E, ?_⟩
  intro f hf
  have h := congrArg
    (fun L : integrableFunctions mu →ₗ[ℂ] ℂ => L ⟨f, hf⟩) hE
  change E f = ∫ q, f q ∂mu at h
  exact h

theorem exists_probability_expectation [IsProbabilityMeasure mu] :
    ∃ E : (Q → ℂ) →ₗ[ℂ] ℂ,
      (∀ f : Q → ℂ, Integrable f mu → E f = ∫ q, f q ∂mu) ∧
        E (fun _ => 1) = 1 := by
  obtain ⟨E, hE⟩ := exists_integral_extension mu
  refine ⟨E, hE, ?_⟩
  rw [hE (fun _ => 1) (integrable_const (1 : ℂ))]
  simp

/-- An algebraic extension of the genuine linear integral on its domain. -/
def globalE : (Q → ℂ) →ₗ[ℂ] ℂ :=
  Classical.choose (exists_integral_extension mu)

theorem globalE_agrees (f : Q → ℂ) (hf : Integrable f mu) :
    globalE mu f = ∫ q, f q ∂mu :=
  Classical.choose_spec (exists_integral_extension mu) f hf

theorem globalE_one [IsProbabilityMeasure mu] : globalE mu (fun _ => 1) = 1 := by
  rw [globalE_agrees mu _ (integrable_const (1 : ℂ))]
  simp

/-- The matrix formed by integrating its entries individually. -/
def entrywiseIntegral {A : Type} (X : Q → Mat A) : Mat A :=
  fun a b => ∫ q, X q a b ∂mu

theorem mix_eq_entrywiseIntegral {A : Type}
    (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : ∀ f : Q → ℂ, Integrable f mu → E f = ∫ q, f q ∂mu)
    (X : Q → Mat A) (hX : ∀ a b, Integrable (fun q => X q a b) mu) :
    mix E X = entrywiseIntegral mu X := by
  funext a b
  exact hE (fun q => X q a b) (hX a b)

theorem mix_independent_of_extension {A : Type}
    (E E' : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : ∀ f : Q → ℂ, Integrable f mu → E f = ∫ q, f q ∂mu)
    (hE' : ∀ f : Q → ℂ, Integrable f mu → E' f = ∫ q, f q ∂mu)
    (X : Q → Mat A) (hX : ∀ a b, Integrable (fun q => X q a b) mu) :
    mix E X = mix E' X := by
  rw [mix_eq_entrywiseIntegral mu E hE X hX,
    mix_eq_entrywiseIntegral mu E' hE' X hX]

/-- The genuine n-copy integral equation, not an assumed cyclic action,
instantiates the existing actual-output/whole-return/marginal algebra.
The needed integrability is explicit in this general theorem; compact
continuity discharges it in the theorem below. No channel or norm conclusion occurs. -/
theorem exists_law_realized_actual_endpoints
    [IsProbabilityMeasure mu] {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hrho : tr rho = 1) (htheta : ∀ q, tr (theta q) = 1)
    (hthetaInt : ∀ a b, Integrable (fun q => theta q a b) mu)
    (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hpowerInt : ∀ a b,
      Integrable (fun q => power (theta q) (m + 1) a b) mu)
    (hF : F (power rho (m + 1)) =
      entrywiseIntegral mu (fun q => power (theta q) (m + 1))) :
    ∃ E : (Q → ℂ) →ₗ[ℂ] ℂ,
      (∀ f : Q → ℂ, Integrable f mu → E f = ∫ q, f q ∂mu) ∧
      E (fun _ => 1) = 1 ∧
      actualCyclicMap m F (tensor rho (tau E rho theta m)) =
        omega E rho theta m ∧
      leftTrace (actualCyclicMap m F (tensor rho (tau E rho theta m))) =
        tau E rho theta m ∧
      rightTrace (actualCyclicMap m F (tensor rho (tau E rho theta m))) =
        entrywiseIntegral mu theta := by
  obtain ⟨E, hE, hEone⟩ := exists_probability_expectation mu
  have hFalg : F (power rho (m + 1)) =
      mix E (fun q => power (theta q) (m + 1)) :=
    hF.trans (mix_eq_entrywiseIntegral mu E hE _ hpowerInt).symm
  refine ⟨E, hE, hEone, ?_, ?_, ?_⟩
  · exact actualCyclicMap_output E hEone rho theta m F hFalg
  · exact actualCyclicMap_entire_return E hEone rho theta htheta m F hFalg
  · rw [actualCyclicMap_emitted_target E hEone rho theta hrho htheta m F hFalg]
    exact mix_eq_entrywiseIntegral mu E hE theta hthetaInt

/-- The catalyst constructed directly from integrals of its actual atom entries. -/
def lawTau {S T : Type} (rho : Mat S) (theta : Q → Mat T) (m : ℕ) :
    Mat (Cat S T m) :=
  fun x y => ((m + 1 : ℕ) : ℂ)⁻¹ *
    diagonal (fun j => entrywiseIntegral mu (fun q => atom rho (theta q) m j)) x y

/-- The joint output constructed directly from the same law, with correlations. -/
def lawOmega {S T : Type} (rho : Mat S) (theta : Q → Mat T) (m : ℕ) :
    Mat (T × Cat S T m) :=
  fun x y => ((m + 1 : ℕ) : ℂ)⁻¹ *
    jointDiagonal (fun j => entrywiseIntegral mu
      (fun q => tensor (theta q) (atom rho (theta q) m j))) x y

theorem tau_eq_lawTau {S T : Type}
    (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : ∀ f : Q → ℂ, Integrable f mu → E f = ∫ q, f q ∂mu)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ)
    (hAtom : ∀ j a b, Integrable (fun q => atom rho (theta q) m j a b) mu) :
    tau E rho theta m = lawTau mu rho theta m := by
  have hc : catBlock E rho theta m =
      fun j => entrywiseIntegral mu (fun q => atom rho (theta q) m j) := by
    funext j
    exact mix_eq_entrywiseIntegral mu E hE _ (hAtom j)
  unfold tau lawTau
  rw [hc]

theorem omega_eq_lawOmega {S T : Type}
    (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : ∀ f : Q → ℂ, Integrable f mu → E f = ∫ q, f q ∂mu)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ)
    (hJoint : ∀ j a b, Integrable
      (fun q => tensor (theta q) (atom rho (theta q) m j) a b) mu) :
    omega E rho theta m = lawOmega mu rho theta m := by
  have hc : jointBlock E rho theta m = fun j => entrywiseIntegral mu
      (fun q => tensor (theta q) (atom rho (theta q) m j)) := by
    funext j
    exact mix_eq_entrywiseIntegral mu E hE _ (hJoint j)
  unfold omega lawOmega
  rw [hc]

/-- Both whole matrices, and hence all their correlations, are extension independent. -/
theorem tau_omega_independent_of_extension {S T : Type}
    (E E' : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : ∀ f : Q → ℂ, Integrable f mu → E f = ∫ q, f q ∂mu)
    (hE' : ∀ f : Q → ℂ, Integrable f mu → E' f = ∫ q, f q ∂mu)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ)
    (hAtom : ∀ j a b, Integrable (fun q => atom rho (theta q) m j a b) mu)
    (hJoint : ∀ j a b, Integrable
      (fun q => tensor (theta q) (atom rho (theta q) m j) a b) mu) :
    tau E rho theta m = tau E' rho theta m ∧
      omega E rho theta m = omega E' rho theta m := by
  constructor
  · rw [tau_eq_lawTau mu E hE rho theta m hAtom,
      tau_eq_lawTau mu E' hE' rho theta m hAtom]
  · rw [omega_eq_lawOmega mu E hE rho theta m hJoint,
      omega_eq_lawOmega mu E' hE' rho theta m hJoint]

/-- The actual map endpoints expressed entirely using genuine law integrals. -/
theorem law_realized_actual_endpoints
    [IsProbabilityMeasure mu] {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hrho : tr rho = 1) (htheta : ∀ q, tr (theta q) = 1)
    (hthetaInt : ∀ a b, Integrable (fun q => theta q a b) mu)
    (m : ℕ)
    (hAtom : ∀ j a b, Integrable (fun q => atom rho (theta q) m j a b) mu)
    (hJoint : ∀ j a b, Integrable
      (fun q => tensor (theta q) (atom rho (theta q) m j) a b) mu)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hpowerInt : ∀ a b, Integrable (fun q => power (theta q) (m + 1) a b) mu)
    (hF : F (power rho (m + 1)) =
      entrywiseIntegral mu (fun q => power (theta q) (m + 1))) :
    actualCyclicMap m F (tensor rho (lawTau mu rho theta m)) =
        lawOmega mu rho theta m ∧
      leftTrace (actualCyclicMap m F (tensor rho (lawTau mu rho theta m))) =
        lawTau mu rho theta m ∧
      rightTrace (actualCyclicMap m F (tensor rho (lawTau mu rho theta m))) =
        entrywiseIntegral mu theta := by
  obtain ⟨E, hE, _, hout, hreturn, hemit⟩ :=
    exists_law_realized_actual_endpoints mu rho theta hrho htheta hthetaInt m F hpowerInt hF
  rw [tau_eq_lawTau mu E hE rho theta m hAtom,
    omega_eq_lawOmega mu E hE rho theta m hJoint] at hout
  rw [tau_eq_lawTau mu E hE rho theta m hAtom] at hreturn hemit
  exact ⟨hout, hreturn, hemit⟩

section ContinuousEntries

variable [TopologicalSpace Q]

omit [MeasurableSpace Q] in
theorem continuous_power_entry {T : Type} (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b)) (k : ℕ) :
    ∀ a b, Continuous (fun q => power (theta q) k a b) := by
  induction k with
  | zero => intro a b; exact continuous_const
  | succ k ih =>
    intro a b
    exact (hc a.1 b.1).mul (ih a.2 b.2)

omit [MeasurableSpace Q] in
theorem continuous_atom_entry {S T : Type} (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (m : ℕ) (j : Fin (m + 1)) (a b : Sector S T m j) :
    Continuous (fun q => atom rho (theta q) m j a b) :=
  continuous_const.mul (continuous_power_entry theta hc (m - j.val) a.2 b.2)

omit [MeasurableSpace Q] in
theorem continuous_joint_entry {S T : Type} (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (m : ℕ) (j : Fin (m + 1)) (a b : T × Sector S T m j) :
    Continuous (fun q => tensor (theta q) (atom rho (theta q) m j) a b) :=
  (hc a.1 b.1).mul (continuous_atom_entry rho theta hc m j a.2 b.2)

variable [CompactSpace Q] [OpensMeasurableSpace Q] [IsFiniteMeasure mu]

theorem integrable_of_compact_continuous (f : Q → ℂ) (hc : Continuous f) :
    Integrable f mu :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Compact continuity supplies the exact genuine integral domain for all blocks;
this does not assert closure of arbitrary L1 functions under multiplication. -/
theorem compact_continuous_all_entry_integrability {S T : Type}
    (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b)) (m : ℕ) :
    (∀ a b, Integrable (fun q => theta q a b) mu) ∧
    (∀ k a b, Integrable (fun q => power (theta q) k a b) mu) ∧
    (∀ j a b, Integrable (fun q => atom rho (theta q) m j a b) mu) ∧
    (∀ j a b, Integrable
      (fun q => tensor (theta q) (atom rho (theta q) m j) a b) mu) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    exact integrable_of_compact_continuous mu _ (hc a b)
  · intro k a b
    exact integrable_of_compact_continuous mu _ (continuous_power_entry theta hc k a b)
  · intro j a b
    exact integrable_of_compact_continuous mu _ (continuous_atom_entry rho theta hc m j a b)
  · intro j a b
    exact integrable_of_compact_continuous mu _ (continuous_joint_entry rho theta hc m j a b)

/-- Compact continuous theta removes every polynomial-entry integrability premise
from the three actual endpoints. F's true n-copy equation remains upstream. -/
theorem compact_continuous_law_realized_actual_endpoints
    [IsProbabilityMeasure mu] {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : tr rho = 1) (htheta : ∀ q, tr (theta q) = 1)
    (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : F (power rho (m + 1)) =
      entrywiseIntegral mu (fun q => power (theta q) (m + 1))) :
    actualCyclicMap m F (tensor rho (lawTau mu rho theta m)) =
        lawOmega mu rho theta m ∧
      leftTrace (actualCyclicMap m F (tensor rho (lawTau mu rho theta m))) =
        lawTau mu rho theta m ∧
      rightTrace (actualCyclicMap m F (tensor rho (lawTau mu rho theta m))) =
        entrywiseIntegral mu theta := by
  obtain ⟨hTheta, hPower, hAtom, hJoint⟩ :=
    compact_continuous_all_entry_integrability mu rho theta hc m
  exact law_realized_actual_endpoints mu rho theta hrho htheta hTheta m
    hAtom hJoint F (hPower (m + 1)) hF

end ContinuousEntries

end C126ContinuousExpectationBridge


-- END. Root alone adopts. Focused proof, not full cold or final LVE verdict.
