/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143OccupationHilbert
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Literal ladder estimates and bounded number-regularized ladder operators on the completion.
No closed domain or self-adjoint realization of an unbounded Hamiltonian is inferred here. -/

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AbPhLean.C143OccupationHilbert
open C143UncappedLadderCore
universe u
variable {V : Type u} [Fintype V]
/-- Classical equality of occupation indices for the finite-support ladder maps. -/
local instance : DecidableEq (Occupation V) := Classical.decEq _

/-- The accepted literal diagonal action as a linear map. -/
def diagLinear (f : Occupation V → ℂ) : Core V →ₗ[ℂ] Core V where
  toFun := diag f
  map_add' ψ φ := by ext n; simp [mul_add]
  map_smul' c ψ := by ext n; simp [mul_left_comm]

/-- A coefficient-preserving occupation reindexing as a linear map. -/
def embLinear (e : Occupation V ↪ Occupation V) : Core V →ₗ[ℂ] Core V where
  toFun ψ := ψ.embDomain e
  map_add' := Finsupp.embDomain_add e
  map_smul' c ψ := by
    ext n
    simp only [Finsupp.embDomain_apply, Finsupp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The actual normalized-basis creation map, with unrestricted occupations. -/
def creationLinear (i : Option V) : Core V →ₗ[ℂ] Core V :=
  (embLinear (raiseEmb i)).comp (diagLinear (fun n => (Real.sqrt (n i + 1 : ℝ) : ℂ)))

omit [Fintype V] in
@[simp] theorem creationLinear_apply (i : Option V) (ψ : Core V) :
    creationLinear i ψ = creation i ψ := rfl

/-- The actual normalized-basis annihilation map. -/
def annihilationLinear (i : Option V) : Core V →ₗ[ℂ] Core V where
  toFun := annihilation i
  map_add' ψ φ := by ext n; simp [annihilation_apply, mul_add]
  map_smul' c ψ := by ext n; simp [annihilation_apply, mul_left_comm]

omit [Fintype V] in
@[simp] theorem annihilationLinear_apply (i : Option V) (ψ : Core V) :
    annihilationLinear i ψ = annihilation i ψ := rfl

/-- The same accepted creation estimate in the completed occupation norm. -/
theorem creation_embed_bound (i : Option V) (ψ : Core V) :
    ‖embedCore (creation i ψ)‖ ≤ ‖embedCore (sqrtNumber ψ)‖ := by
  simpa only [norm_embedCore] using coreNorm_creation_le i ψ

/-- The same accepted annihilation estimate in the completed occupation norm. -/
theorem annihilation_embed_bound (i : Option V) (ψ : Core V) :
    ‖embedCore (annihilation i ψ)‖ ≤ ‖embedCore (sqrtNumber ψ)‖ := by
  simpa only [norm_embedCore] using coreNorm_annihilation_le i ψ

omit [Fintype V] in
/-- Exact finite-core creation coefficients after literal Hilbert embedding. -/
theorem creation_embed_raise (i : Option V) (ψ : Core V) (n : Occupation V) :
    embedCore (creation i ψ) (n + Finsupp.single i 1) =
      (Real.sqrt (n i + 1 : ℝ) : ℂ) * embedCore ψ n := by
  exact creation_raise i ψ n

omit [Fintype V] in
/-- Exact finite-core annihilation coefficients after literal Hilbert embedding. -/
theorem annihilation_embed_apply (i : Option V) (ψ : Core V) (n : Occupation V) :
    embedCore (annihilation i ψ) n = (Real.sqrt (n i + 1 : ℝ) : ℂ) *
      embedCore ψ (n + Finsupp.single i 1) := by
  exact annihilation_apply i ψ n

/-- The accepted integer-weight creation bound, using the actual Hilbert norm. -/
theorem weighted_creation_embed_sq (s : ℕ) (i : Option V) (ψ : Core V) :
    ‖embedCore (weightPower s (creation i ψ))‖ ^ 2 ≤
      (2:ℝ)^(2*s) * ‖embedCore (weightPower (s+1) ψ)‖ ^ 2 := by
  simpa only [norm_embedCore_sq] using weighted_creation_integer_sq s i ψ

/-- The accepted integer-weight annihilation bound in the completion. -/
theorem weighted_annihilation_embed_sq (s : ℕ) (i : Option V) (ψ : Core V) :
    ‖embedCore (weightPower s (annihilation i ψ))‖ ^ 2 ≤
      ‖embedCore (weightPower (s+1) ψ)‖ ^ 2 := by
  simpa only [norm_embedCore_sq] using weighted_annihilation_integer_sq s i ψ

/-- The literal diagonal W^(-1/2), first on finite support. -/
def invSqrtNumber (ψ : Core V) : Core V :=
  diag (fun n => (Real.sqrt (W n) : ℂ)⁻¹) ψ

/-- The inverse square-root number weight as a linear map on the finite core. -/
def invSqrtNumberLinear : Core V →ₗ[ℂ] Core V :=
  diagLinear (fun n => (Real.sqrt (W n) : ℂ)⁻¹)

@[simp] theorem sqrtNumber_invSqrtNumber (ψ : Core V) :
    sqrtNumber (invSqrtNumber ψ) = ψ := by
  ext n
  have h : (Real.sqrt (W n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (W_pos n))
  simp [sqrtNumber, invSqrtNumber, h]

/-- Number-regularized creation before completion. -/
def regularizedCreationCore (i : Option V) : Core V →ₗ[ℂ] Hilbert V :=
  embedCore.comp ((creationLinear i).comp invSqrtNumberLinear)

/-- Number-regularized annihilation before completion. -/
def regularizedAnnihilationCore (i : Option V) : Core V →ₗ[ℂ] Hilbert V :=
  embedCore.comp ((annihilationLinear i).comp invSqrtNumberLinear)

theorem regularizedCreationCore_bound (i : Option V) (ψ : Core V) :
    ‖regularizedCreationCore i ψ‖ ≤ 1 * ‖embedCore ψ‖ := by
  change ‖embedCore (creation i (invSqrtNumber ψ))‖ ≤ 1 * ‖embedCore ψ‖
  simpa only [sqrtNumber_invSqrtNumber, one_mul]
    using creation_embed_bound i (invSqrtNumber ψ)

theorem regularizedAnnihilationCore_bound (i : Option V) (ψ : Core V) :
    ‖regularizedAnnihilationCore i ψ‖ ≤ 1 * ‖embedCore ψ‖ := by
  change ‖embedCore (annihilation i (invSqrtNumber ψ))‖ ≤ 1 * ‖embedCore ψ‖
  simpa only [sqrtNumber_invSqrtNumber, one_mul]
    using annihilation_embed_bound i (invSqrtNumber ψ)

/-- Bounded extension of the actual c_i W^(-1/2) to the whole occupation Hilbert space. -/
def regularizedCreation (i : Option V) : Hilbert V →L[ℂ] Hilbert V :=
  (regularizedCreationCore i).extendOfNorm embedCore

/-- Bounded extension of the actual a_i W^(-1/2) to the whole occupation Hilbert space. -/
def regularizedAnnihilation (i : Option V) : Hilbert V →L[ℂ] Hilbert V :=
  (regularizedAnnihilationCore i).extendOfNorm embedCore

theorem regularizedCreation_embedCore (i : Option V) (ψ : Core V) :
    regularizedCreation i (embedCore ψ) = embedCore (creation i (invSqrtNumber ψ)) := by
  exact LinearMap.extendOfNorm_eq denseRange_embedCore
    ⟨1, regularizedCreationCore_bound i⟩ ψ

theorem regularizedAnnihilation_embedCore (i : Option V) (ψ : Core V) :
    regularizedAnnihilation i (embedCore ψ) = embedCore (annihilation i (invSqrtNumber ψ)) := by
  exact LinearMap.extendOfNorm_eq denseRange_embedCore
    ⟨1, regularizedAnnihilationCore_bound i⟩ ψ

theorem regularizedCreation_bound (i : Option V) (ψ : Hilbert V) :
    ‖regularizedCreation i ψ‖ ≤ ‖ψ‖ := by
  simpa only [regularizedCreation, one_mul] using LinearMap.norm_extendOfNorm_apply_le
    denseRange_embedCore 1 (regularizedCreationCore_bound i) ψ

theorem regularizedAnnihilation_bound (i : Option V) (ψ : Hilbert V) :
    ‖regularizedAnnihilation i ψ‖ ≤ ‖ψ‖ := by
  simpa only [regularizedAnnihilation, one_mul] using LinearMap.norm_extendOfNorm_apply_le
    denseRange_embedCore 1 (regularizedAnnihilationCore_bound i) ψ

/-- The completed regularized creator retains the exact square-root shift coefficient. -/
theorem regularizedCreation_raise (i : Option V) (ψ : Hilbert V) (n : Occupation V) :
    regularizedCreation i ψ (n + Finsupp.single i 1) =
      ((Real.sqrt (n i + 1 : ℝ) : ℂ) * (Real.sqrt (W n) : ℂ)⁻¹) * ψ n := by
  refine denseRange_embedCore.induction ?_ ?_ ψ
  · rintro _ ⟨φ, rfl⟩
    simp [regularizedCreation_embedCore, creation_raise, invSqrtNumber, mul_assoc]
  · exact isClosed_eq
      ((lp.lipschitzWith_one_eval 2 _).continuous.comp (regularizedCreation i).continuous)
      ((lp.lipschitzWith_one_eval 2 n).continuous.const_mul _)

/-- The completed regularized annihilator retains the exact square-root shift coefficient. -/
theorem regularizedAnnihilation_apply (i : Option V) (ψ : Hilbert V) (n : Occupation V) :
    regularizedAnnihilation i ψ n =
      ((Real.sqrt (n i + 1 : ℝ) : ℂ) *
        (Real.sqrt (W (n + Finsupp.single i 1)) : ℂ)⁻¹) *
      ψ (n + Finsupp.single i 1) := by
  refine denseRange_embedCore.induction ?_ ?_ ψ
  · rintro _ ⟨φ, rfl⟩
    simp [regularizedAnnihilation_embedCore, annihilation_apply, invSqrtNumber, mul_assoc]
  · exact isClosed_eq
      ((lp.lipschitzWith_one_eval 2 n).continuous.comp (regularizedAnnihilation i).continuous)
      ((lp.lipschitzWith_one_eval 2 _).continuous.const_mul _)

/-- There is no incoming creation coefficient at zero occupation of the selected mode. -/
theorem regularizedCreation_zero_occupation (i : Option V) (ψ : Hilbert V)
    (n : Occupation V) (hn : n i = 0) : regularizedCreation i ψ n = 0 := by
  refine denseRange_embedCore.induction ?_ ?_ ψ
  · rintro _ ⟨φ, rfl⟩
    rw [regularizedCreation_embedCore]
    change (creation i (invSqrtNumber φ)) n = 0
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨m, hm⟩
    have hc := congrArg (fun f : Occupation V => f i) hm
    simp [raiseEmb_apply, hn] at hc
  · exact isClosed_eq
      ((lp.lipschitzWith_one_eval 2 n).continuous.comp (regularizedCreation i).continuous)
      continuous_const

theorem norm_regularizedCreation_le (i : Option V) : ‖regularizedCreation (V := V) i‖ ≤ 1 :=
  (regularizedCreation i).opNorm_le_bound (by norm_num) (fun ψ => by
    simpa only [one_mul] using regularizedCreation_bound i ψ)

theorem norm_regularizedAnnihilation_le (i : Option V) :
    ‖regularizedAnnihilation (V := V) i‖ ≤ 1 :=
  (regularizedAnnihilation i).opNorm_le_bound (by norm_num) (fun ψ => by
    simpa only [one_mul] using regularizedAnnihilation_bound i ψ)

end AbPhLean.C143OccupationHilbert
