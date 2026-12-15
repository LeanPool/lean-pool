/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DrivenRealization
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

/-! Literal total-number projections and common-space bounded perturbations (B10). -/

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace LinearPMap ComplexConjugate
namespace AbPhLean.C143DrivenDomain
open C143UncappedLadderCore C143OccupationHilbert C143OccupationHamiltonian
  C143FiniteCoreHamiltonianFidelity
universe u
variable {V : Type u} [Fintype V]

omit [Fintype V] in
theorem norm_mono (x y : Hilbert V) (h : ∀ n, ‖x n‖ ≤ ‖y n‖) : ‖x‖ ≤ ‖y‖ := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hx := (lp.memℓp x).summable h2
  have hy := (lp.memℓp y).summable h2
  apply (Real.rpow_le_rpow_iff (norm_nonneg x) (norm_nonneg y) h2).mp
  rw [lp.norm_rpow_eq_tsum h2 x, lp.norm_rpow_eq_tsum h2 y]
  exact hx.tsum_le_tsum (fun n => by gcongr; exact h n) hy

/-- The coordinatewise continuous multiplier for a uniformly bounded weight. -/
def boundedDiagonal (f : Occupation V → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ n, ‖f n‖ ≤ K) : Hilbert V →L[ℂ] Hilbert V := by
  let A : Hilbert V →ₗ[ℂ] Hilbert V := {
    toFun := fun ψ => ⟨fun n => f n * ψ n, ((lp.memℓp ψ).norm.const_smul K).mono (fun n => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hf n) (norm_nonneg _))⟩
    map_add' := by intro ψ φ; ext n; exact mul_add _ _ _
    map_smul' := by intro c ψ; ext n; exact mul_left_comm _ _ _ }
  apply A.mkContinuous K
  intro ψ
  have h := norm_mono (A ψ) ((K : ℂ) • ψ) (fun n => by
    change ‖f n * ψ n‖ ≤ ‖(K : ℂ) * ψ n‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right (hf n) (norm_nonneg _))
  exact h.trans_eq (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK])

/-- The manuscript's projection onto total occupation at most Q. -/
def totalCap (Q : ℕ) : Hilbert V →L[ℂ] Hilbert V :=
  boundedDiagonal (fun n => if total n ≤ Q then 1 else 0) 1 zero_le_one (by
    intro n
    split_ifs <;> simp)

@[simp] theorem totalCap_apply (Q : ℕ) (ψ : Hilbert V) (n : Occupation V) :
    totalCap Q ψ n = if total n ≤ Q then ψ n else 0 := by
  change (if total n ≤ Q then (1 : ℂ) else 0) * ψ n = _
  split_ifs <;> simp

theorem totalCap_idempotent (Q : ℕ) (ψ : Hilbert V) :
    totalCap Q (totalCap Q ψ) = totalCap Q ψ := by
  ext n
  by_cases hn : total n ≤ Q <;> simp [hn]

/-- A single fixed finite set supports every vector in the range of the projection. -/
theorem finite_totalCap_support (Q : ℕ) :
    {n : Occupation V | total n ≤ Q}.Finite := by
  let pack (n : {n : Occupation V // total n ≤ Q}) (i : Option V) : Fin (Q + 1) :=
    ⟨n.val i, Nat.lt_succ_of_le ((coord_le_total i n.val).trans n.property)⟩
  have hpack : Function.Injective pack := by
    intro n m h
    apply Subtype.ext
    ext i
    exact congrArg (fun f : Option V → Fin (Q + 1) => (f i).val) h
  rw [← Set.finite_coe_iff]
  change Finite {n : Occupation V // total n ≤ Q}
  exact Finite.of_injective pack hpack

theorem totalCap_support (Q : ℕ) (ψ : Hilbert V) :
    Function.support (totalCap Q ψ) ⊆ {n : Occupation V | total n ≤ Q} := by
  intro n hn
  by_contra h
  exact hn (by simp [show ¬total n ≤ Q from h])

private theorem totalCap_inner (Q : ℕ) (ψ φ : Hilbert V) :
    ⟪totalCap Q ψ, φ⟫_ℂ = ⟪ψ, totalCap Q φ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  by_cases hn : total n ≤ Q <;> simp [hn]

/-- Multiplication by the square-root number weight inside the total-number cap. -/
def cappedHalfWeight (Q : ℕ) : Hilbert V →L[ℂ] Hilbert V :=
  boundedDiagonal (fun n => if total n ≤ Q then (Real.sqrt (W n) : ℂ) else 0)
    (Real.sqrt ((Q : ℝ) + 1)) (Real.sqrt_nonneg _) (by
    intro n
    split_ifs with hn
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      have h : (total n : ℝ) ≤ Q := by exact_mod_cast hn
      exact add_le_add_left h 1
    · simpa only [norm_zero] using Real.sqrt_nonneg _)

private theorem cappedHalfWeight_apply (Q : ℕ) (ψ : Hilbert V) (n : Occupation V) :
    cappedHalfWeight Q ψ n = (Real.sqrt (W n) : ℂ) * totalCap Q ψ n := by
  change (if total n ≤ Q then (Real.sqrt (W n) : ℂ) else 0) * ψ n =
    (Real.sqrt (W n) : ℂ) * totalCap Q ψ n
  by_cases h : total n ≤ Q <;> simp [h]

theorem halfNumberDomain_totalCap (Q : ℕ) (ψ : Hilbert V) : HalfNumberDomain (totalCap Q ψ) := by
  unfold HalfNumberDomain
  have h : (fun n : Occupation V => (Real.sqrt (W n) : ℂ) * totalCap Q ψ n) =
      ⇑(cappedHalfWeight Q ψ) := by
    funext n
    exact (cappedHalfWeight_apply Q ψ n).symm
  rw [h]
  exact lp.memℓp _

/-- The actual bounded perturbation P_Q Vβ P_Q on the common occupation space. -/
def cappedDrive (Q : ℕ) (β : ℂ) : Hilbert V →L[ℂ] Hilbert V :=
  (totalCap Q).comp
    (β • (regularizedCreation none).comp (cappedHalfWeight Q) +
      (star β) • (regularizedAnnihilation none).comp (cappedHalfWeight Q))

theorem cappedDrive_apply (Q : ℕ) (β : ℂ) (ψ : Hilbert V) :
    cappedDrive Q β ψ =
      totalCap Q (driveOnHalf β (totalCap Q ψ) (halfNumberDomain_totalCap Q ψ)) := by
  have h : cappedHalfWeight Q ψ = halfWeight (totalCap Q ψ) (halfNumberDomain_totalCap Q ψ) := by
    ext n
    exact cappedHalfWeight_apply Q ψ n
  simp only [cappedDrive, ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, h, driveOnHalf, creationOnHalf, annihilationOnHalf]

theorem cappedDrive_support (Q : ℕ) (β : ℂ) (ψ : Hilbert V) :
    Function.support (cappedDrive Q β ψ) ⊆ {n : Occupation V | total n ≤ Q} := by
  rw [cappedDrive_apply]
  exact totalCap_support _ _

/-- The bounded perturbation has finite rank, witnessed by the finite occupation projection. -/
theorem cappedDrive_finiteDimensional_range (Q : ℕ) (β : ℂ) :
    FiniteDimensional ℂ (LinearMap.range (cappedDrive (V := V) Q β).toLinearMap) := by
  let cap : Set (Occupation V) := {n | total n ≤ Q}
  let R := LinearMap.range (cappedDrive (V := V) Q β).toLinearMap
  let : Fintype cap := (finite_totalCap_support (V := V) Q).fintype
  let f : R →ₗ[ℂ] (cap → ℂ) := {
    toFun := fun x n => (x : Hilbert V) n.val
    map_add' := by intro x y; funext n; rfl
    map_smul' := by intro c x; funext n; rfl }
  have hz (x : R) (n : Occupation V) (hn : n ∉ cap) : (x : Hilbert V) n = 0 := by
    obtain ⟨y, hy⟩ := x.property
    change cappedDrive Q β y = (x : Hilbert V) at hy
    rw [← hy]
    by_contra h
    exact hn (cappedDrive_support Q β y h)
  apply FiniteDimensional.of_injective f
  intro x y h
  apply Subtype.ext
  ext n
  by_cases hn : n ∈ cap
  · exact congrFun h ⟨n, hn⟩
  · rw [hz x n hn, hz y n hn]

theorem cappedDrive_selfAdjoint (Q : ℕ) (β : ℂ) :
    IsSelfAdjoint (cappedDrive (V := V) Q β) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro ψ φ
  change ⟪cappedDrive Q β ψ, φ⟫_ℂ = ⟪ψ, cappedDrive Q β φ⟫_ℂ
  rw [cappedDrive_apply, cappedDrive_apply, totalCap_inner, ← totalCap_inner Q ψ,
    inner_driveOnHalf]

/-- The common-space capped operator with the entire accepted undriven drift. -/
def cappedHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) (Q : ℕ) (β : ℂ) :
    Hilbert V →ₗ.[ℂ] Hilbert V :=
  occupationHamiltonian G J U + ((cappedDrive Q β).toLinearMap.toPMap ⊤)

theorem cappedHamiltonian_selfAdjoint (G : SimpleGraph (Option V)) (J U : ℝ) (Q : ℕ) (β : ℂ) :
    IsSelfAdjoint (cappedHamiltonian G J U Q β) := by
  let D := cappedDrive (V := V) Q β
  let P := D.toLinearMap.toPMap (⊤ : Submodule ℂ (Hilbert V))
  have hP : IsSelfAdjoint P := LinearPMap.isSelfAdjoint_toPMap_top (cappedDrive_selfAdjoint Q β)
  have hbound : P.IsRelativelyBounded (occupationHamiltonian G J U) ‖D‖ 0 :=
    D.isRelativelyBounded_toPMap le_top
  exact (occupationHamiltonian_selfAdjoint G J U).add_of_isRelativelyBounded
    hP.isFormalAdjoint hbound zero_lt_one

theorem cappedHamiltonian_domain (G : SimpleGraph (Option V)) (J U : ℝ) (Q : ℕ) (β : ℂ) :
    (cappedHamiltonian G J U Q β).domain = (occupationHamiltonian G J U).domain := by
  change (occupationHamiltonian G J U).domain ⊓ ⊤ = (occupationHamiltonian G J U).domain
  simp

private theorem totalCap_embedCore (Q : ℕ) (φ : Core V) (hQ : φ.support.sup total ≤ Q) :
    totalCap Q (embedCore φ) = embedCore φ := by
  ext n
  rw [totalCap_apply]
  split_ifs with hn
  · rfl
  · symm
    apply Finsupp.notMem_support_iff.mp
    intro h
    exact hn ((Finset.le_sup (f := total) h).trans hQ)

/-- Once Q contains the core input and its one-drive image, P_Q Vβ P_Q agrees with Vβ. -/
theorem cappedDrive_eventual_embedCore (β : ℂ) (ψ : Core V) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀,
      cappedDrive Q β (embedCore ψ) =
        embedCore (β • creation none ψ + (star β) • annihilation none ψ) := by
  let φ := β • creation none ψ + (star β) • annihilation none ψ
  refine ⟨max (ψ.support.sup total) (φ.support.sup total), ?_⟩
  intro Q hQ
  have h (x : Hilbert V) (hx : HalfNumberDomain x) (he : x = embedCore ψ) :
      driveOnHalf β x hx = embedCore φ := by
    subst x
    simp only [driveOnHalf, creationOnHalf_embedCore, annihilationOnHalf_embedCore,
      φ, map_add, map_smul]
  rw [cappedDrive_apply, h _ _ (totalCap_embedCore Q ψ ((le_max_left _ _).trans hQ)),
    totalCap_embedCore Q φ ((le_max_right _ _).trans hQ)]

/-- The common-space capped and driven Hamiltonians agree on each finite-support input
for all sufficiently large caps. -/
theorem cappedHamiltonian_eventual_embedCore (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (ψ : Core V) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀,
      cappedHamiltonian G J U Q β
        ⟨embedCore ψ, (cappedHamiltonian_domain G J U Q β).symm ▸
          embedCore_mem_occupationHamiltonian G J U ψ⟩ =
      drivenHamiltonian G J U hJ hU β
        ⟨embedCore ψ, embedCore_mem_occupationHamiltonian G J U ψ⟩ := by
  obtain ⟨Q₀, h⟩ := cappedDrive_eventual_embedCore β ψ
  refine ⟨Q₀, ?_⟩
  intro Q hQ
  let x := coreDomainMap G J U ψ
  let hx : HalfNumberDomain (embedCore ψ) := halfNumberDomain_embedCore ψ
  change occupationHamiltonian G J U x + cappedDrive Q β (embedCore ψ) =
      occupationHamiltonian G J U x + driveOnHalf β (embedCore ψ) hx
  rw [h Q hQ]
  simp only [driveOnHalf, creationOnHalf_embedCore, annihilationOnHalf_embedCore,
    map_add, map_smul]

end AbPhLean.C143DrivenDomain
