/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143OccupationHamiltonian
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The self-adjoint occupation realization extends the complete literal
normalized finite-polynomial Hamiltonian, at every finite occupation input. -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal LinearPMap
namespace AbPhLean.C143FiniteCoreHamiltonianFidelity
open C143UncappedLadderCore C143OccupationHilbert C143LiteralNumberSectors
open C143OccupationSectorSum C143SectorHamiltonianClosure C143OccupationHamiltonian
open C143ActualFiniteFock C143ActualRootAlgebra
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Decode every finite occupation vector in the actual factorial-normalized polynomial basis. -/
def decodePolynomial : Core V →ₗ[ℂ] Poly V := Finsupp.linearCombination ℂ ket

/-- Encode a source polynomial in the same normalized occupation amplitudes. -/
def encodePolynomial : Poly V →ₗ[ℂ] Core V where
  toFun p := diag normFactor p.coeff
  map_add' p q := by ext n; simp [mul_add]
  map_smul' c p := by ext n; simp [mul_left_comm]

@[simp] theorem encodePolynomial_apply (p : Poly V) (n : Occupation V) :
    encodePolynomial p n = normFactor n * p.coeff n := diag_apply _ _ _

/-- The normalized polynomial decoding and encoding are exact inverses. -/
theorem encodePolynomial_decodePolynomial (ψ : Core V) :
    encodePolynomial (decodePolynomial ψ) = ψ := by
  have heq : encodePolynomial.comp decodePolynomial = (LinearMap.id : Core V →ₗ[ℂ] Core V) := by
    apply Finsupp.lhom_ext
    intro n z
    ext k
    by_cases hkn : k = n
    · subst k
      simp [decodePolynomial, encodePolynomial_apply, ket, normFactor_nonzero]
    · have hnk : n ≠ k := Ne.symm hkn
      simp [decodePolynomial, encodePolynomial_apply, ket, hkn, hnk]
  exact LinearMap.congr_fun heq ψ

theorem encodePolynomial_injective : Function.Injective (encodePolynomial (V := V)) := by
  intro p q h
  apply MvPolynomial.ext
  intro n
  apply mul_left_cancel₀ (normFactor_nonzero n)
  exact congrArg (fun ψ : Core V => ψ n) h

theorem decodePolynomial_encodePolynomial (p : Poly V) :
    decodePolynomial (encodePolynomial p) = p := by
  apply encodePolynomial_injective
  rw [encodePolynomial_decodePolynomial]

/-- The unchanged source Hamiltonian, expressed in normalized finite occupation coordinates. -/
def coreHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) : Core V →ₗ[ℂ] Core V :=
  encodePolynomial.comp ((hamiltonian G (J : ℂ) (U : ℂ)).comp decodePolynomial)

theorem decodePolynomial_sectorCore (m : ℕ) (x : SectorHilbert V m) :
    decodePolynomial (sectorCore m x) = decodeSector x := by
  simp [sectorCore, decodePolynomial, decodeSector, map_sum]

theorem encodePolynomial_decodeSector (m : ℕ) (x : SectorHilbert V m) :
    encodePolynomial (decodeSector x) = sectorCore m x := by
  ext n
  rw [encodePolynomial_apply]
  by_cases hn : total n = m
  · let ns : Sector V m := ⟨n, hn⟩
    change normFactor ns.val * (decodeSector x).coeff ns.val = sectorCore m x ns.val
    rw [decodeSector_coeff_same, sectorCore_same]
  · rw [decodeSector_coeff_other x n hn, mul_zero, sectorCore_other x n hn]

theorem coreHamiltonian_sectorCore (G : SimpleGraph (Option V)) (J U : ℝ)
    (m : ℕ) (x : SectorHilbert V m) :
    coreHamiltonian G J U (sectorCore m x) = sectorCore m (blockOperator m G J U x) := by
  change encodePolynomial (hamiltonian G (J : ℂ) (U : ℂ)
    (decodePolynomial (sectorCore m x))) = _
  rw [decodePolynomial_sectorCore, hamiltonian_decodeSector, encodePolynomial_decodeSector]

/-- Finite occupation support implies finite exact-number-sector support. -/
theorem finite_support_sectorRepr_embedCore (ψ : Core V) :
    {m | sectorRepr (embedCore ψ) m ≠ 0}.Finite := by
  apply (ψ.support.image total).finite_toSet.subset
  intro m hm
  by_contra h
  apply hm
  apply WithLp.ofLp_injective
  funext n
  rw [sectorRepr_apply, embedCore_apply]
  change ψ n.val = 0
  apply Finsupp.notMem_support_iff.mp
  intro hn
  apply h
  exact Finset.mem_image.mpr ⟨n.val, hn, n.property⟩

/-- The pulled finite-sector domain is exactly the literal finite occupation core. -/
theorem finiteOccupationHamiltonian_domain (G : SimpleGraph (Option V)) (J U : ℝ) :
    ((finiteOccupationHamiltonian G J U).domain : Set (Hilbert V)) =
      Set.range (embedCore (V := V)) := by
  apply Set.ext
  intro ψ
  constructor
  · intro hψ
    change {m | sectorRepr ψ m ≠ 0}.Finite at hψ
    refine ⟨∑ m ∈ hψ.toFinset, sectorCore m (sectorRepr ψ m), ?_⟩
    rw [map_sum]
    ext n
    change (∑ m ∈ hψ.toFinset, sectorEmbed m (sectorRepr ψ m)) n = ψ n
    simp only [lp.coeFn_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (total n)]
    · let ns : Sector V (total n) := ⟨n, rfl⟩
      change sectorEmbed (total n) (sectorRepr ψ (total n)) ns.val = ψ ns.val
      rw [sectorEmbed_same, sectorRepr_apply]
    · intro m hm hmn
      exact sectorEmbed_other _ n hmn.symm
    · intro hn
      have hmzero : sectorRepr ψ (total n) = 0 := by
        by_contra hm
        exact hn (hψ.mem_toFinset.mpr hm)
      simp only [hmzero, map_zero, lp.coeFn_zero, Pi.zero_apply]
  · rintro ⟨φ, rfl⟩
    exact finite_support_sectorRepr_embedCore φ

/-- The complete finite occupation core lies in the actual self-adjoint domain. -/
theorem embedCore_mem_occupationHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ)
    (ψ : Core V) : embedCore ψ ∈ (occupationHamiltonian G J U).domain := by
  change sectorRepr (embedCore ψ) ∈ (sectorHamiltonian G J U).domain
  exact (finiteHamiltonian G J U).le_closure.1 (finite_support_sectorRepr_embedCore ψ)

/-- Literal finite occupation inclusion with its proved closed-operator domain membership. -/
def coreDomainMap (G : SimpleGraph (Option V)) (J U : ℝ) :
    Core V →ₗ[ℂ] (occupationHamiltonian G J U).domain where
  toFun ψ := ⟨embedCore ψ, embedCore_mem_occupationHamiltonian G J U ψ⟩
  map_add' ψ φ := Subtype.ext (embedCore.map_add ψ φ)
  map_smul' c ψ := Subtype.ext (embedCore.map_smul c ψ)

/-- The self-adjoint Hamiltonian restricted to its complete finite occupation core. -/
def occupationCoreAction (G : SimpleGraph (Option V)) (J U : ℝ) :
    Core V →ₗ[ℂ] Hilbert V := (occupationHamiltonian G J U).toFun.comp (coreDomainMap G J U)

@[simp] theorem sectorRepr_sectorEmbed (m : ℕ) (x : SectorHilbert V m) :
    sectorRepr (sectorEmbed m x) = lp.single 2 m x := by
  rw [← sectorRepr_symm_single, LinearIsometryEquiv.apply_symm_apply]

theorem occupationCoreAction_sectorCore (G : SimpleGraph (Option V)) (J U : ℝ)
    (m : ℕ) (x : SectorHilbert V m) :
    occupationCoreAction G J U (sectorCore m x) =
      sectorEmbed m (blockOperator m G J U x) := by
  apply sectorRepr.injective
  apply Subtype.ext
  funext k
  change sectorRepr (occupationHamiltonian G J U (coreDomainMap G J U (sectorCore m x))) k = _
  rw [occupationHamiltonian_sector_action]
  change blockOperator k G J U (sectorRepr (sectorEmbed m x) k) = _
  rw [sectorRepr_sectorEmbed, sectorRepr_sectorEmbed]
  simp only [lp.single_apply]
  exact Pi.apply_single (fun k => blockOperator k G J U) (by simp) m x k

/-- Full finite-core source fidelity as an equality of linear maps. -/
theorem occupationCoreAction_eq (G : SimpleGraph (Option V)) (J U : ℝ) :
    occupationCoreAction G J U = embedCore.comp (coreHamiltonian G J U) := by
  apply Finsupp.lhom_ext
  intro n z
  obtain ⟨x, hx⟩ := single_mem_sectorRange n z
  have hcore : sectorCore (total n) x = Finsupp.single n z := by
    apply embedCore_injective
    have hs : (lp.single 2 n z : Hilbert V) = embedCore (Finsupp.single n z) := by
      ext k
      simp [lp.single_apply, Pi.single_apply]
    exact hx.trans hs
  rw [← hcore, occupationCoreAction_sectorCore]
  change sectorEmbed (total n) (blockOperator (total n) G J U x) =
    embedCore (coreHamiltonian G J U (sectorCore (total n) x))
  rw [coreHamiltonian_sectorCore]
  rfl

/-- The actual closed realization agrees with the unchanged polynomial Hamiltonian
on every finite occupation vector, including vectors spanning several sectors. -/
theorem occupationHamiltonian_embedCore (G : SimpleGraph (Option V)) (J U : ℝ)
    (ψ : Core V) :
    occupationHamiltonian G J U
      ⟨embedCore ψ, embedCore_mem_occupationHamiltonian G J U ψ⟩ =
    embedCore (encodePolynomial (hamiltonian G (J : ℂ) (U : ℂ) (decodePolynomial ψ))) := by
  exact LinearMap.congr_fun (occupationCoreAction_eq G J U) ψ

/-- Equivalent source-facing formulation for every original polynomial input. -/
theorem occupationHamiltonian_encodePolynomial (G : SimpleGraph (Option V)) (J U : ℝ)
    (p : Poly V) :
    occupationHamiltonian G J U
      ⟨embedCore (encodePolynomial p),
        embedCore_mem_occupationHamiltonian G J U (encodePolynomial p)⟩ =
      embedCore (encodePolynomial (hamiltonian G (J : ℂ) (U : ℂ) p)) := by
  simpa only [decodePolynomial_encodePolynomial] using
    occupationHamiltonian_embedCore G J U (encodePolynomial p)

end AbPhLean.C143FiniteCoreHamiltonianFidelity
