/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143SectorGrowth
public import LeanPool.BoseHubbardRootIdentification.C143FiniteCoreHamiltonianFidelity

/-! The concrete closed Bose–Hubbard Hamiltonian has exactly the literal W² domain.
This uses actual sector bounds, not a quadratic-domain premise or definition. -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal LinearPMap
namespace AbPhLean.C143HamiltonianQuadraticDomain
open C143UncappedLadderCore C143OccupationHilbert C143LiteralNumberSectors
open C143OccupationSectorSum C143SectorHamiltonianClosure C143OccupationHamiltonian
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The literal number weight W=N+1, squared in the original occupation coordinates. -/
def QuadraticNumberDomain (ψ : Hilbert V) : Prop :=
  Memℓp (fun n : Occupation V => (((W n)^2 : ℝ) : ℂ) * ψ n) 2

/-- W² is scalar (m+1)² on the actual exact-number sector m. -/
def sectorWeight (m : ℕ) : ℂ := (((m:ℝ)+1)^2 : ℝ)

theorem norm_sectorWeight_smul (m : ℕ) (x : SectorHilbert V m) :
    ‖sectorWeight m • x‖ = ((m:ℝ)+1)^2 * ‖x‖ := by
  simp only [sectorWeight, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ((m:ℝ)+1))]

/-- Literal occupation and actual unitary number-sector weighted domains coincide. -/
theorem quadraticNumberDomain_iff_sectorWeight (ψ : Hilbert V) :
    QuadraticNumberDomain ψ ↔
      Memℓp (fun m => sectorWeight m • sectorRepr ψ m) 2 := by
  constructor
  · intro hψ
    let φ : Hilbert V := ⟨fun n => (((W n)^2 : ℝ) : ℂ) * ψ n, hψ⟩
    have he : (fun m => sectorWeight m • sectorRepr ψ m) = ⇑(sectorRepr φ) := by
      funext m
      apply WithLp.ofLp_injective
      funext n
      rw [sectorRepr_apply]
      change sectorWeight m * sectorRepr ψ m n = (((W n.val)^2 : ℝ) : ℂ) * ψ n.val
      rw [sectorRepr_apply]
      simp only [sectorWeight, W, n.property]
    rw [he]
    exact lp.memℓp _
  · intro hψ
    let η : SectorSum V := ⟨fun m => sectorWeight m • sectorRepr ψ m, hψ⟩
    let φ : Hilbert V := sectorRepr.symm η
    have he (n : Occupation V) : φ n = (((W n)^2 : ℝ) : ℂ) * ψ n := by
      let ns : Sector V (total n) := ⟨n, rfl⟩
      have hc := sectorRepr_apply φ (total n) ns
      have hrepr : sectorRepr φ = η := LinearIsometryEquiv.apply_symm_apply _ _
      rw [hrepr] at hc
      change sectorWeight (total n) * sectorRepr ψ (total n) ns = φ n at hc
      rw [sectorRepr_apply] at hc
      simpa only [sectorWeight, W] using hc.symm
    change Memℓp (fun n : Occupation V => (((W n)^2 : ℝ) : ℂ) * ψ n) 2
    convert lp.memℓp φ using 1
    funext n
    exact (he n).symm

/-- The already constructed graph domain is equivalently square-summability of
its literal block outputs; the input sector norm is already summable. -/
theorem occupationHamiltonian_domain_iff_block_memℓp
    (G : SimpleGraph (Option V)) (J U : ℝ) (ψ : Hilbert V) :
    ψ ∈ (occupationHamiltonian G J U).domain ↔
      Memℓp (fun m => blockOperator m G J U (sectorRepr ψ m)) 2 := by
  rw [occupationHamiltonian_domain]
  have hbase : Summable (fun m => ‖sectorRepr ψ m‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (sectorRepr ψ)).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  constructor
  · intro h
    exact h.of_nonneg_of_le (fun m => sq_nonneg _)
      (fun m => le_add_of_nonneg_left (sq_nonneg ‖sectorRepr ψ m‖))
  · intro h
    exact hbase.add h


/-- Concrete upper growth gives the weighted-number-domain to Hamiltonian-domain direction. -/
theorem block_memℓp_of_sectorWeight (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 ≤ U) (ψ : Hilbert V)
    (hψ : Memℓp (fun m => sectorWeight m • sectorRepr ψ m) 2) :
    Memℓp (fun m => blockOperator m G J U (sectorRepr ψ m)) 2 := by
  let C := J * (siteCount V)^2 + U/2
  apply (hψ.norm.const_smul C).mono
  intro m
  change ‖blockOperator m G J U (sectorRepr ψ m)‖ ≤ C * ‖sectorWeight m • sectorRepr ψ m‖
  rw [norm_sectorWeight_smul]
  simpa only [C, mul_assoc] using blockOperator_norm_le m G J U hJ hU (sectorRepr ψ m)

/-- Concrete shifted coercivity gives the Hamiltonian-domain to literal W² direction. -/
theorem sectorWeight_memℓp_of_block (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (ψ : Hilbert V)
    (hψ : Memℓp (fun m => blockOperator m G J U (sectorRepr ψ m)) 2) :
    Memℓp (fun m => sectorWeight m • sectorRepr ψ m) 2 := by
  let a := coercivityAlpha (V := V) U
  let c := a/4
  let γ := coarseCoercivityGamma (V := V) J U
  have ha : 0 < a := block_coercivity_coefficient_pos U hU
  have hc : 0 < c := by dsimp [c]; positivity
  have hshift : Memℓp (fun m => blockOperator m G J U (sectorRepr ψ m) +
      (γ : ℂ) • sectorRepr ψ m) 2 :=
    hψ.add ((lp.memℓp (sectorRepr ψ)).const_smul (γ : ℂ))
  apply (hshift.norm.const_smul c⁻¹).mono
  intro m
  change ‖sectorWeight m • sectorRepr ψ m‖ ≤ c⁻¹ *
    ‖blockOperator m G J U (sectorRepr ψ m) + (γ : ℂ) • sectorRepr ψ m‖
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hc).mpr
  rw [norm_sectorWeight_smul]
  calc
    _ = c * ((m:ℝ)+1)^2 * ‖sectorRepr ψ m‖ := by ring
    _ ≤ (c * ((m:ℝ)+1)^2 + 1) * ‖sectorRepr ψ m‖ := by
      nlinarith [norm_nonneg (sectorRepr ψ m)]
    _ ≤ _ := blockOperator_shifted_norm_lower m G J U hJ hU (sectorRepr ψ m)

/-- The actual closed Hamiltonian's maximal graph domain is precisely D(W²). -/
theorem occupationHamiltonian_domain_iff_quadraticNumberDomain
    (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (ψ : Hilbert V) :
    ψ ∈ (occupationHamiltonian G J U).domain ↔ QuadraticNumberDomain ψ := by
  rw [occupationHamiltonian_domain_iff_block_memℓp, quadraticNumberDomain_iff_sectorWeight]
  exact ⟨sectorWeight_memℓp_of_block G J U hJ hU ψ,
    block_memℓp_of_sectorWeight G J U hJ hU.le ψ⟩

/-- Source-facing literal occupation version: E₂ is a weighted ℓ² condition,
independently defined from the Hamiltonian and proved equal to its domain. -/
theorem occupationHamiltonian_domain_eq_E2
    (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) :
    ((occupationHamiltonian G J U).domain : Set (Hilbert V)) =
      {ψ | Memℓp (fun n : Occupation V => (((W n)^2 : ℝ) : ℂ) * ψ n) 2} := by
  ext ψ
  exact occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU ψ


end AbPhLean.C143HamiltonianQuadraticDomain
