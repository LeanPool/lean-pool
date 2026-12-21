/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143HamiltonianQuadraticDomain
public import LeanPool.BoseHubbardRootIdentification.C143HilbertLadderEstimates

/-! Literal root ladders and the drive bound on the completed occupation space (B7–B9). -/

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace LinearPMap ComplexConjugate
namespace AbPhLean.C143DrivenDomain
open C143UncappedLadderCore C143OccupationHilbert C143OccupationSectorSum
  C143OccupationHamiltonian C143HamiltonianQuadraticDomain C143SectorHamiltonianClosure
  C143LiteralNumberSectors
universe u
variable {V : Type u} [Fintype V]

private theorem summable_sq {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 2) : Summable fun i => ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private theorem norm_sq_eq_tsum {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 2) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) x

private theorem norm_le_of_coord {ι : Type*} {E : ι → Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
    (x : lp E 2) (y : lp F 2) (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : ‖x‖ ≤ ‖y‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg x) (norm_nonneg y) two_ne_zero).mp
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
  exact (summable_sq x).tsum_le_tsum (fun i => by gcongr; exact h i) (summable_sq y)

/-- Literal square-root number-weight domain for the shared unbounded ladder action. -/
def HalfNumberDomain (ψ : Hilbert V) : Prop :=
  Memℓp (fun n : Occupation V => (Real.sqrt (W n) : ℂ) * ψ n) 2

/-- The actual W^(1/2) multiplier on its square-summability domain. -/
def halfWeight (ψ : Hilbert V) (hψ : HalfNumberDomain ψ) : Hilbert V :=
  ⟨fun n => (Real.sqrt (W n) : ℂ) * ψ n, hψ⟩

private theorem norm_sqrt_mul (r : ℝ) (z : ℂ) :
    ‖(Real.sqrt r : ℂ) * z‖ = Real.sqrt r * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem half_le_W (n : Occupation V) : Real.sqrt (W n) ≤ W n := by
  have hW : 1 ≤ W n := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hq := Real.sq_sqrt (show 0 ≤ W n by positivity)
  apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (show 0 ≤ W n by positivity) two_ne_zero).mp
  rw [hq]
  nlinarith

/-- The literal quadratic-number domain embeds in the half-number domain. -/
theorem halfNumberDomain_of_quadratic {ψ : Hilbert V} (hψ : QuadraticNumberDomain ψ) :
    HalfNumberDomain ψ := by
  apply hψ.mono'
  intro n
  rw [norm_sqrt_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  gcongr
  have hW : 1 ≤ W n := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact (half_le_W n).trans (by nlinarith)

theorem root_number_le {ψ : Hilbert V} (hψ : HalfNumberDomain ψ) :
    Memℓp (fun n : Occupation V => (Real.sqrt (total n : ℝ) : ℂ) * ψ n) 2 := by
  apply hψ.mono'
  intro n
  rw [norm_sqrt_mul, norm_sqrt_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (show (total n : ℝ) ≤ W n by unfold W; linarith)) (norm_nonneg _)

/-- The physical normalized-basis creation ladder on D(W^(1/2)). -/
def creationOnHalf (i : Option V) (ψ : Hilbert V) (hψ : HalfNumberDomain ψ) : Hilbert V :=
  regularizedCreation i (halfWeight ψ hψ)

/-- The physical normalized-basis annihilation ladder on D(W^(1/2)). -/
def annihilationOnHalf (i : Option V) (ψ : Hilbert V) (hψ : HalfNumberDomain ψ) : Hilbert V :=
  regularizedAnnihilation i (halfWeight ψ hψ)

theorem creationOnHalf_raise (i : Option V) (ψ : Hilbert V) (hψ : HalfNumberDomain ψ)
    (n : Occupation V) :
    creationOnHalf i ψ hψ (raiseEmb i n) = (Real.sqrt (n i + 1 : ℝ) : ℂ) * ψ n := by
  have h : (Real.sqrt (W n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (W_pos n))
  rw [creationOnHalf, raiseEmb_apply, regularizedCreation_raise]
  change _ * ((Real.sqrt (W n) : ℂ) * ψ n) = _
  rw [mul_assoc, ← mul_assoc ((Real.sqrt (W n) : ℂ)⁻¹), inv_mul_cancel₀ h, one_mul]

theorem creationOnHalf_zero (i : Option V) (ψ : Hilbert V) (hψ : HalfNumberDomain ψ)
    (n : Occupation V) (hn : n i = 0) : creationOnHalf i ψ hψ n = 0 :=
  regularizedCreation_zero_occupation i _ n hn

theorem annihilationOnHalf_apply (i : Option V) (ψ : Hilbert V) (hψ : HalfNumberDomain ψ)
    (n : Occupation V) :
    annihilationOnHalf i ψ hψ n = (Real.sqrt (n i + 1 : ℝ) : ℂ) * ψ (raiseEmb i n) := by
  have h : (Real.sqrt (W (raiseEmb i n)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (W_pos _))
  rw [annihilationOnHalf, regularizedAnnihilation_apply]
  change ((Real.sqrt (n i + 1 : ℝ) : ℂ) * (Real.sqrt (W (raiseEmb i n)) : ℂ)⁻¹) *
    ((Real.sqrt (W (raiseEmb i n)) : ℂ) * ψ (raiseEmb i n)) = _
  rw [mul_assoc, ← mul_assoc ((Real.sqrt (W (raiseEmb i n)) : ℂ)⁻¹), inv_mul_cancel₀ h, one_mul]

/-- (B8), creator estimate. -/
theorem creationOnHalf_bound (i : Option V) (ψ : Hilbert V) (hψ : HalfNumberDomain ψ) :
    ‖creationOnHalf i ψ hψ‖ ≤ ‖halfWeight ψ hψ‖ :=
  regularizedCreation_bound i _

/-- (B8), with the sharp total number weight N^(1/2) for the annihilator. -/
theorem annihilationOnHalf_bound (i : Option V) (ψ : Hilbert V) (hψ : HalfNumberDomain ψ) :
    ‖annihilationOnHalf i ψ hψ‖ ≤
      ‖(⟨fun n : Occupation V => (Real.sqrt (total n : ℝ) : ℂ) * ψ n,
        root_number_le hψ⟩ : Hilbert V)‖ := by
  let z : Hilbert V := ⟨fun n => (Real.sqrt (total n : ℝ) : ℂ) * ψ n, root_number_le hψ⟩
  change ‖annihilationOnHalf i ψ hψ‖ ≤ ‖z‖
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
  refine (summable_sq (annihilationOnHalf i ψ hψ)).tsum_le_tsum_of_inj
    (raiseEmb i) (raiseEmb i).injective (fun n _ => sq_nonneg _) ?_ (summable_sq z)
  intro n
  rw [annihilationOnHalf_apply]
  change ‖(Real.sqrt (n i + 1 : ℝ) : ℂ) * ψ (raiseEmb i n)‖ ^ 2 ≤
    ‖(Real.sqrt (total (raiseEmb i n) : ℝ) : ℂ) * ψ (raiseEmb i n)‖ ^ 2
  simp only [norm_sqrt_mul, raiseEmb_apply, total_raise, Nat.cast_add, Nat.cast_one]
  have hi : (n i : ℝ) ≤ (total n : ℝ) := by exact_mod_cast coord_le_total i n
  gcongr

/-- The literal normalized-basis ladders are adjoint in their pairings on D(W^(1/2)). -/
theorem inner_creationOnHalf (i : Option V) (x y : Hilbert V)
    (hx : HalfNumberDomain x) (hy : HalfNumberDomain y) :
    ⟪creationOnHalf i x hx, y⟫_ℂ = ⟪x, annihilationOnHalf i y hy⟫_ℂ := by
  classical
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let f : Occupation V → ℂ := fun n => ⟪creationOnHalf i x hx n, y n⟫_ℂ
  have hs : Function.support f ⊆ Set.range (raiseEmb i) := by
    intro n hn
    by_cases hz : n i = 0
    · exfalso
      exact hn (by simp [f, creationOnHalf_zero i x hx n hz])
    · exact ⟨n - Finsupp.single i 1, Finsupp.sub_add_single_one_cancel hz⟩
  change (∑' n, f n) = _
  rw [← (raiseEmb i).injective.tsum_eq hs]
  apply tsum_congr
  intro n
  change ⟪creationOnHalf i x hx (raiseEmb i n), y (raiseEmb i n)⟫_ℂ = _
  rw [creationOnHalf_raise, annihilationOnHalf_apply]
  change ⟪(Real.sqrt (n i + 1 : ℝ) : ℂ) • x n, y (raiseEmb i n)⟫_ℂ =
     ⟪x n, (Real.sqrt (n i + 1 : ℝ) : ℂ) • y (raiseEmb i n)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Shift coercivity (B7), obtained by comparing the actual sector norms. -/
theorem squareWeight_bound (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U)
    (ψ : (occupationHamiltonian G J U).domain) :
    let c := coercivityAlpha (V := V) U / 4
    let γ := coarseCoercivityGamma (V := V) J U
    ‖(⟨fun n => ((W n)^2 : ℝ) * (ψ : Hilbert V) n,
      (occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU ψ).mp ψ.property⟩ :
        Hilbert V)‖ ≤ c⁻¹ * ‖occupationHamiltonian G J U ψ + (γ : ℂ) • (ψ : Hilbert V)‖ := by
  dsimp only
  let c := coercivityAlpha (V := V) U / 4
  let γ := coarseCoercivityGamma (V := V) J U
  let z : Hilbert V := ⟨fun n => (((W n)^2 : ℝ) : ℂ) * (ψ : Hilbert V) n,
    (occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU ψ).mp ψ.property⟩
  let w := occupationHamiltonian G J U ψ + (γ : ℂ) • (ψ : Hilbert V)
  have hc : 0 < c := div_pos (block_coercivity_coefficient_pos U hU) (by norm_num)
  change ‖z‖ ≤ c⁻¹ * ‖w‖
  rw [← sectorRepr.norm_map z, ← sectorRepr.norm_map w,
    ← abs_of_nonneg (inv_nonneg.mpr hc.le), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul]
  apply norm_le_of_coord
  intro m
  have hz : sectorRepr z m = sectorWeight m • sectorRepr (ψ : Hilbert V) m := by
    apply WithLp.ofLp_injective
    funext n
    rw [sectorRepr_apply]
    change (((W n.val)^2 : ℝ) : ℂ) * (ψ : Hilbert V) n.val =
      sectorWeight m * sectorRepr (ψ : Hilbert V) m n
    rw [sectorRepr_apply]
    simp only [sectorWeight, W, n.property]
  have hw : sectorRepr w m = blockOperator m G J U (sectorRepr (ψ : Hilbert V) m) +
      (γ : ℂ) • sectorRepr (ψ : Hilbert V) m := by
    simp only [w, map_add, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      occupationHamiltonian_sector_action]
  rw [hz]
  change _ ≤ ‖((c⁻¹ : ℝ) : ℂ) • sectorRepr w m‖
  rw [norm_sectorWeight_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hc.le), hw, inv_mul_eq_div, le_div_iff₀ hc]
  calc
    _ = c * ((m : ℝ) + 1)^2 * ‖sectorRepr (ψ : Hilbert V) m‖ := by ring
    _ ≤ (c * ((m : ℝ) + 1)^2 + 1) * ‖sectorRepr (ψ : Hilbert V) m‖ := by
      nlinarith [norm_nonneg (sectorRepr (ψ : Hilbert V) m)]
    _ ≤ _ := blockOperator_shifted_norm_lower m G J U hJ hU (sectorRepr (ψ : Hilbert V) m)

private theorem halfWeight_interpolation (ψ : Hilbert V) (hψ : QuadraticNumberDomain ψ)
    (ε : ℝ) (hε : 0 < ε) :
    ‖halfWeight ψ (halfNumberDomain_of_quadratic hψ)‖ ≤
      ε * ‖(⟨fun n => (((W n)^2 : ℝ) : ℂ) * ψ n, hψ⟩ : Hilbert V)‖ + ε⁻¹ * ‖ψ‖ := by
  let z : Hilbert V := ⟨fun n => (((W n)^2 : ℝ) : ℂ) * ψ n, hψ⟩
  have hw : ‖halfWeight ψ (halfNumberDomain_of_quadratic hψ)‖ ≤
       ‖(ε : ℂ) • z + ((ε⁻¹ : ℝ) : ℂ) • ψ‖ := by
    apply norm_le_of_coord
    intro n
    change ‖(Real.sqrt (W n) : ℂ) * ψ n‖ ≤
      ‖(ε : ℂ) * ((((W n)^2 : ℝ) : ℂ) * ψ n) + ((ε⁻¹ : ℝ) : ℂ) * ψ n‖
    rw [norm_sqrt_mul, ← mul_assoc, ← add_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ε * W n ^ 2 + ε⁻¹)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (half_le_W n).trans
    by_cases hsmall : W n ≤ ε⁻¹
    · exact hsmall.trans (le_add_of_nonneg_left (by positivity))
    · have hbig : 1 ≤ ε * W n := by
        have h := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hε.le
        rwa [mul_inv_cancel₀ hε.ne'] at h
      calc
        W n = 1 * W n := (one_mul _).symm
        _ ≤ (ε * W n) * W n := mul_le_mul_of_nonneg_right hbig (W_pos n).le
        _ ≤ ε * W n ^ 2 + ε⁻¹ := by
          rw [mul_assoc, ← pow_two]
          exact le_add_of_nonneg_right (inv_nonneg.mpr hε.le)
  apply hw.trans (norm_add_le _ _ |>.trans_eq ?_)
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hε.le, abs_of_nonneg (inv_nonneg.mpr hε.le)]

/-- The literal drive contribution in Eq. (B2). -/
def driveOnHalf (β : ℂ) (ψ : Hilbert V) (hψ : HalfNumberDomain ψ) : Hilbert V :=
  β • creationOnHalf none ψ hψ + (star β) • annihilationOnHalf none ψ hψ

private theorem driveOnHalf_bound (β : ℂ) (ψ : Hilbert V) (hψ : HalfNumberDomain ψ) :
    ‖driveOnHalf β ψ hψ‖ ≤ (2 * ‖β‖) * ‖halfWeight ψ hψ‖ := by
  unfold driveOnHalf
  have hc := creationOnHalf_bound none ψ hψ
  have ha := regularizedAnnihilation_bound (V := V) none (halfWeight ψ hψ)
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, norm_star]
  change ‖β‖ * ‖creationOnHalf none ψ hψ‖ + ‖β‖ * ‖annihilationOnHalf none ψ hψ‖ ≤ _
  exact (add_le_add (mul_le_mul_of_nonneg_left hc (norm_nonneg β))
    (mul_le_mul_of_nonneg_left ha (norm_nonneg β))).trans_eq (by ring)

/-- (B9) for the physical drive and actual drift. Every relative coefficient η > 0 works. -/
theorem drive_relative_bound (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U)
    (β : ℂ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : (occupationHamiltonian G J U).domain,
      ‖driveOnHalf β (ψ : Hilbert V)
        (halfNumberDomain_of_quadratic
          ((occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU ψ).mp ψ.property))‖
      ≤ η * ‖occupationHamiltonian G J U ψ‖ + C * ‖(ψ : Hilbert V)‖ := by
  let c := coercivityAlpha (V := V) U / 4
  let γ := coarseCoercivityGamma (V := V) J U
  have hc : 0 < c := div_pos (block_coercivity_coefficient_pos U hU) (by norm_num)
  let k := 2 * ‖β‖
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let ε := η / (1 + k * c⁻¹)
  have hd : 0 < 1 + k * c⁻¹ := by positivity
  have hε : 0 < ε := div_pos hη hd
  have hcoeff : k * (ε * c⁻¹) ≤ η := by
    dsimp [ε]
    rw [mul_comm (η / _) (c⁻¹), ← mul_assoc, ← mul_div_assoc, div_le_iff₀ hd]
    linarith
  refine ⟨k * (ε * c⁻¹ * |γ| + ε⁻¹), by positivity, ?_⟩
  intro ψ
  let hD := (occupationHamiltonian_domain_iff_quadraticNumberDomain G J U hJ hU ψ).mp ψ.property
  let φ := halfWeight (ψ : Hilbert V) (halfNumberDomain_of_quadratic hD)
  let z : Hilbert V := ⟨fun n => (((W n)^2 : ℝ) : ℂ) * (ψ : Hilbert V) n, hD⟩
  let Hψ := occupationHamiltonian G J U ψ
  have hB7 : ‖z‖ ≤ c⁻¹ * (‖Hψ‖ + |γ| * ‖(ψ : Hilbert V)‖) := by
    apply (squareWeight_bound G J U hJ hU ψ).trans
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs])
  have hhalf : ‖φ‖ ≤ ε * ‖z‖ + ε⁻¹ * ‖(ψ : Hilbert V)‖ :=
    halfWeight_interpolation _ hD ε hε
  calc
    _ ≤ k * ‖φ‖ := driveOnHalf_bound _ _ _
    _ ≤ k * (ε * (c⁻¹ * (‖Hψ‖ + |γ| * ‖(ψ : Hilbert V)‖)) +
        ε⁻¹ * ‖(ψ : Hilbert V)‖) := by
      exact mul_le_mul_of_nonneg_left
        (hhalf.trans (add_le_add_left (mul_le_mul_of_nonneg_left hB7 hε.le) _)) hk
    _ = (k * (ε * c⁻¹)) * ‖Hψ‖ + (k * (ε * c⁻¹ * |γ| + ε⁻¹)) * ‖(ψ : Hilbert V)‖ := by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) _

/-- A finite occupation vector lies in the literal half-number domain. -/
theorem halfNumberDomain_embedCore (ψ : Core V) : HalfNumberDomain (embedCore ψ) := by
  unfold HalfNumberDomain
  have h : (fun n : Occupation V => (Real.sqrt (W n) : ℂ) * embedCore ψ n) =
      ⇑(embedCore (sqrtNumber ψ)) := by
    funext n
    simp [sqrtNumber]
  rw [h]
  exact lp.memℓp _

private theorem halfWeight_embedCore (ψ : Core V) (h : HalfNumberDomain (embedCore ψ)) :
    halfWeight (embedCore ψ) h = embedCore (sqrtNumber ψ) := by
  ext n
  change (Real.sqrt (W n) : ℂ) * ψ n = sqrtNumber ψ n
  simp [sqrtNumber]

private theorem invSqrt_sqrtNumber (ψ : Core V) : invSqrtNumber (sqrtNumber ψ) = ψ := by
  ext n
  have h : (Real.sqrt (W n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (W_pos n))
  simp [sqrtNumber, invSqrtNumber, h]

/-- Agreement with the existing literal finite-core creator. -/
theorem creationOnHalf_embedCore (i : Option V) (ψ : Core V)
    (h : HalfNumberDomain (embedCore ψ)) :
    creationOnHalf i (embedCore ψ) h = embedCore (creation i ψ) := by
  rw [creationOnHalf, halfWeight_embedCore, regularizedCreation_embedCore, invSqrt_sqrtNumber]

/-- Agreement with the existing literal finite-core annihilator. -/
theorem annihilationOnHalf_embedCore (i : Option V) (ψ : Core V)
    (h : HalfNumberDomain (embedCore ψ)) :
    annihilationOnHalf i (embedCore ψ) h = embedCore (annihilation i ψ) := by
  rw [annihilationOnHalf, halfWeight_embedCore, regularizedAnnihilation_embedCore,
    invSqrt_sqrtNumber]



end AbPhLean.C143DrivenDomain
