/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.CovariantSpinors

/-!
# non-forward Gordon identity

The tensor operator is defined from the commutator of the gamma operators
already derived from the cube.  The non-forward identity is then a Clifford
algebra consequence for independently chosen incoming and outgoing momenta.
No electromagnetic field, form factor, or value of `g` is assumed.
-/

@[expose] public section


namespace LeanDirac

noncomputable section
open BigOperators Complex

def covariantSpinorSigma (mu nu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    (I / 2) *
      (covariantSpinorGamma mu (covariantSpinorGamma nu z) component -
        covariantSpinorGamma nu (covariantSpinorGamma mu z) component)

def covariantSpinorLeftOnShell
    (mass energy px py pz : ℝ) (left : CubicalCell4) : Prop :=
  ∀ w : CubicalCell4,
    covariantSpinorDiracBilinear left (covariantSpinorMomentumSlash energy px py pz) w =
      (mass : ℂ) * covariantSpinorDiracBilinear left (fun z => z) w

def covariantSpinorRightOnShell
    (mass energy px py pz : ℝ) (right : CubicalCell4) : Prop :=
  covariantSpinorMomentumSlash energy px py pz right =
    fun component => (mass : ℂ) * right component

theorem covariant_spinor_nonforward_clifford_identity
    (outEnergy outPx outPy outPz inEnergy inPx inPy inPz : ℝ)
    (mu : Fin 4) (z : CubicalCell4) :
    (fun component =>
      covariantSpinorMomentumSlash outEnergy outPx outPy outPz
          (covariantSpinorGamma mu z) component +
        covariantSpinorGamma mu
          (covariantSpinorMomentumSlash inEnergy inPx inPy inPz z) component) =
    (fun component =>
      ((covariantSpinorContravariantMomentum outEnergy outPx outPy outPz mu +
          covariantSpinorContravariantMomentum inEnergy inPx inPy inPz mu : ℝ) : ℂ) *
          z component +
        ∑ nu : Fin 4,
          I * ((covariantSpinorCovariantMomentum outEnergy outPx outPy outPz nu -
            covariantSpinorCovariantMomentum inEnergy inPx inPy inPz nu : ℝ) : ℂ) *
              covariantSpinorSigma mu nu z component) := by
  funext component
  fin_cases mu <;> fin_cases component <;>
    simp [covariantSpinorMomentumSlash, covariantSpinorContravariantMomentum,
      covariantSpinorCovariantMomentum, covariantSpinorGamma, covariantSpinorSigma,
      cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      Fin.sum_univ_four] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem covariant_spinor_positive_spinor_right_on_shell
    (mass energy px py pz : ℝ)
    (hdenom : energy + mass ≠ 0)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (spin : Fin 2) :
    covariantSpinorRightOnShell mass energy px py pz
      (covariantSpinorPositiveSpinor mass energy px py pz spin) := by
  have h := covariant_spinor_positive_spinor_covariant_equation
    mass energy px py pz hdenom hshell spin
  funext component
  have hc := congrFun h component
  exact sub_eq_zero.mp hc

theorem covariant_spinor_bilinear_dirac_residual_is_hamiltonian_residual
    (mass energy px py pz : ℝ) (left right : CubicalCell4) :
    covariantSpinorDiracBilinear left (covariantSpinorMomentumSlash energy px py pz) right -
        (mass : ℂ) * covariantSpinorDiracBilinear left (fun z => z) right =
      cubicalCell4Inner left (fun component =>
        (energy : ℂ) * right component -
          freeFermionContinuumHamiltonian mass px py pz right component) := by
  simp [covariantSpinorDiracBilinear, covariantSpinorDiracAdjointComponent,
    covariantSpinorMomentumSlash, covariantSpinorCovariantMomentum, covariantSpinorGamma,
    cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
    freeFermionContinuumHamiltonian, cubicalCell4Inner,
    cubicalStandardHamiltonian, cubicalStandardSpatial,
    cubicalStandardBeta, cubicalStandardAlphaX,
    cubicalStandardAlphaY, cubicalStandardAlphaZ,
    Fin.sum_univ_four]
  ring

theorem covariant_spinor_positive_spinor_left_on_shell
    (mass energy px py pz : ℝ)
    (hdenom : energy + mass ≠ 0)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (spin : Fin 2) :
    covariantSpinorLeftOnShell mass energy px py pz
      (covariantSpinorPositiveSpinor mass energy px py pz spin) := by
  intro w
  let u := covariantSpinorPositiveSpinor mass energy px py pz spin
  have heigen :
      freeFermionContinuumHamiltonian mass px py pz u =
        fun component => (energy : ℂ) * u component := by
    exact normalized_positive_frequency_is_energy_eigenstate
      mass energy px py pz hdenom hshell (covariantSpinorTwoChannelBasis spin)
  have hhermitian := free_fermion_continuum_hamiltonian_is_hermitian
    mass px py pz u w
  have hinnerEigen :
      cubicalCell4Inner u (freeFermionContinuumHamiltonian mass px py pz w) =
        (energy : ℂ) * cubicalCell4Inner u w := by
    calc
      _ = cubicalCell4Inner
          (freeFermionContinuumHamiltonian mass px py pz u) w := hhermitian
      _ = cubicalCell4Inner
          (fun component => (energy : ℂ) * u component) w := by rw [heigen]
      _ = (energy : ℂ) * cubicalCell4Inner u w := by
        simp [cubicalCell4Inner, Fin.sum_univ_four]
        ring
  have hresidualInner :
      cubicalCell4Inner u (fun component =>
        (energy : ℂ) * w component -
          freeFermionContinuumHamiltonian mass px py pz w component) = 0 := by
    calc
      _ = (energy : ℂ) * cubicalCell4Inner u w -
          cubicalCell4Inner u
            (freeFermionContinuumHamiltonian mass px py pz w) := by
              simp [cubicalCell4Inner, Fin.sum_univ_four]
              ring
      _ = 0 := by rw [hinnerEigen]; ring
  have hbridge := covariant_spinor_bilinear_dirac_residual_is_hamiltonian_residual
    mass energy px py pz u w
  rw [hresidualInner] at hbridge
  exact sub_eq_zero.mp hbridge

theorem covariant_spinor_nonforward_gordon_identity
    (mass outEnergy outPx outPy outPz inEnergy inPx inPy inPz : ℝ)
    (left right : CubicalCell4) (mu : Fin 4)
    (hleft : covariantSpinorLeftOnShell mass outEnergy outPx outPy outPz left)
    (hright : covariantSpinorRightOnShell mass inEnergy inPx inPy inPz right) :
    (2 * mass : ℂ) * covariantSpinorDiracBilinear left (covariantSpinorGamma mu) right =
      ((covariantSpinorContravariantMomentum outEnergy outPx outPy outPz mu +
          covariantSpinorContravariantMomentum inEnergy inPx inPy inPz mu : ℝ) : ℂ) *
        covariantSpinorDiracBilinear left (fun z => z) right +
      ∑ nu : Fin 4,
        I * ((covariantSpinorCovariantMomentum outEnergy outPx outPy outPz nu -
          covariantSpinorCovariantMomentum inEnergy inPx inPy inPz nu : ℝ) : ℂ) *
            covariantSpinorDiracBilinear left (covariantSpinorSigma mu nu) right := by
  have hL := hleft (covariantSpinorGamma mu right)
  have hL' :
      covariantSpinorDiracBilinear left
          (covariantSpinorMomentumSlash outEnergy outPx outPy outPz)
          (covariantSpinorGamma mu right) =
        (mass : ℂ) * covariantSpinorDiracBilinear left (covariantSpinorGamma mu) right := by
    simpa [covariantSpinorDiracBilinear] using hL
  have hrightGamma :
      covariantSpinorDiracBilinear left (covariantSpinorGamma mu)
          (covariantSpinorMomentumSlash inEnergy inPx inPy inPz right) =
        (mass : ℂ) * covariantSpinorDiracBilinear left (covariantSpinorGamma mu) right := by
    rw [hright]
    fin_cases mu <;>
      simp [covariantSpinorDiracBilinear, covariantSpinorGamma, cubicalGammaTime,
        cubicalGammaSpace, cubicalAlpha, cubicalStandardBeta,
        cubicalStandardAlphaX, cubicalStandardAlphaY,
        cubicalStandardAlphaZ, Fin.sum_univ_four] <;> ring
  have hraw := covariant_spinor_nonforward_clifford_identity
    outEnergy outPx outPy outPz inEnergy inPx inPy inPz mu right
  have hrawB := congrArg
    (fun w : CubicalCell4 => covariantSpinorDiracBilinear left (fun z => z) w) hraw
  calc
    (2 * mass : ℂ) * covariantSpinorDiracBilinear left (covariantSpinorGamma mu) right =
        covariantSpinorDiracBilinear left
            (covariantSpinorMomentumSlash outEnergy outPx outPy outPz)
            (covariantSpinorGamma mu right) +
          covariantSpinorDiracBilinear left (covariantSpinorGamma mu)
            (covariantSpinorMomentumSlash inEnergy inPx inPy inPz right) := by
              rw [hL', hrightGamma]
              ring
    _ = covariantSpinorDiracBilinear left (fun z => z)
        (fun component =>
          covariantSpinorMomentumSlash outEnergy outPx outPy outPz
              (covariantSpinorGamma mu right) component +
            covariantSpinorGamma mu
              (covariantSpinorMomentumSlash inEnergy inPx inPy inPz right) component) := by
          simp [covariantSpinorDiracBilinear, Fin.sum_univ_four]
          ring
    _ = covariantSpinorDiracBilinear left (fun z => z)
        (fun component =>
          ((covariantSpinorContravariantMomentum outEnergy outPx outPy outPz mu +
              covariantSpinorContravariantMomentum inEnergy inPx inPy inPz mu : ℝ) : ℂ) *
              right component +
            ∑ nu : Fin 4,
              I * ((covariantSpinorCovariantMomentum outEnergy outPx outPy outPz nu -
                covariantSpinorCovariantMomentum inEnergy inPx inPy inPz nu : ℝ) : ℂ) *
                  covariantSpinorSigma mu nu right component) := hrawB
    _ = _ := by
      simp [covariantSpinorDiracBilinear, Fin.sum_univ_four]
      ring

theorem covariant_spinor_nonforward_gordon_for_native_spinors
    (mass outEnergy outPx outPy outPz inEnergy inPx inPy inPz : ℝ)
    (outSpin inSpin : Fin 2) (mu : Fin 4)
    (houtDenom : outEnergy + mass ≠ 0)
    (houtShell : outEnergy ^ 2 = mass ^ 2 + outPx ^ 2 + outPy ^ 2 + outPz ^ 2)
    (hinDenom : inEnergy + mass ≠ 0)
    (hinShell : inEnergy ^ 2 = mass ^ 2 + inPx ^ 2 + inPy ^ 2 + inPz ^ 2) :
    (2 * mass : ℂ) *
        covariantSpinorDiracBilinear
          (covariantSpinorPositiveSpinor mass outEnergy outPx outPy outPz outSpin)
          (covariantSpinorGamma mu)
          (covariantSpinorPositiveSpinor mass inEnergy inPx inPy inPz inSpin) =
      ((covariantSpinorContravariantMomentum outEnergy outPx outPy outPz mu +
          covariantSpinorContravariantMomentum inEnergy inPx inPy inPz mu : ℝ) : ℂ) *
        covariantSpinorDiracBilinear
          (covariantSpinorPositiveSpinor mass outEnergy outPx outPy outPz outSpin)
          (fun z => z)
          (covariantSpinorPositiveSpinor mass inEnergy inPx inPy inPz inSpin) +
      ∑ nu : Fin 4,
        I * ((covariantSpinorCovariantMomentum outEnergy outPx outPy outPz nu -
          covariantSpinorCovariantMomentum inEnergy inPx inPy inPz nu : ℝ) : ℂ) *
            covariantSpinorDiracBilinear
              (covariantSpinorPositiveSpinor mass outEnergy outPx outPy outPz outSpin)
              (covariantSpinorSigma mu nu)
              (covariantSpinorPositiveSpinor mass inEnergy inPx inPy inPz inSpin) := by
  exact covariant_spinor_nonforward_gordon_identity
    mass outEnergy outPx outPy outPz inEnergy inPx inPy inPz
    (covariantSpinorPositiveSpinor mass outEnergy outPx outPy outPz outSpin)
    (covariantSpinorPositiveSpinor mass inEnergy inPx inPy inPz inSpin) mu
    (covariant_spinor_positive_spinor_left_on_shell
      mass outEnergy outPx outPy outPz houtDenom houtShell outSpin)
    (covariant_spinor_positive_spinor_right_on_shell
      mass inEnergy inPx inPy inPz hinDenom hinShell inSpin)

structure NonforwardGordonCertificate : Prop where
  clifford : ∀ outEnergy outPx outPy outPz inEnergy inPx inPy inPz mu z,
    (fun component =>
      covariantSpinorMomentumSlash outEnergy outPx outPy outPz
          (covariantSpinorGamma mu z) component +
        covariantSpinorGamma mu
          (covariantSpinorMomentumSlash inEnergy inPx inPy inPz z) component) =
    (fun component =>
      ((covariantSpinorContravariantMomentum outEnergy outPx outPy outPz mu +
          covariantSpinorContravariantMomentum inEnergy inPx inPy inPz mu : ℝ) : ℂ) *
          z component +
        ∑ nu : Fin 4,
          I * ((covariantSpinorCovariantMomentum outEnergy outPx outPy outPz nu -
            covariantSpinorCovariantMomentum inEnergy inPx inPy inPz nu : ℝ) : ℂ) *
              covariantSpinorSigma mu nu z component)
  gordon : ∀ mass outEnergy outPx outPy outPz inEnergy inPx inPy inPz
      left right mu,
    covariantSpinorLeftOnShell mass outEnergy outPx outPy outPz left →
    covariantSpinorRightOnShell mass inEnergy inPx inPy inPz right →
    (2 * mass : ℂ) * covariantSpinorDiracBilinear left (covariantSpinorGamma mu) right =
      ((covariantSpinorContravariantMomentum outEnergy outPx outPy outPz mu +
          covariantSpinorContravariantMomentum inEnergy inPx inPy inPz mu : ℝ) : ℂ) *
        covariantSpinorDiracBilinear left (fun z => z) right +
      ∑ nu : Fin 4,
        I * ((covariantSpinorCovariantMomentum outEnergy outPx outPy outPz nu -
          covariantSpinorCovariantMomentum inEnergy inPx inPy inPz nu : ℝ) : ℂ) *
            covariantSpinorDiracBilinear left (covariantSpinorSigma mu nu) right
  nativeLeftOnShell : ∀ mass energy px py pz,
    energy + mass ≠ 0 →
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 → ∀ spin,
      covariantSpinorLeftOnShell mass energy px py pz
        (covariantSpinorPositiveSpinor mass energy px py pz spin)
  nativeGordon : ∀ (mass outEnergy outPx outPy outPz
      inEnergy inPx inPy inPz : ℝ),
    ∀ (outSpin inSpin : Fin 2) (mu : Fin 4),
    outEnergy + mass ≠ 0 →
    outEnergy ^ 2 = mass ^ 2 + outPx ^ 2 + outPy ^ 2 + outPz ^ 2 →
    inEnergy + mass ≠ 0 →
    inEnergy ^ 2 = mass ^ 2 + inPx ^ 2 + inPy ^ 2 + inPz ^ 2 →
    (2 * mass : ℂ) *
        covariantSpinorDiracBilinear
          (covariantSpinorPositiveSpinor mass outEnergy outPx outPy outPz outSpin)
          (covariantSpinorGamma mu)
          (covariantSpinorPositiveSpinor mass inEnergy inPx inPy inPz inSpin) =
      ((covariantSpinorContravariantMomentum outEnergy outPx outPy outPz mu +
          covariantSpinorContravariantMomentum inEnergy inPx inPy inPz mu : ℝ) : ℂ) *
        covariantSpinorDiracBilinear
          (covariantSpinorPositiveSpinor mass outEnergy outPx outPy outPz outSpin)
          (fun z => z)
          (covariantSpinorPositiveSpinor mass inEnergy inPx inPy inPz inSpin) +
      ∑ nu : Fin 4,
        I * ((covariantSpinorCovariantMomentum outEnergy outPx outPy outPz nu -
          covariantSpinorCovariantMomentum inEnergy inPx inPy inPz nu : ℝ) : ℂ) *
            covariantSpinorDiracBilinear
              (covariantSpinorPositiveSpinor mass outEnergy outPx outPy outPz outSpin)
              (covariantSpinorSigma mu nu)
              (covariantSpinorPositiveSpinor mass inEnergy inPx inPy inPz inSpin)

theorem covariant_spinor_nonforward_gordon : NonforwardGordonCertificate where
  clifford := covariant_spinor_nonforward_clifford_identity
  gordon := covariant_spinor_nonforward_gordon_identity
  nativeLeftOnShell := covariant_spinor_positive_spinor_left_on_shell
  nativeGordon := covariant_spinor_nonforward_gordon_for_native_spinors

end
end LeanDirac
