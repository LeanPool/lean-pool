/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Adapted from gpartin/LeanDiracDerivation at commit
ea09b8d244c8fc1297cb4b805ba5a955347c32aa.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license. See the existing project MIT notice.
-/
module

public import LeanPool.LatticeDiracDerivation.CompleteDiracDerivation
public import LeanPool.LatticeDiracDerivation.FlavorClassification
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dirac.ThreeOne

/-!
# Independent Tau Ceti free Dirac endpoint

The two native cube sectors share the same standard grading and transport
operators. Tau Ceti independently defines its gamma matrices in two Weyl
summands, with spatial index order (2,3,1). The reversible sum and difference
of upper and lower standard components intertwines the two conventions.
The resulting imported equation acts on the native continuum readout.
-/

@[expose] public section

noncomputable section
namespace LeanDirac.TauCetiComparison

open Complex Matrix

/-- The independent four-component Weyl-style spinor carrier. -/
abbrev WeylCell := (Fin 2 ⊕ Fin 2) → ℂ

/-- Map the actual native spinor to the sum and difference Weyl coordinates. -/
def toWeyl (z : CubicalCell4) : WeylCell
  | Sum.inl i => ![z 0 + z 2, z 1 + z 3] i
  | Sum.inr i => ![z 0 - z 2, z 1 - z 3] i

/-- The inverse change of basis from Weyl coordinates to the native spinor. -/
def fromWeyl (w : WeylCell) : CubicalCell4 :=
  ![(w (.inl 0) + w (.inr 0)) / 2, (w (.inl 1) + w (.inr 1)) / 2,
    (w (.inl 0) - w (.inr 0)) / 2, (w (.inl 1) - w (.inr 1)) / 2]

theorem from_to (z : CubicalCell4) : fromWeyl (toWeyl z) = z := by
  funext j
  fin_cases j <;> simp [fromWeyl, toWeyl]

theorem to_from (w : WeylCell) : toWeyl (fromWeyl w) = w := by
  funext j
  rcases j with i | i <;> fin_cases i <;> simp [fromWeyl, toWeyl] <;> ring

theorem toWeyl_injective : Function.Injective toWeyl := by
  intro x y h
  rw [← from_to x, ← from_to y, h]

/-- Match the native spatial-axis labels to the independent gamma-matrix labels. -/
def spatialIndex (a : Fin 3) : Fin 4 := ![2, 3, 1] a

theorem gamma_time (z : CubicalCell4) :
    (TauCeti.diracGamma 0).mulVec (toWeyl z) = toWeyl (cubicalGammaTime z) := by
  rw [TauCeti.diracGamma_zero]
  funext j
  rcases j with i | i <;> fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks, Matrix.one_apply, toWeyl, cubicalGammaTime, cubicalStandardBeta]
  all_goals ring

theorem gamma_space (a : Fin 3) (z : CubicalCell4) :
    (TauCeti.diracGamma (spatialIndex a)).mulVec (toWeyl z) =
      toWeyl (cubicalGammaSpace a z) := by
  fin_cases a
  · change (TauCeti.diracGamma 2).mulVec (toWeyl z) = _
    rw [TauCeti.diracGamma_two]
    funext j
    rcases j with i | i <;> fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.fromBlocks, toWeyl, cubicalGammaSpace, cubicalGammaTime, cubicalAlpha,
        cubicalStandardBeta, cubicalStandardAlphaX] <;> ring
  · change (TauCeti.diracGamma 3).mulVec (toWeyl z) = _
    rw [TauCeti.diracGamma_three]
    funext j
    rcases j with i | i <;> fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.fromBlocks, toWeyl, cubicalGammaSpace, cubicalGammaTime, cubicalAlpha,
        cubicalStandardBeta, cubicalStandardAlphaY] <;> ring
  · change (TauCeti.diracGamma 1).mulVec (toWeyl z) = _
    rw [TauCeti.diracGamma_one]
    funext j
    rcases j with i | i <;> fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.fromBlocks, toWeyl, cubicalGammaSpace, cubicalGammaTime, cubicalAlpha,
        cubicalStandardBeta, cubicalStandardAlphaZ] <;> ring

/-- Imported Hamiltonian written in the independent Weyl gamma matrices. -/
def externalHamiltonian (m px py pz : ℂ) (w : WeylCell) : WeylCell :=
  (TauCeti.diracGamma 0).mulVec (fun j => m * w j +
    px * (TauCeti.diracGamma 2).mulVec w j +
    py * (TauCeti.diracGamma 3).mulVec w j +
    pz * (TauCeti.diracGamma 1).mulVec w j)

/-- The native Hamiltonian intertwines with the imported gamma product on
every four-component vector, without assuming an energy eigenstate. -/
theorem hamiltonian_eq (m px py pz : ℂ) (z : CubicalCell4) :
    externalHamiltonian m px py pz (toWeyl z) =
      toWeyl (cubicalStandardHamiltonian m px py pz z) := by
  unfold externalHamiltonian
  have h0 := gamma_space 0 z
  have h1 := gamma_space 1 z
  have h2 := gamma_space 2 z
  change (TauCeti.diracGamma 2).mulVec (toWeyl z) = _ at h0
  change (TauCeti.diracGamma 3).mulVec (toWeyl z) = _ at h1
  change (TauCeti.diracGamma 1).mulVec (toWeyl z) = _ at h2
  rw [h0, h1, h2]
  let r : CubicalCell4 := fun j => m * z j + px * cubicalGammaSpace 0 z j +
    py * cubicalGammaSpace 1 z j + pz * cubicalGammaSpace 2 z j
  have hr : (fun j => m * toWeyl z j +
      px * toWeyl (cubicalGammaSpace 0 z) j +
      py * toWeyl (cubicalGammaSpace 1 z) j +
      pz * toWeyl (cubicalGammaSpace 2 z) j) = toWeyl r := by
    funext j
    rcases j with i | i <;> fin_cases i <;> simp [toWeyl, r]
    all_goals ring
  rw [hr, gamma_time]
  congr 1
  funext j
  fin_cases j <;>
    simp [r, cubicalStandardHamiltonian, cubicalStandardSpatial, cubicalGammaSpace,
      cubicalGammaTime, cubicalAlpha, cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ]
  all_goals ring

/-- Each of the exhaustive native cube copies intertwines with the same
imported four-component Hamiltonian, on every Weyl vector. -/
theorem both_native_hamiltonians (m px py pz : ℂ) (w : WeylCell) :
    cubicalNativeHamiltonian m px py pz (cubicalDiracEmbedPlus (fromWeyl w)) =
      cubicalDiracEmbedPlus (fromWeyl (externalHamiltonian m px py pz w)) ∧
    cubicalNativeHamiltonian m px py pz (cubicalDiracEmbedMinus (fromWeyl w)) =
      cubicalDiracEmbedMinus (fromWeyl (externalHamiltonian m px py pz w)) := by
  rw [cubical_hamiltonian_intertwines_plus, cubical_hamiltonian_intertwines_minus]
  have h := hamiltonian_eq m px py pz (fromWeyl w)
  rw [to_from] at h
  rw [h, from_to]
  exact ⟨rfl, rfl⟩

/-- Independent imported gamma residual, with native continuum speed. -/
def externalResidual (m : ℝ) (w dt : WeylCell) (dx : Fin 3 → WeylCell) : WeylCell :=
  fun j => I * (TauCeti.diracGamma 0).mulVec dt j +
    I * ∑ a : Fin 3, (c19ContinuumSpeed : ℂ) *
        (TauCeti.diracGamma (spatialIndex a)).mulVec (dx a) j - (m : ℂ) * w j

theorem residual_eq (m : ℝ) (z dt : CubicalCell4) (dx : Fin 3 → CubicalCell4) :
    externalResidual m (toWeyl z) (toWeyl dt) (fun a => toWeyl (dx a)) =
      toWeyl (cubicalCovariantDiracResidual m z dt dx) := by
  unfold externalResidual
  simp_rw [gamma_time, gamma_space]
  funext j
  rcases j with i | i <;> fin_cases i <;>
    simp [toWeyl, cubicalCovariantDiracResidual, Fin.sum_univ_succ] <;> ring

/-- The actual finite native reconstructed field has the independent residual
zero, not merely a gamma algebra with a matching signature. -/
theorem finite_native_fields {Mode : Type} [Fintype Mode] (momentum : Mode → LatticeMomentum)
    (phase : Mode → UniformTwoChannelPhase) (site : InfiniteCubicSite) :
    externalResidual chi0 (toWeyl (finiteDiracField chi0 momentum phase site))
      (toWeyl (finiteDiracTimeDerivative chi0 momentum phase site))
      (fun a => toWeyl (finiteDiracSpatialDerivative a chi0 momentum phase site)) = 0 := by
  rw [residual_eq, canonical_finite_fields_obey_covariant_dirac]
  funext j
  rcases j with i | i <;> fin_cases i <;> simp [toWeyl]

/-- The imported Minkowski momentum contraction uses the external time-first
index (0,2,3,1) for energy and the native x,y,z momenta respectively. -/
def externalSlash (e px py pz : ℝ) (w : WeylCell) : WeylCell :=
  fun j => (e : ℂ) * (TauCeti.diracGamma 0).mulVec w j -
    (px : ℂ) * (TauCeti.diracGamma 2).mulVec w j -
    (py : ℂ) * (TauCeti.diracGamma 3).mulVec w j -
    (pz : ℂ) * (TauCeti.diracGamma 1).mulVec w j

/-- The actual native gamma action contracted with energy and spatial momentum. -/
def nativeSlash (e px py pz : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun j => (e : ℂ) * cubicalGammaTime z j -
    (px : ℂ) * cubicalGammaSpace 0 z j -
    (py : ℂ) * cubicalGammaSpace 1 z j -
    (pz : ℂ) * cubicalGammaSpace 2 z j

theorem slash_eq (e px py pz : ℝ) (z : CubicalCell4) :
    externalSlash e px py pz (toWeyl z) = toWeyl (nativeSlash e px py pz z) := by
  unfold externalSlash
  rw [gamma_time]
  have h0 := gamma_space 0 z
  have h1 := gamma_space 1 z
  have h2 := gamma_space 2 z
  change (TauCeti.diracGamma 2).mulVec (toWeyl z) = _ at h0
  change (TauCeti.diracGamma 3).mulVec (toWeyl z) = _ at h1
  change (TauCeti.diracGamma 1).mulVec (toWeyl z) = _ at h2
  rw [h0, h1, h2]
  funext j
  rcases j with i | i <;> fin_cases i <;> simp [toWeyl, nativeSlash] <;> ring

/-- The existing normalized native positive-frequency embedding of a two-spinor. -/
def positiveReadout (e px py pz : ℝ) (q : UniformCell2) : CubicalCell4 :=
  normalizedPositiveFrequencyEmbedding chi0 e px py pz q

theorem positive_phase_preimage (e px py pz : ℝ) (q : UniformCell2)
    (he : 0 < e) (hshell : e ^ 2 = chi0 ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) :
    ∃ phase : UniformTwoChannelPhase,
      cubicalPhaseReadout (chi0 : ℂ) (px : ℂ) (py : ℂ) (pz : ℂ) phase =
        positiveReadout e px py pz q ∧
      uniformTwoChannelKleinGordonVector (chi0 : ℂ) (px : ℂ) (py : ℂ) (pz : ℂ) phase =
        uniformTwoChannelScale (-I * (e : ℂ)) phase := by
  have hm0 : 0 < chi0 := by norm_num [chi0]
  exact normalized_embedding_has_action_positive_preimage chi0 e px py pz
    hm0.ne' (add_pos he hm0).ne' hshell q

/-- The actual native positive branch is on the imported gamma mass shell. -/
theorem positive_slash (e px py pz : ℝ) (q : UniformCell2)
    (he : 0 < e) (hshell : e ^ 2 = chi0 ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) :
    externalSlash e px py pz (toWeyl (positiveReadout e px py pz q)) =
      fun j => (chi0 : ℂ) * toWeyl (positiveReadout e px py pz q) j := by
  have hm0 : 0 < chi0 := by norm_num [chi0]
  have hh := normalized_positive_frequency_is_energy_eigenstate chi0 e px py pz
    (add_pos he hm0).ne' hshell q
  change cubicalStandardHamiltonian (chi0 : ℂ) (px : ℂ) (py : ℂ) (pz : ℂ)
    (positiveReadout e px py pz q) =
      (fun j => (e : ℂ) * positiveReadout e px py pz q j) at hh
  let z := positiveReadout e px py pz q
  have h0 := congrFun hh 0
  have h1 := congrFun hh 1
  have h2 := congrFun hh 2
  have h3 := congrFun hh 3
  have hs : nativeSlash e px py pz z = fun j => (chi0 : ℂ) * z j := by
    funext j
    fin_cases j
    all_goals simp [z, nativeSlash, cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalGammaSpace, cubicalGammaTime, cubicalAlpha, cubicalStandardBeta,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ] at h0 h1 h2 h3 ⊢
    · linear_combination -h0
    · linear_combination -h1
    · linear_combination h2
    · linear_combination h3
  change externalSlash e px py pz (toWeyl z) = _
  rw [slash_eq, hs]
  funext j
  rcases j with i | i <;> fin_cases i <;> simp [toWeyl, z] <;> ring

/-- Both independently classified cube copies carry this same imported shell. -/
theorem two_native_copies_shell (e px py pz : ℝ) (q : UniformCell2)
    (he : 0 < e) (hshell : e ^ 2 = chi0 ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) :
    let w := toWeyl (positiveReadout e px py pz q)
    let z := fromWeyl w
    cubicalNativeHamiltonian (chi0 : ℂ) (px : ℂ) (py : ℂ) (pz : ℂ)
      (cubicalDiracEmbedPlus z) =
        cubicalDiracEmbedPlus (fun j => (e : ℂ) * z j) ∧
    cubicalNativeHamiltonian (chi0 : ℂ) (px : ℂ) (py : ℂ) (pz : ℂ)
      (cubicalDiracEmbedMinus z) =
        cubicalDiracEmbedMinus (fun j => (e : ℂ) * z j) ∧
    externalSlash e px py pz w = fun j => (chi0 : ℂ) * w j := by
  dsimp only
  rw [from_to, cubical_hamiltonian_intertwines_plus, cubical_hamiltonian_intertwines_minus]
  have hm0 : 0 < chi0 := by norm_num [chi0]
  have hh := normalized_positive_frequency_is_energy_eigenstate chi0 e px py pz
    (add_pos he hm0).ne' hshell q
  change cubicalStandardHamiltonian (chi0 : ℂ) (px : ℂ) (py : ℂ) (pz : ℂ)
    (positiveReadout e px py pz q) =
      (fun j => (e : ℂ) * positiveReadout e px py pz q j) at hh
  rw [hh]
  exact ⟨rfl, rfl, positive_slash e px py pz q he hshell⟩

theorem positive_weyl_nonzero (e px py pz : ℝ) (q : UniformCell2)
    (he : 0 < e) (hshell : e ^ 2 = chi0 ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (hq : 0 < uniformCell2Density q) : toWeyl (positiveReadout e px py pz q) ≠ 0 := by
  have hm0 : 0 < chi0 := by norm_num [chi0]
  have hden : 0 < cubicalCell4Density (positiveReadout e px py pz q) := by
    unfold positiveReadout
    rw [normalized_positive_frequency_density _ _ _ _ _ (add_pos he hm0) hshell]
    exact mul_pos he hq
  intro h
  have hz : positiveReadout e px py pz q = 0 := by
    rw [← from_to (positiveReadout e px py pz q), h]
    funext j
    fin_cases j <;> simp [fromWeyl]
  rw [hz] at hden
  simp [cubicalCell4Density] at hden

/-- An explicit moving, nonzero on-shell native readout; the rational momenta
are continuum-reference quantities, not a finite-spacing Dirac claim. -/
theorem moving_native_witness :
    ∃ e px : ℝ, 0 < px ∧ 0 < e ∧ e ^ 2 = chi0 ^ 2 + px ^ 2 + 0 ^ 2 + 0 ^ 2 ∧
      ∃ q : UniformCell2, toWeyl (positiveReadout e px 0 0 q) ≠ 0 ∧
        externalSlash e px 0 0 (toWeyl (positiveReadout e px 0 0 q)) =
          fun j => (chi0 : ℂ) * toWeyl (positiveReadout e px 0 0 q) j := by
  let e : ℝ := 19 * (10001 / 9999)
  let px : ℝ := 19 * (200 / 9999)
  have hp : 0 < px := by norm_num [px]
  have he : 0 < e := by norm_num [e]
  have hs : e ^ 2 = chi0 ^ 2 + px ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 := by
    norm_num [e, px, chi0]
  let q : UniformCell2 := ![1, 0]
  have hq : 0 < uniformCell2Density q := by
    norm_num [q, uniformCell2Density, Fin.sum_univ_two]
  exact ⟨e, px, hp, he, hs, q, positive_weyl_nonzero e px 0 0 q he hs hq,
    positive_slash e px 0 0 q he hs⟩

end LeanDirac.TauCetiComparison
