/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic
public import LeanPool.FiniteStrictKMSLocality.C113ResetSemigroup
import LeanPool.FiniteStrictKMSLocality.AppendixF

/-! # C113 Appendix F
Thermal restriction and a single-jump common-output time bound.
The support convention is a literal identity extension from a half-open
interval of sites. The norm is the matrix L² operator norm.
-/

@[expose] public section

noncomputable section
open Matrix Finset
open scoped BigOperators Kronecker

namespace C113AppendixF

variable {N : ℕ}
variable (L : Fin N → Type*) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- A configuration chooses a basis label independently at each site. -/
abbrev Config := ∀ i, L i
/-- Configurations restricted to a subset of sites. -/
abbrev Coords (S : Set (Fin N)) := ∀ i : S, L i

/-- Membership in a set of chain sites is classically decidable. -/
local instance decidableMemChainSet (S : Set (Fin N)) : DecidablePred (· ∈ S) :=
  Classical.decPred _
/-- A set of sites inherits finiteness from the chain index. -/
local instance fintypeChainSet (S : Set (Fin N)) : Fintype S := Fintype.ofFinite S
/-- Restricted configurations admit classical decidable equality. -/
local instance decidableEqChainCoords (S : Set (Fin N)) : DecidableEq (Coords L S) :=
  Classical.decEq _

/-- The sites in the half-open interval `[l, u)`. -/
def interval (l u : ℕ) : Set (Fin N) := {i | l ≤ i.val ∧ i.val < u}
/-- The singleton set at the given site index, when that index is in range. -/
def site (i : ℕ) : Set (Fin N) := {j | j.val = i}
/-- The two neighboring sites beginning at the given site index. -/
def edge (i : ℕ) : Set (Fin N) := {j | j.val = i ∨ j.val = i + 1}

/-- Extend a supported operator by the identity on the complementary sites. -/
def extend (S : Set (Fin N)) (A : Matrix (Coords L S) (Coords L S) ℂ) :
    Matrix (Config L) (Config L) ℂ :=
  (A ⊗ₖ (1 : Matrix (Coords L Sᶜ) (Coords L Sᶜ) ℂ)).submatrix
    (Equiv.piEquivPiSubtypeProd (· ∈ S) L) (Equiv.piEquivPiSubtypeProd (· ∈ S) L)

/-- An operator is supported on `S` when it is an identity extension from `S`. -/
def Supports (S : Set (Fin N)) (Q : Matrix (Config L) (Config L) ℂ) : Prop :=
  ∃ A : Matrix (Coords L S) (Coords L S) ℂ, Q = extend L S A

variable {L}

/-- Hermitian onsite terms and nearest-neighbor bond terms for a finite spin chain. -/
structure Chain where
  /-- The local onsite term at each site. -/
  onsite : (i : Fin N) → Matrix (Coords L (site i.val)) (Coords L (site i.val)) ℂ
  /-- The local bond term beginning at each site. -/
  bond : (i : Fin N) → Matrix (Coords L (edge i.val)) (Coords L (edge i.val)) ℂ
  onsiteHermitian : ∀ i, (onsite i).IsHermitian
  bondHermitian : ∀ i, (bond i).IsHermitian

/-- The extended onsite term, with value zero outside the chain. -/
def Chain.onsiteAt (D : Chain (L := L)) (i : ℕ) : Matrix (Config L) (Config L) ℂ :=
  if hi : i < N then extend L (site i) (D.onsite ⟨i, hi⟩) else 0

/-- The extended bond term, with value zero when the bond is out of range. -/
def Chain.bondAt (D : Chain (L := L)) (i : ℕ) : Matrix (Config L) (Config L) ℂ :=
  if hi : i + 1 < N then extend L (edge i) (D.bond ⟨i, by omega⟩) else 0

/-- The Hamiltonian from onsite terms and internal bonds in a half-open interval. -/
def Chain.restrictedH (D : Chain (L := L)) (l u : ℕ) : Matrix (Config L) (Config L) ℂ :=
  (∑ i ∈ Ico l u, D.onsiteAt i) + (∑ i ∈ Ico l (u - 1), D.bondAt i)

omit [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] in
private lemma extend_hermitian (S : Set (Fin N))
    {A : Matrix (Coords L S) (Coords L S) ℂ} (hA : A.IsHermitian) :
    (extend L S A).IsHermitian := by
  unfold Matrix.IsHermitian at hA ⊢
  rw [extend, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hA]

omit [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] in
theorem Chain.restrictedH_hermitian (D : Chain (L := L)) (l u : ℕ) :
    (D.restrictedH l u).IsHermitian := by
  have hOnsite (i : ℕ) : (D.onsiteAt i).IsHermitian := by
    unfold Chain.onsiteAt
    split_ifs
    · exact extend_hermitian _ (D.onsiteHermitian _)
    · simp [Matrix.IsHermitian]
  have hBond (i : ℕ) : (D.bondAt i).IsHermitian := by
    unfold Chain.bondAt
    split_ifs
    · exact extend_hermitian _ (D.bondHermitian _)
    · simp [Matrix.IsHermitian]
  change (D.restrictedH l u)ᴴ = _
  rw [Chain.restrictedH, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_sum]
  rw [show (∑ i ∈ Ico l u, (D.onsiteAt i)ᴴ) = ∑ i ∈ Ico l u, D.onsiteAt i from
    Finset.sum_congr rfl (fun i _ ↦ (hOnsite i).eq),
    show (∑ i ∈ Ico l (u - 1), (D.bondAt i)ᴴ) = ∑ i ∈ Ico l (u - 1), D.bondAt i from
    Finset.sum_congr rfl (fun i _ ↦ (hBond i).eq)]

/-- (i/2) tanh((β/4) ad H) in a Hermitian eigenbasis. -/
def thermalCompletion {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (Q : Matrix n n ℂ) :
    Matrix n n ℂ :=
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let Q' := Uᴴ * Q * U
  let E := hH.eigenvalues
  let spectral : Matrix n n ℂ := fun i j ↦
    (Complex.I / 2) * (Real.tanh (β * (E i - E j) / 4) : ℂ) * Q' i j
  U * spectral * Uᴴ

/-- The two-cut constant from Eq. (F.1). -/
def thermalTail (R : ℕ) (θ : ℝ) : ℝ :=
  (8 / (3 * Real.pi * R)) * (4 : ℝ)⁻¹ ^ R +
    (2 / Real.pi) * Real.log (Real.cosh (Real.pi * R / (8 * Real.exp 1 * θ)) /
      Real.sinh (Real.pi * R / (8 * Real.exp 1 * θ)))

open scoped Matrix.Norms.L2Operator in
/-- Appendix F, Eq. (F.1), with arbitrary Hermitian onsite terms. -/
theorem physical_restriction_bound [∀ i, Nonempty (L i)] (D : Chain (L := L))
    {Q : Matrix (Config L) (Config L) ℂ} {l u R : ℕ}
    (hlu : l < u) (huN : u ≤ N) (hQ : Supports L (interval l u) Q)
    {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    (hbound : ∀ i, ‖D.bondAt i‖ ≤ J) (hR : 1 ≤ R) :
    ‖thermalCompletion (D.restrictedH_hermitian 0 N) β Q -
      thermalCompletion (D.restrictedH_hermitian (l - (R - 1)) (u + (R - 1))) β Q‖ ≤
      ‖Q‖ * thermalTail R (β * J) := by
  let d : C113.ChainGeometry.LocalData L :=
    ⟨D.onsite, D.bond, D.onsiteHermitian, D.bondHermitian⟩
  have hT {H : Matrix (Config L) (Config L) ℂ}
      (hH : H.IsHermitian) (A : Matrix (Config L) (Config L) ℂ) :
      thermalCompletion hH β A = C113.ThermalSpectral.completion hH β A := by
    unfold C113.ThermalSpectral.completion
    rw [C113.thermalCompletion_eq_tanh]
    simp only [thermalCompletion, C113.ThermalSpectral.conjugate,
      Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [hT, hT]
  exact d.physical_restriction_bound hlu huN hQ hβ hJ hbound hR

section SingleJump
variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "Mat" => Matrix m m ℂ

/-- The state-acting single-jump GKSL generator from (2). -/
def singleForward (B j X : Mat) : Mat :=
  -Complex.I • (B * X - X * B) + j * X * jᴴ -
    (1 / 2 : ℂ) • ((jᴴ * j) * X + X * (jᴴ * j))

/-- The trace adjoint in the Hermitian drift gauge. -/
def singleAdjoint (B j X : Mat) : Mat :=
  Complex.I • (B * X - X * B) + jᴴ * X * j -
    (1 / 2 : ℂ) • ((jᴴ * j) * X + X * (jᴴ * j))

/-- Strict KMS in the equivalent state-acting form of §2. -/
def singleStrictKMS (M B j : Mat) : Prop :=
  ∀ X : Mat, singleForward B j X =
    M * singleAdjoint B j (M⁻¹ * X * M⁻¹) * M

section Channel
open scoped C113 Matrix.Norms.Elementwise
/-- The continuous complex-linear map underlying the single-jump generator. -/
def singleOperator (B j : Mat) : Mat →L[ℂ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := singleForward B j
    map_add' := by
      intro X Y
      simp only [singleForward, Matrix.mul_add, Matrix.add_mul, smul_add]
      module
    map_smul' := by
      intro a X
      change singleForward B j (a • X) = a • singleForward B j X
      simp only [singleForward, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, smul_smul]
      module }

/-- Unnormalized forward evolution, with no division of the generator by S. -/
def singleChannel (B j : Mat) (t : ℝ) : Mat →L[ℂ] Mat :=
  NormedSpace.exp ((t : ℂ) • singleOperator B j)
end Channel

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
/-- Infimum over times admitting one density matrix for all density-matrix inputs.
The trace norm is Tr|X| without a factor 1/2. The empty infimum is +∞. -/
def ordinaryCommonTime (B j : Mat) (α : ℝ) : EReal :=
  sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | 0 ≤ t ∧
    ∃ σ : Mat, σ.PosSemidef ∧ Matrix.trace σ = 1 ∧
      ∀ X : Mat, X.PosSemidef → Matrix.trace X = 1 →
        (Matrix.trace (CFC.abs (singleChannel B j t X - σ))).re ≤ α})
end SingleJump

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
/-- Appendix F, Eq. (F.4). For a zero denominator the right-hand
time is infinite. The last spin is nontrivial (automatic for qubits). -/
theorem single_jump_common_time_lower_bound [∀ i, Nonempty (L i)]
    (D : Chain (L := L)) {B j : Matrix (Config L) (Config L) ℂ}
    (hB : B.IsHermitian) (hcentered : Matrix.trace j = 0)
    {β J α : ℝ} (hβ : 0 < β) (hJ : 0 < J) (hα : 0 < α ∧ α < 1)
    (hbound : ∀ i, ‖D.bondAt i‖ ≤ J)
    (hkms : singleStrictKMS (NormedSpace.exp ((-β / 2 : ℂ) • D.restrictedH 0 N)) B j)
    {k : ℕ} (hk : 1 ≤ k) (hkN : k < N) (hsupp : Supports L (interval 0 k) j)
    (x : Fin N) (hlast : x.val + 1 = N) [Nontrivial (L x)] :
    let d := 2 * ‖j‖ ^ 2 * thermalTail (N-k) (β*J)
    (if d = 0 then (⊤ : EReal) else (((1-α)/d : ℝ) : EReal)) ≤ ordinaryCommonTime B j α := by
  classical
  let data : C113.ChainGeometry.LocalData L :=
    ⟨D.onsite, D.bond, D.onsiteHermitian, D.bondHermitian⟩
  let jumps : Unit → Matrix (Config L) (Config L) ℂ := fun _ ↦ j
  let radii : Unit → ℕ := fun _ ↦ N-k
  let d := 2 * ‖j‖ ^ 2 * thermalTail (N-k) (β*J)
  change (if d = 0 then (⊤ : EReal) else (((1-α)/d : ℝ) : EReal)) ≤ _
  have hHamiltonian : data.restrictedH 0 N = D.restrictedH 0 N := rfl
  have hstrict : C113.SchattenOne.generatorMap B jumps =
      C113.SchattenOne.generatorSharpMap
        (NormedSpace.exp ((-β/2 : ℂ) • data.restrictedH 0 N)) B jumps := by
    apply LinearMap.ext
    intro X
    rw [C113.SchattenOne.generatorMap_apply, C113.SchattenOne.generatorSharpMap_apply, hHamiltonian]
    simpa [C113.generator, C113.generatorAdjoint, C113.gamma, C113.noiseMap,
      C113.noiseAdjoint, C113.jumpIntensity, jumps, singleForward, singleAdjoint] using hkms X
  have hzero : C113.SchattenOne.diamondNorm
      (0 : Matrix (Config L) (Config L) ℂ →ₗ[ℂ] Matrix (Config L) (Config L) ℂ) = 0 := by
    simpa using C113.SchattenOne.diamondNorm_smul (0 : ℂ)
      (C113.SchattenOne.generatorMap B jumps)
      (C113.SchattenOne.generator_diamondValues_bddAbove B jumps)
  have hreduce : data.robustSpatialDenominator β J B jumps radii jumps = d := by
    rw [C113.ChainGeometry.LocalData.robustSpatialDenominator, hstrict, sub_self, hzero,
      C113.SchattenOne.noiseDifference, sub_self, hzero, data.spatialTailError_eq_source]
    simp [d, radii, jumps, thermalTail, C113.ThermalTail.f, C113.ThermalTail.logCoth, mul_assoc]
  have hchan (t : ℝ) (X : Matrix (Config L) (Config L) ℂ) :
      singleChannel B j t X = C113.gkslChannel B jumps t X := by
    have hop : singleOperator B j = C113.gkslOperator B jumps := by
      apply ContinuousLinearMap.ext
      intro Y
      change singleForward B j Y = C113.generator B jumps Y
      simp [singleForward, C113.generator, C113.noiseMap, C113.jumpIntensity, jumps]
    simp only [singleChannel, C113.gkslChannel, hop]
  have hdist (a : Unit) : radii a ≤ C113.ChainGeometry.intervalDistance 0 k x := by
    dsimp [radii, C113.ChainGeometry.intervalDistance]
    split_ifs <;> omega
  unfold ordinaryCommonTime
  apply le_sInf
  rintro _ ⟨t, ⟨ht, σ, _, _, hall⟩, rfl⟩
  have hmix (X : Matrix (Config L) (Config L) ℂ) (hX : X.PosSemidef) (hTr : Matrix.trace X = 1) :
      C113.SchattenOne.norm (C113.gkslChannel B jumps t X - σ) ≤ α := by
    simpa only [C113.SchattenOne.norm, hchan] using hall X hX hTr
  by_cases hden : d = 0
  · have hz : data.robustSpatialDenominator β J B jumps radii jumps = 0 := hreduce.trans hden
    have hx (a : Unit) :
        x ∉ C113.ChainGeometry.interval (0-(radii a-1)) (k+(radii a-1)) :=
      C113.ChainGeometry.intervalDistance_excludes (by omega) (by dsimp [radii]; omega) (hdist a)
    let z : C113.ChainGeometry.Coords L (C113.ChainGeometry.rest x) := Classical.arbitrary _
    obtain ⟨us, vs, huv⟩ := exists_pair_ne (L x)
    exact (data.robust_spatial_zero_no_convergence hβ hJ hbound hB jumps
      (fun _ ↦ hcentered) (fun _ ↦ 0) (fun _ ↦ k) radii jumps
      (fun _ ↦ by omega) (fun _ ↦ hkN.le) (fun _ ↦ by dsimp [radii]; omega) (fun _ ↦ hsupp) hx
      (C113.UntouchedSite.sitePure_posSemidef z) (C113.UntouchedSite.sitePure_trace z)
      huv ht hα.2 hz σ hmix).elim
  · rw [ite_eq_right hden, EReal.coe_le_coe_iff]
    have hR : 0 < ((N-k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkN
    have harg : 0 < Real.pi * (↑(N-k) : ℝ) / (8 * Real.exp 1 * (β * J)) := by positivity
    have hden_nonneg : 0 ≤ d := by
      have hlog : 0 < Real.log (Real.cosh (Real.pi * (↑(N-k) : ℝ) / (8 * Real.exp 1 * (β * J))) /
          Real.sinh (Real.pi * (↑(N-k) : ℝ) / (8 * Real.exp 1 * (β * J)))) := by
        apply Real.log_pos
        exact (one_lt_div (Real.sinh_pos_iff.mpr harg)).mpr (Real.sinh_lt_cosh _)
      unfold d thermalTail
      positivity
    have hpos : 0 < d := lt_of_le_of_ne hden_nonneg (Ne.symm hden)
    have h := data.source_spatial_time_lower_bound hβ hJ hbound hB jumps
      (fun _ ↦ hcentered) (fun _ ↦ 0) (fun _ ↦ k) radii jumps
      (fun _ ↦ by omega) (fun _ ↦ hkN.le) (fun _ ↦ by dsimp [radii]; omega) (fun _ ↦ hsupp)
      x hdist ht (hreduce.symm ▸ hpos) σ hmix
    rwa [hreduce] at h

end C113AppendixF
