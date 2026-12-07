/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126MinimalActualCentralProjectionFamily
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Tactic.Push

/-!
Current supervised status: focused kernel acceptance, before this comment-only
revision's complete cold validation. Actual spectral-polynomial central projections,
minimal-central scalar corner and complete-family center span are derived; no
scalar-corner/span/classification premise.

Original draft wording and failures remain frozen in the case acceptance
evidence. Any remaining historical draft-status comment describes that earlier
development; current exact scope and prerequisites are those stated here.
-/

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix Polynomial

namespace C126MinimalCentralScalarSpan

open C126FaithfulSector C126FixedAlgebraKrausCommutant
open C126MinimalActualCentralProjectionFamily

variable {n e : Type*} [Fintype n] [DecidableEq n]

/-- An actual center inside the supplied star algebra, without a sector premise. -/
def centerStarSubalgebra (A : StarSubalgebra ℂ (Op n)) :
    StarSubalgebra ℂ (Op n) :=
  A ⊓ StarSubalgebra.centralizer ℂ (A : Set (Op n))

theorem mem_centerStarSubalgebra_iff (A : StarSubalgebra ℂ (Op n)) (Z : Op n) :
    Z ∈ centerStarSubalgebra A ↔
      Z ∈ A ∧ ∀ X : Op n, X ∈ A → Z * X = X * Z := by
  change Z ∈ A ∧ Z ∈ StarSubalgebra.centralizer ℂ (A : Set (Op n)) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · rintro ⟨hZ, hcomm⟩
    exact ⟨hZ, fun X hX => (hcomm X hX).1.symm⟩
  · rintro ⟨hZ, hcomm⟩
    refine ⟨hZ, fun X hX => ⟨(hcomm X hX).symm, ?_⟩⟩
    exact (hcomm (star X) (star_mem hX)).symm

/-- Distinct eigenvalues; repeated eigenspace indices are removed. -/
noncomputable def spectralNodes {H : Op n} (hH : H.IsHermitian) : Finset ℂ :=
  Finset.univ.image (fun i : n => (hH.eigenvalues i : ℂ))

theorem eigenvalue_mem_spectralNodes {H : Op n} (hH : H.IsHermitian) (i : n) :
    (hH.eigenvalues i : ℂ) ∈ spectralNodes hH := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- A polynomial expression in the actual H, with the ambient identity. -/
noncomputable def spectralProjection {H : Op n} (hH : H.IsHermitian) (t : ℂ) : Op n :=
  Polynomial.aeval H (Lagrange.basis (spectralNodes hH) (fun z : ℂ => z) t)

theorem lagrange_indicator {H : Op n} (hH : H.IsHermitian)
    (t : ℂ) (ht : t ∈ spectralNodes hH) (i : n) :
    (Lagrange.basis (spectralNodes hH) (fun z : ℂ => z) t).eval
        (hH.eigenvalues i : ℂ) =
      if (hH.eigenvalues i : ℂ) = t then 1 else 0 := by
  classical
  by_cases hit : (hH.eigenvalues i : ℂ) = t
  · rw [hit, ite_eq_left rfl]
    exact Lagrange.eval_basis_self (fun _ _ _ _ h => h) ht
  · rw [ite_eq_right hit]
    exact Lagrange.eval_basis_of_ne (v := fun z : ℂ => z)
      (s := spectralNodes hH) (Ne.symm hit) (eigenvalue_mem_spectralNodes hH i)

/-- Polynomial evaluation commutes with diagonalization. This also handles
the zero eigenvalue and the zero-dimensional ambient matrix algebra. -/
theorem spectralProjection_eq {H : Op n} (hH : H.IsHermitian)
    (t : ℂ) (ht : t ∈ spectralNodes hH) :
    spectralProjection hH t =
      Unitary.conjStarAlgAut ℂ (Op n) hH.eigenvectorUnitary
        (Matrix.diagonal (fun i : n =>
          if (hH.eigenvalues i : ℂ) = t then (1 : ℂ) else 0)) := by
  classical
  let f := Unitary.conjStarAlgAut ℂ (Op n) hH.eigenvectorUnitary
  let L := Lagrange.basis (spectralNodes hH) (fun z : ℂ => z) t
  change Polynomial.aeval H L = f _
  have hdiag : Polynomial.aeval
      (Matrix.diagonal (fun i : n => (hH.eigenvalues i : ℂ))) L =
      Matrix.diagonal (fun i : n =>
        if (hH.eigenvalues i : ℂ) = t then (1 : ℂ) else 0) := by
    change Polynomial.aeval
        ((Matrix.diagonalAlgHom (n := n) (α := ℂ) ℂ)
          (fun i : n => (hH.eigenvalues i : ℂ))) L = _
    rw [Polynomial.aeval_algHom_apply]
    apply congrArg (Matrix.diagonalAlgHom (n := n) (α := ℂ) ℂ)
    funext i
    rw [Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval]
    exact lagrange_indicator hH t ht i
  calc
    _ = f (Polynomial.aeval
        (Matrix.diagonal (fun i : n => (hH.eigenvalues i : ℂ))) L) := by
      conv_lhs => rw [hH.spectral_theorem]
      exact Polynomial.aeval_algHom_apply f _ L
    _ = _ := congrArg f hdiag

/-- Membership and actual centrality come from polynomial evaluation INSIDE
the actual center star algebra, rather than from diagonalization alone. -/
theorem spectralProjection_mem_center
    {A : StarSubalgebra ℂ (Op n)} {H : Op n}
    (hHC : H ∈ centerStarSubalgebra A) (hH : H.IsHermitian) (t : ℂ) :
    spectralProjection hH t ∈ centerStarSubalgebra A := by
  let B := (centerStarSubalgebra A).toSubalgebra
  let L := Lagrange.basis (spectralNodes hH) (fun z : ℂ => z) t
  have hm : ((Polynomial.aeval (⟨H, hHC⟩ : B) L : B) : Op n) ∈ B :=
    (Polynomial.aeval (⟨H, hHC⟩ : B) L : B).property
  change Polynomial.aeval H L ∈ B
  simpa only [Polynomial.coe_aeval_mk_apply] using hm

theorem spectralProjection_isStarProjection {H : Op n} (hH : H.IsHermitian)
    (t : ℂ) (ht : t ∈ spectralNodes hH) :
    IsStarProjection (spectralProjection hH t) := by
  classical
  rw [spectralProjection_eq hH t ht]
  apply IsStarProjection.map
  refine (isStarProjection_iff').mpr ⟨?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : (hH.eigenvalues i : ℂ) = t <;> simp [hi]
  · change (Matrix.diagonal _)ᴴ = _
    rw [Matrix.diagonal_conjTranspose]
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : (hH.eigenvalues i : ℂ) = t <;> simp [hi]

theorem spectralProjection_mul {H : Op n} (hH : H.IsHermitian)
    (t : ℂ) (ht : t ∈ spectralNodes hH) :
    spectralProjection hH t * H = t • spectralProjection hH t := by
  classical
  rw [spectralProjection_eq hH t ht]
  conv_lhs => rhs; rw [hH.spectral_theorem]
  rw [← map_mul, ← map_smul]
  apply congrArg (Unitary.conjStarAlgAut ℂ (Op n) hH.eigenvectorUnitary)
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  apply congrArg Matrix.diagonal
  funext i
  dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hit
  · simpa only [one_mul, mul_one] using! hit
  · simp only [zero_mul, mul_zero]

theorem sum_spectralProjection {H : Op n} (hH : H.IsHermitian) :
    ∑ t ∈ spectralNodes hH, spectralProjection hH t = (1 : Op n) := by
  classical
  let f := Unitary.conjStarAlgAut ℂ (Op n) hH.eigenvectorUnitary
  have hdiag :
      (∑ t ∈ spectralNodes hH, Matrix.diagonal (fun i : n =>
        if (hH.eigenvalues i : ℂ) = t then (1 : ℂ) else 0)) = 1 := by
    calc
      _ = Matrix.diagonal (∑ t ∈ spectralNodes hH, fun i : n =>
          if (hH.eigenvalues i : ℂ) = t then (1 : ℂ) else 0) := by
            exact (map_sum (Matrix.diagonalAlgHom (n := n) (α := ℂ) ℂ) _ _).symm
      _ = Matrix.diagonal (fun _ : n => (1 : ℂ)) := by
        congr 1
        funext i
        simp only [Finset.sum_apply]
        simp [eigenvalue_mem_spectralNodes]
      _ = 1 := Matrix.diagonal_one
  calc
    _ = ∑ t ∈ spectralNodes hH, f (Matrix.diagonal (fun i : n =>
          if (hH.eigenvalues i : ℂ) = t then (1 : ℂ) else 0)) := by
      exact Finset.sum_congr rfl (fun t ht => spectralProjection_eq hH t ht)
    _ = f (∑ t ∈ spectralNodes hH, Matrix.diagonal (fun i : n =>
          if (hH.eigenvalues i : ℂ) = t then (1 : ℂ) else 0)) :=
      (map_sum f _ _).symm
    _ = f 1 := congrArg f hdiag
    _ = 1 := map_one f

theorem spectralProjection_centralProjection
    {A : StarSubalgebra ℂ (Op n)} {H : Op n}
    (hHC : H ∈ centerStarSubalgebra A) (hH : H.IsHermitian)
    (t : ℂ) (ht : t ∈ spectralNodes hH) :
    IsCentralProjection A (spectralProjection hH t) := by
  have hc := (mem_centerStarSubalgebra_iff A _).mp
    (spectralProjection_mem_center hHC hH t)
  exact ⟨hc.1, spectralProjection_isStarProjection hH t ht, hc.2⟩

theorem centralProjection_mul {A : StarSubalgebra ℂ (Op n)} {p q : Op n}
    (hp : IsCentralProjection A p) (hq : IsCentralProjection A q) :
    IsCentralProjection A (p * q) := by
  refine ⟨mul_mem hp.mem hq.mem,
    hp.projection.mul hq.projection (hp.central q hq.mem), ?_⟩
  intro X hX
  calc
    (p * q) * X = p * (q * X) := mul_assoc _ _ _
    _ = p * (X * q) := by rw [hq.central X hX]
    _ = (p * X) * q := (mul_assoc _ _ _).symm
    _ = (X * p) * q := by rw [hp.central X hX]
    _ = X * (p * q) := mul_assoc _ _ _

/-- The actual central Hermitian corner is scalar. No scalar-corner,
spectral-centrality or center-span hypothesis occurs in the signature. -/
theorem minimalCentral_hermitian_scalar_corner
    {A : StarSubalgebra ℂ (Op n)} {p H : Op n}
    (hp : IsMinimalCentralProjection A p)
    (hHC : H ∈ centerStarSubalgebra A) (hH : H.IsHermitian) :
    ∃ r : ℝ, p * H = (r : ℂ) • p := by
  classical
  have hsome : ∃ t ∈ spectralNodes hH, p * spectralProjection hH t ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hp.nonzero
    calc
      p = p * (∑ t ∈ spectralNodes hH, spectralProjection hH t) := by
        rw [sum_spectralProjection hH, mul_one]
      _ = ∑ t ∈ spectralNodes hH, p * spectralProjection hH t := by
        rw [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero hn
  obtain ⟨t, ht, hq0⟩ := hsome
  have hQ := spectralProjection_centralProjection hHC hH t ht
  have hqp : (p * spectralProjection hH t) * p = p * spectralProjection hH t := by
    calc
      _ = p * (spectralProjection hH t * p) := mul_assoc _ _ _
      _ = p * (p * spectralProjection hH t) := by
        rw [← hp.central _ hQ.mem]
      _ = (p * p) * spectralProjection hH t := (mul_assoc _ _ _).symm
      _ = p * spectralProjection hH t := by rw [hp.projection.isIdempotentElem.eq]
  have hqp_eq : p * spectralProjection hH t = p :=
    (hp.minimal _ (centralProjection_mul hp.toIsCentralProjection hQ) hqp).resolve_left hq0
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
  refine ⟨hH.eigenvalues i, ?_⟩
  calc
    p * H = (p * spectralProjection hH t) * H := by rw [hqp_eq]
    _ = p * (spectralProjection hH t * H) := mul_assoc _ _ _
    _ = p * (t • spectralProjection hH t) := by rw [spectralProjection_mul hH t ht]
    _ = t • (p * spectralProjection hH t) := Matrix.mul_smul _ _ _
    _ = t • p := by rw [hqp_eq]
    _ = (hH.eigenvalues i : ℂ) • p := by rw [hi]

/-- Real and imaginary parts are taken INSIDE the actual center star algebra,
so their membership and centrality are conclusions of subtype operations. -/
theorem minimalCentral_scalar_corner
    {A : StarSubalgebra ℂ (Op n)} {p Z : Op n}
    (hp : IsMinimalCentralProjection A p)
    (hZ : Z ∈ centerStarSubalgebra A) :
    ∃ c : ℂ, p * Z = c • p := by
  let B := centerStarSubalgebra A
  let z : B := ⟨Z, hZ⟩
  let h : selfAdjoint B := realPart z
  let k : selfAdjoint B := imaginaryPart z
  let H : Op n := ((h : B) : Op n)
  let K : Op n := ((k : B) : Op n)
  have hH : H.IsHermitian := h.property.map B.subtype
  have hK : K.IsHermitian := k.property.map B.subtype
  have hHC : H ∈ centerStarSubalgebra A := (h : B).property
  have hKC : K ∈ centerStarSubalgebra A := (k : B).property
  obtain ⟨r, hr⟩ := minimalCentral_hermitian_scalar_corner hp hHC hH
  obtain ⟨s, hs⟩ := minimalCentral_hermitian_scalar_corner hp hKC hK
  have hdecomp : H + Complex.I • K = Z := by
    exact congrArg B.subtype (realPart_add_I_smul_imaginaryPart z)
  refine ⟨(r : ℂ) + Complex.I * (s : ℂ), ?_⟩
  rw [← hdecomp, mul_add, Matrix.mul_smul, hr, hs, smul_smul, add_smul]

/-- Completeness plus actual CENTRAL minimality proves center span.
No inhabited ambient or nonempty-family hypothesis is required. -/
theorem center_span_of_complete_minimal_family
    {A : StarSubalgebra ℂ (Op n)} (s : Finset (Op n))
    (hminimal : ∀ p ∈ s, IsMinimalCentralProjection A p)
    (hcomplete : ∑ p ∈ s, p = 1)
    (Z : Op n) (hZ : Z ∈ centerStarSubalgebra A) :
    ∃ c : Op n → ℂ, Z = ∑ p ∈ s, c p • p := by
  classical
  have hcoeff : ∀ p : Op n, ∃ c : ℂ, p ∈ s → p * Z = c • p := by
    intro p
    by_cases hp : p ∈ s
    · obtain ⟨c, hc⟩ := minimalCentral_scalar_corner (hminimal p hp) hZ
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  let c : Op n → ℂ := fun p => Classical.choose (hcoeff p)
  have hc : ∀ p : Op n, p ∈ s → p * Z = c p • p :=
    fun p => Classical.choose_spec (hcoeff p)
  refine ⟨c, ?_⟩
  calc
    Z = (∑ p ∈ s, p) * Z := by rw [hcomplete, one_mul]
    _ = ∑ p ∈ s, p * Z := by rw [Finset.sum_mul]
    _ = ∑ p ∈ s, c p • p := Finset.sum_congr rfl (fun p hp => hc p hp)

/-- The constructed actual family now comes with the missing center-span
certificate, rather than leaving a generic hspan assumption. -/
theorem exists_complete_minimal_central_spanning_family
    (A : StarSubalgebra ℂ (Op n)) :
    ∃ s : Finset (Op n),
      (∀ p ∈ s, IsMinimalCentralProjection A p) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0) ∧
      (∑ p ∈ s, p) = 1 ∧
      (∀ Z : Op n, Z ∈ centerStarSubalgebra A →
        ∃ c : Op n → ℂ, Z = ∑ p ∈ s, c p • p) := by
  obtain ⟨s, hm, ho, hc⟩ := exists_complete_minimal_central_family A
  exact ⟨s, hm, ho, hc, fun Z hZ => center_span_of_complete_minimal_family s hm hc Z hZ⟩

/-- Direct application to the actual faithful stationary fixed algebra.
The final two hypotheses describe its actual center, not output constancy. -/
theorem actual_fixed_exists_complete_minimal_central_spanning_family
    [Fintype e] [DecidableEq e]
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) :
    ∃ s : Finset (Op n),
      (∀ p ∈ s, IsMinimalCentralProjection
        (fixedStarSubalgebra σ hσ W hW hstationary) p) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0) ∧
      (∑ p ∈ s, p) = 1 ∧
      (∀ p ∈ s, dual W p = p) ∧
      (∀ Z : Op n, dual W Z = Z →
        (∀ X : Op n, dual W X = X → Z * X = X * Z) →
        ∃ c : Op n → ℂ, Z = ∑ p ∈ s, c p • p) := by
  let A := fixedStarSubalgebra σ hσ W hW hstationary
  obtain ⟨s, hm, ho, hc, hspan⟩ := exists_complete_minimal_central_spanning_family A
  refine ⟨s, hm, ho, hc, ?_, ?_⟩
  · intro p hp
    exact (mem_fixedStarSubalgebra σ hσ W hW hstationary p).mp
      (hm p hp).toIsCentralProjection.mem
  · intro Z hZ hcentral
    apply hspan Z
    apply (mem_centerStarSubalgebra_iff A Z).mpr
    refine ⟨(mem_fixedStarSubalgebra σ hσ W hW hstationary Z).mpr hZ, ?_⟩
    intro X hX
    exact hcentral X ((mem_fixedStarSubalgebra σ hσ W hW hstationary X).mp hX)

end C126MinimalCentralScalarSpan

-- Requests only: neither these nor any compiler command were executed here.

-- Root-normalized full ordinary owned-name coverage, original requests retained in input/draft.
