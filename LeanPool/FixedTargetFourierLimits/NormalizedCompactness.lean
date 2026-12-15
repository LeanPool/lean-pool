/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.LaurentSupport
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Tactic

/-! Normalized Compactness for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Finset Polynomial Filter
open scoped LaurentPolynomial Topology

namespace C153.NormalizedCompactness
open C153.LaurentSupport C153.FiniteSampleCH

/-- The exact finite coefficient coordinate set; there are no out-of-band
slots and the leading `u^q` coordinate is included. -/
abbrev Coord (q R : ℕ) :=
  Σ s : Fin (q + 1),
    {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)}

/-- Coordinates of the literal marked generator's characteristic polynomial. -/
def coeffVector {q R : ℕ} (m : Model q R) : Coord q R → ℂ :=
  fun sr => ((laurentTilted m).charpoly.coeff sr.1.val).coeff sr.2.val

theorem coeffVector_ne_zero {q R : ℕ} (m : Model q R) :
    coeffVector m ≠ 0 := by
  intro h
  let s : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
  let r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)} :=
    ⟨0, by simp [s]⟩
  have hc := congrArg (fun f : Coord q R → ℂ => f ⟨s, r⟩) h
  simp [coeffVector, s, r, generator_charpoly_leading_one] at hc

private theorem normalized_norm_one {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (hv : v ≠ 0) :
    ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v)]
  exact inv_mul_cancel₀ hn

/-- A nonzero finite complex coefficient vector has a unit-norm subsequential
limit after normalization, even if a distinguished coordinate tends to zero. -/
theorem normalized_subsequence {ι : Type*} [Fintype ι]
    (v : ℕ → ι → ℂ) (hv : ∀ n, v n ≠ 0) :
    ∃ a : ι → ℂ, ‖a‖ = 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => (‖v (φ n)‖⁻¹ : ℝ) • v (φ n)) atTop (𝓝 a) := by
  let w : ℕ → ι → ℂ := fun n => (‖v n‖⁻¹ : ℝ) • v n
  have hw (n : ℕ) : w n ∈ Metric.sphere (0 : ι → ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact normalized_norm_one (v n) (hv n)
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : ι → ℂ) 1).tendsto_subseq hw
  refine ⟨a, ?_, φ, hφ, ?_⟩
  · simpa [Metric.mem_sphere, dist_zero_right] using ha
  · exact hlim

local notation "LP" => LaurentPolynomial ℂ

/-- The Laurent coefficient of the spectral monomial indexed by `s`, assembled from the
admissible displacement coordinates. -/
def coordCoeff {q R : ℕ} (a : Coord q R → ℂ)
    (s : Fin (q + 1)) : LP :=
  ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
    LaurentPolynomial.C (a ⟨s, r⟩) * LaurentPolynomial.T r.val

/-- The formal two-variable Laurent polynomial represented by normalized
finite coordinates. Its degree in `u` may be less than `q`. -/
def polyOfCoords {q R : ℕ} (a : Coord q R → ℂ) : LP[X] :=
  ∑ s : Fin (q + 1), Polynomial.monomial s.val (coordCoeff a s)

private theorem coeff_polyOfCoords {q R : ℕ} (a : Coord q R → ℂ)
    (s : Fin (q + 1)) :
    (polyOfCoords a).coeff s.val = coordCoeff a s := by
  simp [polyOfCoords, Finsupp.single_apply, Fin.val_inj]

private def finsuppCoeffHom (r : ℤ) : (ℤ →₀ ℂ) →+ ℂ where
  toFun f := f r
  map_zero' := by simp
  map_add' f g := by simp

private theorem coeff_coordCoeff {q R : ℕ} (a : Coord q R → ℂ)
    (s : Fin (q + 1))
    (r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)}) :
    (coordCoeff a s).coeff r.val = a ⟨s, r⟩ := by
  simp only [coordCoeff, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  change finsuppCoeffHom r.val (∑ i, Finsupp.single i.val (a ⟨s, i⟩)) = a ⟨s, r⟩
  rw [map_sum]
  calc
    (∑ i : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
      finsuppCoeffHom r.val (Finsupp.single i.val (a ⟨s, i⟩))) =
        finsuppCoeffHom r.val (Finsupp.single r.val (a ⟨s, r⟩)) := by
          apply Finset.sum_eq_single r
          · intro i hi hne
            have hv : r.val ≠ i.val := fun h => hne (Subtype.ext h.symm)
            change (Finsupp.single i.val (a ⟨s, i⟩)) r.val = 0
            exact Finsupp.single_eq_of_ne hv
          · simp
    _ = a ⟨s, r⟩ := by
      change (Finsupp.single r.val (a ⟨s, r⟩)) r.val = a ⟨s, r⟩
      exact Finsupp.single_eq_same

theorem polyOfCoords_ne_zero {q R : ℕ} (a : Coord q R → ℂ)
    (ha : a ≠ 0) : polyOfCoords a ≠ 0 := by
  intro hp
  apply ha
  funext sr
  rcases sr with ⟨s, r⟩
  have h := congrArg (fun p : LP[X] => (p.coeff s.val).coeff r.val) hp
  simpa [coeff_polyOfCoords, coeff_coordCoeff] using h

private theorem coeff_polyOfPhysicalCoords {q R : ℕ} (m : Model q R)
    (s : ℕ) (hs : s ≤ q) :
    (polyOfCoords (coeffVector m)).coeff s =
      (laurentTilted m).charpoly.coeff s := by
  let t : Fin (q + 1) := ⟨s, Nat.lt_succ_of_le hs⟩
  have h := generator_charpoly_finite_laurent m s hs
  rw [show s = t.val from rfl, coeff_polyOfCoords]
  let B := Finset.Icc (-(((q - s) * R : ℕ) : ℤ)) (((q - s) * R : ℕ) : ℤ)
  have hattach := (Finset.sum_attach B (fun r : ℤ =>
    LaurentPolynomial.C (((laurentTilted m).charpoly.coeff s).coeff r) *
      LaurentPolynomial.T r)).trans h.symm
  simpa [coordCoeff, coeffVector, B] using hattach

/-- The coordinate construction exactly reconstructs the generator
characteristic polynomial, before normalization. -/
theorem polyOfPhysicalCoords {q R : ℕ} (m : Model q R) :
    polyOfCoords (coeffVector m) = (laurentTilted m).charpoly := by
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro s
  by_cases hs : s ≤ q
  · exact coeff_polyOfPhysicalCoords m s hs
  · have hpoly : (polyOfCoords (coeffVector m)).coeff s = 0 := by
      simp only [polyOfCoords, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      apply Finset.sum_eq_zero
      intro b hb
      have hne : b.val ≠ s := by omega
      simp [hne]
    have hdeg : (laurentTilted m).charpoly.natDegree = q := by
      simpa only [Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim (laurentTilted m)
    have hchar : (laurentTilted m).charpoly.coeff s = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact hpoly.trans hchar.symm

/-- Evaluation of the finite coordinate Laurent polynomial at a nonzero
Fourier point and a spectral parameter. -/
def finiteEval {q R : ℕ} (a : Coord q R → ℂ) (z : ℂˣ) (u : ℂ) : ℂ :=
  ∑ s : Fin (q + 1),
    ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
      a ⟨s, r⟩ * (z : ℂ) ^ r.val * u ^ s.val

theorem polyOfCoords_eval {q R : ℕ} (a : Coord q R → ℂ)
    (z : ℂˣ) (u : ℂ) :
    Polynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) u
      (polyOfCoords a) = finiteEval a z u := by
  simp [polyOfCoords, coordCoeff, finiteEval,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    LaurentPolynomial.eval₂_C_mul_T]

/-- Fixed-point evaluation is continuous jointly in the finite coefficient
vector and spectral value. -/
theorem continuous_finiteEval {q R : ℕ} (z : ℂˣ) :
    Continuous (fun p : (Coord q R → ℂ) × ℂ => finiteEval p.1 z p.2) := by
  unfold finiteEval
  fun_prop

/-- The finite fixed-point evaluation interface can pass a moving bounded
spectral root through a coefficient limit once both inputs converge. -/
theorem continuous_joint_limit_zero {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X × Y → ℂ) (hf : Continuous f)
    (a : ℕ → X) (u : ℕ → Y) (A : X) (U : Y)
    (ha : Tendsto a atTop (𝓝 A)) (hu : Tendsto u atTop (𝓝 U))
    (hzero : ∀ n, f (a n, u n) = 0) : f (A, U) = 0 := by
  have hpair : Tendsto (fun n => (a n, u n)) atTop (𝓝 (A, U)) :=
    ha.prodMk_nhds hu
  have hlim : Tendsto (fun n => f (a n, u n)) atTop (𝓝 (f (A, U))) :=
    (hf.tendsto (A, U)).comp hpair
  have hlim0 : Tendsto (fun n => f (a n, u n)) atTop (𝓝 (0 : ℂ)) := by
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)) using 1
    funext n
    exact hzero n
  exact tendsto_nhds_unique hlim hlim0

/-- Any sequence of physical finite marked models, with arbitrary changing
nonnegative finite rates and preparations, has a nonzero normalized coefficient
limit in this exact finite Laurent coordinate space. -/
theorem physical_normalized_subsequence {q R : ℕ}
    (m : ℕ → Model q R) :
    ∃ a : Coord q R → ℂ, ‖a‖ = 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => (‖coeffVector (m (φ n))‖⁻¹ : ℝ) •
          coeffVector (m (φ n))) atTop (𝓝 a) :=
  normalized_subsequence (fun n => coeffVector (m n))
    (fun n => coeffVector_ne_zero (m n))

/-- The normalized physical generator polynomials have a nonzero
subsequential formal Laurent-polynomial limit. The leading `u^q` coefficient
may disappear in that limit; only the whole finite coordinate norm stays one. -/
theorem physical_nonzero_limit_polynomial {q R : ℕ}
    (m : ℕ → Model q R) :
    ∃ a : Coord q R → ℂ, ∃ F : LP[X],
      ‖a‖ = 1 ∧ F = polyOfCoords a ∧ F ≠ 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => (‖coeffVector (m (φ n))‖⁻¹ : ℝ) •
          coeffVector (m (φ n))) atTop (𝓝 a) := by
  obtain ⟨a, ha, φ, hφ, hlim⟩ := physical_normalized_subsequence m
  refine ⟨a, polyOfCoords a, ha, rfl, ?_, φ, hφ, hlim⟩
  apply polyOfCoords_ne_zero a
  intro hz
  simp [hz] at ha

end C153.NormalizedCompactness
