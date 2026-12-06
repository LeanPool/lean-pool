/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143SectorCoreEmbedding
public import LeanPool.BoseHubbardRootIdentification.C143HilbertLadderEstimates
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.Chebyshev

/-! Growth estimates for the exact occupation sectors. -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate Matrix
namespace AbPhLean.C143LiteralNumberSectors
open C143UncappedLadderCore C143ActualFiniteFock
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The finite occupation Hilbert space at total-number cap `Q`. -/
abbrev CapHilbert (V : Type u) [Fintype V] (Q : ℕ) := EuclideanSpace ℂ (Occ V Q)

theorem occ_injective (Q : ℕ) : Function.Injective (occ (V := V) (Q := Q)) := by
  intro n k h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrArg (fun f : Occupation V => f i) h

theorem total_occ_le {Q : ℕ} (n : Occ V Q) : total (occ n) ≤ Q := by
  simpa only [total, occ, Finsupp.coe_equivFunOnFinite_symm] using n.property

/-- Extend the normalized cutoff amplitudes by zero, retaining their literal labels. -/
def capCore (Q : ℕ) (x : CapHilbert V Q) : Core V :=
  (Finsupp.equivFunOnFinite.symm x.ofLp).embDomain
    (⟨occ, occ_injective Q⟩ : Occ V Q ↪ Occupation V)

@[simp] theorem capCore_same {Q : ℕ} (x : CapHilbert V Q) (n : Occ V Q) :
    capCore Q x (occ n) = x n := by
  exact Finsupp.embDomain_apply_self _ _ n

@[simp] theorem capCore_other {Q : ℕ} (x : CapHilbert V Q) (n : Occupation V)
    (hn : ¬ total n ≤ Q) : capCore Q x n = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨k, rfl⟩
  exact hn (total_occ_le k)

theorem capCore_sqNorm {Q : ℕ} (x : CapHilbert V Q) :
    sqNorm (capCore Q x) = ‖x‖^2 := by
  unfold capCore sqNorm qform
  rw [Finsupp.sum_embDomain]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [one_mul, Finsupp.coe_equivFunOnFinite_symm]
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro n hn
  exact Complex.normSq_eq_norm_sq (x n)

/-- The unchanged finite annihilator as a bounded operator. -/
def capAnn (Q : ℕ) (i : Option V) : CapHilbert V Q →L[ℂ] CapHilbert V Q :=
  (annMatrix Q i).toEuclideanLin.toContinuousLinearMap

theorem capAnn_apply (Q : ℕ) (i : Option V) (x : CapHilbert V Q) (n : Occ V Q) :
    capAnn Q i x n = ∑ k : Occ V Q, annMatrix Q i n k * x k := by
  change ((annMatrix Q i).toEuclideanLin x) n = _
  rw [Matrix.toLpLin_apply]
  rfl

theorem capCore_ann {Q : ℕ} (i : Option V) (x : CapHilbert V Q) :
    capCore Q (capAnn Q i x) = annihilation i (capCore Q x) := by
  ext n
  by_cases hn : total n ≤ Q
  · let nn := occupationToOcc Q n hn
    have hnn : occ nn = n := occ_occupationToOcc Q n hn
    rw [← hnn, capCore_same, capAnn_apply, annihilation_apply]
    by_cases hu : total (occ nn + Finsupp.single i 1) ≤ Q
    · let kk := occupationToOcc Q (occ nn + Finsupp.single i 1) hu
      have hkk : occ kk = occ nn + Finsupp.single i 1 := occ_occupationToOcc _ _ _
      rw [Finset.sum_eq_single kk]
      · rw [annMatrix, ite_eq_left hkk, ← hkk, capCore_same]
        simp only [hkk, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
      · intro k hk hne
        have hnot : occ k ≠ occ nn + Finsupp.single i 1 := by
          intro he
          exact hne (occ_injective Q (he.trans hkk.symm))
        simp [annMatrix, hnot]
      · simp
    · rw [capCore_other x _ hu, mul_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have hnot : occ k ≠ occ nn + Finsupp.single i 1 := by
        intro he
        exact hu (he ▸ total_occ_le k)
      simp [annMatrix, hnot]
  · rw [capCore_other _ _ hn, annihilation_apply]
    have hu : ¬ total (n + Finsupp.single i 1) ≤ Q := by
      rw [total_raise]
      omega
    rw [capCore_other _ _ hu, mul_zero]

/-- Exact finite-annihilator norm identity, inherited from the actual occupation core. -/
theorem capAnn_norm_sq {Q : ℕ} (i : Option V) (x : CapHilbert V Q) :
    ‖capAnn Q i x‖^2 = ∑ n : Occ V Q, (occ n i : ℝ) * Complex.normSq (x n) := by
  rw [← capCore_sqNorm, capCore_ann, sqNorm_annihilation]
  unfold qform capCore
  rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  rfl

theorem capAnn_norm_sq_le {Q : ℕ} (i : Option V) (x : CapHilbert V Q) :
    ‖capAnn Q i x‖^2 ≤ (Q : ℝ) * ‖x‖^2 := by
  rw [capAnn_norm_sq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [← Complex.normSq_eq_norm_sq]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  exact_mod_cast (coord_le_total i (occ n)).trans (total_occ_le n)


/-- The exact-number sector sits inside the accepted total cutoff without changing coefficients. -/
def sectorInclusionMatrix (m : ℕ) : Matrix (Occ V m) (Sector V m) ℂ :=
  fun p n => if p = sectorToOcc n then 1 else 0

/-- Include the exact `m`-particle sector in the cap-`m` space by zero extension. -/
def sectorInclusion (m : ℕ) : SectorHilbert V m →L[ℂ] CapHilbert V m :=
  (sectorInclusionMatrix (V := V) m).toEuclideanLin.toContinuousLinearMap

theorem sectorInclusion_apply (m : ℕ) (x : SectorHilbert V m) (p : Occ V m) :
    sectorInclusion m x p = ∑ n : Sector V m,
      (if p = sectorToOcc n then 1 else 0) * x n := by
  change ((sectorInclusionMatrix (V := V) m).toEuclideanLin x) p = _
  rw [Matrix.toLpLin_apply]
  rfl

@[simp] theorem sectorInclusion_same {m : ℕ} (x : SectorHilbert V m) (n : Sector V m) :
    sectorInclusion m x (sectorToOcc n) = x n := by
  rw [sectorInclusion_apply, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hne : sectorToOcc n ≠ sectorToOcc k := fun h =>
      hkn ((sectorToOcc_injective m h).symm)
    simp [hne]
  · simp

theorem sectorInclusion_other {m : ℕ} (x : SectorHilbert V m) (p : Occ V m)
    (hp : total (occ p) ≠ m) : sectorInclusion m x p = 0 := by
  rw [sectorInclusion_apply]
  apply Finset.sum_eq_zero
  intro n hn
  have hne : p ≠ sectorToOcc n := by
    rintro rfl
    exact hp (by simp only [occ_sectorToOcc, n.property])
  simp [hne]

theorem capCore_sectorInclusion {m : ℕ} (x : SectorHilbert V m) :
    capCore m (sectorInclusion m x) = sectorCore m x := by
  ext n
  by_cases hn : total n = m
  · let ns : Sector V m := ⟨n, hn⟩
    change capCore m (sectorInclusion m x) ns.val = sectorCore m x ns.val
    rw [← occ_sectorToOcc ns, capCore_same, sectorInclusion_same, occ_sectorToOcc,
      sectorCore_same]
  · rw [sectorCore_other x n hn]
    by_cases hle : total n ≤ m
    · let nn := occupationToOcc m n hle
      have he : occ nn = n := occ_occupationToOcc _ _ _
      rw [← he, capCore_same]
      exact sectorInclusion_other x nn (by simpa only [he] using hn)
    · exact capCore_other _ _ hle

theorem sectorInclusion_norm {m : ℕ} (x : SectorHilbert V m) :
    ‖sectorInclusion m x‖ = ‖x‖ := by
  have h : ‖sectorInclusion m x‖^2 = ‖x‖^2 := by
    rw [← capCore_sqNorm, capCore_sectorInclusion, sectorCore_sqNorm]
  nlinarith [norm_nonneg (sectorInclusion m x), norm_nonneg x]

theorem sectorInclusion_left {m : ℕ} (M : Matrix (Occ V m) (Occ V m) ℂ)
    (n : Sector V m) (p : Occ V m) :
    ((sectorInclusionMatrix (V := V) m)ᴴ * M) n p = M (sectorToOcc n) p := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorInclusionMatrix]

theorem sectorInclusion_right {m : ℕ} (M : Matrix (Sector V m) (Occ V m) ℂ)
    (n k : Sector V m) :
    (M * sectorInclusionMatrix (V := V) m) n k = M n (sectorToOcc k) := by
  simp [Matrix.mul_apply, sectorInclusionMatrix]

theorem sectorInclusion_compression (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
    (sectorInclusionMatrix (V := V) m)ᴴ * hMatrix m G J U * sectorInclusionMatrix (V := V) m =
      blockMatrix m G J U := by
  ext n k
  rw [sectorInclusion_right, sectorInclusion_left]
  rfl

/-- The full accepted matrix, as an operator on the total cutoff. -/
def capHamiltonian (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
    CapHilbert V Q →L[ℂ] CapHilbert V Q := (hMatrix Q G J U).toEuclideanLin.toContinuousLinearMap

theorem compression_operator (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
    (sectorInclusion m).adjoint ∘L capHamiltonian m G J U ∘L sectorInclusion m =
      blockOperator m G J U := by
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun A : Matrix (Sector V m) (Sector V m) ℂ =>
    A.toEuclideanLin x) (sectorInclusion_compression m G J U)
  simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
  simpa only [sectorInclusion, capHamiltonian, blockOperator,
    ContinuousLinearMap.comp_apply, ← LinearMap.adjoint_toContinuousLinearMap,
    LinearMap.coe_toContinuousLinearMap'] using h

theorem block_form_eq_cap (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (x : SectorHilbert V m) :
    inner ℂ x (blockOperator m G J U x) =
      inner ℂ (sectorInclusion m x) (capHamiltonian m G J U (sectorInclusion m x)) := by
  rw [← compression_operator]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]


theorem matrixCLM_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A = A.toEuclideanLin.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun f : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι => f x)
    (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A)

theorem capHamiltonian_decomposition (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
    capHamiltonian Q G J U =
      (J : ℂ) • (∑ i : Option V, ∑ j : Option V,
        if G.Adj i j then (capAnn Q i).adjoint ∘L capAnn Q j else 0) +
      ((U : ℂ) / 2) • (∑ i : Option V,
        ((capAnn Q i).adjoint ^ 2) * (capAnn Q i)^2) := by
  have ha (i : Option V) : Matrix.toEuclideanCLM (n := Occ V Q) (𝕜 := ℂ)
      (annMatrix Q i) = capAnn Q i := matrixCLM_eq _
  have hc (i : Option V) : Matrix.toEuclideanCLM (n := Occ V Q) (𝕜 := ℂ)
      (creMatrix Q i) = (capAnn Q i).adjoint := by
    rw [creMatrix, ← Matrix.star_eq_conjTranspose, map_star, ha]
    rfl
  rw [capHamiltonian, ← matrixCLM_eq]
  unfold hMatrix
  simp only [map_add, map_smul, map_sum, apply_ite, map_mul, map_pow, map_zero, ha, hc]
  rfl

theorem capAnn_norm_le {Q : ℕ} (i : Option V) (x : CapHilbert V Q) :
    ‖capAnn Q i x‖ ≤ Real.sqrt Q * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Q)]
  exact capAnn_norm_sq_le i x

theorem capAnn_opNorm_le (Q : ℕ) (i : Option V) :
    ‖capAnn (V := V) Q i‖ ≤ Real.sqrt Q := by
  exact (capAnn Q i).opNorm_le_bound (Real.sqrt_nonneg _) (capAnn_norm_le i)

theorem capAnn_twice_norm_sq {Q : ℕ} (i : Option V) (x : CapHilbert V Q) :
    ‖capAnn Q i (capAnn Q i x)‖^2 =
      ∑ n : Occ V Q, ((occ n i : ℝ)^2 - occ n i) * Complex.normSq (x n) := by
  rw [← capCore_sqNorm, capCore_ann, capCore_ann, sqNorm_annihilation, qform_annihilation]
  unfold capCore
  rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  congr 1
  change ((lower i (occ n) i : ℕ) : ℝ) * (occ n i : ℝ) = _
  by_cases hz : occ n i = 0
  · simp [hz]
  · have hpos : 1 ≤ occ n i := Nat.one_le_iff_ne_zero.mpr hz
    have hc : ((occ n i - 1 : ℕ) : ℝ) = (occ n i : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) hpos
    simp only [lower]
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hc]
    ring


private theorem finite_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

/-- The literal finite Hamiltonian form, as ladder pairings and positive onsite terms. -/
theorem capHamiltonian_form (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (y : CapHilbert V Q) :
    (inner ℂ y (capHamiltonian Q G J U y)).re =
      J * (∑ i : Option V, ∑ j : Option V,
        if G.Adj i j then (inner ℂ (capAnn Q i y) (capAnn Q j y)).re else 0) +
      U / 2 * ∑ i : Option V, ‖capAnn Q i (capAnn Q i y)‖^2 := by
  have hu : ((U : ℂ) / 2) = ((U / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [capHamiltonian_decomposition, hu]
  simp only [add_apply, smul_apply,
    sum_apply, inner_add_right, inner_smul_right, inner_sum,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, finite_re_sum]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs with h
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    · simp
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [pow_two, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
    simpa only [pow_two, RCLike.re_eq_complex_re] using
      (norm_sq_eq_re_inner (𝕜 := ℂ) (capAnn Q i (capAnn Q i y))).symm

theorem capAnn_twice_sector_norm_sq {m : ℕ} (i : Option V) (x : SectorHilbert V m) :
    ‖capAnn m i (capAnn m i (sectorInclusion m x))‖^2 =
      ∑ n : Sector V m, ((n.val i : ℝ)^2 - n.val i) * Complex.normSq (x n) := by
  rw [← capCore_sqNorm, capCore_ann, capCore_ann, capCore_sectorInclusion,
    sqNorm_annihilation, qform_annihilation, sectorCore_eq_embDomain]
  rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  congr 1
  change ((lower i n.val i : ℕ) : ℝ) * (n.val i : ℝ) = _
  by_cases hz : n.val i = 0
  · simp [hz]
  · have hc : ((n.val i - 1 : ℕ) : ℝ) = (n.val i : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) (Nat.one_le_iff_ne_zero.mpr hz)
    simp only [lower]
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hc]
    ring

/-- The number of graph sites, including the root, as a real scalar. -/
def siteCount (V : Type u) [Fintype V] : ℝ := Fintype.card (Option V)

theorem siteCount_pos : 0 < siteCount V := by
  unfold siteCount
  exact_mod_cast Fintype.card_pos_iff.mpr (⟨none⟩ : Nonempty (Option V))

/-- Occupation convexity on an actual normalized number sector. -/
theorem sector_onsite_scalar_lower {m : ℕ} (n : Sector V m) :
    (m : ℝ)^2 / siteCount V - m ≤ ∑ i : Option V, ((n.val i : ℝ)^2 - n.val i) := by
  have hsum : ∑ i : Option V, (n.val i : ℝ) = (m : ℝ) := by
    exact_mod_cast n.property
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Option V => (n.val i : ℝ))
  simp only [hsum, Finset.card_univ] at hsq
  rw [Finset.sum_sub_distrib, hsum]
  have hd := siteCount_pos (V := V)
  have hdiv : (m : ℝ)^2 / siteCount V ≤ ∑ i : Option V, (n.val i : ℝ)^2 := by
    apply (div_le_iff₀ hd).mpr
    simpa only [siteCount, mul_comm] using hsq
  linarith

theorem sector_onsite_lower {m : ℕ} (x : SectorHilbert V m) :
    ((m : ℝ)^2 / siteCount V - m) * ‖x‖^2 ≤
      ∑ i : Option V, ‖capAnn m i (capAnn m i (sectorInclusion m x))‖^2 := by
  simp_rw [capAnn_twice_sector_norm_sq]
  rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [← Complex.normSq_eq_norm_sq, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sector_onsite_scalar_lower n) (Complex.normSq_nonneg _)

theorem capAnn_pair_abs_le {Q : ℕ} (i j : Option V) (y : CapHilbert V Q) :
    |(inner ℂ (capAnn Q i y) (capAnn Q j y)).re| ≤ (Q:ℝ) * ‖y‖^2 := by
  calc
    _ ≤ ‖inner ℂ (capAnn Q i y) (capAnn Q j y)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖capAnn Q i y‖ * ‖capAnn Q j y‖ := norm_inner_le_norm _ _
    _ ≤ (Real.sqrt Q * ‖y‖) * (Real.sqrt Q * ‖y‖) :=
      mul_le_mul (capAnn_norm_le i y) (capAnn_norm_le j y) (norm_nonneg _) (by positivity)
    _ = (Q:ℝ) * ‖y‖^2 := by
      calc
        _ = (Real.sqrt Q)^2 * ‖y‖^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg Q)]


/-- The ordered graph hopping form appearing in the literal `hMatrix`. -/
def hoppingForm (Q : ℕ) (G : SimpleGraph (Option V)) (y : CapHilbert V Q) : ℝ :=
  ∑ i : Option V, ∑ j : Option V,
    if G.Adj i j then (inner ℂ (capAnn Q i y) (capAnn Q j y)).re else 0

/-- The onsite interaction form, summed over the squared norms of double annihilation. -/
def onsiteForm (Q : ℕ) (y : CapHilbert V Q) : ℝ :=
  ∑ i : Option V, ‖capAnn Q i (capAnn Q i y)‖^2

/-- A deliberately coarser site-count bound, uniform in the number-sector dimension.
The source's maximum-degree constant is not asserted here. -/
theorem hoppingForm_abs_le (Q : ℕ) (G : SimpleGraph (Option V)) (y : CapHilbert V Q) :
    |hoppingForm Q G y| ≤ (siteCount V)^2 * Q * ‖y‖^2 := by
  have hp (i j : Option V) :
      |if G.Adj i j then (inner ℂ (capAnn Q i y) (capAnn Q j y)).re else 0| ≤
        (Q : ℝ) * ‖y‖^2 := by
    split_ifs
    · exact capAnn_pair_abs_le i j y
    · simp only [abs_zero]
      positivity
  unfold hoppingForm
  calc
    _ ≤ ∑ i : Option V, |∑ j : Option V,
        if G.Adj i j then (inner ℂ (capAnn Q i y) (capAnn Q j y)).re else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Option V, ∑ j : Option V,
        |if G.Adj i j then (inner ℂ (capAnn Q i y) (capAnn Q j y)).re else 0| := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Option V, ∑ j : Option V, (Q : ℝ) * ‖y‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum (fun j hj => hp i j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, siteCount]; ring

theorem sector_onsite_scalar_upper {m : ℕ} (n : Sector V m) :
    ∑ i : Option V, ((n.val i : ℝ)^2 - n.val i) ≤ (m : ℝ)^2 := by
  have hsum : ∑ i : Option V, (n.val i : ℝ) = (m : ℝ) := by
    exact_mod_cast n.property
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i : Option V => (n.val i : ℝ)) (fun i hi => Nat.cast_nonneg _)
  rw [hsum] at hsq
  rw [Finset.sum_sub_distrib, hsum]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem sector_onsite_upper {m : ℕ} (x : SectorHilbert V m) :
    onsiteForm m (sectorInclusion m x) ≤ (m : ℝ)^2 * ‖x‖^2 := by
  unfold onsiteForm
  simp_rw [capAnn_twice_sector_norm_sq]
  rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [← Complex.normSq_eq_norm_sq, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sector_onsite_scalar_upper n) (Complex.normSq_nonneg _)

/-- Actual literal-sector coercivity with a coarse site-count hopping constant.
Here a=U/(2d)>0 and b=U/2+J*d²; d counts the actual finite sites. -/
theorem blockOperator_form_lower (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 ≤ U) (x : SectorHilbert V m) :
    (U / (2 * siteCount V) * (m:ℝ)^2 -
      (U/2 + J * (siteCount V)^2) * m) * ‖x‖^2 ≤
        (inner ℂ x (blockOperator m G J U x)).re := by
  rw [block_form_eq_cap, capHamiltonian_form]
  change _ ≤ J * hoppingForm m G (sectorInclusion m x) +
    U/2 * onsiteForm m (sectorInclusion m x)
  have hh := (abs_le.mp (hoppingForm_abs_le m G (sectorInclusion m x))).1
  rw [sectorInclusion_norm] at hh
  have ho := sector_onsite_lower x
  change _ ≤ onsiteForm m (sectorInclusion m x) at ho
  calc
    _ = J * (-((siteCount V)^2 * m * ‖x‖^2)) +
        U/2 * (((m:ℝ)^2 / siteCount V - m) * ‖x‖^2) := by
      field_simp [ne_of_gt (siteCount_pos (V := V))]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hh hJ)
      (mul_le_mul_of_nonneg_left ho (by positivity))

/-- The quadratic coefficient in the actual block lower bound is strictly positive for U>0. -/
theorem block_coercivity_coefficient_pos (U : ℝ) (hU : 0 < U) :
    0 < U / (2 * siteCount V) := div_pos hU (mul_pos (by norm_num) siteCount_pos)

/-- Actual literal-sector absolute form growth, with no sector-dimension factor. -/
theorem blockOperator_form_abs_le (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 ≤ U) (x : SectorHilbert V m) :
    |(inner ℂ x (blockOperator m G J U x)).re| ≤
      (J * (siteCount V)^2 * m + U/2 * (m:ℝ)^2) * ‖x‖^2 := by
  rw [block_form_eq_cap, capHamiltonian_form]
  change |J * hoppingForm m G (sectorInclusion m x) +
    U/2 * onsiteForm m (sectorInclusion m x)| ≤ _
  have hh := hoppingForm_abs_le m G (sectorInclusion m x)
  rw [sectorInclusion_norm] at hh
  have ho := sector_onsite_upper x
  have hon : 0 ≤ onsiteForm m (sectorInclusion m x) := by unfold onsiteForm; positivity
  calc
    _ ≤ |J * hoppingForm m G (sectorInclusion m x)| +
        |U/2 * onsiteForm m (sectorInclusion m x)| := abs_add_le _ _
    _ = J * |hoppingForm m G (sectorInclusion m x)| +
        U/2 * onsiteForm m (sectorInclusion m x) := by
      rw [abs_mul, abs_of_nonneg hJ, abs_of_nonneg (mul_nonneg (by positivity) hon)]
    _ ≤ J * ((siteCount V)^2 * m * ‖x‖^2) + U/2 * ((m:ℝ)^2 * ‖x‖^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hh hJ)
        (mul_le_mul_of_nonneg_left ho (by positivity))
    _ = _ := by ring


/-- The literal block operator norm has quadratic growth in m, uniformly in sector dimension. -/
theorem blockOperator_opNorm_le (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 ≤ U) :
    ‖blockOperator (V := V) m G J U‖ ≤
      J * (siteCount V)^2 * m + U/2 * (m:ℝ)^2 := by
  rw [(blockOperator m G J U).norm_eq_iSup_rayleighQuotient
    (blockOperator_selfAdjoint m G J U).isSymmetric]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp only [hx, ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      map_zero, inner_zero_left, norm_zero, zero_pow (by omega : 2 ≠ 0), zero_div, abs_zero]
    positivity
  · rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
    apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr
    have h := blockOperator_form_abs_le m G J U hJ hU x
    rw [← RCLike.re_eq_complex_re, inner_re_symm] at h
    exact h

/-- Explicit polynomial norm bound for the actual block, using the coarse d² hopping constant. -/
theorem blockOperator_norm_le (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 ≤ U) (x : SectorHilbert V m) :
    ‖blockOperator m G J U x‖ ≤
      (J * (siteCount V)^2 + U/2) * ((m:ℝ)+1)^2 * ‖x‖ := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm₁ : (m : ℝ) ≤ ((m:ℝ)+1)^2 := by nlinarith
  have hm₂ : (m : ℝ)^2 ≤ ((m:ℝ)+1)^2 := by nlinarith
  calc
    _ ≤ ‖blockOperator m G J U‖ * ‖x‖ := (blockOperator m G J U).le_opNorm x
    _ ≤ (J * (siteCount V)^2 * m + U/2 * (m:ℝ)^2) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (blockOperator_opNorm_le m G J U hJ hU) (norm_nonneg _)
    _ ≤ (J * (siteCount V)^2 * ((m:ℝ)+1)^2 + U/2 * ((m:ℝ)+1)^2) * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left hm₁ (by positivity))
        (mul_le_mul_of_nonneg_left hm₂ (by positivity))
    _ = _ := by ring


/-- Source alpha, using the actual finite site count. -/
def coercivityAlpha (U : ℝ) : ℝ := U / (2 * siteCount V)

/-- Coarse replacement for the source's U/2+J*maximum-degree beta. -/
def coarseCoercivityBeta (J U : ℝ) : ℝ := U/2 + J * (siteCount V)^2

/-- The source completing-square shift, with the explicitly coarse beta. -/
def coarseCoercivityGamma (J U : ℝ) : ℝ :=
  (coarseCoercivityBeta (V := V) J U)^2 / (2 * coercivityAlpha (V := V) U) +
    coercivityAlpha (V := V) U / 2 + 1

private theorem shifted_quadratic_scalar (a b t : ℝ) (ha : 0 < a) :
    a/4*(t+1)^2+1 ≤ a*t^2-b*t + (b^2/(2*a)+a/2+1) := by
  have he : a*t^2-b*t + (b^2/(2*a)+a/2+1) - (a/4*(t+1)^2+1) =
      (a*t-b)^2/(2*a) + a/4*(t-1)^2 := by field_simp; ring
  rw [← sub_nonneg, he]
  exact add_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (by positivity)

/-- Shifted coercivity for the literal block, with no Hamiltonian-bound premise. -/
theorem blockOperator_shifted_form_lower (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (x : SectorHilbert V m) :
    (coercivityAlpha (V := V) U / 4 * ((m:ℝ)+1)^2 + 1) * ‖x‖^2 ≤
      (inner ℂ x (blockOperator m G J U x +
        (coarseCoercivityGamma (V := V) J U : ℂ) • x)).re := by
  have ha : 0 < coercivityAlpha (V := V) U := block_coercivity_coefficient_pos U hU
  have hs := shifted_quadratic_scalar (coercivityAlpha (V := V) U)
    (coarseCoercivityBeta (V := V) J U) (m:ℝ) ha
  change _ ≤ coercivityAlpha (V := V) U * (m:ℝ)^2 -
    coarseCoercivityBeta (V := V) J U * m + coarseCoercivityGamma (V := V) J U at hs
  have hl := blockOperator_form_lower m G J U hJ hU.le x
  change (coercivityAlpha (V := V) U * (m:ℝ)^2 -
    coarseCoercivityBeta (V := V) J U * m) * ‖x‖^2 ≤ _ at hl
  have hn : (inner ℂ x x).re = ‖x‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hn]
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖x‖)
  nlinarith

/-- The commuting number-sector lower norm estimate needed for D(H)=D(W²).
It follows from the concrete block form and Cauchy–Schwarz, without squaring
any inequality between noncommuting operators. -/
theorem blockOperator_shifted_norm_lower (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (x : SectorHilbert V m) :
    (coercivityAlpha (V := V) U / 4 * ((m:ℝ)+1)^2 + 1) * ‖x‖ ≤
      ‖blockOperator m G J U x + (coarseCoercivityGamma (V := V) J U : ℂ) • x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp
    calc
      _ = (coercivityAlpha (V := V) U / 4 * ((m:ℝ)+1)^2 + 1) * ‖x‖^2 := by ring
      _ ≤ _ := blockOperator_shifted_form_lower m G J U hJ hU x
      _ ≤ ‖inner ℂ x (blockOperator m G J U x +
          (coarseCoercivityGamma (V := V) J U : ℂ) • x)‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖blockOperator m G J U x +
          (coarseCoercivityGamma (V := V) J U : ℂ) • x‖ := norm_inner_le_norm _ _
      _ = _ := mul_comm _ _






end AbPhLean.C143LiteralNumberSectors
