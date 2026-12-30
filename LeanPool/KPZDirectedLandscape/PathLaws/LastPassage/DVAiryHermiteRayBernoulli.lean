/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteMultitimeMultipliers
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteHistoryGapDeterminant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryCountMoments
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

/-! Finite strict-ray count generating functions for Hermite chamber histories. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open PathLaws.DL
open Matrix
open scoped BigOperators NNReal

namespace PathLaws

open Classical in
/-- The finite strict-ray count PGF for the normalized chamber history is the
Hermite overlap determinant, by
`brownianChamberEntranceHistoryLaw_hermite_multitime_bounded_multiplier` and
`integral_hermitePolynomialMode_restrict` (Adler–van Moerbeke §7.1). -/
theorem brownianChamberEntranceHistoryLaw_normalized_ray_count_pgf (n : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (b z : ℝ) :
    (∀ i j : Fin n, IntegrableOn (fun x => hermiteMode i x * hermiteMode j x) (Set.Ioi b)) ∧
    Integrable (fun Y : Fin 1 → BrownianChamber n => z ^
      (Finset.univ.filter (fun i : Fin n => b < (Y 0).val i / Real.sqrt (t 0 : ℝ))).card)
      (brownianChamberEntranceHistoryLaw n t 1) ∧
    (∫ Y : Fin 1 → BrownianChamber n, z ^
      (Finset.univ.filter (fun i : Fin n => b < (Y 0).val i / Real.sqrt (t 0 : ℝ))).card
      ∂brownianChamberEntranceHistoryLaw n t 1) =
      (Matrix.of fun i j : Fin n => (if i = j then 1 else 0) +
        (z - 1) * ∫ x in Set.Ioi b, hermiteMode i x * hermiteMode j x).det := by
  classical
  let q : Fin 1 → ℝ → ℝ := fun _ x => if x ∈ Set.Ioi b then z else 1
  have hq (l : Fin 1) : Measurable (q l) :=
    measurable_const.piecewise measurableSet_Ioi measurable_const
  have hbound (l : Fin 1) (x : ℝ) : |q l x| ≤ max 1 |z| := by
    by_cases hx : b < x
    · simp [q, Set.mem_Ioi, hx]
    · simp [q, Set.mem_Ioi, hx]
  have hs : StrictMono (fun l : Fin 1 => t l) := by
    intro a c hac
    exact (not_lt_of_ge (Subsingleton.elim a c).ge hac).elim
  obtain ⟨f, hf, _, _, _, hI, hE⟩ :=
    brownianChamberEntranceHistoryLaw_hermite_multitime_bounded_multiplier n 0 t ht hs
      (max 1 |z|) (le_max_left _ _) q hq hbound
  have hprod (Y : Fin 1 → BrownianChamber n) :
      (∏ l : Fin 1, ∏ i : Fin n, q l ((Y l).val i / Real.sqrt (t l : ℝ))) =
        z ^ (Finset.univ.filter (fun i : Fin n => b < (Y 0).val i / Real.sqrt (t 0 : ℝ))).card := by
    simp only [Fin.prod_univ_one, q, Set.mem_Ioi]
    rw [← Finset.prod_filter]
    simp
  have hoverlap (i j : Fin n) :
      (∫ x, (f (Fin.last 0) i x * q (Fin.last 0) x) * hermitePolynomialMode j x
        ∂gaussianReal 0 1) =
      (if i = j then 1 else 0) +
        (z - 1) * ∫ x in Set.Ioi b, hermiteMode i x * hermiteMode j x := by
    have hfull := hermitePolynomialMode_orthonormal i j
    have hray := integral_hermitePolynomialMode_restrict i j (measurableSet_Ioi (a := b))
    have he (x : ℝ) :
        (f (Fin.last 0) i x * q (Fin.last 0) x) * hermitePolynomialMode j x =
        hermitePolynomialMode i x * hermitePolynomialMode j x +
        (z - 1) * (Set.Ioi b).indicator
          (fun y => hermitePolynomialMode i y * hermitePolynomialMode j y) x := by
      rw [show Fin.last 0 = (0 : Fin 1) from rfl, hf i]
      by_cases hx : b < x
      · simp [q, Set.mem_Ioi, hx]; ring
      · simp [q, Set.mem_Ioi, hx]
    simp_rw [he, integral_add hfull.1 (((integrable_indicator_iff measurableSet_Ioi).2
      hray.2.1).const_mul _),
      integral_const_mul, integral_indicator measurableSet_Ioi, hfull.2, hray.2.2]
    simp only [Fin.val_inj]
  refine ⟨fun i j => (integral_hermitePolynomialMode_restrict i j measurableSet_Ioi).1, ?_, ?_⟩
  · simpa only [hprod] using hI
  · simpa only [hprod, Finset.univ_eq_empty, Finset.prod_empty, one_mul, hoverlap] using hE

open Classical in
/-- The strict-ray PGF of the actual normalized Brownian melon is the finite
Hermite determinant. The law transfer uses `brownianMelonLaw_reversed_history`,
and the determinant is `brownianChamberEntranceHistoryLaw_normalized_ray_count_pgf`
(Adler–van Moerbeke §7.1). -/
theorem brownianMelonLaw_normalized_ray_count_pgf (n : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (b z : ℝ) :
    (∀ i j : Fin n, IntegrableOn (fun x => hermiteMode i x * hermiteMode j x) (Set.Ioi b)) ∧
    Integrable (fun w : Fin n → NonnegativePath => z ^
      (Finset.univ.filter (fun i : Fin n => b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card)
      (brownianMelonLaw n : Measure _) ∧
    (∫ w : Fin n → NonnegativePath, z ^
      (Finset.univ.filter (fun i : Fin n => b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card
      ∂(brownianMelonLaw n : Measure _)) =
      (Matrix.of fun i j : Fin n => (if i = j then 1 else 0) +
        (z - 1) * ∫ x in Set.Ioi b, hermiteMode i x * hermiteMode j x).det := by
  classical
  let E (w : Fin n → NonnegativePath) (l : Fin 1) (i : Fin n) := w (Fin.rev i) (t l)
  let V (Y : Fin 1 → BrownianChamber n) (l : Fin 1) := (Y l).val
  let Q (v : Fin 1 → Fin n → ℝ) := (Finset.univ.filter (fun i : Fin n =>
    b < v 0 i / Real.sqrt (t 0 : ℝ))).card
  have hE : Measurable E := Measurable.of_eval fun _ => Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply (Fin.rev i))
  have hV : Measurable V := Measurable.of_eval fun l =>
    measurable_subtypeVal.comp (measurable_pi_apply l)
  have hQ : Measurable Q := by
    have hi (i : Fin n) : MeasurableSet {v : Fin 1 → Fin n → ℝ |
        b < v 0 i / Real.sqrt (t 0 : ℝ)} :=
      measurableSet_lt measurable_const (((measurable_pi_apply i).comp
        (measurable_pi_apply (0 : Fin 1))).div_const _)
    have he : Q = fun v => ∑ i : Fin n,
        if b < v 0 i / Real.sqrt (t 0 : ℝ) then 1 else 0 := by
      funext v
      simp only [Q, Finset.card_filter]
    rw [he]
    exact Finset.measurable_sum _ (fun i _ => measurable_const.piecewise (hi i) measurable_const)
  have hs : StrictMono (fun l : Fin 1 => t l) := by
    intro i j hij
    exact (not_lt_of_ge (Subsingleton.elim i j).ge hij).elim
  have hobs := brownianMelonLaw_reversed_history n 0 t (fun l => by
    have hl : (l : ℕ) = 0 := by omega
    simpa [hl] using ht) hs
  change Measure.map E _ = Measure.map V _ at hobs
  have hcount (w : Fin n → NonnegativePath) : Q (E w) =
      (Finset.univ.filter (fun i : Fin n => b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card := by
    dsimp only [Q, E, Fin.val_zero]
    apply Finset.card_equiv (Fin.revPerm : Fin n ≃ Fin n)
    intro i
    simp [Fin.revPerm]
  have hG : Measurable (fun v => z ^ Q v) := (measurable_of_countable _).comp hQ
  obtain ⟨hentry, hI, hpgf⟩ :=
    brownianChamberEntranceHistoryLaw_normalized_ray_count_pgf n t ht b z
  have hmap : Integrable (fun v => z ^ Q v)
      ((brownianChamberEntranceHistoryLaw n t 1).map V) :=
    (integrable_map_measure hG.aestronglyMeasurable hV.aemeasurable).2 hI
  refine ⟨hentry, ?_, ?_⟩
  · have h := (integrable_map_measure hG.aestronglyMeasurable hE.aemeasurable).1
      (hobs.symm ▸ hmap)
    simpa only [Function.comp_def, hcount] using h
  · have he := integral_map (μ := (brownianMelonLaw n : Measure _))
      hE.aemeasurable hG.aestronglyMeasurable
    have hv := integral_map (μ := brownianChamberEntranceHistoryLaw n t 1) hV.aemeasurable
      hG.aestronglyMeasurable
    rw [hobs] at he
    have htransfer := he.symm.trans hv
    simp only [hcount, Q, V] at htransfer
    exact htransfer.trans hpgf


open Classical in
private theorem hermite_restricted_gram_posSemidef (n : ℕ) (S : Set ℝ) :
    (Matrix.of fun i j : Fin n => ∫ x in S, hermiteMode i x * hermiteMode j x).PosSemidef := by
  classical
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    ∫ x in S, hermiteMode i x * hermiteMode j x
  -- Each mode product is integrable on the restricted domain.
  have hi (i j : Fin n) : IntegrableOn (fun x => hermiteMode i x * hermiteMode j x) S :=
    (hermiteMode_orthonormal i j).1.integrableOn
  change G.PosSemidef
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    simp only [G, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  · intro a
    have hc (i j : Fin n) : IntegrableOn
        (fun x => a i * (hermiteMode i x * hermiteMode j x) * a j) S :=
      ((hi i j).const_mul _).mul_const _
    -- Expand the finite square and exchange its two sums with the integral.
    have hexp (x : ℝ) :
        (∑ i : Fin n, ∑ j : Fin n, a i * (hermiteMode i x * hermiteMode j x) * a j) =
          (∑ i : Fin n, a i * hermiteMode i x) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsum : (∑ i : Fin n, ∑ j : Fin n, a i * G i j * a j) =
        ∫ x in S, (∑ i : Fin n, a i * hermiteMode i x) ^ 2 := by
      calc
        _ = ∑ i : Fin n, ∑ j : Fin n, ∫ x in S, a i * (hermiteMode i x * hermiteMode j x) * a j
          := by
          simp only [G, Matrix.of_apply, integral_mul_const, integral_const_mul]
        _ = ∫ x in S, ∑ i : Fin n, ∑ j : Fin n, a i * (hermiteMode i x * hermiteMode j x) * a j
          := by
          rw [integral_finsetSum]
          · apply Finset.sum_congr rfl
            intro i _
            rw [integral_finsetSum _ (fun j _ => hc i j)]
          · exact fun i _ => integrable_finsetSum _ fun j _ => hc i j
        _ = _ := integral_congr_ae (Filter.Eventually.of_forall hexp)
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, ← mul_assoc]
    rw [hsum]
    exact integral_nonneg fun _ => sq_nonneg _

open Classical in
/-- The finite strict-ray Hermite Gram matrix and its complement are positive
semidefinite by orthonormality and integration of finite squares. These are
finite-count inputs to the Lean derivation; DV Lemma 5.2 cites [25, Theorem
4.5.3] for the Airy Bernoulli-sum law, while Adler–van Moerbeke §7.1 supplies
the Hermite determinant context. -/
theorem hermite_ray_gram_posSemidef (n : ℕ) (b : ℝ) :
    (Matrix.of fun i j : Fin n => ∫ x in Set.Ioi b, hermiteMode i x * hermiteMode j x).PosSemidef ∧
    (1 - Matrix.of fun i j : Fin n => ∫ x in Set.Ioi b, hermiteMode i x * hermiteMode j
      x).PosSemidef := by
  classical
  refine ⟨hermite_restricted_gram_posSemidef n _, ?_⟩
  -- Orthonormality identifies the complement Gram matrix with one minus the ray Gram matrix.
  have he : (1 - Matrix.of fun i j : Fin n => ∫ x in Set.Ioi b,
      hermiteMode i x * hermiteMode j x) =
      Matrix.of fun i j : Fin n => ∫ x in (Set.Ioi b)ᶜ, hermiteMode i x * hermiteMode j x := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    rw [setIntegral_compl measurableSet_Ioi (hermiteMode_orthonormal i j).1,
      (hermiteMode_orthonormal i j).2]
    simp only [Fin.val_inj]
  rw [he]
  exact hermite_restricted_gram_posSemidef n _
open Classical in
private theorem hermite_ray_gram_eigenvalues_spec (n : ℕ) (b : ℝ) :
    let p := (hermite_ray_gram_posSemidef n b).1.1.eigenvalues
    (∀ i j : Fin n, IntegrableOn (fun x => hermiteMode i x * hermiteMode j x) (Set.Ioi b)) ∧
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
    ∀ z : ℝ, (Matrix.of fun i j : Fin n => (if i = j then 1 else 0) +
      (z - 1) * ∫ x in Set.Ioi b, hermiteMode i x * hermiteMode j x).det =
        ∏ i, (1 + (z - 1) * p i) := by
  classical
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    ∫ x in Set.Ioi b, hermiteMode i x * hermiteMode j x
  have hG : G.PosSemidef := (hermite_ray_gram_posSemidef n b).1
  have hC : (1 - G).PosSemidef := (hermite_ray_gram_posSemidef n b).2
  let p := hG.1.eigenvalues
  refine ⟨fun i j => (hermiteMode_orthonormal i j).1.integrableOn, ?_, ?_⟩
  · intro i
    refine ⟨hG.eigenvalues_nonneg i, ?_⟩
    -- Evaluate the positive complement on a normalized eigenvector.
    let v : Fin n → ℝ := ⇑(hG.1.eigenvectorBasis i)
    have hn : star v ⬝ᵥ v = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
      simp only [inner_self_eq_norm_sq_to_K, hG.1.eigenvectorBasis.orthonormal.1 i]
      norm_num
    have hv : G *ᵥ v = p i • v := hG.1.mulVec_eigenvectorBasis i
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv, dotProduct_smul, hn] at h
    simp only [smul_eq_mul, mul_one] at h
    linarith
  · intro z
    -- Conjugate the affine matrix by the unitary eigenbasis and take determinants.
    let U := hG.1.eigenvectorUnitary
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => 1 + (z - 1) * p i)
    have he : (Matrix.of fun i j : Fin n => (if i = j then 1 else 0) +
        (z - 1) * ∫ x in Set.Ioi b, hermiteMode i x * hermiteMode j x) =
        Unitary.conjStarAlgAut ℝ _ U D := by
      change 1 + (z - 1) • G = _
      rw [show G = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal p) from hG.1.spectral_theorem]
      rw [← map_smul, ← map_one (Unitary.conjStarAlgAut ℝ _ U), ← map_add]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [D, smul_eq_mul, hij]
    rw [he]
    have hu : (↑U : Matrix (Fin n) (Fin n) ℝ).det * (star (↑U : Matrix (Fin n) (Fin n) ℝ)).det = 1
      := by
      rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.det_mul, D, Matrix.det_diagonal]
    rw [mul_assoc, mul_comm (∏ i, (1 + (z - 1) * p i)), ← mul_assoc, hu, one_mul]
open Classical in
/-- The finite strict-ray Gram eigenvalues lie in the unit interval, and the
count determinant factors as their product by positivity and the Hermitian
spectral theorem. This is the finite Gram derivation; DV Lemma 5.2 cites [25,
Theorem 4.5.3] for the Airy Bernoulli-sum law, and Adler–van Moerbeke §7.1
provides the Hermite determinant context. -/
theorem hermite_ray_gram_spectral_factorization (n : ℕ) (b : ℝ) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      ∀ z : ℝ, (Matrix.of fun i j : Fin n => (if i = j then 1 else 0) +
        (z - 1) * ∫ x in Set.Ioi b, hermiteMode i x * hermiteMode j x).det =
          ∏ i, (1 + (z - 1) * p i) := by
  exact ⟨_, (hermite_ray_gram_eigenvalues_spec n b).2⟩
open Classical in
/-- The actual normalized melon strict-ray PGF is a product with parameters in
`[0,1]`, by `brownianMelonLaw_normalized_ray_count_pgf` and the finite Gram
spectral factorization. The determinant context is Adler–van Moerbeke §7.1;
the Airy Bernoulli-sum theorem cited by DV is [25, Theorem 4.5.3]. -/
theorem brownianMelonLaw_normalized_ray_count_pgf_product (n : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (b : ℝ) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      (∀ i j : Fin n, IntegrableOn (fun x => hermiteMode i x * hermiteMode j x) (Set.Ioi b)) ∧
      ∀ z : ℝ, Integrable (fun w : Fin n → NonnegativePath => z ^
        (Finset.univ.filter (fun i : Fin n => b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card)
        (brownianMelonLaw n : Measure _) ∧
        (∫ w : Fin n → NonnegativePath, z ^
          (Finset.univ.filter (fun i : Fin n => b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card
          ∂(brownianMelonLaw n : Measure _)) = ∏ i, (1 + (z - 1) * p i) := by
  obtain ⟨p, hp, hfactor⟩ := hermite_ray_gram_spectral_factorization n b
  refine ⟨p, hp, (brownianMelonLaw_normalized_ray_count_pgf n t ht b 1).1, ?_⟩
  intro z
  obtain ⟨_, hI, hpgf⟩ := brownianMelonLaw_normalized_ray_count_pgf n t ht b z
  exact ⟨hI, hpgf.trans (hfactor z)⟩

open Classical in
private theorem bernoulli_le_one (p : Set.Icc (0 : ℝ) 1) :
    ∀ᵐ k ∂bernoulliMeasure (1 : ℕ) 0 p, k ≤ 1 := by
  rw [ae_iff_of_countable]
  intro k hk
  by_contra! h
  exact hk (bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton k)
    (by simp; omega) (by simp; omega))

open Classical in
private theorem bernoulli_pi_le_one {n : ℕ} (p : Fin n → Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂Measure.pi (fun i => bernoulliMeasure (1 : ℕ) 0 (p i)), ∀ i, x i ≤ 1 := by
  -- Pull the two-point support back along each evaluation and intersect the events.
  exact Filter.eventually_all.2 fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun j => bernoulliMeasure (1 : ℕ) 0 (p j))
      (i := i)).eventually (bernoulli_le_one (p i))

open Classical in
private theorem bounded_count_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (C : α → ℕ) (hC : Measurable C)
    (n : ℕ) (hbound : ∀ᵐ x ∂μ, C x ≤ n) (f : ℕ → ℝ) :
    Integrable (fun x => f (C x)) μ ∧
      (∫ x, f (C x) ∂μ) =
        ∑ k ∈ Finset.range (n + 1), (μ.map C).real {k} * f k := by
  classical
  -- Clip the count to obtain the pointwise bound required by the shared partition lemma.
  let C' (x : α) := min (C x) n
  have hC' : Measurable C' := hC.min measurable_const
  have hC'bound (x : α) : C' x ≤ n := min_le_right _ _
  have hC'eq : C' =ᵐ[μ] C := hbound.mono fun x hx => min_eq_left hx
  have hbase := integral_of_bounded_count μ n C' hC' hC'bound f
  have hfeq : (fun x => f (C' x)) =ᵐ[μ] fun x => f (C x) :=
    hC'eq.mono fun x hx => congrArg f hx
  refine ⟨hbase.1.congr hfeq, ?_⟩
  rw [← integral_congr_ae hfeq, hbase.2]
  apply Finset.sum_congr rfl
  intro k hk
  have hfiber : {x | C' x = k} =ᵐ[μ] {x | C x = k} := hC'eq.mono fun x hx => by
    simp [hx]
  rw [measureReal_def, measureReal_def, measure_congr hfiber,
    Measure.map_apply hC (measurableSet_singleton k)]
  rfl

open Classical in
private theorem bernoulli_pi_sum_le {n : ℕ} (p : Fin n → Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂Measure.pi (fun i => bernoulliMeasure (1 : ℕ) 0 (p i)),
      (∑ i, x i) ≤ n := by
    filter_upwards [bernoulli_pi_le_one p] with x hx
    calc
      ∑ i, x i ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hx i
      _ = n := by simp

open Classical in
theorem bernoulli_pi_pgf {n : ℕ} (p : Fin n → Set.Icc (0 : ℝ) 1) (z : ℝ) :
    Integrable (fun x : Fin n → ℕ => z ^ (∑ i, x i))
      (Measure.pi fun i => bernoulliMeasure (1 : ℕ) 0 (p i)) ∧
    (∫ x : Fin n → ℕ, z ^ (∑ i, x i)
      ∂Measure.pi (fun i => bernoulliMeasure (1 : ℕ) 0 (p i))) =
      ∏ i, (1 + (z - 1) * (p i : ℝ)) := by
  have hD : Measurable (fun x : Fin n → ℕ => ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  refine ⟨(bounded_count_integral _ _ hD n (bernoulli_pi_sum_le p) (z ^ ·)).1, ?_⟩
  -- Integrate the coordinate powers separately under the product law.
  simp only [← Finset.prod_pow_eq_pow_sum]
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_bernoulliMeasure]
  simp only [pow_one, pow_zero, smul_eq_mul]
  ring

open Classical in
private theorem map_eq_of_bounded_count_pgfs {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : α → ℕ) (D : β → ℕ) (hC : Measurable C) (hD : Measurable D)
    (n : ℕ) (hCn : ∀ᵐ x ∂μ, C x ≤ n) (hDn : ∀ᵐ x ∂ν, D x ≤ n)
    (hpgf : ∀ z : ℝ, (∫ x, z ^ C x ∂μ) = ∫ x, z ^ D x ∂ν) :
    μ.map C = ν.map D := by
  classical
  let P (ρ : Measure ℕ) : Polynomial ℝ :=
    ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (ρ.real {k})
  -- The finite PGFs agree on all reals, so the polynomials agree.
  have he : P (μ.map C) = P (ν.map D) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hall : {z : ℝ | (P (μ.map C)).eval z = (P (ν.map D)).eval z} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, P, Polynomial.eval_finsetSum,
        Polynomial.eval_monomial]
      rw [← (bounded_count_integral μ C hC n hCn (z ^ ·)).2,
        ← (bounded_count_integral ν D hD n hDn (z ^ ·)).2]
      exact hpgf z
    rw [hall]
    exact Set.infinite_univ
  -- On the support, coefficients give atom masses. Outside it, both masses vanish.
  apply Measure.ext_of_singleton
  intro k
  by_cases hk : k ∈ Finset.range (n + 1)
  · have hc := congrArg (fun q : Polynomial ℝ => q.coeff k) he
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq, hk, ite_true] at hc
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hc
  · rw [Measure.map_apply hC (measurableSet_singleton k),
      Measure.map_apply hD (measurableSet_singleton k)]
    have hkn : n < k := by simpa using hk
    have hleft : ∀ᵐ x ∂μ, ¬ C x = k :=
      hCn.mono fun x hx h => hkn.not_ge (h ▸ hx)
    have hright : ∀ᵐ x ∂ν, ¬ D x = k :=
      hDn.mono fun x hx h => hkn.not_ge (h ▸ hx)
    simpa only [Set.preimage, Set.mem_singleton_iff, not_not] using
      (ae_iff.mp hleft).trans (ae_iff.mp hright).symm

open Classical in
private theorem measurable_normalized_melon_ray_count (n : ℕ) (t : ℕ → ℝ≥0) (b : ℝ) :
    Measurable (fun w : Fin n → NonnegativePath =>
      (Finset.univ.filter (fun i : Fin n => b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card) := by
  simp only [Finset.card_filter]
  refine Finset.measurable_sum _ fun i _ => ?_
  have hi : MeasurableSet {w : Fin n → NonnegativePath |
      b < w i (t 0) / Real.sqrt (t 0 : ℝ)} :=
    measurableSet_lt measurable_const (((ContinuousMap.measurable_eval _).comp
      (measurable_pi_apply i)).div_const _)
  exact measurable_const.piecewise hi measurable_const

open Classical in
/-- The finite normalized melon strict-ray count has the Bernoulli product-sum
law with strict-ray Gram eigenvalues as parameters. The PGF is obtained from
`brownianMelonLaw_normalized_ray_count_pgf` and the finite spectral factorization;
`bernoulli_pi_pgf` computes the product-law PGF and
`map_eq_of_bounded_count_pgfs` identifies the finite atom coefficients. DV
Lemma 5.2 cites [25, Theorem 4.5.3] for the Airy Bernoulli-sum law; this is its
finite Hermite derivation, with Hermite determinant context from Adler–van
Moerbeke §7.1. -/
theorem brownian_melon_normalized_ray_count_law (n : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (b : ℝ) :
    ∃ p : Fin n → Set.Icc (0 : ℝ) 1,
      (∀ i j : Fin n, IntegrableOn (fun x => hermiteMode i x * hermiteMode j x) (Set.Ioi b)) ∧
      (∀ i, (p i : ℝ) = (hermite_ray_gram_posSemidef n b).1.1.eigenvalues i) ∧
      Measure.map (fun w : Fin n → NonnegativePath =>
        (Finset.univ.filter (fun i : Fin n => b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card)
        (brownianMelonLaw n : Measure _) =
      Measure.map (fun x : Fin n → ℕ => ∑ i, x i)
        (Measure.pi fun i => bernoulliMeasure (1 : ℕ) 0 (p i)) := by
  classical
  obtain ⟨hentry, hq, hfactor⟩ := hermite_ray_gram_eigenvalues_spec n b
  let p (i : Fin n) : Set.Icc (0 : ℝ) 1 :=
    ⟨(hermite_ray_gram_posSemidef n b).1.1.eigenvalues i, hq i⟩
  refine ⟨p, hentry, fun _ => rfl, ?_⟩
  have hD : Measurable (fun x : Fin n → ℕ => ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  refine map_eq_of_bounded_count_pgfs (brownianMelonLaw n : Measure (Fin n → NonnegativePath))
    (Measure.pi fun i => bernoulliMeasure (1 : ℕ) 0 (p i))
    _ _ (measurable_normalized_melon_ray_count n t b) hD n ?_ (bernoulli_pi_sum_le p) ?_
  · exact Filter.Eventually.of_forall fun _ => (Finset.card_filter_le _ _).trans_eq (by simp)
  · intro z
    obtain ⟨_, hI, hpgf⟩ := brownianMelonLaw_normalized_ray_count_pgf n t ht b z
    obtain ⟨hB, hprod⟩ := bernoulli_pi_pgf p z
    exact hpgf.trans ((hfactor z).trans hprod.symm)

open Classical in
private theorem exp_bounded_summand (s y : ℝ) (hy : |y| ≤ 1) :
    Real.exp (s * y) ≤ 1 + s * y + y ^ 2 * (Real.exp |s| - 1 - |s|) := by
  -- Split the exponential series after its linear term.
  have hseries (a : ℝ) : HasSum (fun k : ℕ => a ^ k / k.factorial) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp a
  have htail (a : ℝ) : Real.exp a = 1 + a +
      ∑' k : ℕ, a ^ (k + 2) / (k + 2).factorial := by
    rw [← (hseries a).tsum_eq, ← (hseries a).summable.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have hsum (a : ℝ) : Summable (fun k : ℕ => a ^ (k + 2) / (k + 2).factorial) :=
    (summable_nat_add_iff 2).2 (hseries a).summable
  have hle : (∑' k : ℕ, (s * y) ^ (k + 2) / (k + 2).factorial) ≤
      y ^ 2 * ∑' k : ℕ, |s| ^ (k + 2) / (k + 2).factorial := by
    rw [← tsum_mul_left]
    refine (hsum (s * y)).tsum_le_tsum (fun k => ?_) ((hsum |s|).mul_left _)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      (s * y) ^ (k + 2) ≤ |(s * y) ^ (k + 2)| := le_abs_self _
      _ = (|s| ^ (k + 2) * |y| ^ k) * y ^ 2 := by
        rw [abs_pow, abs_mul, mul_pow, pow_add |y|, sq_abs, mul_assoc]
      _ ≤ y ^ 2 * |s| ^ (k + 2) := by
        have h := pow_le_one₀ (abs_nonneg y) hy (n := k)
        rw [mul_comm (y ^ 2)]
        gcongr
        exact mul_le_of_le_one_right (by positivity) h
  rw [htail (s * y), htail |s|]
  linarith only [hle]

open Classical in
private theorem centered_bernoulli_mgf (p : Set.Icc (0 : ℝ) 1) (s : ℝ) :
    Integrable (fun k : ℕ => Real.exp (s * ((k : ℝ) - p)))
      (bernoulliMeasure (1 : ℕ) 0 p) ∧
    (∫ k : ℕ, Real.exp (s * ((k : ℝ) - p)) ∂bernoulliMeasure (1 : ℕ) 0 p) ≤
      Real.exp ((p : ℝ) * (1 - p) * (Real.exp |s| - 1 - |s|)) := by
  refine ⟨integrable_bernoulliMeasure _ _ _ _, ?_⟩
  have hp := p.property
  rw [integral_bernoulliMeasure]
  simp only [Nat.cast_one, Nat.cast_zero, smul_eq_mul]
  have h1 := exp_bounded_summand s (1 - (p : ℝ)) (abs_le.mpr (by constructor <;> linarith [hp.1,
    hp.2]))
  have h0 := exp_bounded_summand s (0 - (p : ℝ)) (abs_le.mpr (by constructor <;> linarith [hp.1,
    hp.2]))
  -- The weighted linear terms cancel, and the quadratic coefficient is the variance.
  calc
    _ ≤ (p : ℝ) * (1 + s * (1 - p) + (1 - p : ℝ) ^ 2 * (Real.exp |s| - 1 - |s|)) +
        (1 - p : ℝ) * (1 + s * (0 - p) + (0 - p : ℝ) ^ 2 * (Real.exp |s| - 1 - |s|)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hp.1)
        (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp.2))
    _ = 1 + (p : ℝ) * (1 - p) * (Real.exp |s| - 1 - |s|) := by ring
    _ ≤ _ := by simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp ((p : ℝ) * (1 - p) *
      (Real.exp |s| - 1 - |s|))

open Classical in
theorem bernoulli_pi_mean_variance {n : ℕ} (p : Fin n → Set.Icc (0 : ℝ) 1) :
    let μ := Measure.pi fun i => bernoulliMeasure (1 : ℕ) 0 (p i)
    let S (x : Fin n → ℕ) : ℝ := ∑ i, (x i : ℝ)
    Integrable S μ ∧ (∫ x, S x ∂μ) = ∑ i, (p i : ℝ) ∧
      Var[S; μ] = ∑ i, (p i : ℝ) * (1 - p i) := by
  dsimp only
  let ν (i : Fin n) := bernoulliMeasure (1 : ℕ) 0 (p i)
  let X : Fin n → ℕ → ℝ := fun _ k => k
  have hm (i : Fin n) : Measurable (X i) := measurable_of_countable _
  have hi (i : Fin n) : Integrable (X i) (ν i) := integrable_bernoulliMeasure _ _ _ _
  have hmean (i : Fin n) : (∫ k, X i k ∂ν i) = p i := by
    simp [ν, X, integral_bernoulliMeasure]
  have hLp (i : Fin n) : MemLp (X i) 2 (ν i) := by
    refine MemLp.of_bound (hm i).aestronglyMeasurable 1 ?_
    filter_upwards [bernoulli_le_one (p i)] with k hk
    simpa [X, Real.norm_eq_abs] using hk
  change Integrable (fun x => ∑ i, X i (x i)) (Measure.pi ν) ∧
    (∫ x, ∑ i, X i (x i) ∂Measure.pi ν) = ∑ i, (p i : ℝ) ∧
    Var[(fun x => ∑ i, X i (x i)); Measure.pi ν] = _
  have hcoord (i : Fin n) : Integrable (fun x => X i (x i)) (Measure.pi ν) :=
    integrable_comp_eval (hi i)
  refine ⟨integrable_finsetSum _ (fun i _ => hcoord i), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => hcoord i)]
    simp_rw [integral_comp_eval (μ := ν) ((hm _).aestronglyMeasurable), hmean]
  · -- Independence adds the variances of the coordinate variables.
    have he : (fun x : Fin n → ℕ => ∑ i, X i (x i)) =
        ∑ i, (fun x : Fin n → ℕ => X i (x i)) := by
      funext x
      rw [Finset.sum_apply]
    rw [he]
    rw [variance_sum_pi hLp]
    apply Finset.sum_congr rfl
    intro i _
    rw [variance_eq_integral (hm i).aemeasurable, hmean, show ν i = _ from rfl,
      integral_bernoulliMeasure]
    simp only [X, Nat.cast_one, Nat.cast_zero, smul_eq_mul]
    ring

open Classical in
/-- The finite normalized melon ray count has an integrable centered MGF bounded
using its actual variance. This is the finite bounded-summand step toward DV
Lemma 5.2, using `brownian_melon_normalized_ray_count_law`. -/
theorem brownian_melon_normalized_ray_count_centered_mgf (n : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (b s : ℝ) :
    let μ : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
    let C (w : Fin n → NonnegativePath) : ℝ :=
      (Finset.univ.filter (fun i : Fin n => b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card
    let m := ∫ w, C w ∂μ
    Integrable C μ ∧ Integrable (fun w => C w ^ 2) μ ∧
      Integrable (fun w => Real.exp (s * (C w - m))) μ ∧
      (∫ w, Real.exp (s * (C w - m)) ∂μ) ≤
        Real.exp (Var[C; μ] * (Real.exp |s| - 1 - |s|)) := by
  classical
  dsimp only
  obtain ⟨p, _, _, hlaw⟩ := brownian_melon_normalized_ray_count_law n t ht b
  let μ : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
  let ν := Measure.pi fun i => bernoulliMeasure (1 : ℕ) 0 (p i)
  let C (w : Fin n → NonnegativePath) :=
    (Finset.univ.filter (fun i : Fin n => b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card
  let D (x : Fin n → ℕ) := ∑ i, x i
  have hC : Measurable C := measurable_normalized_melon_ray_count n t b
  have hD : Measurable D := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  -- Transfer test integrals through the common natural-valued count law.
  have htransfer (f : ℕ → ℝ) :
      (∫ w, f (C w) ∂μ) = ∫ x, f (D x) ∂ν :=
    (integral_map hC.aemeasurable (measurable_of_countable f).aestronglyMeasurable).symm.trans
      (hlaw ▸ integral_map hD.aemeasurable (measurable_of_countable f).aestronglyMeasurable)
  have hI (f : ℕ → ℝ) : Integrable (fun w => f (C w)) μ := by
    have hf := (measurable_of_countable f)
    have hprod := (bounded_count_integral ν D hD n (bernoulli_pi_sum_le p) f).1
    apply (integrable_map_measure hf.aestronglyMeasurable hC.aemeasurable).1
    rw [show μ.map C = ν.map D from hlaw]
    exact (integrable_map_measure hf.aestronglyMeasurable hD.aemeasurable).2 hprod
  have hcast (x : Fin n → ℕ) : (D x : ℝ) = ∑ i, (x i : ℝ) := Nat.cast_sum ..
  obtain ⟨_, hmean, hvar⟩ := bernoulli_pi_mean_variance p
  have hm : (∫ w, (C w : ℝ) ∂μ) = ∑ i, (p i : ℝ) := by
    rw [htransfer (fun k => (k : ℝ))]
    simpa only [hcast] using hmean
  have hv : Var[(fun w => (C w : ℝ)); μ] = ∑ i, (p i : ℝ) * (1 - p i) := by
    have hleft : Var[(fun k : ℕ => (k : ℝ)); μ.map C] =
        Var[(fun w => (C w : ℝ)); μ] :=
      variance_map (by fun_prop) hC.aemeasurable
    have hright : Var[(fun k : ℕ => (k : ℝ)); ν.map D] =
        Var[(fun x => (D x : ℝ)); ν] :=
      variance_map (by fun_prop) hD.aemeasurable
    have hlawvar := congrArg (fun ρ : Measure ℕ => Var[(fun k : ℕ => (k : ℝ)); ρ]) hlaw
    rw [hleft, hright] at hlawvar
    have hvarD : Var[(fun x => (D x : ℝ)); ν] = ∑ i, (p i : ℝ) * (1 - p i) := by
      simpa only [D, hcast] using hvar
    exact hlawvar.trans hvarD
  change Integrable (fun w => (C w : ℝ)) μ ∧ Integrable (fun w => (C w : ℝ) ^ 2) μ ∧ _
  refine ⟨hI (fun k => (k : ℝ)), hI (fun k => (k : ℝ) ^ 2), ?_⟩
  rw [hm, hv]
  refine ⟨hI (fun k => Real.exp (s * ((k : ℝ) - ∑ i, (p i : ℝ)))), ?_⟩
  rw [htransfer (fun k => Real.exp (s * ((k : ℝ) - ∑ i, (p i : ℝ))))]
  -- Factor the centered exponential into coordinate exponentials and integrate.
  simp_rw [hcast, ← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (k : ℕ) => Real.exp (s * ((k : ℝ) - p i)))]
  simp only [Finset.sum_mul, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · exact fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le
  · exact fun i _ => (centered_bernoulli_mgf (p i) s).2

end PathLaws
