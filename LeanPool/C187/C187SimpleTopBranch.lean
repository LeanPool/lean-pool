/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Tactic

/-! Estimates for the simple top branch of a compact real-Hilbert resolvent. -/

@[expose] public section

noncomputable section
open InnerProductSpace Module.End
open scoped InnerProductSpace
namespace C187.PassB.SimpleTop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The positive compact resolvent attains its nonzero operator norm as an eigenvalue. -/
theorem exists_unit_top [CompleteSpace H] [Nontrivial H] (R : H →L[ℝ] H)
    (hc : IsCompactOperator R) (hs : R.IsSymmetric)
    (hp : ∀ x : H, 0 ≤ ⟪R x, x⟫_ℝ) (hn : 0 < ‖R‖) :
    ∃ x : H, ‖x‖ = 1 ∧ R x = ‖R‖ • x := by
  have hspec : ‖R‖ ∈ spectrum ℝ R := by
    by_contra h
    have hr : algebraMap ℝ ℝ ‖R‖ ∈ resolventSet ℝ R := spectrum.notMem_iff.mp h
    obtain ⟨ε, hε, hbound⟩ := R.rayleighQuotient_le_of_norm_mem_resolventSet hr
    have habs (x : H) : |R.rayleighQuotient x| ≤ ‖R‖ - ε := by
      have hq : 0 ≤ R.rayleighQuotient x := div_nonneg (hp x) (sq_nonneg _)
      simpa only [abs_of_nonneg hq] using hbound x
    have := ciSup_le habs
    rw [← R.norm_eq_iSup_rayleighQuotient hs] at this
    linarith
  obtain ⟨y, hy, hne⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hn.ne').2 hspec).exists_hasEigenvector
  have he := mem_eigenspace_iff.mp hy
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · simp [norm_smul, norm_ne_zero_iff.mpr hne]
  · rw [map_smul, show R y = ‖R‖ • y from he, smul_comm]

/-- The component perpendicular to a reference unit vector. -/
def transverse (u : H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - (innerSL ℝ u).smulRight u

@[simp] theorem transverse_apply (u x : H) : transverse u x = x - ⟪u, x⟫_ℝ • u := rfl

theorem inner_transverse {u : H} (hu : ‖u‖ = 1) (x : H) :
    ⟪u, transverse u x⟫_ℝ = 0 := by
  simp [inner_sub_right, real_inner_smul_right, hu]

theorem transverse_sq {u : H} (hu : ‖u‖ = 1) (x : H) :
    ‖transverse u x‖ ^ 2 = ‖x‖ ^ 2 - ⟪u, x⟫_ℝ ^ 2 := by
  rw [transverse_apply, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u x,
    norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem transverse_le {u : H} (hu : ‖u‖ = 1) (x : H) : ‖transverse u x‖ ≤ ‖x‖ := by
  have := transverse_sq hu x
  nlinarith [norm_nonneg (transverse u x), norm_nonneg x, sq_nonneg ⟪u, x⟫_ℝ]

theorem commute_transverse {u : H} {R : H →L[ℝ] H} {lam : ℝ}
    (hs : R.IsSymmetric) (he : R u = lam • u) (x : H) :
    transverse u (R x) = R (transverse u x) := by
  have hin : ⟪u, R x⟫_ℝ = lam * ⟪u, x⟫_ℝ := by
    rw [← hs.apply_clm u x, he, real_inner_smul_left]
  simp only [transverse_apply, map_sub, map_smul, he, hin, smul_smul, mul_comm lam]

/-- The isolated top gap controls the transverse part of any perturbed eigenvector. -/
theorem transverse_eigen_bound {u x : H} {R F : H →L[ℝ] H} {lam μ b : ℝ}
    (hu : ‖u‖ = 1) (hs : R.IsSymmetric) (he : R u = lam • u)
    (hb : ∀ y : H, ⟪u, y⟫_ℝ = 0 → ‖R y‖ ≤ b * ‖y‖)
    (hx : (R + F) x = μ • x) :
    (μ - b) * ‖transverse u x‖ ≤ ‖F‖ * ‖x‖ := by
  have hproj := congrArg (transverse u) hx
  simp only [_root_.add_apply, map_add, map_smul, commute_transverse hs he] at hproj
  have htri := norm_add_le (R (transverse u x)) (transverse u (F x))
  rw [hproj, norm_smul, Real.norm_eq_abs] at htri
  have hm := mul_le_mul_of_nonneg_right (le_abs_self μ) (norm_nonneg (transverse u x))
  linarith [hb _ (inner_transverse hu x), transverse_le hu (F x), F.le_opNorm x]

/-- The top eigenspace has at most one direction when the perturbation is below its gap. -/
theorem proportional_top {u v x : H} {R F : H →L[ℝ] H} {lam μ b : ℝ}
    (hu : ‖u‖ = 1) (hs : R.IsSymmetric) (he : R u = lam • u)
    (hb : ∀ y : H, ⟪u, y⟫_ℝ = 0 → ‖R y‖ ≤ b * ‖y‖) (hgap : b + ‖F‖ < μ)
    (hv : (R + F) v = μ • v) (hx : (R + F) x = μ • x) :
    ⟪u, v⟫_ℝ • x = ⟪u, x⟫_ℝ • v := by
  let y := ⟪u, v⟫_ℝ • x - ⟪u, x⟫_ℝ • v
  have hy : (R + F) y = μ • y := by
    simp only [y, map_sub, map_smul, hx, hv, smul_sub, smul_smul]
    simp [mul_comm]
  have hyperp : ⟪u, y⟫_ℝ = 0 := by
    simp [y, inner_sub_right, real_inner_smul_right, mul_comm]
  have h := transverse_eigen_bound hu hs he hb hy
  rw [transverse_apply, hyperp, zero_smul, sub_zero] at h
  have hzero : y = 0 := by
    by_contra hne
    have ht := mul_lt_mul_of_pos_right (show ‖F‖ < μ - b by linarith) (norm_pos_iff.mpr hne)
    linarith
  exact sub_eq_zero.mp hzero

/-- Normalizing and orienting the eigenvector changes its longitudinal component
only at quadratic order in its transverse displacement. -/
theorem longitudinal_quadratic {u x : H} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1)
    (hpos : 0 ≤ ⟪u, x⟫_ℝ) :
    ‖x - u - transverse u x‖ ≤ ‖transverse u x‖ ^ 2 := by
  have hle := abs_real_inner_le_norm u x
  rw [hu, hx, mul_one, abs_of_nonneg hpos] at hle
  have hid : x - u - transverse u x = (⟪u, x⟫_ℝ - 1) • u := by
    rw [transverse_apply, sub_smul, one_smul]
    abel
  rw [hid, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith),
    transverse_sq hu x, hx]
  nlinarith [mul_nonneg hpos (sub_nonneg.mpr hle)]

theorem transverse_idem {u : H} (hu : ‖u‖ = 1) (x : H) :
    transverse u (transverse u x) = transverse u x := by
  rw [transverse_apply u (transverse u x), inner_transverse hu, zero_smul, sub_zero]

/-- The full space inverse used for the reduced first-order equation. On the ground
direction its value is the reciprocal eigenvalue; on the orthogonal complement
it is the reduced resolvent. -/
theorem exists_reduced_inverse [CompleteSpace H] [Nontrivial H] {u : H} {R : H →L[ℝ] H}
    {lam b : ℝ} (hu : ‖u‖ = 1) (hb0 : 0 ≤ b) (hgap : b < lam)
    (hb : ∀ y : H, ⟪u, y⟫_ℝ = 0 → ‖R y‖ ≤ b * ‖y‖) :
    ∃ G : H →L[ℝ] H, ∀ z, G (lam • z - R (transverse u z)) = z := by
  let B := R.comp (transverse u)
  have hB : ‖B‖ ≤ b := ContinuousLinearMap.opNorm_le_bound _ hb0 fun x =>
    (hb _ (inner_transverse hu x)).trans
      (mul_le_mul_of_nonneg_left (transverse_le hu x) hb0)
  have hnot : lam ∉ spectrum ℝ B := by
    intro hmem
    have hn := spectrum.norm_le_norm_of_mem hmem
    rw [Real.norm_eq_abs, abs_of_pos (hb0.trans_lt hgap)] at hn
    linarith
  have hunit := spectrum.notMem_iff.mp hnot
  let G : H →L[ℝ] H := (↑hunit.unit⁻¹ : H →L[ℝ] H)
  have hprod : G * (algebraMap ℝ (H →L[ℝ] H) lam - B) = 1 := hunit.val_inv_mul
  refine ⟨G, fun z => ?_⟩
  exact congrArg (fun A : H →L[ℝ] H => A z) hprod

/-- A quantitative, two-sided first-order approximation of an oriented unit eigenvector.
Here F is the entire perturbation and F − gD its quadratic operator remainder. -/
theorem oriented_first_order {u x : H} {R F D G : H →L[ℝ] H} {lam μ g : ℝ}
    (hu : ‖u‖ = 1) (hs : R.IsSymmetric) (he : R u = lam • u)
    (hx : ‖x‖ = 1) (hpos : 0 ≤ ⟪u, x⟫_ℝ) (heig : (R + F) x = μ • x)
    (hG : ∀ z, G (lam • z - R (transverse u z)) = z) :
    ‖x - u - g • G (transverse u (D u))‖ ≤
      ‖transverse u x‖ ^ 2 + ‖G‖ * (|lam - μ| * ‖transverse u x‖ +
        ‖F‖ * ‖x - u‖ + ‖F - g • D‖) := by
  let q := transverse u x
  have hproj := congrArg (transverse u) heig
  simp only [_root_.add_apply, map_add, map_smul, commute_transverse hs he] at hproj
  change R q + transverse u (F x) = μ • q at hproj
  have hres :
      lam • q - R q - g • transverse u (D u) =
      (lam - μ) • q + transverse u (F (x - u)) + transverse u ((F - g • D) u) := by
    rw [sub_smul, ← hproj]
    simp only [map_sub, sub_apply, smul_apply, map_smul]
    abel
  have hinv : q - g • G (transverse u (D u)) =
      G ((lam - μ) • q + transverse u (F (x - u)) + transverse u ((F - g • D) u)) := by
    rw [← hres, map_sub, map_smul]
    congr 1
    have hq := hG q
    rw [show transverse u q = q from transverse_idem hu x] at hq
    exact hq.symm
  have hsmall : ‖(lam - μ) • q + transverse u (F (x - u)) + transverse u ((F - g • D) u)‖ ≤
      |lam - μ| * ‖q‖ + ‖F‖ * ‖x - u‖ + ‖F - g • D‖ := by
    calc
      _ ≤ (‖(lam - μ) • q‖ + ‖transverse u (F (x - u))‖) +
          ‖transverse u ((F - g • D) u)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hur := (F - g • D).le_opNorm u
        rw [hu, mul_one] at hur
        exact add_le_add (add_le_add le_rfl ((transverse_le hu _).trans (F.le_opNorm _)))
          ((transverse_le hu _).trans hur)
  calc
    _ = ‖(x - u - q) + (q - g • G (transverse u (D u)))‖ := by congr 1; abel
    _ ≤ ‖x - u - q‖ + ‖q - g • G (transverse u (D u))‖ := norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add (longitudinal_quadratic hu hx hpos)
      rw [hinv]
      exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _))

theorem exists_oriented_unit_top [CompleteSpace H] [Nontrivial H] (T : H →L[ℝ] H)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (hp : ∀ x : H, 0 ≤ ⟪T x, x⟫_ℝ) (hn : 0 < ‖T‖) (u : H) :
    ∃ x : H, ‖x‖ = 1 ∧ 0 ≤ ⟪u, x⟫_ℝ ∧ T x = ‖T‖ • x := by
  obtain ⟨x, hx, he⟩ := exists_unit_top T hc hs hp hn
  by_cases hor : 0 ≤ ⟪u, x⟫_ℝ
  · exact ⟨x, hx, hor, he⟩
  · refine ⟨-x, by simp [hx], ?_, by simp [he]⟩
    rw [inner_neg_right]
    linarith

/-- Uniform quadratic approximation of the normalized oriented top eigenvector,
with an explicit coefficient and constant independent of the sign of the perturbation. -/
theorem exists_top_quadratic [CompleteSpace H] [Nontrivial H] {u : H}
    {R D G F : H →L[ℝ] H} {b L K g : ℝ}
    (hu : ‖u‖ = 1) (hs : R.IsSymmetric) (he : R u = ‖R‖ • u)
    (hb0 : 0 ≤ b) (hgap : b < ‖R‖)
    (hb : ∀ y : H, ⟪u, y⟫_ℝ = 0 → ‖R y‖ ≤ b * ‖y‖)
    (hG : ∀ z, G (‖R‖ • z - R (transverse u z)) = z)
    (hpert : ‖F‖ ≤ L * |g|) (hL : 0 ≤ L)
    (hsmall : 2 * ‖F‖ < ‖R‖ - b) (hrem : ‖F - g • D‖ ≤ K * g ^ 2)
    (hc : IsCompactOperator (R + F)) (hs' : (R + F).IsSymmetric)
    (hp : ∀ x : H, 0 ≤ ⟪(R + F) x, x⟫_ℝ) :
    let c := 2 * L / (‖R‖ - b)
    ∃ x : H, ‖x‖ = 1 ∧ 0 < ⟪u, x⟫_ℝ ∧ (R + F) x = ‖R + F‖ • x ∧
      (∀ y : H, (R + F) y = ‖R + F‖ • y → ∃ t : ℝ, y = t • x) ∧
      ‖x - u - g • G (transverse u (D u))‖ ≤
        (c ^ 2 + ‖G‖ * (3 * L * c + K)) * g ^ 2 := by
  let c := 2 * L / (‖R‖ - b)
  have hg : 0 < ‖R‖ - b := sub_pos.mpr hgap
  have hc0 : 0 ≤ c := div_nonneg (by positivity) hg.le
  have hcEq : c * (‖R‖ - b) = 2 * L := div_mul_cancel₀ _ hg.ne'
  have hnorm : |‖R‖ - ‖R + F‖| ≤ ‖F‖ := by
    rw [abs_sub_comm]
    simpa using abs_norm_sub_norm_le (R + F) R
  obtain ⟨hlo, hhi⟩ := abs_le.mp hnorm
  have hgap' : b + ‖F‖ < ‖R + F‖ := by linarith
  have hnormpos : 0 < ‖R + F‖ := by linarith [norm_nonneg F]
  obtain ⟨x, hx, hor, hxe⟩ := exists_oriented_unit_top _ hc hs' hp hnormpos u
  have hstrict : 0 < ⟪u, x⟫_ℝ := by
    apply lt_of_le_of_ne hor
    intro hz
    have ht := transverse_eigen_bound hu hs he hb hxe
    rw [transverse_apply, ← hz, zero_smul, sub_zero, hx, mul_one, mul_one] at ht
    linarith
  have hsimple (y : H) (hy : (R + F) y = ‖R + F‖ • y) : ∃ t : ℝ, y = t • x := by
    have hprop := proportional_top hu hs he hb hgap' hxe hy
    refine ⟨(⟪u, x⟫_ℝ)⁻¹ * ⟪u, y⟫_ℝ, ?_⟩
    rw [← smul_smul, ← hprop, smul_smul, inv_mul_cancel₀ hstrict.ne', one_smul]
  refine ⟨x, hx, hstrict, hxe, hsimple, ?_⟩
  let q := transverse u x
  have hq : ‖q‖ ≤ c * |g| := by
    have h := transverse_eigen_bound hu hs he hb hxe
    rw [hx, mul_one] at h
    change (‖R + F‖ - b) * ‖q‖ ≤ ‖F‖ at h
    have hmul := mul_le_mul_of_nonneg_right
      (show ‖R‖ - b ≤ 2 * (‖R + F‖ - b) by linarith) (norm_nonneg q)
    apply (le_of_mul_le_mul_right _ hg)
    calc
      ‖q‖ * (‖R‖ - b) ≤ 2 * L * |g| := by nlinarith
      _ = c * |g| * (‖R‖ - b) := by rw [mul_right_comm c, hcEq]
  have hq1 : ‖q‖ ≤ 1 := (transverse_le hu x).trans_eq hx
  have hdx : ‖x - u‖ ≤ 2 * (c * |g|) := by
    have ht : ‖x - u‖ ≤ ‖x - u - q‖ + ‖q‖ := by simpa using norm_add_le (x - u - q) q
    have hl := longitudinal_quadratic hu hx hor
    change ‖x - u - q‖ ≤ ‖q‖ ^ 2 at hl
    nlinarith [mul_nonneg (norm_nonneg q) (sub_nonneg.mpr hq1)]
  have ht := oriented_first_order hu hs he hx hor hxe hG (D := D) (g := g)
  apply ht.trans
  have hq2 := sq_le_sq' ((neg_nonpos.mpr (mul_nonneg hc0 (abs_nonneg g))).trans
    (norm_nonneg q)) hq
  have hlin := mul_le_mul (hnorm.trans hpert) hq (norm_nonneg q)
    (mul_nonneg hL (abs_nonneg g))
  have hpertx := mul_le_mul hpert hdx (norm_nonneg _) (mul_nonneg hL (abs_nonneg g))
  change ‖q‖ ^ 2 + ‖G‖ * (|‖R‖ - ‖R + F‖| * ‖q‖ + ‖F‖ * ‖x - u‖ + ‖F - g • D‖) ≤ _
  calc
    _ ≤ (c * |g|) ^ 2 + ‖G‖ * ((L * |g|) * (c * |g|) +
        (L * |g|) * (2 * (c * |g|)) + K * g ^ 2) :=
      add_le_add hq2 (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hlin hpertx) hrem)
        (norm_nonneg _))
    _ = _ := by change _ = (c ^ 2 + ‖G‖ * (3 * L * c + K)) * g ^ 2
                calc
                  _ = c ^ 2 * |g| ^ 2 + ‖G‖ * (3 * L * c * |g| ^ 2 + K * g ^ 2) := by ring
                  _ = _ := by rw [sq_abs]; ring

end C187.PassB.SimpleTop
