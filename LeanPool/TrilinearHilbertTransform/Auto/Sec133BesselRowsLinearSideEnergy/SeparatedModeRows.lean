/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

/- Adapted for Lean Pool from roos-j/lean-trilinearht at
7b4209609e6a7fb9d9935973ee8541495f943660. Imports, names, proof organization and
Mathlib interfaces have been updated; original authorship is retained above. -/

meta import LeanPool.TrilinearHilbertTransform.Auto.ProofTools -- shake: keep

public import LeanPool.TrilinearHilbertTransform.Auto.Sec132TwoGraphsHeightStabilization
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Separated mode rows and Bessel bounds

The phase estimates and Bessel lemmas used to assemble the row operators of the linear side.
-/

@[expose] public section

section
namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

/-! ### Separated mode rows (lem:mode-rows, blueprint lines 2049-2059) -/

/-- Blueprint lines 2054-2055: a quadratic phase difference whose derivative `2αx + β` exceeds
`θ` at one point of a cell `[a, a + r]`, with slope variation `2|α| r ≤ θ/2`, has normalized
oscillatory integral at most `8/(θ r)` on the cell. -/
theorem cell_cross_pair_le (α β γ : ℝ) {a r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a (a + r)) (hlarge : θ ≤ |2 * α * x₀ + β|)
    (hvar : 2 * |α| * r ≤ θ / 2) :
    r⁻¹ * ‖∫ x in Set.Icc a (a + r), fourierWave 1 (α * x ^ 2 + β * x + γ)‖ ≤ 8 / (θ * r) := by
  have hlower : ∀ x ∈ Set.Icc a (a + r), θ / 2 ≤ |2 * α * x + β| := by
    intro x hx
    have hxx : |x - x₀| ≤ r := by
      rw [abs_le]; constructor <;> linarith only [hx.1, hx.2, hx₀.1, hx₀.2]
    have hd : |(2 * α * x + β) - (2 * α * x₀ + β)| ≤ θ / 2 := by
      rw [show (2 * α * x + β) - (2 * α * x₀ + β) = 2 * α * (x - x₀) by ring, abs_mul,
        abs_mul, abs_two]
      calc 2 * |α| * |x - x₀| ≤ 2 * |α| * r := by gcongr
        _ ≤ θ / 2 := hvar
    have := abs_sub_abs_le_abs_sub (2 * α * x₀ + β) (2 * α * x + β)
    rw [abs_sub_comm] at this
    linarith only [hlarge, hd, this]
  have h := quadratic_oscillatory_integral_bound α β γ (by linarith) (by positivity) hlower
  calc r⁻¹ * ‖∫ x in Set.Icc a (a + r), fourierWave 1 (α * x ^ 2 + β * x + γ)‖ ≤
        r⁻¹ * (4 / (θ / 2)) := by gcongr
    _ = 8 / (θ * r) := by field_simp; ring

/-- `Σ ‖γ_n‖ ≤ √|N| (Σ ‖γ_n‖²)^{1/2}`. -/
theorem sum_norm_le_sqrt_card_mul {ν : Type*} (N : Finset ν) (γ : ν → ℂ) :
    ∑ n ∈ N, ‖γ n‖ ≤ Real.sqrt N.card * Real.sqrt (∑ n ∈ N, ‖γ n‖ ^ 2) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt N (fun _ => (1 : ℝ)) (fun n => ‖γ n‖)
  simpa using this

section ModeRows
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Blueprint line 2058: two finite mode combinations with pairwise normalized inner products at
most `ε` on an overlap of length `L` pair to at most `ε L √|M| √|M'| b b'`. -/
theorem mode_combination_cross_le {μ μ' : Type*} (M : Finset μ) (M' : Finset μ')
    (β : μ → ℂ) (β' : μ' → ℂ) (x : μ → μ' → ℂ) {ε L : ℝ} (hεL : 0 ≤ ε * L)
    (hx : ∀ m ∈ M, ∀ m' ∈ M', ‖x m m'‖ ≤ ε * L) :
    ‖∑ m ∈ M, ∑ m' ∈ M', β m * β' m' * x m m'‖ ≤
      ε * L * (Real.sqrt M.card * Real.sqrt (∑ m ∈ M, ‖β m‖ ^ 2)) *
        (Real.sqrt M'.card * Real.sqrt (∑ m' ∈ M', ‖β' m'‖ ^ 2)) := by
  calc ‖∑ m ∈ M, ∑ m' ∈ M', β m * β' m' * x m m'‖ ≤
        ∑ m ∈ M, ∑ m' ∈ M', ‖β m‖ * ‖β' m'‖ * (ε * L) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m' hm' => ?_)
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hx m hm m' hm') (by positivity)
    _ = ε * L * ((∑ m ∈ M, ‖β m‖) * (∑ m' ∈ M', ‖β' m'‖)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m' _
        ring
    _ ≤ ε * L * ((Real.sqrt M.card * Real.sqrt (∑ m ∈ M, ‖β m‖ ^ 2)) *
          (Real.sqrt M'.card * Real.sqrt (∑ m' ∈ M', ‖β' m'‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (sum_norm_le_sqrt_card_mul M β)
          (sum_norm_le_sqrt_card_mul M' β') (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (by positivity)) hεL
    _ = _ := by ring

/-- Symmetric overlap and diagonal bounds control the absolute synthesis energy error.
The upper and lower almost-orthogonality estimates are its two order consequences. -/
theorem almost_orthogonal_synthesis_error {κ : Type*} (s : Finset κ) (v : κ → H)
    (b ℓ : κ → ℝ) (w : κ → κ → ℝ) {D η : ℝ} (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hw0 : ∀ e e', 0 ≤ w e e') (hws : ∀ e e', w e e' = w e' e)
    (hcross : ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → ‖inner ℂ (v e) (v e')‖ ≤ η * w e e' * b e * b e')
    (hmult : ∀ e ∈ s, ∑ e' ∈ s, w e e' ≤ D * ℓ e)
    (hdiag : ∀ e ∈ s, ℓ e * b e ^ 2 ≤ D ^ 2 * ‖v e‖ ^ 2) :
    |‖∑ e ∈ s, v e‖ ^ 2 - ∑ e ∈ s, ‖v e‖ ^ 2| ≤
      η * D ^ 3 * ∑ e ∈ s, ‖v e‖ ^ 2 := by
  classical
  have! hexp : ‖∑ e ∈ s, v e‖ ^ 2 =
      ∑ e ∈ s, ∑ e' ∈ s, RCLike.re (inner ℂ (v e) (v e')) := by
    rw [@norm_sq_eq_re_inner ℂ, sum_inner]
    simp only [inner_sum, map_sum]
  have! hdiagSum : (∑ e ∈ s, ∑ e' ∈ s, if e = e' then ‖v e‖ ^ 2 else 0) =
      ∑ e ∈ s, ‖v e‖ ^ 2 := by
    simp only [Finset.sum_ite_eq]
    exact Finset.sum_congr rfl fun e he => by simp only [he, ↓reduceIte]
  have! hpt : ∀ e ∈ s, ∀ e' ∈ s,
      |RCLike.re (inner ℂ (v e) (v e')) - (if e = e' then ‖v e‖ ^ 2 else 0)| ≤
        η * (w e e' * ((b e ^ 2 + b e' ^ 2) / 2)) := by
    intro e he e' he'
    have! hw2 : 0 ≤ η * (w e e' * ((b e ^ 2 + b e' ^ 2) / 2)) := by
      have := hw0 e e'
      positivity
    by_cases hee : e = e'
    · subst e'
      rw [ite_eq_left rfl, ← @norm_sq_eq_re_inner ℂ, sub_self, abs_zero]
      exact hw2
    · rw [ite_eq_right hee, sub_zero]
      refine (RCLike.abs_re_le_norm _).trans ((hcross e he e' he' hee).trans ?_)
      have! h2 : b e * b e' ≤ (b e ^ 2 + b e' ^ 2) / 2 := by
        nlinarith only [sq_nonneg (b e - b e')]
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hη (hw0 e e'))
      linarith only [this]
  have! hsym : ∑ e ∈ s, ∑ e' ∈ s, w e e' * ((b e ^ 2 + b e' ^ 2) / 2) =
      ∑ e ∈ s, ∑ e' ∈ s, w e e' * b e ^ 2 := by
    have! hswap : ∑ e ∈ s, ∑ e' ∈ s, w e e' * b e' ^ 2 = ∑ e ∈ s, ∑ e' ∈ s, w e e' * b e ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro e' _
      rw [hws]
    have! hsplit : ∑ e ∈ s, ∑ e' ∈ s, w e e' * ((b e ^ 2 + b e' ^ 2) / 2) =
        (∑ e ∈ s, ∑ e' ∈ s, w e e' * b e ^ 2 + ∑ e ∈ s, ∑ e' ∈ s, w e e' * b e' ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro e _
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro e' _
      ring
    rw [hsplit, hswap]; ring
  have! hmain : ∑ e ∈ s, ∑ e' ∈ s, w e e' * b e ^ 2 ≤ D ^ 3 * ∑ e ∈ s, ‖v e‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro e he
    rw [← Finset.sum_mul]
    calc (∑ e' ∈ s, w e e') * b e ^ 2 ≤ D * ℓ e * b e ^ 2 :=
          mul_le_mul_of_nonneg_right (hmult e he) (sq_nonneg _)
      _ = D * (ℓ e * b e ^ 2) := by ring
      _ ≤ D * (D ^ 2 * ‖v e‖ ^ 2) := mul_le_mul_of_nonneg_left (hdiag e he) hD
      _ = D ^ 3 * ‖v e‖ ^ 2 := by ring
  calc |‖∑ e ∈ s, v e‖ ^ 2 - ∑ e ∈ s, ‖v e‖ ^ 2| =
        |∑ e ∈ s, ∑ e' ∈ s,
          (RCLike.re (inner ℂ (v e) (v e')) - (if e = e' then ‖v e‖ ^ 2 else 0))| := by
          simp only [Finset.sum_sub_distrib]
          rw [← hexp, hdiagSum]
    _ ≤ ∑ e ∈ s, ∑ e' ∈ s,
        |RCLike.re (inner ℂ (v e) (v e')) - (if e = e' then ‖v e‖ ^ 2 else 0)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ s, ∑ e' ∈ s, η * (w e e' * ((b e ^ 2 + b e' ^ 2) / 2)) :=
          Finset.sum_le_sum fun e he => Finset.sum_le_sum fun e' he' => hpt e he e' he'
    _ = η * ∑ e ∈ s, ∑ e' ∈ s, w e e' * ((b e ^ 2 + b e' ^ 2) / 2) := by
          simp only [Finset.mul_sum]
    _ ≤ η * (D ^ 3 * ∑ e ∈ s, ‖v e‖ ^ 2) := by
          rw [hsym]
          exact mul_le_mul_of_nonneg_left hmain hη
    _ = η * D ^ 3 * ∑ e ∈ s, ‖v e‖ ^ 2 := by ring

/-- Blueprint lines 2057-2058: almost-orthogonal synthesis. If `|⟨f_e, f_f⟩| ≤ η w_{ef} b_e b_f`
for `e ≠ f`, with symmetric overlaps `w` of multiplicity `Σ_f w_{ef} ≤ D ℓ_e` and diagonal control
`ℓ_e b_e² ≤ D² ‖f_e‖²`, then `‖Σ f_e‖² ≤ (1 + η D³) Σ ‖f_e‖²`. -/
theorem almost_orthogonal_synthesis {κ : Type*} (s : Finset κ) (v : κ → H)
    (b ℓ : κ → ℝ) (w : κ → κ → ℝ) {D η : ℝ} (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hw0 : ∀ e e', 0 ≤ w e e') (hws : ∀ e e', w e e' = w e' e)
    (hcross : ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → ‖inner ℂ (v e) (v e')‖ ≤ η * w e e' * b e * b e')
    (hmult : ∀ e ∈ s, ∑ e' ∈ s, w e e' ≤ D * ℓ e)
    (hdiag : ∀ e ∈ s, ℓ e * b e ^ 2 ≤ D ^ 2 * ‖v e‖ ^ 2) :
    ‖∑ e ∈ s, v e‖ ^ 2 ≤ (1 + η * D ^ 3) * ∑ e ∈ s, ‖v e‖ ^ 2 := by
  have h := (abs_le.mp (almost_orthogonal_synthesis_error s v b ℓ w hη hD hw0 hws
    hcross hmult hdiag)).2
  nlinarith only [h]

/-- Blueprint line 2057 ("by duality"): row outputs `g_e = P_e F` of orthogonal projections satisfy
`Re⟨g_e, F⟩ = ‖g_e‖²`, so a synthesis bound `‖Σ g_e‖² ≤ C Σ ‖g_e‖²` gives
`Σ ‖g_e‖² ≤ C ‖F‖²`. -/
theorem rows_bessel_of_synthesis {κ : Type*} (s : Finset κ) (g : κ → H) (F : H) {C : ℝ}
    (hC : 0 ≤ C) (hproj : ∀ e ∈ s, RCLike.re (inner ℂ (g e) F) = ‖g e‖ ^ 2)
    (hsyn : ‖∑ e ∈ s, g e‖ ^ 2 ≤ C * ∑ e ∈ s, ‖g e‖ ^ 2) :
    ∑ e ∈ s, ‖g e‖ ^ 2 ≤ C * ‖F‖ ^ 2 := by
  set E := ∑ e ∈ s, ‖g e‖ ^ 2
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : E = RCLike.re (inner ℂ (∑ e ∈ s, g e) F) := by
    rw [sum_inner, map_sum]
    exact (Finset.sum_congr rfl hproj).symm
  have hle : E ≤ ‖∑ e ∈ s, g e‖ * ‖F‖ := by
    rw [hE]; exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsq : E ^ 2 ≤ C * E * ‖F‖ ^ 2 := by
    calc E ^ 2 ≤ (‖∑ e ∈ s, g e‖ * ‖F‖) ^ 2 := pow_le_pow_left₀ hE0 hle 2
      _ = ‖∑ e ∈ s, g e‖ ^ 2 * ‖F‖ ^ 2 := by ring
      _ ≤ C * E * ‖F‖ ^ 2 := mul_le_mul_of_nonneg_right hsyn (sq_nonneg _)
  rcases hE0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- Blueprint `lem:mode-rows` (lines 2049-2059), assembled: projection-row outputs `g_e = P_e F`
on cells of lengths `ℓ_e` with coefficient norms `b_e`, with cross pairings at most
`η w_{ef} b_e b_f` (`η = D_*^{-199}` from `cell_cross_pair_le`, `fourier_sum_tail_le`,
`mode_combination_cross_le`), overlap multiplicity `D_*` and private-coordinate diagonal control,
satisfy `Σ ‖P_e F‖² ≤ (1 + η D_*³) ‖F‖²`. -/
theorem separated_projection_rows {κ : Type*} (s : Finset κ) (g : κ → H) (F : H)
    (b ℓ : κ → ℝ) (w : κ → κ → ℝ) {D η : ℝ} (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hproj : ∀ e ∈ s, RCLike.re (inner ℂ (g e) F) = ‖g e‖ ^ 2)
    (hw0 : ∀ e e', 0 ≤ w e e') (hws : ∀ e e', w e e' = w e' e)
    (hcross : ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → ‖inner ℂ (g e) (g e')‖ ≤ η * w e e' * b e * b e')
    (hmult : ∀ e ∈ s, ∑ e' ∈ s, w e e' ≤ D * ℓ e)
    (hdiag : ∀ e ∈ s, ℓ e * b e ^ 2 ≤ D ^ 2 * ‖g e‖ ^ 2) :
    ∑ e ∈ s, ‖g e‖ ^ 2 ≤ (1 + η * D ^ 3) * ‖F‖ ^ 2 :=
  rows_bessel_of_synthesis s g F (by positivity) hproj
    (almost_orthogonal_synthesis s g b ℓ w hη hD hw0 hws hcross hmult hdiag)

end ModeRows

section HeteroRows
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Joint Bessel bounds for rows with group-dependent targets (lines 2068-2072) -/

/-- Blueprint lines 2068-2072: rows `R_{G,k} : H → F_G` that are Bessel with constant `c` within
each group `G`, and whose adjoint outputs `S_G = Σ_k R_{G,k}^* R_{G,k} h` satisfy the whole-range
almost orthogonality `‖Σ_G S_G‖² ≤ C Σ_G ‖S_G‖²`, have joint squared sum at most `C c ‖h‖²`. -/
theorem joint_bessel_hetero {ι : Type*} {κ : ι → Type*} [Fintype ι] (F : ι → Type*)
    [∀ G, NormedAddCommGroup (F G)] [∀ G, InnerProductSpace ℂ (F G)] [∀ G, CompleteSpace (F G)]
    (s : ∀ G, Finset (κ G)) (R : ∀ G, κ G → H →L[ℂ] F G) {c : ℝ} (hc : 0 ≤ c)
    (hgrp : ∀ G x, ∑ k ∈ s G, ‖R G k x‖ ^ 2 ≤ c * ‖x‖ ^ 2) {C : ℝ} (hC : 0 ≤ C) (h : H)
    (hwr : ‖∑ G, ∑ k ∈ s G, ContinuousLinearMap.adjoint (R G k) (R G k h)‖ ^ 2 ≤
      C * ∑ G, ‖∑ k ∈ s G, ContinuousLinearMap.adjoint (R G k) (R G k h)‖ ^ 2) :
    ∑ G, ∑ k ∈ s G, ‖R G k h‖ ^ 2 ≤ C * c * ‖h‖ ^ 2 := by
  set X := ∑ G, ∑ k ∈ s G, ‖R G k h‖ ^ 2
  set S := ∑ G, ∑ k ∈ s G, ContinuousLinearMap.adjoint (R G k) (R G k h)
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hXS : X = RCLike.re (inner ℂ h S) := by
    simp only [S, inner_sum, ContinuousLinearMap.adjoint_inner_right, map_sum, X]
    refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun k _ => ?_
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hSG : ‖S‖ ^ 2 ≤ C * c * X := by
    refine hwr.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun G _ =>
      synthesis_le_of_bessel' (s G) (R G) hc (hgrp G) (fun k => R G k h)
  have hCc : 0 ≤ C * c := mul_nonneg hC hc
  have hXle : X ≤ ‖h‖ * Real.sqrt (C * c * X) := by
    refine hXS.le.trans ((RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left (by
      rw [← Real.sqrt_sq (norm_nonneg S)]; exact Real.sqrt_le_sqrt hSG) (norm_nonneg _)
  rcases eq_or_lt_of_le hX0 with h0 | hpos
  · rw [← h0]; positivity
  · have h1 : X ^ 2 ≤ ‖h‖ ^ 2 * (C * c * X) := by
      have := pow_le_pow_left₀ hX0 hXle 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
    have h2 : X * X ≤ (C * c * ‖h‖ ^ 2) * X := by nlinarith
    exact le_of_mul_le_mul_right h2 hpos

end HeteroRows

/-- Blueprint line 2091, first term: for `1 ≤ p_h ≤ M` the shifted logarithmic increments
`Σ_{h<n} log(p_{h+Δ}/p_h)` sum to at most `Δ log M`. -/
theorem sum_log_shift_le {p : ℕ → ℝ} {M : ℝ} (hp1 : ∀ h, 1 ≤ p h) (hpM : ∀ h, p h ≤ M)
    (Δ n : ℕ) :
    ∑ h ∈ Finset.range n, (Real.log (p (h + Δ)) - Real.log (p h)) ≤ Δ * Real.log M := by
  have htel : ∀ n, ∑ h ∈ Finset.range n, (Real.log (p (h + Δ)) - Real.log (p h)) =
      ∑ i ∈ Finset.range Δ, (Real.log (p (n + i)) - Real.log (p i)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have := Finset.sum_range_sub (fun i => Real.log (p (n + i))) Δ
      simp only [add_zero] at this
      have e : ∑ i ∈ Finset.range Δ, (Real.log (p (n + 1 + i)) - Real.log (p i)) =
          ∑ i ∈ Finset.range Δ, (Real.log (p (n + i)) - Real.log (p i)) +
            ∑ i ∈ Finset.range Δ, (Real.log (p (n + (i + 1))) - Real.log (p (n + i))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [show n + 1 + i = n + (i + 1) by ring]; ring
      rw [e, this]
  rw [htel]
  calc ∑ i ∈ Finset.range Δ, (Real.log (p (n + i)) - Real.log (p i)) ≤
      ∑ _i ∈ Finset.range Δ, Real.log M := by
        apply Finset.sum_le_sum; intro i _
        have h1 := Real.log_nonneg (hp1 i)
        have h2 := Real.log_le_log (by linarith [hp1 (n + i)]) (hpM (n + i))
        linarith
    _ = Δ * Real.log M := by simp

/-- Blueprint line 2091, second term: along a chain `P_i ⊆ C_i ⊆ P_{i+1}` of positive sizes,
`Σ_i log(|C_i|/|P_i|) ≤ log |P_N| - log |P_0|`. -/
theorem sum_log_chain_le {a c : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hac : ∀ i, a i ≤ c i)
    (hca : ∀ i, c i ≤ a (i + 1)) (N : ℕ) :
    ∑ i ∈ Finset.range N, (Real.log (c i) - Real.log (a i)) ≤
      Real.log (a N) - Real.log (a 0) := by
  rw [← Finset.sum_range_sub (fun i => Real.log (a i))]
  apply Finset.sum_le_sum; intro i _
  have := Real.log_le_log (lt_of_lt_of_le (ha i) (hac i)) (hca i)
  linarith

end TrilinearHT.Auto

end

section

namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

section GlobalLiftOp
variable {Pr Md : Type*} [Fintype Pr] [Fintype Md] [DecidableEq Pr]

namespace LiftData
variable (L : LiftData Pr Md)

theorem norm_op_le (F : ColumnL2 Pr) : ‖L.op F‖ ≤ Real.sqrt 5 * ‖F‖ :=
  (L.op.le_opNorm F).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) (norm_nonneg _))

end LiftData

end GlobalLiftOp

theorem fourierWave_one_mul (x y : ℝ) :
    fourierWave 1 x * fourierWave 1 y = fourierWave 1 (x + y) := by
  simp only [fourierWave, one_mul]
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]

/-- Blueprint lines 2054-2056: a quadratic oscillation `e(αy² + βy + γ)` against an amplitude `Z`
that is, on the cell `[a, a + r]`, a finite Fourier sum `Σ c_k e(ν_k y)` up to `τ`: if every
shifted derivative `2αx + β + ν_k` exceeds `Θ` at some point of the cell and the slope varies by
at most `Θ/2`, the normalized pairing is at most `(Σ |c_k|) 8/(Θ r) + τ`. -/
theorem expanded_pair_le {κ : Type*} (S : Finset κ) (c : κ → ℂ) (ν : κ → ℝ) (Z : ℝ → ℂ)
    {a r Θ τ : ℝ} (hr : 0 < r) (hΘ : 0 < Θ) (hZm : Measurable Z) (hZb : ∀ y, ‖Z y‖ ≤ 1)
    (hZ : ∀ y ∈ Set.Icc a (a + r), ‖Z y - ∑ k ∈ S, c k * fourierWave 1 (ν k * y)‖ ≤ τ)
    (α β γ : ℝ) (hlarge : ∀ k ∈ S, ∃ x₀ ∈ Set.Icc a (a + r), Θ ≤ |2 * α * x₀ + (β + ν k)|)
    (hvar : 2 * |α| * r ≤ Θ / 2) :
    r⁻¹ * ‖∫ y in Set.Icc a (a + r), Z y * fourierWave 1 (α * y ^ 2 + β * y + γ)‖ ≤
      (∑ k ∈ S, ‖c k‖) * (8 / (Θ * r)) + τ := by
  set I := Set.Icc a (a + r)
  have! hIfin : volume I < ⊤ := by simp [I]
  have! hvol : volume.real I = r := by
    simp only [I, Real.volume_real_Icc]; rw [max_eq_left (by linarith)]; ring
  have! hwc : ∀ ξ : ℝ, Continuous fun y : ℝ => fourierWave 1 (ξ * y) := fun ξ =>
    (fourierWave_continuous 1).comp (continuous_const.mul continuous_id)
  have! hqc : Continuous fun y : ℝ => fourierWave 1 (α * y ^ 2 + β * y + γ) :=
    (fourierWave_continuous 1).comp (by fun_prop)
  set P : ℝ → ℂ := fun y => ∑ k ∈ S, c k * fourierWave 1 (ν k * y)
  have! hPc : Continuous P := continuous_finsetSum _ fun k _ => continuous_const.mul (hwc _)
  have! hq1 : ∀ y, ‖fourierWave 1 (α * y ^ 2 + β * y + γ)‖ = 1 := fun y => by
    simp [fourierWave]
  have! hint1 : IntegrableOn (fun y => (Z y - P y) * fourierWave 1 (α * y ^ 2 + β * y + γ)) I := by
    refine Measure.integrableOn_of_bounded (M := 1 + ∑ k ∈ S, ‖c k‖) hIfin.ne ?_ ?_
    · exact ((hZm.sub hPc.measurable).mul hqc.measurable).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul, hq1, mul_one]
      refine (norm_sub_le _ _).trans (add_le_add (hZb y) ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      simp [fourierWave]
  have! hint2 : IntegrableOn (fun y => P y * fourierWave 1 (α * y ^ 2 + β * y + γ)) I :=
    (hPc.mul hqc).integrableOn_Icc
  have! hsplit : ∫ y in I, Z y * fourierWave 1 (α * y ^ 2 + β * y + γ) =
      (∫ y in I, (Z y - P y) * fourierWave 1 (α * y ^ 2 + β * y + γ)) +
        ∑ k ∈ S, c k * ∫ y in I, fourierWave 1 (α * y ^ 2 + (β + ν k) * y + γ) := by
    have! e2 : ∀ y, P y * fourierWave 1 (α * y ^ 2 + β * y + γ) =
        ∑ k ∈ S, c k * fourierWave 1 (α * y ^ 2 + (β + ν k) * y + γ) := fun y => by
      simp only [P, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, fourierWave_one_mul]; congr 2; ring
    have! e3 : ∫ y in I, P y * fourierWave 1 (α * y ^ 2 + β * y + γ) =
        ∑ k ∈ S, c k * ∫ y in I, fourierWave 1 (α * y ^ 2 + (β + ν k) * y + γ) := by
      simp_rw [e2]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      · intro k _
        exact (continuous_const.mul ((fourierWave_continuous 1).comp
          (by fun_prop))).integrableOn_Icc
    rw [← e3, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    ring
  have! hb1 : ‖∫ y in I, (Z y - P y) * fourierWave 1 (α * y ^ 2 + β * y + γ)‖ ≤ τ * r := by
    rw [← hvol]
    refine norm_setIntegral_le_of_norm_le_const hIfin fun y hy => ?_
    rw [norm_mul, hq1, mul_one]; exact hZ y hy
  have! hb2 : ∀ k ∈ S, ‖∫ y in I, fourierWave 1 (α * y ^ 2 + (β + ν k) * y + γ)‖ ≤
      r * (8 / (Θ * r)) := by
    intro k hk
    obtain ⟨x₀, hx₀, hl⟩ := hlarge k hk
    have! h := cell_cross_pair_le α (β + ν k) γ hr hΘ hx₀ hl hvar
    rw [inv_mul_le_iff₀ hr] at h; exact h
  rw [hsplit, inv_mul_le_iff₀ hr]
  refine (norm_add_le _ _).trans ?_
  have! hsum : ‖∑ k ∈ S, c k * ∫ y in I, fourierWave 1 (α * y ^ 2 + (β + ν k) * y + γ)‖ ≤
      ∑ k ∈ S, ‖c k‖ * (r * (8 / (Θ * r))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb2 k hk) (norm_nonneg _)
  rw [← Finset.sum_mul] at hsum
  nlinarith [hb1, hsum]

/-- The pointwise pairing of two modes of one role and group: the common gauge cancels. -/
theorem modeWave_mul_conj (z : ChartTag) (δ : ℝ) (ρ : Fin z.dim → ℝ) (cl : ℤ)
    (lam a γ lam' a' γ' y : ℝ) :
    modeWave z δ ρ cl lam a γ y * (starRingEnd ℂ) (modeWave z δ ρ cl lam' a' γ' y) =
      gaugeSq δ ρ (fun i => z.θ i * y) * fourierWave 1 ((lam - lam') * y ^ 2 +
        (2 * lam' * a' - 2 * lam * a + γ - γ') * y +
          (lam * a ^ 2 - γ * a - lam' * a' ^ 2 + γ' * a')) := by
  rw [← centerCut_sq_eq]
  simp only [modeWave, map_mul, Complex.conj_ofReal, fourierWave, one_mul]
  have hc : ∀ t : ℝ, (starRingEnd ℂ) (Real.fourierChar t : ℂ) = (Real.fourierChar (-t) : ℂ) :=
    fun t => by rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [hc, hc]
  have hm : ∀ s t : ℝ, (Real.fourierChar s : ℂ) * (Real.fourierChar t : ℂ) =
      (Real.fourierChar (s + t) : ℂ) := fun s t => by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  have e : ((centerCut z δ ρ y : ℝ) : ℂ) * (Real.fourierChar ((cl : ℝ) * centerPhase z ρ y) : ℂ) *
      (Real.fourierChar (lam * (y - a) ^ 2 + γ * (y - a)) : ℂ) *
      (((centerCut z δ ρ y : ℝ) : ℂ) *
        (Real.fourierChar (-((cl : ℝ) * centerPhase z ρ y)) : ℂ) *
        (Real.fourierChar (-(lam' * (y - a') ^ 2 + γ' * (y - a'))) : ℂ)) =
      ((centerCut z δ ρ y : ℝ) : ℂ) ^ 2 *
        ((Real.fourierChar ((cl : ℝ) * centerPhase z ρ y) : ℂ) *
          (Real.fourierChar (-((cl : ℝ) * centerPhase z ρ y)) : ℂ)) *
        ((Real.fourierChar (lam * (y - a) ^ 2 + γ * (y - a)) : ℂ) *
          (Real.fourierChar (-(lam' * (y - a') ^ 2 + γ' * (y - a'))) : ℂ)) := by ring
  rw [e, hm, hm, add_neg_cancel, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
  congr 3
  ring

end TrilinearHT.Auto

end
