/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Lower
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Upper
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Window
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Costs
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Radius
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Geometric
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Joining the three interval tests at a cut (l:joined, pl:3605–3641). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem joined_card_bound (μ : PtNorm 1) (t : ℝ) {c : ℝ} (hc : 0 < c)
    (hg : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
      c * (v / u) ^ (1 / 10 : ℝ) * scaleR μ u t ≤ scaleR μ v t ∧
        scaleR μ v t ≤ Real.sqrt (v / u) * scaleR μ u t ∧
        c * v ^ (1 / 4 : ℝ) ≤ scaleR μ v t)
    {K L : ℕ} {a b : ℤ} {l : ℝ} (hL : (1 : ℝ) ≤ L) (hl : (L : ℝ) ≤ l)
    (hw : ((b : ℝ) - a) * L ≤ l) :
    ((joinedShellPieces K a b).card : ℝ) ≤
      (max c⁻¹ (Real.sqrt 3) / c) *
        (4 + 2 * ((2 : ℝ) ^ (1 / 10 : ℝ) / ((2 : ℝ) ^ (1 / 10 : ℝ) - 1))) * scaleR μ l t := by
  let S := joinedShellPieces K a b
  let G := max c⁻¹ (Real.sqrt 3)
  have hl' : 0 < l := by linarith
  have hQ : 0 ≤ scaleR μ l t := Real.sSup_nonneg fun _ hx => hx.1.le
  have hloc (I : ℤ × ℤ) (hi : I ∈ S) :
      1 ≤ G / c * (joinedPieceLength L a b I / l) ^ (1 / 10 : ℝ) * scaleR μ l t := by
    have hB := hL.trans (joinedPieceLength_ge hi)
    have h₁ := (hg _ _ hB le_rfl).2.2
    have hcB := mul_le_mul_of_nonneg_left (Real.one_le_rpow hB (by norm_num : (0 : ℝ) ≤
      1 / 4)) hc.le
    rw [mul_one] at hcB
    have h₂ := joined_scale_bound hc hg (hL.trans hl) hB
      ((joinedPieceLength_le I).1.trans (hw.trans (by linarith)))
    have hh := (hcB.trans h₁).trans h₂
    have hh' : 1 ≤ (G * (joinedPieceLength L a b I / l) ^ (1 / 10 : ℝ) *
        scaleR μ l t) / c := (le_div_iff₀ hc).mpr (by simpa only [one_mul] using hh)
    convert hh' using 1
    ring
  calc
    _ = ∑ _ ∈ S, (1 : ℝ) := by
      change (S.card : ℝ) = _
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ I ∈ S, G / c * (joinedPieceLength L a b I / l) ^ (1 / 10 : ℝ) * scaleR μ l t :=
      Finset.sum_le_sum hloc
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (joined_geometric_sum (by linarith : (0 : ℝ) < L) hl hw (by norm_num))
        (div_nonneg ((inv_pos.mpr hc).le.trans (le_max_left ..)) hc.le)) hQ

private theorem joined_scaleW_lower {μ : PtNorm 1} {t s c : ℝ}
    (hc : 0 < c) (hh : c⁻¹ ^ (4 : ℕ) ≤ s) (hQ : c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    (1 / 4 : ℝ) ≤ scaleW μ s t := by
  have hh' := Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr hc.le) 4) hh
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hc.le)] at hh'
  norm_num at hh'
  have hcc := mul_le_mul_of_nonneg_left hh' hc.le
  rw [mul_inv_cancel₀ hc.ne'] at hcc
  have hQ' : 1 ≤ scaleR μ s t := hcc.trans hQ
  unfold scaleW
  nlinarith only [hQ', sq_nonneg (scaleR μ s t - 1)]

private theorem joined_cut_parameters {L : ℕ} {i₀ i j R : ℤ}
    (hL₀ : (0 : ℝ) < L) (hi : i₀ - R ≤ i) (hij : i < j) (hj : j ≤ i₀ + R) :
    let a := i - i₀
    let b := j - i₀
    let l := ((j : ℝ) - i) * L
    i₀ + a = i ∧ i₀ + b = j ∧ -R ≤ a ∧ b ≤ R ∧ a < b ∧
      l = ((b : ℝ) - a) * L ∧ (L : ℝ) ≤ l ∧ ((b : ℝ) - a) * L ≤ 3 * l := by
  let a := i - i₀
  let b := j - i₀
  let l := ((j : ℝ) - i) * L
  have hai : i₀ + a = i := by dsimp [a]; omega
  have hbj : i₀ + b = j := by dsimp [b]; omega
  have ha : -R ≤ a := by dsimp [a]; omega
  have hb : b ≤ R := by dsimp [b]; omega
  have hab : a < b := by dsimp [a, b]; omega
  have hlag : l = ((b : ℝ) - a) * L := by dsimp [a, b, l]; push_cast; ring
  have hl : (L : ℝ) ≤ l := by
    have hh : (1 : ℝ) ≤ (j : ℝ) - i := by exact_mod_cast (show (1 : ℤ) ≤ j - i by omega)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hL₀.le
  have hw : ((b : ℝ) - a) * L ≤ 3 * l := by rw [← hlag]; linarith
  exact ⟨hai, hbj, ha, hb, hab, hlag, hl, hw⟩

private theorem joined_error_bounds {A s r l p γ Q M η R C : ℝ}
    (hA : 1 ≤ A) (hs : 0 < s) (hr : 0 < r) (hl : 0 < l) (hp : 0 ≤ p) (hγ : 0 ≤ γ)
    (hQ : 0 ≤ Q) (hCM : M + η + R ≤ C) (hCp : 2 * p ≤ C) (hC : 0 ≤ C) :
    let X := chiRatio s r * (1 + s / l)
    let E := A ^ (2 * p) * X ^ γ * Q
    Q ≤ E ∧ (M + η + R) * E ≤ C * A ^ C * chiRatio s r ^ γ * (1 + s / l) ^ γ * Q := by
  intro X E
  have hχ := joined_one_le_chiRatio hs hr
  have hsplit : 1 ≤ 1 + s / l := le_add_of_nonneg_right (div_nonneg hs.le hl.le)
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hχ hsplit
  have hE := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA (by positivity : 0 ≤ 2 * p))
    (Real.one_le_rpow hX hγ)
  refine ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hE hQ, ?_⟩
  unfold E X
  rw [Real.mul_rpow (zero_le_one.trans hχ) (zero_le_one.trans hsplit)]
  calc
    _ = ((M + η + R) * A ^ (2 * p)) * (chiRatio s r ^ γ * (1 + s / l) ^ γ * Q) := by ring
    _ ≤ (C * A ^ C) * (chiRatio s r ^ γ * (1 + s / l) ^ γ * Q) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hCM (Real.rpow_le_rpow_of_exponent_le hA hCp)
          (Real.rpow_nonneg (zero_le_one.trans hA) _) hC)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hχ) _)
          (Real.rpow_nonneg (zero_le_one.trans hsplit) _)) hQ)
    _ = _ := by ring

private theorem joined_large_scale {c u : ℝ} (hu : 0 < u) {k₀ k : ℕ} (hk : k₀ ≤ k)
    (hk₀ : max 1 (max (2 / u) (c⁻¹ ^ (4 : ℕ))) < (k₀ : ℝ)) :
    let L : ℕ := k ^ 19
    1 ≤ (L : ℝ) ∧ 1 ≤ u / 2 * L ∧ c⁻¹ ^ (4 : ℕ) ≤ (L : ℝ) := by
  intro L
  have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall := hk₀.le.trans hk'
  have hk₁ : (1 : ℝ) ≤ k := (le_max_left ..).trans hsmall
  have hLk : (k : ℝ) ≤ L := by
    simpa only [L, Nat.cast_pow] using le_self_pow₀ hk₁ (by decide : 19 ≠ 0)
  have hmax := hsmall.trans hLk
  have hround : 2 / u ≤ (L : ℝ) := (le_max_left ..).trans ((le_max_right ..).trans hmax)
  exact ⟨hk₁.trans hLk, by linarith only [(div_le_iff₀ hu).mp hround],
    (le_max_right ..).trans ((le_max_right ..).trans hmax)⟩

private theorem joined_rounding_budget {V G c p M η : ℝ}
    (hV : 0 ≤ V) (hG : 0 < G) (hc : 0 < c) (hp : 0 ≤ p) :
    let R₀ := 4 * V * (G / c) *
      (4 + 2 * ((2 : ℝ) ^ (1 / 10 : ℝ) / ((2 : ℝ) ^ (1 / 10 : ℝ) - 1)))
    let C := 1 + max (2 * p) (M + η + R₀)
    0 ≤ R₀ ∧ 0 < C ∧ 2 * p ≤ C ∧ M + η + R₀ ≤ C := by
  intro R₀ C
  have hh : 0 < (2 : ℝ) ^ (1 / 10 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hCp : 2 * p ≤ max (2 * p) (M + η + R₀) := le_max_left ..
  have hCM : M + η + R₀ ≤ max (2 * p) (M + η + R₀) := le_max_right ..
  exact ⟨hR₀, by dsimp [C]; linarith, by dsimp [C]; linarith, by dsimp [C]; linarith⟩

private theorem joined_lower_linear_budget {lin Y T Q θ : ℝ}
    (hlin : 0 < lin) (hQ : 0 < Q) (hT : 0 ≤ T) (hθ : θ ≤ 1)
    (hdisp : Y ≤ T * Q ^ 2) :
    (lin / 2) * Y / Q + θ * lin / 2 * T * Q ≤ lin * T * Q := by
  have hlin' : (lin / 2) * Y / Q ≤ (lin / 2) * T * Q := by
    apply (div_le_iff₀ hQ).mpr
    simpa only [pow_two, mul_assoc] using
      mul_le_mul_of_nonneg_left hdisp (by positivity : 0 ≤ lin / 2)
  have hη : θ * lin / 2 ≤ lin / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hθ hlin.le]
  have hη' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη hT) hQ.le
  linarith only [hlin', hη']

/-- (CG-JOINED) **Lemma l:joined** (pl:3605–3641), deterministic on `Z_r ≤ Z`,
conditional on the scale growth and profile bounds. -/
theorem joinedTests_of_shellZ_le_of_inputs
    (h_scaleR_growth :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_profileE_profileK_bounds_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
          (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
            c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
            profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
          (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
            profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω := by
  intro c₁ uStar hc₁ hu _ γ ε' hγ hγ' hε' hε'₁
  obtain ⟨c, hc, hg⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hK⟩ := h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  let G := max c⁻¹ (Real.sqrt 3)
  let lin := c₁ / (G * (3 : ℝ) ^ (1 / 10 : ℝ))
  have hG : 0 < G := (inv_pos.mpr hc).trans_le (le_max_left ..)
  have hlin : 0 < lin := div_pos hc₁ (by positivity)
  let θ := ε' / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ < 1 := by dsimp [θ]; linarith
  let η := θ * lin / 2
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨θ, hθ, ?_⟩
  intro ε hε hεθ p hp
  have hε₁ : ε ≤ 1 := hεθ.le.trans hθ₁.le
  obtain ⟨d, M, hd, hd₁, hM, hbudget⟩ := joined_sum_error_budget μ hc hp hγ hγ' hη
  refine ⟨d, hd, ?_⟩
  intro lam hlam hld
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  let R₀ := 4 * V * (G / c) *
    (4 + 2 * ((2 : ℝ) ^ (1 / 10 : ℝ) / ((2 : ℝ) ^ (1 / 10 : ℝ) - 1)))
  let C := 1 + max (2 * p) (M + η + R₀)
  obtain ⟨hR₀, hC, hCp, hCM⟩ := joined_rounding_budget (M := M) (η := η) hV hG hc hp.le
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max 1 (max (2 / uStar) (c⁻¹ ^ (4 : ℕ))))
  refine ⟨lin / 2, C, by positivity, hC, k₀, ?_⟩
  intro k hk t ht i₀ y₀ ω r Z hLr hrN hZ hz s hLs hsN
  let L : ℕ := k ^ 19
  let N := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
  let h := (y₀ : ℝ) - t * ((i₀ : ℝ) * (L : ℝ))
  let J := shellCount L N
  let R : ℤ := ⌊s / (L : ℝ)⌋₊
  let Q := fun l => scaleR μ l t
  have hkL : (k : ℝ) ^ 19 = (L : ℝ) := (Nat.cast_pow k 19).symm
  simp only [hkL] at hLr hLs hz ⊢
  change (L : ℝ) ≤ r at hLr
  change (L : ℝ) ≤ s at hLs
  change r ≤ N at hrN
  change s ≤ N at hsN
  change shellZ μ t h L N c₁ uStar ε p lam i₀ r ω ≤ ENNReal.ofReal Z at hz
  obtain ⟨hL, hround, hcL⟩ := joined_large_scale hu hk hk₀
  have hL₁ : 1 ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have hs := hL₀.trans_le hLs
  have hr := hL₀.trans_le hLr
  have hWs := joined_scaleW_lower hc (hcL.trans hLs) (hg t ht s s (hL.trans hLs) le_rfl).2.2
  have hR : R ≤ (2 : ℤ) ^ J := joined_floor_le_shell_extent hL₀ hLs hsN
  have hg' := hg t ht
  have hTests (I : ℤ × ℤ) (hI : I ∈ shellIntervals J) :=
    joined_local_tests μ t h L N c₁ uStar ε p lam i₀ ω (hLs.trans hsN) hL₁ hp.le hr hZ hz hI
  let A (x y : Vertex 1) := Z + Real.log (profileH μ t h s x y)
  let X (l : ℝ) := chiRatio s r * (1 + s / l)
  let E (l : ℝ) (x y : Vertex 1) := A x y ^ (2 * p) * X l ^ γ * Q l
  let Err (l : ℝ) (x y : Vertex 1) :=
    C * A x y ^ C * chiRatio s r ^ γ * (1 + s / l) ^ γ * Q l
  have hA (x y : Vertex 1) : 1 ≤ A x y :=
    joined_one_le_error_base μ t h L N c₁ uStar ε p lam i₀ ω hL₀ hLr hrN hlam.le
      (hld.trans hd₁) hZ hz x y
  have hQ (l : ℝ) : 0 ≤ Q l := Real.sSup_nonneg fun _ hx => hx.1.le
  have herrors (l : ℝ) (hl : 0 < l) (x y : Vertex 1) :
      Q l ≤ E l x y ∧ (M + η + R₀) * E l x y ≤ Err l x y :=
    joined_error_bounds (hA x y) hs hr hl hp.le hγ.le (hQ l) hCM hCp hC.le
  have hE (l : ℝ) (hl : 0 < l) (x y : Vertex 1) := (herrors l hl x y).1
  have hErr (l : ℝ) (hl : 0 < l) (x y : Vertex 1) := (herrors l hl x y).2
  have hlocalBudget {a b : ℤ} {l T : ℝ} {x y : Vertex 1}
      (hl : (L : ℝ) ≤ l) (hls : l ≤ 2 * s) (ha : -R ≤ a) (hb : b ≤ R)
      (hw : ((b : ℝ) - a) * L ≤ 3 * l) (hT : 0 ≤ T) (u v : (ℤ × ℤ) → Vertex 1)
      (hf : ∀ I ∈ joinedShellPieces J a b,
        profileH μ t h (joinedPieceLength L a b I) (u I) (v I) ≤
            2 * (profileH μ t h s x y + 4 * T) * (s / joinedPieceLength L a b I)) :
      (∑ I ∈ joinedShellPieces J a b, joinedPieceError μ t h L p lam Z r a b I (u I) (v I)) ≤
        η * T * Q l + M * E l x y := by
    have hh := hbudget hg' hL hl hls hLs hLr ha hb hw hlam hld hZ
      (joined_profileH_ge_two μ t h s x y) (hA x y) hT u v hf
    exact hh.trans_eq (by dsimp [Q, E, X, A]; ring)
  change TestsWithError μ t L (i₀ - R) (i₀ + R) (2 * s) (lin / 2) (uStar / 2) ε' Err ω
  refine ⟨?_, ?_, ?_⟩
  · intro l α hl hls hα hβ x y π hπ hsup
    have hl₀ := hL₀.trans_le hl
    obtain ⟨a, b, ha, hab, hb, hw, hwπ⟩ := joined_enclose_walk hL₀ hl hα hβ π hπ hsup
    obtain ⟨T, u, v, hT, hf, hdisp, hcost, _⟩ :=
      joined_walk_lower μ t h hL₁ hc hc₁ hε₁ hp.le hr hZ hLs hl hls hg' i₀ a b hab.le
        ((neg_le_neg hR).trans ha) (hb.trans hR) ha hb hw ω hTests π hwπ
    have hbudget' := hlocalBudget hl hls ha hb hw hT u v hf
    have hQ₀ : 0 < Q l := (mul_pos hc (Real.rpow_pos_of_pos hl₀ _)).trans_le
      (hg' l l (hL.trans hl) le_rfl).2.2
    have hlinear := joined_lower_linear_budget (θ := θ) hlin hQ₀ hT hθ₁.le
      (by simpa only [Q, scaleW] using hdisp)
    have hlarge := (mul_le_mul_of_nonneg_right
      (show M ≤ M + η + R₀ by linarith) ((hQ l).trans (hE l hl₀ x y))).trans (hErr l hl₀ x y)
    change lin * T * Q l - _ ≤ _ at hcost
    dsimp only [η] at hbudget'
    linarith only [hlinear, hlarge, hcost, hbudget']
  · intro i j hi hij hj hjl y w
    let a := i - i₀
    let b := j - i₀
    let l := ((j : ℝ) - i) * L
    let x := cutSite L i y
    let v := cutSite L j w
    let W := lineOffset t 0 (v - x)
    obtain ⟨hai, hbj, ha, hb, hab, hlag, hl, hw⟩ := joined_cut_parameters hL₀ hi hij hj
    have hl₀ := hL₀.trans_le hl
    have hnon := ((hK t ht l (hL.trans hl)).2 W).1
    apply joined_le_cutReduced μ t L ω i j y w _
    intro π hπ
    have hπ' : IsLayeredWalk L (i₀ + a) (i₀ + b) π := by rwa [hai, hbj]
    obtain ⟨T, u, v', hT, hf, _, hlin', hshape⟩ :=
      joined_walk_lower μ t h hL₁ hc hc₁ hε₁ hp.le hr hZ hLs hl hjl hg' i₀ a b hab.le
        ((neg_le_neg hR).trans ha) (hb.trans hR) ha hb hw ω hTests π hπ'
    have hbudget' := hlocalBudget hl hjl ha hb hw hT u v' hf
    have hshape' := hshape (by rw [hai]; rfl) (by rw [hbj]; rfl) hlag
    have hmix : 1 - ε' ≤ (1 - θ) * (1 - ε) := by
      dsimp [θ] at hεθ ⊢
      nlinarith only [hεθ, mul_nonneg hε.le hε'.le]
    have hgain := mul_le_mul_of_nonneg_right hmix hnon
    have hθcost := mul_le_mul_of_nonneg_left hlin' hθ.le
    have hshape'' := mul_le_mul_of_nonneg_left hshape' (sub_nonneg.mpr hθ₁.le)
    have hη' : η ≤ θ * lin := by dsimp [η]; linarith only [mul_nonneg hθ.le hlin.le]
    have ht' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη' hT) (hQ l)
    have hlarge := (mul_le_mul_of_nonneg_right
      (show M ≤ M + η + R₀ by linarith) ((hQ l).trans (hE l hl₀ x v))).trans (hErr l hl₀ x v)
    change (1 - ε') * profileK μ t l W - Err l x v ≤ _
    dsimp only [Q, x, v, W] at *
    nlinarith only [hθcost, hshape'', hgain, hbudget', ht', hlarge]
  · intro i j hi hij hj hjl y w hd'
    let a := i - i₀
    let b := j - i₀
    let l := ((j : ℝ) - i) * L
    let x := cutSite L i y
    let v := cutSite L j w
    let W := lineOffset t 0 (v - x)
    obtain ⟨hai, hbj, ha, hb, hab, hlag, hl, hw⟩ := joined_cut_parameters hL₀ hi hij hj
    have hl₀ := hL₀.trans_le hl
    have hnon := ((hK t ht l (hL.trans hl)).2 W).1
    have hd'' : |lineOffset t 0 (cutSite L (i₀ + b) w - cutSite L (i₀ + a) y)| ≤
        uStar / 2 * (((b : ℝ) - a) * L) := by
      rwa [hai, hbj, ← hlag]
    obtain ⟨u, v', hprof, hup⟩ :=
      joined_cut_upper μ t h hL₁ hu hε.le hε₁ hround hWs hLs hg'
        i₀ a b y w hab ((neg_le_neg hR).trans ha) (hb.trans hR) ha hb ω hTests hd''
    have hiEq : i₀ + (i - i₀) = i := by omega
    have hjEq : i₀ + (j - i₀) = j := by omega
    have hLen : (((j - i₀ : ℤ) : ℝ) - ((i - i₀ : ℤ) : ℝ)) * L = l := hlag.symm
    simp only [a, b, hiEq, hjEq, hLen] at hup hprof
    have hbudget' := hlocalBudget hl hjl ha hb hw (by norm_num : (0 : ℝ) ≤ 1) u v'
      (by simpa only [mul_one] using hprof)
    have hcard := joined_card_bound μ t hc hg' (K := J) hL hl hlag.ge
    have hround' := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 4 * V)
    have hround'' : 4 * V * ((joinedShellPieces J a b).card : ℝ) ≤ R₀ * Q l := by
      exact hround'.trans_eq (by dsimp [R₀, V, G, Q]; ring)
    have hR' := mul_le_mul_of_nonneg_left (hE l hl₀ x v) hR₀
    have hη' := mul_le_mul_of_nonneg_left (hE l hl₀ x v) hη.le
    have herr := hErr l hl₀ x v
    have hrel := mul_le_mul_of_nonneg_right
      (show 1 + ε ≤ 1 + ε' by dsimp [θ] at hεθ; linarith only [hεθ, hε']) hnon
    refine hup.trans (EReal.coe_le_coe_iff.mpr ?_)
    change _ ≤ (1 + ε') * profileK μ t l W + Err l x v
    nlinarith only [hrel, hbudget', hround'', hR', hη', herr]

end FPPCurvature
