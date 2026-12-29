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

/-- The statement assumed as `h_scaleR_growth` in `joinedTests_of_shellZ_le_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_profileE_profileK_bounds_of_useful` in
`joinedTests_of_shellZ_le_of_inputs`. -/
private abbrev ProfileEProfileKBoundsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
          (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
            c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
            profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
          (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
            profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t)

/-- The conclusion of `joinedTests_of_shellZ_le_of_inputs`. -/
private abbrev JoinedTestsOfShellZLeOfInputsConclusion (μ : PtNorm 1) : Prop :=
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
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω

private theorem joinedTests_of_shellZ_le_of_inputs_core_part1 (μ : PtNorm (1 : ℕ)) (c₁ uStar : ℝ)
    (hc₁ : (0 : ℝ) < c₁) (hu : (0 : ℝ) < uStar) (γ ε' : ℝ) (hγ : (0 : ℝ) < γ)
    (hγ' : γ < (1 / 40 : ℝ)) (hε' : (0 : ℝ) < ε') (hε'₁ : ε' < (1 / 10 : ℝ)) (c : ℝ)
    (hc : (0 : ℝ) < c)
    (hg : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → c * (s / r) ^ (1 / 10
        : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ c * s ^ (1 /
        4 : ℝ) ≤ scaleR μ s t) (aux1 aux2 aux3 aux4 aux5 : ℝ)
    (hK : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (s : ℝ), (1 : ℝ) ≤ s → (∀ (B : ℝ), (1 : ℝ) ≤ B → B *
        scaleU μ s t ≤ aux5 → aux3 * B ^ aux1 * scaleR μ s t ≤ profileE μ t s B ∧ profileE μ t s B
        ≤ aux4 * B ^ aux2 * scaleR μ s t) ∧ ∀ (y : ℝ), (0 : ℝ) ≤ profileK μ t s y ∧ profileK μ t s
        y ≤ aux4 * ((1 : ℝ) + |y| / scaleW μ s t) ^ aux2 * scaleR μ s t) :
    let G : ℝ := max c⁻¹ √(3 : ℝ)
    let lin : ℝ := c₁ / (G * (3 : ℝ) ^ (1 / 10 : ℝ))
    ∀ (_hlin : (0 : ℝ) < lin),
    let θ : ℝ := ε' / (2 : ℝ)
    ∀ (_hθ : (0 : ℝ) < θ) (hθ₁ : θ < (1 : ℝ)),
    let η : ℝ := θ * lin / (2 : ℝ)
    ∀ (_hη : (0 : ℝ) < η) (ε : ℝ) (_hε : (0 : ℝ) < ε) (hεθ : ε < θ) (p : ℝ) (hp : (0 : ℝ) < p)
      (_hε₁ : ε ≤ (1 : ℝ)) (d : ℝ) (M : ℝ) (_hd₁ : d ≤ (1 : ℝ))
      (_hbudget : ∀ {t h : ℝ}, (∀ (u v : ℝ), (1 : ℝ) ≤ u → u ≤ v → c * (v / u) ^ (1 / 10 : ℝ) *
          scaleR μ u t ≤ scaleR μ v t ∧ scaleR μ v t ≤ √(v / u) * scaleR μ u t ∧ c * v ^ (1 / 4 :
          ℝ) ≤ scaleR μ v t) → ∀ {K L : ℕ} {a b : ℤ} {s l r lam Z H T : ℝ}, (1 : ℝ) ≤ (↑L : ℝ) →
          (↑L : ℝ) ≤ l → l ≤ (2 : ℝ) * s → (↑L : ℝ) ≤ s → (↑L : ℝ) ≤ r → -(↑⌊s / (↑L : ℝ)⌋₊ : ℤ) ≤
          a → b ≤ (↑⌊s / (↑L : ℝ)⌋₊ : ℤ) → ((↑b : ℝ) - (↑a : ℝ)) * (↑L : ℝ) ≤ (3 : ℝ) * l → (0 :
          ℝ) < lam → lam ≤ d → (0 : ℝ) ≤ Z → (2 : ℝ) ≤ H → (1 : ℝ) ≤ Z + Real.log H → (0 : ℝ) ≤ T
          → ∀ (u v : ℤ × ℤ → Vertex (1 : ℕ)), (∀ I ∈ joinedShellPieces K a b, profileH μ t h
          (joinedPieceLength L a b I) (u I) (v I) ≤ (2 : ℝ) * (H + (4 : ℝ) * T) * (s /
          joinedPieceLength L a b I)) → ∑ I ∈ joinedShellPieces K a b, joinedPieceError μ t h L p
          lam Z r a b I (u I) (v I) ≤ (η * T + M * (Z + Real.log H) ^ ((2 : ℝ) * p) * (chiRatio s
          r * ((1 : ℝ) + s / l)) ^ γ) * scaleR μ l t) (lam : ℝ) (_hlam : (0 : ℝ) < lam)
      (_hld : lam ≤ d),
    let V : ℝ := ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
    let R₀ : ℝ := (4 : ℝ) * V * (G / c) * ((4 : ℝ) + (2 : ℝ) * ((2 : ℝ) ^ (1 / 10 : ℝ) / ((2 : ℝ)
        ^ (1 / 10 : ℝ) - (1 : ℝ))))
    ∀ (_hR₀ : (0 : ℝ) ≤ R₀),
    let C : ℝ := (1 : ℝ) + max ((2 : ℝ) * p) (M + η + R₀)
    ∀ (_hC : (0 : ℝ) < C) (_hCp : (2 : ℝ) * p ≤ C) (_hCM : M + η + R₀ ≤ C) (k₀ : ℕ)
      (hk₀ : max (1 : ℝ) (max ((2 : ℝ) / uStar) (c⁻¹ ^ (4 : ℕ))) < (↑k₀ : ℝ)) (k : ℕ)
      (hk : k₀ ≤ k) (t : ℝ) (ht : |t| ≤ (5 / 4 : ℝ)) (i₀ : ℤ) (y₀ : ℤ) (ω : Config (1 : ℕ))
      (r : ℝ) (Z : ℝ) (_hZ : (0 : ℝ) ≤ Z) (s : ℝ),
    let L : ℕ := k ^ (19 : ℕ)
    let N : ℝ := (4 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (101 / 100 : ℝ)
    let h : ℝ := (↑y₀ : ℝ) - t * ((↑i₀ : ℝ) * (↑L : ℝ))
    let J : ℕ := shellCount L N
    let R : ℤ := (↑⌊s / (↑L : ℝ)⌋₊ : ℤ)
    let Q : ℝ → ℝ := fun (l : ℝ) ↦ scaleR μ l t
    ∀ (hkL : (↑k : ℝ) ^ (19 : ℕ) = (↑L : ℝ)) (hLr : (↑L : ℝ) ≤ r) (hLs : (↑L : ℝ) ≤ s)
      (_hrN : r ≤ N) (_hsN : s ≤ N)
      (_hz : shellZ μ t h L N c₁ uStar ε p lam i₀ r ω ≤ ENNReal.ofReal Z)
      (hk' : (↑k₀ : ℝ) ≤ (↑k : ℝ))
      (hsmall : max (1 : ℝ) (max ((2 : ℝ) / uStar) (c⁻¹ ^ (4 : ℕ))) ≤ (↑k : ℝ))
      (hk₁ : (1 : ℝ) ≤ (↑k : ℝ)) (hLk : (↑k : ℝ) ≤ (↑L : ℝ)) (hL : (1 : ℝ) ≤ (↑L : ℝ))
      (_hL₁ : (1 : ℕ) ≤ L) (hL₀ : (0 : ℝ) < (↑L : ℝ)) (_hs : (0 : ℝ) < s) (_hr : (0 : ℝ) < r)
      (_hround : (1 : ℝ) ≤ uStar / (2 : ℝ) * (↑L : ℝ)) (_hWs : (1 / 4 : ℝ) ≤ scaleW μ s t),
    TestsWithError μ t (k ^ (19 : ℕ)) (i₀ - (↑⌊s / (↑L : ℝ)⌋₊ : ℤ)) (i₀ + (↑⌊s / (↑L : ℝ)⌋₊ : ℤ))
        ((2 : ℝ) * s) (lin / (2 : ℝ)) (uStar / (2 : ℝ)) ε' (fun (l : ℝ) (x y : Vertex (1 : ℕ)) ↦ C
        * (Z + Real.log (profileH μ t ((↑y₀ : ℝ) - t * ((↑i₀ : ℝ) * (↑L : ℝ))) s x y)) ^ C *
        chiRatio s r ^ γ * ((1 : ℝ) + s / l) ^ γ * scaleR μ l t) ω := by
  intro G lin hlin θ hθ hθ₁ η hη ε hε hεθ p hp hε₁ d M hd₁ hbudget lam hlam hld V R₀ hR₀ C hC hCp
    hCM k₀ hk₀ k hk t ht i₀ y₀ ω r Z hZ s L N h J R Q hkL hLr hLs hrN hsN hz hk' hsmall hk₁ hLk hL
      hL₁ hL₀ hs hr hround hWs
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
  have hX (l : ℝ) (hl : 0 < l) : 1 ≤ X l :=
    one_le_mul_of_one_le_of_one_le (joined_one_le_chiRatio hs hr)
      (le_add_of_nonneg_right (div_nonneg hs.le hl.le))
  have hQ (l : ℝ) : 0 ≤ Q l := Real.sSup_nonneg fun _ hx => hx.1.le
  have hE (l : ℝ) (hl : 0 < l) (x y : Vertex 1) : Q l ≤ E l x y := by
    have hh := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (hA x y) (by positivity : 0 ≤ 2 *
    p))
      (Real.one_le_rpow (hX l hl) hγ.le)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (hQ l)
  have hErr (l : ℝ) (hl : 0 < l) (x y : Vertex 1) :
      (M + η + R₀) * E l x y ≤ Err l x y := by
    unfold E Err X
    rw [Real.mul_rpow (zero_le_one.trans (joined_one_le_chiRatio hs hr))
      (show 0 ≤ 1 + s / l by positivity)]
    calc
      _ = ((M + η + R₀) * A x y ^ (2 * p)) *
          (chiRatio s r ^ γ * (1 + s / l) ^ γ * Q l) := by ring
      _ ≤ (C * A x y ^ C) * (chiRatio s r ^ γ * (1 + s / l) ^ γ * Q l) := by
        have hχ := zero_le_one.trans (joined_one_le_chiRatio hs hr)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hCM (Real.rpow_le_rpow_of_exponent_le (hA x y) hCp)
            (Real.rpow_nonneg (zero_le_one.trans (hA x y)) _) hC.le)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hχ _) (by positivity)) (hQ l))
      _ = _ := by ring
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
    have hlin' : (lin / 2) * |lineOffset t 0 (y - x)| / Q l ≤ (lin / 2) * T * Q l := by
      apply (div_le_iff₀ hQ₀).mpr
      simpa only [Q, scaleW, pow_two, mul_assoc] using
        mul_le_mul_of_nonneg_left hdisp (by positivity : 0 ≤ lin / 2)
    have hη' : η ≤ lin / 2 := by
      dsimp [η]
      nlinarith only [mul_le_mul_of_nonneg_right hθ₁.le hlin.le]
    have hsmall' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη' hT) (hQ l)
    have hlarge := (mul_le_mul_of_nonneg_right
      (show M ≤ M + η + R₀ by linarith) ((hQ l).trans (hE l hl₀ x y))).trans (hErr l hl₀ x y)
    change lin * T * Q l - _ ≤ _ at hcost
    linarith only [hlin', hsmall', hlarge, hcost, hbudget']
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

/-- The proof of `joinedTests_of_shellZ_le_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem joinedTests_of_shellZ_le_of_inputs_core (h_scaleR_growth : ScaleRGrowthInput)
    (h_profileE_profileK_bounds_of_useful : ProfileEProfileKBoundsOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    JoinedTestsOfShellZLeOfInputsConclusion μ := by
  unfold JoinedTestsOfShellZLeOfInputsConclusion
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
  let V := μ.1 (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  let R₀ := 4 * V * (G / c) *
    (4 + 2 * ((2 : ℝ) ^ (1 / 10 : ℝ) / ((2 : ℝ) ^ (1 / 10 : ℝ) - 1)))
  have hR₀ : 0 ≤ R₀ := by
    have hh : 0 < (2 : ℝ) ^ (1 / 10 : ℝ) - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by
    norm_num))
    dsimp [R₀]
    positivity
  let C := 1 + max (2 * p) (M + η + R₀)
  have hC : 0 < C := by dsimp [C]; have := le_max_left (2 * p) (M + η + R₀); linarith
  have hCp : 2 * p ≤ C := by dsimp [C]; linarith only [le_max_left (2 * p) (M + η + R₀)]
  have hCM : M + η + R₀ ≤ C := by dsimp [C]; linarith only [le_max_right (2 * p) (M + η + R₀)]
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
  have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall : max 1 (max (2 / uStar) (c⁻¹ ^ (4 : ℕ))) ≤ (k : ℝ) := hk₀.le.trans hk'
  have hk₁ : (1 : ℝ) ≤ k := (le_max_left ..).trans hsmall
  have hLk : (k : ℝ) ≤ L := hkL ▸ le_self_pow₀ hk₁ (by decide : 19 ≠ 0)
  have hL : (1 : ℝ) ≤ L := hk₁.trans hLk
  have hL₁ : 1 ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have hs := hL₀.trans_le hLs
  have hr := hL₀.trans_le hLr
  have hround : 1 ≤ uStar / 2 * L := by
    have hh : 2 / uStar ≤ (L : ℝ) :=
      (le_max_left ..).trans ((le_max_right ..).trans (hsmall.trans hLk))
    have hh' := (div_le_iff₀ hu).mp hh
    linarith only [hh']
  have hWs := joined_scaleW_lower hc
    ((le_max_right ..).trans ((le_max_right ..).trans (hsmall.trans (hLk.trans hLs))))
    (hg t ht s s (hL.trans hLs) le_rfl).2.2
  exact joinedTests_of_shellZ_le_of_inputs_core_part1 μ c₁ uStar hc₁ hu γ ε' hγ hγ' hε' hε'₁ c hc
    hg _ _ _ _ _ hK hlin hθ hθ₁ hη ε hε hεθ p hp hε₁ d M hd₁ hbudget lam hlam hld hR₀ hC hCp hCM
    k₀ hk₀ k hk t ht i₀ y₀ ω r Z hZ s hkL hLr hLs hrN hsN hz hk' hsmall hk₁ hLk hL hL₁ hL₀ hs hr
    hround hWs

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
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω :=
  joinedTests_of_shellZ_le_of_inputs_core h_scaleR_growth h_profileE_profileK_bounds_of_useful F
    hU P hP μ hμ

end FPPCurvature
