/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Partition
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Geometric
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Errors
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Radius

/-! Summing the local error terms and absorbing the transverse variation (pl:3624–3636). -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Error of a clipped piece read from its containing shell. -/
noncomputable def joinedPieceError (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (p lam Z r : ℝ)
    (a b : ℤ) (I : ℤ × ℤ) (x y : Vertex 1) : ℝ :=
  let w := ((I.2 : ℝ) - I.1) * L
  testError μ t h p (Z * chiRatio w r ^ lam) w (joinedPieceLength L a b I) x y

theorem joined_profileH_ge_two (μ : PtNorm 1) (t h b : ℝ) (x y : Vertex 1) :
    2 ≤ profileH μ t h b x y := by
  unfold profileH scaleW
  exact le_add_of_nonneg_right (by positivity)

/-- Growth for normalized lengths at most three times the lag. -/
theorem joined_scale_bound {Q : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
      c * (v / u) ^ (1 / 10 : ℝ) * Q u ≤ Q v ∧
        Q v ≤ Real.sqrt (v / u) * Q u ∧ c * v ^ (1 / 4 : ℝ) ≤ Q v)
    {l b : ℝ} (hl : 1 ≤ l) (hb : 1 ≤ b) (hbl : b ≤ 3 * l) :
    Q b ≤ max c⁻¹ (Real.sqrt 3) * (b / l) ^ (1 / 10 : ℝ) * Q l := by
  have hl0 : 0 < l := by linarith
  have hb0 : 0 < b := by linarith
  have hQ : 0 ≤ Q l := (by positivity : 0 ≤ c * l ^ (1 / 4 : ℝ)).trans (hg l l hl le_rfl).2.2
  have hG : 0 ≤ max c⁻¹ (Real.sqrt 3) := (Real.sqrt_nonneg _).trans (le_max_right ..)
  rcases le_total b l with hh | hh
  · have hg' := (hg b l hb hh).1
    have hδ : 0 < c * (l / b) ^ (1 / 10 : ℝ) := by positivity
    have he : (c * (l / b) ^ (1 / 10 : ℝ))⁻¹ = c⁻¹ * (b / l) ^ (1 / 10 : ℝ) := by
      rw [mul_inv, ← Real.inv_rpow (by positivity), inv_div]
    calc
      _ ≤ Q l / (c * (l / b) ^ (1 / 10 : ℝ)) := (le_div_iff₀ hδ).mpr (by rwa [mul_comm])
      _ = c⁻¹ * (b / l) ^ (1 / 10 : ℝ) * Q l := by rw [div_eq_mul_inv, he, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) hQ
  · have hdiv := (div_le_iff₀ hl0).mpr hbl
    have hpow : 1 ≤ (b / l) ^ (1 / 10 : ℝ) :=
      Real.one_le_rpow ((one_le_div hl0).mpr hh) (by norm_num)
    calc
      _ ≤ Real.sqrt (b / l) * Q l := (hg l b hl hh).2.1
      _ ≤ Real.sqrt 3 * Q l :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiv) hQ
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_max_right ..).trans (le_mul_of_one_le_right hG hpow)) hQ

/-- Normalized cut offsets bound the profile height at the local scale. -/
theorem joined_piece_profile_bound (μ : PtNorm 1) (t h : ℝ)
    {s b T : ℝ} (hb : 0 < b) (hbs : b ≤ s) (hT : 0 ≤ T)
    (hWb : 0 < scaleW μ b t) (hWs : 0 < scaleW μ s t) (hscale : scaleW μ s t ≤ s / b * scaleW μ b t)
    {x y u v : Vertex 1}
    (hoff : |lineOffset t h u| + |lineOffset t h v| ≤
      2 * (|lineOffset t h x| + |lineOffset t h y|) + 4 * T * scaleW μ s t) :
    profileH μ t h b u v ≤ (2 * (profileH μ t h s x y + 4 * T)) * (s / b) := by
  let W := scaleW μ s t
  let R := s / b
  let A := |lineOffset t h x| + |lineOffset t h y|
  let B := |lineOffset t h u| + |lineOffset t h v|
  have hR : 1 ≤ R := (one_le_div hb).mpr hbs
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hW : 0 < W := hWs
  change 2 + B / scaleW μ b t ≤ (2 * (2 + A / W + 4 * T)) * R
  have hRB : B / scaleW μ b t ≤ (2 * (A / W) + 4 * T) * R := by
    apply (div_le_iff₀ hWb).mpr
    calc
      _ ≤ 2 * A + 4 * T * W := hoff
      _ = (2 * (A / W) + 4 * T) * W := by field_simp
      _ ≤ (2 * (A / W) + 4 * T) * (R * scaleW μ b t) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  nlinarith only [hRB, hR, mul_nonneg hT (show 0 ≤ R by linarith)]

/-- For sufficiently small shell-weight exponent, the error on any family of clipped
shells is bounded by the joined error plus an arbitrarily small multiple of the
normalized transverse variation. -/
theorem joined_sum_error_budget (μ : PtNorm 1) {c p γ η : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hγ : 0 < γ) (hγ' : γ < 1 / 40) (hη : 0 < η) :
    ∃ d M : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < M ∧
    ∀ {t h : ℝ},
    (∀ u v : ℝ, 1 ≤ u → u ≤ v →
      c * (v / u) ^ (1 / 10 : ℝ) * scaleR μ u t ≤ scaleR μ v t ∧
        scaleR μ v t ≤ Real.sqrt (v / u) * scaleR μ u t ∧
        c * v ^ (1 / 4 : ℝ) ≤ scaleR μ v t) →
    ∀ {K L : ℕ} {a b : ℤ} {s l r lam Z H T : ℝ},
      1 ≤ (L : ℝ) → (L : ℝ) ≤ l → l ≤ 2 * s → (L : ℝ) ≤ s →
      (L : ℝ) ≤ r → -(⌊s / L⌋₊ : ℤ) ≤ a → b ≤ (⌊s / L⌋₊ : ℤ) →
      ((b : ℝ) - a) * L ≤ 3 * l → 0 < lam → lam ≤ d → 0 ≤ Z →
      2 ≤ H → 1 ≤ Z + Real.log H → 0 ≤ T →
      ∀ u v : (ℤ × ℤ) → Vertex 1,
      (∀ I ∈ joinedShellPieces K a b,
        profileH μ t h (joinedPieceLength L a b I) (u I) (v I) ≤
          2 * (H + 4 * T) * (s / joinedPieceLength L a b I)) →
      (∑ I ∈ joinedShellPieces K a b, joinedPieceError μ t h L p lam Z r a b I (u I) (v I)) ≤
        (η * T + M * (Z + Real.log H) ^ (2 * p) *
          (chiRatio s r * (1 + s / l)) ^ γ) * scaleR μ l t := by
  let d := γ / (4 * (1 + p))
  let G := max c⁻¹ (Real.sqrt 3)
  let e := 1 / 10 - d * p
  let D := 1 + (Real.log 3 + 2 / d) / Real.log 2
  let geo : ℝ := 4 + 2 * (2 ^ e / (2 ^ e - 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hdp : d * p ≤ γ / 4 := by
    have heq : d * (4 * (1 + p)) = γ := by dsimp [d]; field_simp
    nlinarith only [heq, hd]
  have he : 0 < e := by dsimp [e]; linarith only [hdp, hγ']
  have hgeo : 0 < geo := by
    have h := Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) he
    have hn : 0 < (2 : ℝ) ^ e - 1 := sub_pos.mpr h
    dsimp [geo]
    positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hG : 0 < G := (inv_pos.mpr hc).trans_le (le_max_left ..)
  obtain ⟨J, hJ, hlog⟩ := joined_log_height_pow_le hp
  let A₀ := p * D ^ p * 3 ^ e * geo * G * (1 + Real.log 2) ^ p * J
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  refine ⟨d, η / 2 + A₀ ^ 2 / (2 * η), hd, hd₁, by positivity, ?_⟩
  intro t h hg K L a b s l r lam Z H T hL hLl _ hLs hLr ha hb hwindow hlam hld hZ hH hA hT u v hprof
  let X := chiRatio s r * (1 + s / l)
  let A := Z + Real.log H
  let A' := Z + Real.log (2 * (H + 4 * T))
  have hL0 : 0 < (L : ℝ) := by linarith
  have hl := hL0.trans_le hLl
  have hs := hL0.trans_le hLs
  have hr := hL0.trans_le hLr
  have hX : 1 ≤ X :=
    one_le_mul_of_one_le_of_one_le (joined_one_le_chiRatio hs hr) (le_add_of_nonneg_right (by
    positivity))
  have hQ : 0 ≤ scaleR μ l t := Real.sSup_nonneg fun _ ha => ha.1.le
  have hA' : 0 ≤ A' := by dsimp [A']; exact add_nonneg hZ (Real.log_nonneg (by linarith))
  have hlocal (I : ℤ × ℤ) (hI : I ∈ joinedShellPieces K a b) :
      joinedPieceError μ t h L p lam Z r a b I (u I) (v I) ≤
        p * D ^ p * A' ^ p * X ^ (d * p) * (joinedPieceLength L a b I / l) ^ e *
          (G * scaleR μ l t) := by
    let B := joinedPieceLength L a b I
    let w := ((I.2 : ℝ) - I.1) * L
    let U := chiRatio s r * (s / B)
    have hLB : (L : ℝ) ≤ B := joinedPieceLength_ge hI
    have hB := hL0.trans_le hLB
    have hBw : B ≤ w := (joinedPieceLength_le I).2
    have hw := hB.trans_le hBw
    have hI' := joinedShellPieces_mem.mp hI
    have hIa : -(⌊s / L⌋₊ : ℤ) < I.2 :=
      ha.trans_lt ((le_max_left ..).trans_lt (hI'.2.trans_le (min_le_right ..)))
    have hIb : I.1 < (⌊s / L⌋₊ : ℤ) :=
      ((le_max_right ..).trans_lt (hI'.2.trans_le (min_le_left ..))).trans_le hb
    have hws : w ≤ s := joined_shell_length_le_radius hLs hI'.1 hIa hIb
    have hBwall : B ≤ 3 * l := (joinedPieceLength_le I).1.trans hwindow
    have hsB : 1 ≤ s / B := (one_le_div hB).mpr (hBw.trans hws)
    have hchi := joined_one_le_chiRatio hs hr
    have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hchi hsB
    have hUB : U ≤ X / (B / l) := by
      dsimp [X, U]
      rw [div_div_eq_mul_div, mul_assoc, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith only [hchi])
      apply (div_le_div_iff_of_pos_right hB).mpr
      rw [add_mul, one_mul, div_mul_cancel₀ _ hl.ne']
      linarith only [hl]
    have hχ : chiRatio w r ≤ U := by
      calc
        _ ≤ chiRatio w s * chiRatio s r := joined_chiRatio_le_mul hw hs hr
        _ ≤ (s / B) * chiRatio s r := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          apply max_le
          · exact ((div_le_one hs).mpr hws).trans hsB
          · exact div_le_div_of_nonneg_left hs.le hB hBw
        _ = U := mul_comm _ _
    have hz : Z * chiRatio w r ^ lam ≤ Z * U ^ lam :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by exact (zero_le_one.trans (joined_one_le_chiRatio hw hr))) hχ hlam.le) hZ
    have hloglen : 2 + w / B ≤ 3 * U := by
      have hh := mul_le_mul_of_nonneg_right hchi (show 0 ≤ s / B by linarith)
      have hh' := div_le_div_of_nonneg_right hws hB.le
      rw [one_mul] at hh
      linarith only [hh, hh', hU]
    have hBU : s / B ≤ U := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hchi (div_nonneg hs.le hB.le)
    have hprofile := (hprof I hI).trans (mul_le_mul_of_nonneg_left hBU (show 0 ≤ 2 * (H + 4 * T) by
    linarith))
    have hscale := joined_scale_bound hc hg (hL.trans hLl) (hL.trans hLB) hBwall
    rw [mul_right_comm] at hscale
    refine joined_test_error_bound μ t h hp hd hld hZ hU (by linarith) (by positivity) hUB
      (by linarith) (by positivity) hloglen hprofile hz hscale (mul_nonneg hG.le hQ) ?_
    have h₁ := Real.log_nonneg (show 1 ≤ 2 + w / B by have := div_nonneg hw.le hB.le; linarith)
    have h₂ := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (joined_profileH_ge_two μ t h B (u
    I) (v I)))
    exact add_nonneg (add_nonneg (mul_nonneg hZ (Real.rpow_nonneg
      (zero_le_one.trans (joined_one_le_chiRatio hw hr)) _)) h₁) h₂
  have hgeo' : (∑ I ∈ joinedShellPieces K a b, (joinedPieceLength L a b I / l) ^ e) ≤ 3 ^ e * geo :=
  by
    have hf (I : ℤ × ℤ) (hi : I ∈ joinedShellPieces K a b) :
        (joinedPieceLength L a b I / l) ^ e =
          3 ^ e * (joinedPieceLength L a b I / (3 * l)) ^ e := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3)
        (div_nonneg (hL0.le.trans (joinedPieceLength_ge hi)) (by positivity))]
      congr 1
      field_simp
    rw [Finset.sum_congr rfl hf, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (joined_geometric_sum hL0 (by linarith) hwindow he) (by
    positivity)
  have hin : A' ^ p ≤ (1 + Real.log 2) ^ p * J * A ^ p * Real.sqrt (1 + 2 * T) := by
    have hh : A ≤ Z + Real.log (H + 4 * T) :=
      add_le_add_right (Real.log_le_log (by linarith) (by linarith)) Z
    have hAA : 1 ≤ Z + Real.log (H + 4 * T) := hA.trans hh
    have hA'' : A' ≤ (1 + Real.log 2) * (Z + Real.log (H + 4 * T)) := by
      dsimp [A']
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : H + 4 * T ≠ 0)]
      have hh' := mul_le_mul_of_nonneg_left hAA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      linarith only [hh']
    have hz := Real.rpow_le_rpow hA' hA'' hp.le
    rw [Real.mul_rpow (by positivity) (by linarith)] at hz
    exact hz.trans ((mul_le_mul_of_nonneg_left (hlog hH hA hT) (by positivity)).trans_eq (by ring))
  have hall : (∑ I ∈ joinedShellPieces K a b, joinedPieceError μ t h L p lam Z r a b I (u I) (v I))
  ≤
      (A₀ * A ^ p * X ^ (d * p) * Real.sqrt (1 + 2 * T)) * scaleR μ l t := by
    calc
      _ ≤ ∑ I ∈ joinedShellPieces K a b, p * D ^ p * A' ^ p * X ^ (d * p) *
          (joinedPieceLength L a b I / l) ^ e * (G * scaleR μ l t) := Finset.sum_le_sum hlocal
      _ ≤ (p * D ^ p * A' ^ p * X ^ (d * p) * (3 ^ e * geo)) * (G * scaleR μ l t) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        gcongr
      _ = (p * D ^ p * X ^ (d * p) * (3 ^ e * geo) * G) * A' ^ p * scaleR μ l t := by ring
      _ ≤ (p * D ^ p * X ^ (d * p) * (3 ^ e * geo) * G) *
          ((1 + Real.log 2) ^ p * J * A ^ p * Real.sqrt (1 + 2 * T)) * scaleR μ l t := by gcongr
      _ = _ := by dsimp [A₀]; ring
  have habs := joined_sqrt_absorb (A := A₀ * A ^ p * X ^ (d * p)) hT hη
  have hh : (A₀ * A ^ p * X ^ (d * p)) ^ 2 ≤ A₀ ^ 2 * A ^ (2 * p) * X ^ γ := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (A ^ p), ← Real.rpow_natCast (X ^ (d * p)),
      ← Real.rpow_mul (by linarith : 0 ≤ A), ← Real.rpow_mul (by linarith : 0 ≤ X)]
    norm_num
    rw [mul_comm p 2]
    gcongr
    linarith only [hdp, hγ]
  have hAX : 1 ≤ A ^ (2 * p) * X ^ γ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA (by positivity))
      (Real.one_le_rpow hX hγ.le)
  have hconst : η / 2 + (A₀ * A ^ p * X ^ (d * p)) ^ 2 / (2 * η) ≤
      (η / 2 + A₀ ^ 2 / (2 * η)) * A ^ (2 * p) * X ^ γ := by
    have h := div_le_div_of_nonneg_right hh (show 0 ≤ 2 * η by positivity)
    rw [show A₀ ^ 2 * A ^ (2 * p) * X ^ γ / (2 * η) =
      (A₀ ^ 2 / (2 * η)) * (A ^ (2 * p) * X ^ γ) by ring] at h
    have h' := mul_le_mul_of_nonneg_left hAX (show 0 ≤ η / 2 by positivity)
    rw [show (η / 2 + A₀ ^ 2 / (2 * η)) * A ^ (2 * p) * X ^ γ =
      (η / 2) * (A ^ (2 * p) * X ^ γ) + (A₀ ^ 2 / (2 * η)) * (A ^ (2 * p) * X ^ γ) by ring]
    exact add_le_add (by simpa only [mul_one] using h') h
  exact hall.trans (mul_le_mul_of_nonneg_right (habs.trans (add_le_add_right hconst _)) hQ)

end FPPCurvature
