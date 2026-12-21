/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetTightnessInputs
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.SquareDyadicLogScale

/-! # Spatial edge tails for the preliminary Airy sheet -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset

namespace PathLaws.DL
/-- DOV L:Sn-tight: the guarded grid start increment is exactly the literal
preliminary-sheet increment, by `preliminary_sheet_eq_public_grid`. -/
theorem preliminary_sheet_grid_start_increment_eq {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (n : ℕ) (b s x x' y : ℝ) (hb : 0 < b)
    (hgap : 1 / b ≤ s - 0) (hu : s - 0 ≤ 2 * b) (hx : |x| ≤ b) (hx' : |x'| ≤ b)
    (hy : |y + (1 - s) / (2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3))| ≤ b)
    (hscale : 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hs : 1 - s = 1 / ((n + 1 : ℕ) : ℝ))
    (hk : ((-(n : ℤ) : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) * s) (ω : Ω) :
    brownianPublicGridReadout B b ((n + 1 : ℕ) : ℝ) x
      (y + (1 - s) / (2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)))
      0 s 0 (-(n : ℤ)) hb (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      hgap hu hx hy hscale (by simp) hk ω -
    brownianPublicGridReadout B b ((n + 1 : ℕ) : ℝ) x'
      (y + (1 - s) / (2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)))
      0 s 0 (-(n : ℤ)) hb (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      hgap hu hx' hy hscale (by simp) hk ω =
    preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) -
      preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x',y) := by
  rw [preliminary_sheet_eq_public_grid B n b s x y hb hgap hu hx hy hscale hs hk ω,
    preliminary_sheet_eq_public_grid B n b s x' y hb hgap hu hx' hy hscale hs hk ω]
  ring

/-- The start grid difference is the terminal difference in reflected rows,
by `brownian_public_grid_start_spatial_reversal`. -/
theorem preliminary_grid_start_reflected_eq {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (b n x x' y t s : ℝ) (ℓ k : ℤ) (hb : 0 < b) (hn : 1 ≤ n)
    (hgap : 1 / b ≤ s - t) (hu : s - t ≤ 2 * b)
    (hx : |x| ≤ b) (hx' : |x'| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s) :
    let R := fun i ω => reversedIncrementPath 0 (B (-i) ω)
    let X := brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
    let Y := brownianPublicGridReadout B b n x' y t s ℓ k hb hn hgap hu hx' hy hscale hℓ hk
    let U := brownianPublicGridReadout R b n (-y) (-x) (-s) (-t) (-k) (-ℓ) hb hn
      (by linarith) (by linarith) (by simpa only [abs_neg] using hy)
      (by simpa only [abs_neg] using hx) hscale (by push_cast; linarith) (by push_cast; linarith)
    let V := brownianPublicGridReadout R b n (-y) (-x') (-s) (-t) (-k) (-ℓ) hb hn
      (by linarith) (by linarith) (by simpa only [abs_neg] using hy)
      (by simpa only [abs_neg] using hx') hscale (by push_cast; linarith) (by push_cast; linarith)
    (fun ω => X ω - Y ω) = (fun ω => U ω - V ω) := by
  exact funext (brownian_public_grid_start_spatial_reversal B b n x x' y t s ℓ k
    hb hn hgap hu hx hx' hy hscale hℓ hk)

/-- The guarded start edge has the terminal tail by `brownian_public_terminal_space_grid_increment_tail` and `brownian_public_grid_start_spatial_reversal`. -/
theorem preliminary_grid_start_increment_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n x x' y t s : ℝ) (ℓ k : ℤ) (hn : 1 ≤ n)
      (_ht : |t| ≤ b) (_hs : |s| ≤ b) (hgap : 1 / b ≤ s - t)
      (hu : s - t ≤ 2 * b) (hx : |x| ≤ b) (hx' : |x'| ≤ b)
      (hy : |y| ≤ b) (_hdx : |x-x'| ≤ 1)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
      (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (m : ℝ) (_hm : 0 < m),
    let X := brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
    let Y := brownianPublicGridReadout B b n x' y t s ℓ k hb hn hgap hu hx' hy hscale hℓ hk
    μ.real {ω | m * Real.sqrt |x-x'| < |X ω - Y ω|} ≤ K * Real.exp (-c * m ^ ((3 : ℝ)/2)) := by
  obtain ⟨K,c,hK,hc,htail⟩ := brownian_public_terminal_space_grid_increment_tail b hb
  refine ⟨K,c,hK,hc, ?_⟩
  intro n x x' y t s ℓ k hn ht hs hgap hu hx hx' hy hdx hscale hℓ hk Ω inst μ prob B hB hind m hm
  let R : ℤ → Ω → C(ℝ, ℝ) := fun i ω => reversedIncrementPath 0 (B (-i) ω)
  have hR := brownian_signed_reversed_rows μ B hB hind
  have hts : |-s| ≤ b := by simpa only [abs_neg] using hs
  have htt : |-t| ≤ b := by simpa only [abs_neg] using ht
  have hg : 1 / b ≤ -t - -s := by linarith
  have hyR : |-y| ≤ b := by simpa only [abs_neg] using hy
  have hxR : |-x| ≤ b := by simpa only [abs_neg] using hx
  have hxR' : |-x'| ≤ b := by simpa only [abs_neg] using hx'
  have hdR : |-x - -x'| ≤ 1 := by simpa only [neg_sub_neg, abs_sub_comm] using hdx
  have hkR : ((-k : ℤ) : ℝ) = -n * -s := by push_cast; linarith
  have hℓR : ((-ℓ : ℤ) : ℝ) = -n * -t := by push_cast; linarith
  have h := htail n (-y) (-x) (-x') (-s) (-t) (-k) (-ℓ) hn hts htt hg hyR hxR hxR' hdR hscale hkR
    hℓR (Ω := Ω) μ R hR.1 hR.2 m hm
  have heq := preliminary_grid_start_reflected_eq B b n x x' y t s ℓ k hb hn hgap hu hx hx' hy
    hscale hℓ hk
  dsimp only at heq ⊢ h
  simp_rw [congrFun heq]
  simpa only [neg_sub_neg, abs_sub_comm] using h

/-- DOV L:Sn-tight: short start edges of the literal sheet have the guarded
stretched-exponential tail, by `preliminary_grid_start_increment_tail`. -/
theorem preliminary_sheet_short_start_tail (R : ℝ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (x x' y : ℝ), |x| ≤ R → |x'| ≤ R → |y| ≤ R → |x-x'| ≤ 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
        (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ → ∀ m : ℝ, 0 < m →
      μ.real {ω | m * Real.sqrt |x-x'| <
        |preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) -
          preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x',y)|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ)/2)) := by
  let b : ℝ := max 2 (R+1)
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨K,c,hK,hc,hgrid⟩ := preliminary_grid_start_increment_tail b hb
  refine ⟨K,c,hK,hc, ?_⟩
  filter_upwards [preliminary_sheet_eventually_grid_scale R, Filter.eventually_ge_atTop 1] with n
    hscale hn
  intro x x' y hx hx' hy hd Ω _ μ _ B hB hind m hm
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let s : ℝ := (n : ℝ) / N
  let d : ℝ := (1-s) / (2 * N ^ (-(1 : ℝ) / 3))
  have hg := preliminary_sheet_compact_guards R n hn
  change 0 < b ∧ 1 / 2 ≤ s ∧ s ≤ 1 ∧ 1 / b ≤ s ∧ s ≤ 2*b ∧
    1-s = 1/N ∧ ((-(n : ℤ) : ℤ) : ℝ) = -N*s ∧ 0 ≤ d ∧ d ≤ 1/2 ∧
    ∀ y : ℝ, |y| ≤ R → |y+d| ≤ b at hg
  rcases hg with ⟨_, hslo, hshi, hgap0, hu0, hsid, hlabel, _, _, hshift⟩
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hbR : R ≤ b := by dsimp [b]; have := le_max_right (2 : ℝ) (R+1); linarith
  have hxB : |x| ≤ b := hx.trans hbR
  have hxB' : |x'| ≤ b := hx'.trans hbR
  have hyB : |y+d| ≤ b := hshift y hy
  have hgap : 1/b ≤ s-0 := by simpa using hgap0
  have hu : s-0 ≤ 2*b := by simpa using hu0
  have hs : |s| ≤ b := by
    rw [abs_of_nonneg (by linarith : 0 ≤ s)]
    have hb2 : 2 ≤ b := le_max_left _ _
    linarith
  -- Transfer the guarded tail through the exact grid readout identity.
  have h := hgrid N x x' (y+d) 0 s 0 (-(n : ℤ)) hN (by simp [hb.le]) hs
    hgap hu hxB hxB' hyB hd hscale (by simp) hlabel μ B hB hind m hm
  have heq := preliminary_sheet_grid_start_increment_eq B n b s x x' y hb hgap hu hxB hxB'
    hyB hscale hsid hlabel
  dsimp only [N, d] at h
  simp_rw [heq] at h
  exact h

/-- DOV L:Sn-tight: short terminal edges of the literal sheet have the
stretched-exponential tail of `brownian_public_terminal_space_grid_increment_tail`. -/
theorem preliminary_sheet_short_terminal_tail (R : ℝ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (x y y' : ℝ), |x| ≤ R → |y| ≤ R → |y'| ≤ R → |y-y'| ≤ 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
        (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ → ∀ m : ℝ, 0 < m →
      μ.real {ω | m * Real.sqrt |y-y'| <
        |preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) -
          preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y')|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ)/2)) := by
  let b : ℝ := max 2 (R+1)
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨K,c,hK,hc,hgrid⟩ := brownian_public_terminal_space_grid_increment_tail b hb
  refine ⟨K,c,hK,hc, ?_⟩
  filter_upwards [preliminary_sheet_eventually_grid_scale R, Filter.eventually_ge_atTop 1] with n
    hscale hn
  intro x y y' hx hy hy' hd Ω _ μ _ B hB hind m hm
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let s : ℝ := (n : ℝ) / N
  let d : ℝ := (1-s) / (2 * N ^ (-(1 : ℝ) / 3))
  have hg := preliminary_sheet_compact_guards R n hn
  change 0 < b ∧ 1 / 2 ≤ s ∧ s ≤ 1 ∧ 1 / b ≤ s ∧ s ≤ 2*b ∧
    1-s = 1/N ∧ ((-(n : ℤ) : ℤ) : ℝ) = -N*s ∧ 0 ≤ d ∧ d ≤ 1/2 ∧
    ∀ y : ℝ, |y| ≤ R → |y+d| ≤ b at hg
  rcases hg with ⟨_, hslo, hshi, hgap0, hu0, hsid, hlabel, _, _, hshift⟩
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hbR : R ≤ b := by dsimp [b]; have := le_max_right (2 : ℝ) (R+1); linarith
  have hxB : |x| ≤ b := hx.trans hbR
  have hyB : |y+d| ≤ b := hshift y hy
  have hyB' : |y'+d| ≤ b := hshift y' hy'
  have hgap : 1/b ≤ s-0 := by simpa using hgap0
  have hu : s-0 ≤ 2*b := by simpa using hu0
  have hs : |s| ≤ b := by
    rw [abs_of_nonneg (by linarith : 0 ≤ s)]
    have hb2 : 2 ≤ b := le_max_left _ _
    linarith
  have hd' : |(y+d)-(y'+d)| ≤ 1 := by simpa only [add_sub_add_right_eq_sub] using hd
  -- Shift both terminal endpoints and cancel the common correction.
  have h := hgrid N x (y+d) (y'+d) 0 s 0 (-(n : ℤ)) hN (by simp [hb.le]) hs
    hgap hxB hyB hyB' hd' hscale (by simp) hlabel μ B hB hind m hm
  have heq (ω : Ω) :
      brownianPublicGridReadout B b N x (y+d) 0 s 0 (-(n : ℤ)) hb hN hgap hu hxB hyB hscale (by
        simp) hlabel ω -
      brownianPublicGridReadout B b N x (y'+d) 0 s 0 (-(n : ℤ)) hb hN hgap hu hxB hyB' hscale (by
        simp) hlabel ω =
      preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) -
        preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y') := by
    rw [preliminary_sheet_eq_public_grid B n b s x y hb hgap hu hxB hyB hscale hsid hlabel ω,
      preliminary_sheet_eq_public_grid B n b s x y' hb hgap hu hxB hyB' hscale hsid hlabel ω]
    ring
  dsimp only at h
  simp_rw [heq] at h
  simpa only [add_sub_add_right_eq_sub] using h

private theorem spatial_tail_of_short (R K c : ℝ)
    (hR : 0 < R) (hK : 0 < K) (hc : 0 < c) :
    ∃ K' c' : ℝ, 0 < K' ∧ 0 < c' ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : ℝ → Ω → ℝ),
      (∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |x-y| ≤ 1 →
        ∀ m : ℝ, 0 < m →
        μ.real {ω | m * Real.sqrt |x-y| < |F x ω - F y ω|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ)/2))) →
      ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ m : ℝ, 0 < m →
      μ.real {ω | m * Real.sqrt |x-y| < |F x ω - F y ω|} ≤
        K' * Real.exp (-c' * m ^ ((3 : ℝ)/2)) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * R + 1)
  have hNR : 2 * R ≤ (N : ℝ) := by
    linarith
  have hNposR : 0 < (N : ℝ) := by
    linarith
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNposR
  let s : ℝ := Real.sqrt (N : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 hNposR
  refine ⟨(N : ℝ) * K, c / s ^ ((3 : ℝ) / 2),
    mul_pos hNposR hK, div_pos hc (Real.rpow_pos_of_pos hs _), ?_⟩
  intro Ω _ μ _ F hshort x hx y hy m hm

  let z : ℕ → ℝ := fun i => x + ((i : ℝ) / (N : ℝ)) * (y - x)
  have hz0 : z 0 = x := by
    simp [z]
  have hzN : z N = y := by
    dsimp [z]
    rw [div_self hNne]
    ring
  have hz_diff (i : ℕ) :
      z (i + 1) - z i = (y - x) / (N : ℝ) := by
    simp only [z, Nat.cast_add, Nat.cast_one]
    ring
  have hz_dist (i : ℕ) :
      |z i - z (i + 1)| = |x - y| / (N : ℝ) := by
    rw [abs_sub_comm (z i) (z (i + 1)), hz_diff, abs_div,
      abs_of_pos hNposR, abs_sub_comm y x]

  have hz_mem (i : ℕ) (hi : i ≤ N) : z i ∈ Icc (-R) R := by
    have hiR : (i : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hi
    have ht0 : 0 ≤ (i : ℝ) / (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hNposR.le
    have ht1 : (i : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNposR).2 hiR
    have hcomb :
        z i = (1 - (i : ℝ) / (N : ℝ)) * x + ((i : ℝ) / (N : ℝ)) * y := by
      dsimp [z]
      ring
    change -R ≤ z i ∧ z i ≤ R
    rw [hcomb]
    constructor
    · calc
        -R = (1 - (i : ℝ) / (N : ℝ)) * (-R) +
            ((i : ℝ) / (N : ℝ)) * (-R) := by ring
        _ ≤ (1 - (i : ℝ) / (N : ℝ)) * x + ((i : ℝ) / (N : ℝ)) * y :=
          add_le_add
            (mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht1))
            (mul_le_mul_of_nonneg_left hy.1 ht0)
    · calc
        (1 - (i : ℝ) / (N : ℝ)) * x + ((i : ℝ) / (N : ℝ)) * y
            ≤ (1 - (i : ℝ) / (N : ℝ)) * R + ((i : ℝ) / (N : ℝ)) * R :=
          add_le_add
            (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht1))
            (mul_le_mul_of_nonneg_left hy.2 ht0)
        _ = R := by ring

  have hd2R : |x - y| ≤ 2 * R := by
    apply abs_le.2
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hstep_le_one (i : Fin N) :
      |z (i : ℕ) - z ((i : ℕ) + 1)| ≤ 1 := by
    rw [hz_dist]
    exact (div_le_one hNposR).2 (hd2R.trans hNR)

  have hinc (i : Fin N) :
      (m / s) * Real.sqrt |z (i : ℕ) - z ((i : ℕ) + 1)| =
        (m * Real.sqrt |x - y|) / (N : ℝ) := by
    dsimp [s]
    rw [hz_dist, Real.sqrt_div (abs_nonneg _), div_mul_div_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg N)]

  have htel (ω : Ω) :
      (∑ i : Fin N,
        (F (z (i : ℕ)) ω - F (z ((i : ℕ) + 1)) ω)) =
        F x ω - F y ω := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => F (z i) ω - F (z (i+1)) ω)]
    simpa [hz0, hzN] using
      (sum_range_sub' (fun i => F (z i) ω) N)

  let A : Fin N → Set Ω := fun i =>
    {ω | (m / s) * Real.sqrt |z (i : ℕ) - z ((i : ℕ) + 1)| <
      |F (z (i : ℕ)) ω - F (z ((i : ℕ) + 1)) ω|}

  have hsub :
      {ω | m * Real.sqrt |x - y| < |F x ω - F y ω|} ⊆ ⋃ i, A i := by
    intro ω hω
    by_contra hωunion
    have hle (i : Fin N) :
        |F (z (i : ℕ)) ω - F (z ((i : ℕ) + 1)) ω| ≤
          (m / s) * Real.sqrt |z (i : ℕ) - z ((i : ℕ) + 1)| := by
      apply le_of_not_gt
      intro hi
      apply hωunion
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    have hbound : |F x ω - F y ω| ≤ m * Real.sqrt |x - y| := by
      calc
        |F x ω - F y ω| =
            |∑ i : Fin N,
              (F (z (i : ℕ)) ω - F (z ((i : ℕ) + 1)) ω)| := by
          rw [htel]
        _ ≤ ∑ i : Fin N,
            |F (z (i : ℕ)) ω - F (z ((i : ℕ) + 1)) ω| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N,
            ((m / s) * Real.sqrt |z (i : ℕ) - z ((i : ℕ) + 1)|) := by
          exact Finset.sum_le_sum fun i _ => hle i
        _ = ∑ _i : Fin N, (m * Real.sqrt |x - y|) / (N : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hinc i
        _ = m * Real.sqrt |x - y| := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp [hNne]
    exact (not_lt_of_ge hbound) hω

  have hA (i : Fin N) :
      μ.real (A i) ≤ K * Real.exp (-c * (m / s) ^ ((3 : ℝ) / 2)) := by
    simpa [A] using
      hshort (z (i : ℕ)) (hz_mem _ (Nat.le_of_lt i.isLt))
        (z ((i : ℕ) + 1)) (hz_mem _ (Nat.succ_le_of_lt i.isLt))
        (hstep_le_one i) (m / s) (div_pos hm hs)

  have hexp :
      -c * (m / s) ^ ((3 : ℝ) / 2) =
        -(c / s ^ ((3 : ℝ) / 2)) * m ^ ((3 : ℝ) / 2) := by
    rw [Real.div_rpow hm.le hs.le]
    ring

  calc
    μ.real {ω | m * Real.sqrt |x - y| < |F x ω - F y ω|}
        ≤ μ.real (⋃ i, A i) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i, μ.real (A i) :=
      measureReal_iUnion_fintype_le (μ := μ) A
    _ ≤ ∑ _i : Fin N, K * Real.exp (-c * (m / s) ^ ((3 : ℝ) / 2)) := by
      exact Finset.sum_le_sum fun i _ => hA i
    _ = (N : ℝ) * (K * Real.exp (-c * (m / s) ^ ((3 : ℝ) / 2))) := by
      simp
    _ = (N : ℝ) * K *
        Real.exp (-(c / s ^ ((3 : ℝ) / 2)) * m ^ ((3 : ℝ) / 2)) := by
      rw [hexp]
      ring

private theorem affine_square_mem {R t : ℝ} (hR : 0 < R) (ht : t ∈ Set.Icc 0 1) :
    2 * R * t - R ∈ Set.Icc (-R) R := by
  constructor
  · linarith [mul_nonneg hR.le ht.1]
  · nlinarith [mul_nonneg hR.le (sub_nonneg.mpr ht.2)]

private theorem affine_square_dist {R x y : ℝ} (hR : 0 < R) :
    |(2 * R * x - R) - (2 * R * y - R)| = 2 * R * |x - y| := by
  rw [show 2 * R * x - R - (2 * R * y - R) = 2 * R * (x - y) by ring,
    abs_mul, abs_of_pos (show 0 < 2 * R by positivity)]

private theorem dyadic_edge_coordinates (k : ℕ) (i : Fin (2 ^ k)) (j : Fin (2 ^ k + 1)) :
    let x : ℝ := ((i.val + 1 : ℕ) : ℝ) / 2 ^ k
    let y : ℝ := (i.val : ℝ) / 2 ^ k
    let z : ℝ := (j.val : ℝ) / 2 ^ k
    x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧ z ∈ Set.Icc 0 1 ∧
      Real.sqrt |x-y| = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  intro x y z
  have hmem (l : ℕ) (hl : l ≤ 2 ^ k) : (l : ℝ) / (2 : ℝ)^k ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hl)⟩
  refine ⟨hmem _ i.isLt, hmem _ i.isLt.le, hmem _ (Nat.le_of_lt_succ j.isLt), ?_⟩
  have hxy : x - y = 1 / (2 : ℝ)^k := by dsimp [x, y]; push_cast; ring
  rw [hxy, abs_of_pos (by positivity), Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num)]
  congr 1
  ring

private theorem preliminary_sheet_normalized_edges (R : ℝ) (hR : 0 < R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
        (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k)) (j : Fin (2 ^ k + 1))
        (r : ℝ), 0 ≤ r →
      let F (p : ℝ × ℝ) (ω : Ω) := preliminaryAirySheet
        (fun l : Fin (n+1) => B (-(l.val : ℤ)) ω) (2 * R * p.1 - R, 2 * R * p.2 - R)
      μ.real {ω | r * (2 : ℝ) ^ (-(k : ℝ) / 2) <
        if d.val = 0 then
          |F (((i.val + 1 : ℕ) : ℝ) / 2 ^ k, (j.val : ℝ) / 2 ^ k) ω -
            F ((i.val : ℝ) / 2 ^ k, (j.val : ℝ) / 2 ^ k) ω|
        else
          |F ((j.val : ℝ) / 2 ^ k, ((i.val + 1 : ℕ) : ℝ) / 2 ^ k) ω -
            F ((j.val : ℝ) / 2 ^ k, (i.val : ℝ) / 2 ^ k) ω|} ≤
        K * Real.exp (-c * r ^ ((3 : ℝ) / 2)) := by
  obtain ⟨Kx, cx, hKx, hcx, hx⟩ := preliminary_sheet_short_start_tail R
  obtain ⟨Ky, cy, hKy, hcy, hy⟩ := preliminary_sheet_short_terminal_tail R
  let K := max Kx Ky
  let c := min cx cy
  have hK : 0 < K := hKx.trans_le (le_max_left _ _)
  have hc : 0 < c := lt_min hcx hcy
  obtain ⟨A, b, hA, hb, hlong⟩ := spatial_tail_of_short R K c hR hK hc
  let s := Real.sqrt (2 * R)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  refine ⟨max 1 A, b / s ^ ((3 : ℝ)/2), by positivity,
    div_pos hb (Real.rpow_pos_of_pos hs _), ?_⟩
  filter_upwards [hx, hy] with n hnx hny
  intro Ω _ μ _ B hB hind k d i j r hr
  dsimp only
  rcases hr.eq_or_lt with rfl | hr
  · rw [Real.zero_rpow (by norm_num : (3 : ℝ)/2 ≠ 0), mul_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (le_max_left _ _)
  let x : ℝ := ((i.val + 1 : ℕ) : ℝ) / 2 ^ k
  let y : ℝ := (i.val : ℝ) / 2 ^ k
  let z : ℝ := (j.val : ℝ) / 2 ^ k
  let a (t : ℝ) := 2 * R * t - R
  obtain ⟨hx', hy', hz', hd⟩ := dyadic_edge_coordinates k i j
  have hdist : (r / s) * Real.sqrt |a x - a y| = r * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [affine_square_dist hR, Real.sqrt_mul (by positivity : 0 ≤ 2 * R)]
    change (r / s) * (s * Real.sqrt |x-y|) = _
    rw [show Real.sqrt |x-y| = _ from hd, ← mul_assoc, div_mul_cancel₀ _ hs.ne']
  let H (u v : ℝ) (ω : Ω) := preliminaryAirySheet
    (fun l : Fin (n+1) => B (-(l.val : ℤ)) ω) (u,v)
  have hwiden {J l m : ℝ} (hJ : J ≤ K) (hl : c ≤ l) (hJ0 : 0 ≤ J) (hm : 0 < m) :
      J * Real.exp (-l * m ^ ((3 : ℝ)/2)) ≤ K * Real.exp (-c * m ^ ((3 : ℝ)/2)) := by
    gcongr
  have hbound {E : Set Ω} (hE : μ.real E ≤ A * Real.exp (-b * (r/s) ^ ((3 : ℝ)/2))) :
      μ.real E ≤ max 1 A * Real.exp (-(b / s ^ ((3 : ℝ)/2)) * r ^ ((3 : ℝ)/2)) := by
    refine hE.trans ?_
    rw [Real.div_rpow hr.le hs.le, show -b * (r ^ ((3 : ℝ)/2) / s ^ ((3 : ℝ)/2)) =
      -(b / s ^ ((3 : ℝ)/2)) * r ^ ((3 : ℝ)/2) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  -- The affine edge length is 2R times the unit edge length.
  split
  · apply hbound
    rw [← hdist]
    exact hlong μ (fun u => H u (a z))
      (fun u hu v hv hd m hm => (hnx u v (a z) (abs_le.mpr hu) (abs_le.mpr hv)
        (abs_le.mpr (affine_square_mem hR hz')) hd μ B hB hind m hm).trans
          (hwiden (le_max_left _ _) (min_le_left _ _) hKx.le hm))
      (a x) (affine_square_mem hR hx') (a y) (affine_square_mem hR hy') (r/s) (div_pos hr hs)
  · apply hbound
    rw [← hdist]
    exact hlong μ (H (a z))
      (fun u hu v hv hd m hm => (hny (a z) u v (abs_le.mpr (affine_square_mem hR hz'))
        (abs_le.mpr hu) (abs_le.mpr hv) hd μ B hB hind m hm).trans
          (hwiden (le_max_right _ _) (min_le_right _ _) hKy.le hm))
      (a x) (affine_square_mem hR hx') (a y) (affine_square_mem hR hy') (r/s) (div_pos hr hs)

/-- DOV E:Cn-m on the literal preliminary sheet: the probability of violating
the corrected logarithmic modulus on a compact square decays with stretch 3/2.
The distances in the modulus are normalized by the side length. -/
theorem preliminary_sheet_square_log_modulus_tail (R : ℝ) (hR : 0 < R) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
        (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ m : ℝ, 0 ≤ m →
      μ.real {ω | ∃ u v : ℝ × ℝ, |u.1| ≤ R ∧ |u.2| ≤ R ∧ |v.1| ≤ R ∧ |v.2| ≤ R ∧
        m * (Real.sqrt (dist u v / (2 * R)) *
          (1 + |Real.log (dist u v / (2 * R))|) ^ ((2 : ℝ) / 3)) <
        |preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) u -
          preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) v|} ≤
        A * Real.exp (-b * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, hedge⟩ := preliminary_sheet_normalized_edges R hR
  obtain ⟨A, b, hA, hb, hprob⟩ := squareDyadicEdgeEvent_tail K c hK hc
  obtain ⟨C, hC, hmod⟩ := squareDyadic_log_modulus
  refine ⟨A, b / C ^ ((3 : ℝ)/2), hA, div_pos hb (Real.rpow_pos_of_pos hC _), ?_⟩
  filter_upwards [hedge] with n hn
  intro Ω _ μ _ B hB hind m hm
  let H (ω : Ω) := preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)
  let ν := μ.map H
  have hH : AEMeasurable H μ := aemeasurable_preliminary_sheet_brownian μ B hB n
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hH).2 inferInstance
  let a (x : ℝ) := 2 * R * x - R
  let F (p : ℝ × ℝ) (f : C(ℝ × ℝ, ℝ)) := f (a p.1, a p.2)
  have hF (p : ℝ × ℝ) : Measurable (F p) := ContinuousMap.measurable_eval _
  -- Work under the literal field law to use measurable evaluations at every dyadic vertex.
  obtain ⟨hE, htail⟩ := hprob ν F (fun p _ _ => hF p) (by
    intro k d i j r hr
    have h := hn μ B hB hind k d i j r hr
    have hmap (p q : ℝ × ℝ) :
        ν.real {f | r * (2 : ℝ) ^ (-(k : ℝ)/2) < |F p f - F q f|} =
          μ.real {ω | r * (2 : ℝ) ^ (-(k : ℝ)/2) < |F p (H ω) - F q (H ω)|} := by
      have hset : MeasurableSet {f | r * (2 : ℝ) ^ (-(k : ℝ)/2) < |F p f - F q f|} :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp ((hF p).sub (hF q)))
      simp only [measureReal_def, ν, Measure.map_apply_of_aemeasurable hH hset]
      rfl
    by_cases hdir : d.val = 0 <;> simp only [hdir, ite_true, ite_false, hmap] at h ⊢ <;> exact h)
      (m/C) (div_nonneg hm hC.le)
  have hside : 0 < 2 * R := by positivity
  let t (x : ℝ) := (x + R) / (2 * R)
  have ht (x : ℝ) (hx : |x| ≤ R) : t x ∈ Set.Icc 0 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    exact ⟨div_nonneg (by linarith) hside.le, (div_le_one hside).2 (by linarith)⟩
  have hat (x : ℝ) : a (t x) = x := by
    dsimp [a, t]
    rw [mul_comm (2 * R), div_mul_cancel₀ _ hside.ne']
    ring
  have htd (x y : ℝ) : |t x - t y| = |x - y| / (2 * R) := by
    dsimp [t]
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hside]
  -- Off the union of dyadic edge events, pull the modulus back by the inverse affine map.
  refine (measureReal_mono (μ := μ) (s₂ := H ⁻¹' (⋃ (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k))
    (j : Fin (2 ^ k + 1)), squareDyadicEdgeEvent F (m/C) k d i j)) ?_ (measure_ne_top μ _)).trans ?_
  · rintro ω ⟨u, v, hu₁, hu₂, hv₁, hv₂, hbad⟩
    by_contra hω
    have hcont : Continuous (fun p => F p (H ω)) :=
      (H ω).continuous.comp
        (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
          ((continuous_const.mul continuous_snd).sub continuous_const))
    have h := hmod F (m/C) (div_nonneg hm hC.le) (H ω) hcont.continuousOn hω
      (t u.1) (t u.2) (t v.1) (t v.2) (ht _ hu₁) (ht _ hu₂) (ht _ hv₁) (ht _ hv₂)
    have hd : max |t u.1 - t v.1| |t u.2 - t v.2| = dist u v / (2 * R) := by
      rw [htd, htd, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_of_nonneg _ _ (by positivity)]
    simp only [F, hat, hd, show C * (m / C) = m by rw [mul_comm, div_mul_cancel₀ _ hC.ne']] at h
    exact (not_lt_of_ge h) hbad
  · rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hH hE, ← measureReal_def]
    simpa only [Real.div_rpow hm hC.le,
      show -b * (m ^ ((3 : ℝ)/2) / C ^ ((3 : ℝ)/2)) =
        -(b / C ^ ((3 : ℝ)/2)) * m ^ ((3 : ℝ)/2) by ring] using htail

end PathLaws.DL
