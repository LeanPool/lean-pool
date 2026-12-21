/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetField
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicGridPointTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridSpatialMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridMixedMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.RealWindowCover
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CompactHolderMomentTails
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CompactHolderTightness

/-! # Preliminary Airy sheet and the physical grid -/

@[expose] public section

namespace PathLaws.DL

/-- DOV L:Sn-tight and the approved preliminary centering: shifting the grid
terminal coordinate makes its physical endpoint equal to the sheet endpoint. -/
theorem preliminary_sheet_grid_terminal_alignment (N s y : ℝ) (hN : 0 < N) :
    s + 2 * (y + (1 - s) / (2 * N ^ (-(1 : ℝ) / 3))) *
      N ^ (-(1 : ℝ) / 3) = 1 + 2 * y * N ^ (-(1 : ℝ) / 3) := by
  -- The positive spatial scale cancels the coordinate shift.
  have hr : N ^ (-(1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  field_simp
  ring

/-- DOV L:Sn-tight and the approved preliminary centering: the grid center
has the factor-two drift and differs by the extra-row correction. -/
theorem preliminary_sheet_grid_center_alignment (N s x y : ℝ) (hN : 0 < N)
    (hs : 1 - s = 1 / N) :
    N ^ ((1 : ℝ) / 6) * (2 * Real.sqrt N +
        2 * (y - x) * N ^ ((1 : ℝ) / 6) -
        Real.sqrt N * (s + (1 + 2 * y * N ^ (-(1 : ℝ) / 3) -
          2 * x * N ^ (-(1 : ℝ) / 3)))) = N ^ (-(1 : ℝ) / 3) := by
  -- Combine the square-root and spatial powers into the sheet drift.
  have hp : Real.sqrt N * N ^ (-(1 : ℝ) / 3) = N ^ ((1 : ℝ) / 6) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]
    norm_num
  -- The missing grid time is one row, yielding the correction N^(-1/3).
  have hc : N ^ ((1 : ℝ) / 6) * Real.sqrt N * (1 / N) =
      N ^ (-(1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]
    have h : N ^ ((1 : ℝ) / 6 + 1 / 2) / N = N ^ (-(1 : ℝ) / 3) := by
      calc
        _ = N ^ ((1 : ℝ) / 6 + 1 / 2) / N ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hN]; norm_num
    simpa [div_eq_mul_inv] using h
  calc
    _ = N ^ ((1 : ℝ) / 6) * Real.sqrt N * (1 - s) := by rw [← hp]; ring
    _ = _ := by rw [hs]; exact hc

/-- DOV L:Sn-tight: the guarded physical grid readout equals the preliminary
sheet plus the extra-row correction, using `brownian_public_grid_readout_eq_prefix`. -/
theorem preliminary_sheet_eq_public_grid {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (n : ℕ) (b s x y : ℝ)
    (hb : 0 < b)
    (hgap : 1 / b ≤ s - 0) (hu : s - 0 ≤ 2 * b) (hx : |x| ≤ b)
    (hy : |y + (1 - s) / (2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3))| ≤ b)
    (hscale : 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hs : 1 - s = 1 / ((n + 1 : ℕ) : ℝ))
    (hk : ((-(n : ℤ) : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) * s) (ω : Ω) :
    brownianPublicGridReadout B b ((n + 1 : ℕ) : ℝ) x
      (y + (1 - s) / (2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)))
      0 s 0 (-(n : ℤ)) hb (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      hgap hu hx hy hscale (by simp) hk ω =
      preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω) (x, y) +
        ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) := by
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let R : ℝ := ((n + 1 : ℕ) : ℝ)
  let y' : ℝ := y + (1 - s) / (2 * R ^ (-(1 : ℝ) / 3))
  have hR : 0 < R := by dsimp [R]; positivity
  have hn : 1 ≤ R := by dsimp [R]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hord := grid_physical_endpoints_ordered b R x y' 0 s hb hn hgap hu hx hy hscale
  have hd : 0 ≤ (s - 0) + 2 * (y' - x) * R ^ (-(1 : ℝ) / 3) := by linarith
  have halign : s + 2 * y' * R ^ (-(1 : ℝ) / 3) =
      1 + 2 * y * R ^ (-(1 : ℝ) / 3) :=
    preliminary_sheet_grid_terminal_alignment R s y hR
  have horder : airySheetPhysicalStart N x ≤ rescaledMelonTime N y := by
    unfold airySheetPhysicalStart rescaledMelonTime
    simp only [N, R, PNat.mk_coe] at *
    linarith
  -- Rewrite the grid readout before identifying its positive row count.
  rw [brownian_public_grid_readout_eq_prefix]
  have hrows : (⟨(0 - (-(n : ℤ))).toNat + 1, by omega⟩ : ℕ+) = N := by
    apply Subtype.ext
    change (0 - (-(n : ℤ))).toNat + 1 = n + 1
    simp
  rw [hrows]
  -- Match the physical interval and row profiles with the sheet's ordered readout.
  have hprefix : prefixSliceValue B N 0 (0 + 2 * x * R ^ (-(1 : ℝ) / 3))
      ((s - 0) + 2 * (y' - x) * R ^ (-(1 : ℝ) / 3)).toNNReal ω =
      lastPassage (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)
        ⟨(airySheetPhysicalStart N x, rescaledMelonTime N y), horder⟩ := by
    unfold prefixSliceValue
    simp only [zero_sub, zero_add, Real.coe_toNNReal _ hd]
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · simp only [airySheetPhysicalStart, N, R, PNat.mk_coe]; norm_num
    · simp only [N, R, PNat.mk_coe, rescaledMelonTime, sub_zero] at *
      change 2 * x * R ^ (-(1 : ℝ) / 3) + (s + 2 * (y' - x) * R ^ (-(1 : ℝ) / 3)) = _
      simp only [neg_div]
      simp only [neg_div] at halign
      linarith
  rw [hprefix, preliminaryAirySheet_apply _ _ _ horder]
  -- The two centerings differ by precisely one row of deterministic drift.
  have hc := preliminary_sheet_grid_center_alignment R s x y hR hs
  unfold rescaledMelonScale
  change R ^ ((1 : ℝ) / 6) * (_ - _) = R ^ ((1 : ℝ) / 6) * (_ - _ - _) + _
  simp only [PNat.mk_coe] at *
  change R ^ ((1 : ℝ) / 6) * (_ - Real.sqrt R * (s - 0 + ((s - 0) + 2 * (y' - x) * R ^ (-(1 : ℝ) /
    3)))) = _
  have hD : s - 0 + ((s - 0) + 2 * (y' - x) * R ^ (-(1 : ℝ) / 3)) = s + (1 + 2 * y * R ^ (-(1 : ℝ) /
    3) - 2 * x * R ^ (-(1 : ℝ) / 3)) := by linarith only [halign]
  rw [hD]
  nlinarith only [hc]

/-- DOV L:Sn-tight: on a compact square the shifted grid coordinates and
row labels satisfy the deterministic guards. -/
theorem preliminary_sheet_compact_guards (R : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    let N : ℝ := ((n + 1 : ℕ) : ℝ)
    let s : ℝ := (n : ℝ) / N
    let b : ℝ := max 2 (R + 1)
    0 < b ∧ 1 / 2 ≤ s ∧ s ≤ 1 ∧ 1 / b ≤ s ∧ s ≤ 2 * b ∧
    1 - s = 1 / N ∧ ((-(n : ℤ) : ℤ) : ℝ) = -N * s ∧
    0 ≤ (1 - s) / (2 * N ^ (-(1 : ℝ) / 3)) ∧
    (1 - s) / (2 * N ^ (-(1 : ℝ) / 3)) ≤ 1 / 2 ∧
    ∀ y : ℝ, |y| ≤ R → |y + (1 - s) / (2 * N ^ (-(1 : ℝ) / 3))| ≤ b := by
  dsimp only
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let s : ℝ := (n : ℝ) / N
  let b : ℝ := max 2 (R + 1)
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hN0 : 0 < N := by linarith
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNe : N = (n : ℝ) + 1 := by simp [N]
  have hb : 2 ≤ b := le_max_left _ _
  have hbR : R + 1 ≤ b := le_max_right _ _
  -- The row ratio lies between one half and one, and identifies the labels.
  have hs0 : 1 / 2 ≤ s := by dsimp [s]; apply (le_div_iff₀ hN0).2; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; apply (div_le_one hN0).2; linarith
  have hgap : 1 / b ≤ s := by
    have hh : 1 / b ≤ (1 : ℝ) / 2 := by gcongr
    linarith
  have hsid : 1 - s = 1 / N := by dsimp [s]; field_simp; linarith
  have hlabel : ((-(n : ℤ) : ℤ) : ℝ) = -N * s := by
    dsimp [s]; push_cast; field_simp
  -- The terminal shift is nonnegative and at most one half.
  have hp : 0 < N ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hN0 _
  have hprod : 1 ≤ N * N ^ (-(1 : ℝ) / 3) := by
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]
    exact Real.one_le_rpow hN (by norm_num)
  have hd0 : 0 ≤ (1 - s) / (2 * N ^ (-(1 : ℝ) / 3)) := by positivity
  have hd1 : (1 - s) / (2 * N ^ (-(1 : ℝ) / 3)) ≤ 1 / 2 := by
    rw [hsid]
    apply (div_le_iff₀ (by positivity : 0 < 2 * N ^ (-(1 : ℝ) / 3))).2
    have hh : 1 / N ≤ N ^ (-(1 : ℝ) / 3) :=
      (div_le_iff₀ hN0).2 (by nlinarith [hprod])
    nlinarith
  refine ⟨by linarith, hs0, hs1, hgap, by linarith, hsid, hlabel, hd0, hd1, ?_⟩
  intro y hy
  change |y + (1 - s) / (2 * N ^ (-(1 : ℝ) / 3))| ≤ b
  have hh := abs_add_le y ((1 - s) / (2 * N ^ (-(1 : ℝ) / 3)))
  rw [abs_of_nonneg hd0] at hh
  linarith

/-- DOV L:Sn-tight: the physical grid small-scale guard holds eventually,
using `tendsto_rpow_neg_atTop`. -/
theorem preliminary_sheet_eventually_grid_scale (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) * (2 * max 2 (R + 1) + 1) ≤
        1 / (2 * max 2 (R + 1)) := by
  -- The negative one-third power tends to zero along successive row counts.
  have hn : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hp : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3))
      Filter.atTop (nhds 0) :=
    by simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hn
  have ht : Filter.Tendsto
      (fun n : ℕ => 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) * (2 * max 2 (R + 1) + 1))
      Filter.atTop (nhds 0) := by
    simpa using (hp.const_mul 2).mul_const (2 * max 2 (R + 1) + 1)
  -- The target threshold is strictly positive for the chosen square radius.
  have hb : (0 : ℝ) < max 2 (R + 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact (ht.eventually_lt_const (by positivity : 0 < 1 / (2 * max 2 (R + 1)))).mono
    (fun _ h => h.le)

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-- DOV L:Sn-tight: the literal preliminary sheet has uniform local spatial
moments on compact squares, by `brownian_public_grid_spatial_increment_memLp`. -/
theorem preliminary_sheet_local_spatial_memLp (R : ℝ) (_hR : 0 ≤ R)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x x' y y' : ℝ), |x| ≤ R → |x'| ≤ R → |y| ≤ R → |y'| ≤ R →
      |x-x'| ≤ 1 → |y-y'| ≤ 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
        (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      MemLp (fun ω => preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) -
        preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x',y')) (ENNReal.ofReal p) μ
          ∧
      eLpNorm (fun ω => preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) -
        preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x',y')) (ENNReal.ofReal p) μ
          ≤
        C * ENNReal.ofReal (Real.sqrt |x-x'| + Real.sqrt |y-y'|) := by
  let b : ℝ := max 2 (R+1)
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨C, hC, hgrid⟩ := brownian_public_grid_spatial_increment_memLp b hb p hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [preliminary_sheet_eventually_grid_scale R, Filter.eventually_ge_atTop 1] with n
    hscale hn
  intro x x' y y' hx hx' hy hy' hdx hdy Ω _ μ _ B hB hind
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let s : ℝ := (n : ℝ) / N
  let d : ℝ := (1-s) / (2 * N ^ (-(1 : ℝ) / 3))
  have hg := preliminary_sheet_compact_guards R n hn
  change 0 < b ∧ 1 / 2 ≤ s ∧ s ≤ 1 ∧ 1 / b ≤ s ∧ s ≤ 2*b ∧
    1-s = 1/N ∧ ((-(n : ℤ) : ℤ) : ℝ) = -N*s ∧ 0 ≤ d ∧ d ≤ 1/2 ∧
    ∀ y : ℝ, |y| ≤ R → |y+d| ≤ b at hg
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hbR : R ≤ b := by dsimp [b]; have := le_max_right (2 : ℝ) (R+1); linarith
  have hxB : |x| ≤ b := hx.trans hbR
  have hxB' : |x'| ≤ b := hx'.trans hbR
  rcases hg with ⟨_hbGuard, hsloGuard, hshiGuard, hgapGuard, huGuard, hsidGuard,
    hlabelGuard, _hd0, _hd1, hshiftGuard⟩
  have hyB : |y+d| ≤ b := hshiftGuard y hy
  have hyB' : |y'+d| ≤ b := hshiftGuard y' hy'
  have hgap : 1/b ≤ s-0 := by simpa using hgapGuard
  have hu : s-0 ≤ 2*b := by simpa using huGuard
  have hlabel : ((-(n : ℤ) : ℤ) : ℝ) = -N*s := hlabelGuard
  -- Apply the accepted grid estimate at both equally shifted terminal coordinates.
  have h := hgrid N x x' (y+d) (y'+d) 0 s 0 (-(n : ℤ)) hN
    (by simp [hb.le]) (by
      rw [abs_of_nonneg (by linarith [hsloGuard] : 0 ≤ s)]
      have hb2 : 2 ≤ b := le_max_left _ _
      linarith [hshiGuard, hb2])
    hgap hu hxB hxB' hyB hyB' hdx (by convert hdy using 1; ring_nf)
    hscale (by simp) hlabel μ B hB hind
  -- The common grid correction cancels in the difference.
  have heq : (fun ω => brownianPublicGridReadout B b N x (y+d) 0 s 0 (-(n : ℤ)) hb hN hgap hu hxB
    hyB hscale (by simp) hlabel ω -
      brownianPublicGridReadout B b N x' (y'+d) 0 s 0 (-(n : ℤ)) hb hN hgap hu hxB' hyB' hscale (by
        simp) hlabel ω) =
      (fun ω => preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) -
        preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x',y')) := by
    funext ω
    rw [preliminary_sheet_eq_public_grid B n b s x y hb hgap hu hxB hyB hscale hsidGuard hlabel ω,
      preliminary_sheet_eq_public_grid B n b s x' y' hb hgap hu hxB' hyB' hscale hsidGuard hlabel ω]
    ring
  dsimp only at h
  rw [heq] at h
  simpa only [add_sub_add_right_eq_sub] using h

/-- DOV L:Sn-tight: the literal preliminary sheet has uniform one-point tails
on compact squares, by `brownian_public_grid_point_tail`. -/
theorem preliminary_sheet_compact_point_tail (R : ℝ) (_hR : 0 ≤ R) :
    ∃ C₀ C₁ K c : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < K ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, |x| ≤ R → |y| ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ m : ℝ, 0 ≤ m →
      μ.real {ω | C₀ + C₁ * m <
        |preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y)|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  let b : ℝ := max 2 (R+1)
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨C₀, C₁, K, c, hC₀, hC₁, hK, hc, hgrid⟩ := brownian_public_grid_point_tail b hb
  refine ⟨C₀+1, C₁, K, c, by linarith, hC₁, hK, hc, ?_⟩
  filter_upwards [preliminary_sheet_eventually_grid_scale R, Filter.eventually_ge_atTop 1] with n
    hscale hn
  intro x y hx hy Ω _ μ _ B hB hind m hm
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let s : ℝ := (n : ℝ) / N
  let d : ℝ := (1-s) / (2 * N ^ (-(1 : ℝ) / 3))
  have hg := preliminary_sheet_compact_guards R n hn
  change 0 < b ∧ 1 / 2 ≤ s ∧ s ≤ 1 ∧ 1 / b ≤ s ∧ s ≤ 2*b ∧
    1-s = 1/N ∧ ((-(n : ℤ) : ℤ) : ℝ) = -N*s ∧ 0 ≤ d ∧ d ≤ 1/2 ∧
    ∀ y : ℝ, |y| ≤ R → |y+d| ≤ b at hg
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hbR : R ≤ b := by dsimp [b]; have := le_max_right (2 : ℝ) (R+1); linarith
  have hxB : |x| ≤ b := hx.trans hbR
  rcases hg with ⟨_hbGuard, _hslo, _hshi, hgapGuard, huGuard, hsidGuard,
    hlabelGuard, _hd0, _hd1, hshiftGuard⟩
  have hyB : |y+d| ≤ b := hshiftGuard y hy
  have hgap : 1/b ≤ s-0 := by simpa using hgapGuard
  have hu : s-0 ≤ 2*b := by simpa using huGuard
  have hlabel : ((-(n : ℤ) : ℤ) : ℝ) = -N*s := hlabelGuard
  -- Apply the grid tail at the sheet's shifted physical endpoint.
  have h := hgrid N x (y+d) 0 s 0 (-(n : ℤ)) hN hgap hu hxB hyB hscale (by simp) hlabel μ B hB hind
    m hm
  have heq := preliminary_sheet_eq_public_grid B n b s x y hb hgap hu hxB hyB hscale hsidGuard
    hlabel
  have hpow : N ^ (-(1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have hpow0 : 0 ≤ N ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  -- The extra-row correction costs at most one in the threshold.
  apply (measureReal_mono (μ := μ) ?_ (measure_ne_top μ _)).trans h
  intro ω hω
  change C₀ + C₁*m < |brownianPublicGridReadout B b N x (y+d) 0 s 0 (-(n : ℤ)) hb hN hgap hu hxB hyB
    hscale (by simp) hlabel ω|
  rw [heq ω]
  have ha := abs_add_le
    (preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) + N ^ (-(1 : ℝ) / 3))
    (-(N ^ (-(1 : ℝ) / 3)))
  simp only [add_neg_cancel_right, abs_neg, abs_of_nonneg hpow0] at ha
  change C₀ + 1 + C₁ * m <
    |preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω) (x, y)| at hω
  linarith
/-- DOV L:Sn-tight: the actual preliminary sheet is a measurable random
field up to null sets, by `aemeasurable_preliminaryAirySheet`. -/
theorem aemeasurable_preliminary_sheet_brownian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (n : ℕ) :
    AEMeasurable (fun ω => preliminaryAirySheet
      (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)) μ := by
  -- Assemble the Brownian rows and apply the continuous field readout.
  apply aemeasurable_preliminaryAirySheet
  exact AEMeasurable.of_eval fun i => (hB (-(i.val : ℤ))).aemeasurable_and_zero_provider.1
/-- DOV L:Sn-tight: chain the local spatial estimate
`preliminary_sheet_local_spatial_memLp` across the whole square. -/
theorem preliminary_sheet_spatial_memLp (R : ℝ) (hR : 0 ≤ R)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x x' y y' : ℝ), |x| ≤ R → |x'| ≤ R → |y| ≤ R → |y'| ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
        (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      MemLp (fun ω => preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) -
        preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x',y')) (ENNReal.ofReal p) μ
          ∧
      eLpNorm (fun ω => preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) -
        preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x',y')) (ENNReal.ofReal p) μ
          ≤
        C * ENNReal.ofReal (Real.sqrt |x-x'| + Real.sqrt |y-y'|) := by
  -- Choose a single positive number of segments for the entire square.
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * R)
  let q := k + 1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hq : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hRq : 2 * R ≤ (q : ℝ) := hk.trans (by exact_mod_cast Nat.le_succ k)
  obtain ⟨C, hC, hlocal⟩ := preliminary_sheet_local_spatial_memLp R hR p hp
  refine ⟨(q : ℝ≥0∞) * C, ENNReal.mul_lt_top (ENNReal.natCast_lt_top q) hC, ?_⟩
  filter_upwards [hlocal] with n hn
  intro x x' y y' hx hx' hy hy' Ω _ μ _ B hB hind
  -- Subdivide the spatial segment inside the closed square.
  let u : BrownianGridBox R := (⟨x, abs_le.mp hx⟩, ⟨y, abs_le.mp hy⟩)
  let v : BrownianGridBox R := (⟨x', abs_le.mp hx'⟩, ⟨y', abs_le.mp hy'⟩)
  obtain ⟨w, hw0, hwq, hw⟩ := brownianGridBox_subdivision R u v q (Nat.succ_pos k)
  have hstep {a b d : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) (hd : d = |a-b| / q) :
      d ≤ 1 ∧ d ≤ |a-b| := by
    rw [hd]
    refine ⟨(div_le_one hq).2 ?_, div_le_self (abs_nonneg _) hq1⟩
    have hdist := abs_sub_le a 0 b
    simp only [sub_zero, zero_sub, abs_neg] at hdist
    linarith only [hdist, ha, hb, hRq]
  let S (j : ℕ) (ω : Ω) := preliminaryAirySheet
    (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) ((w j).1, (w j).2)
  let A := ENNReal.ofReal (Real.sqrt |x-x'| + Real.sqrt |y-y'|)
  have hD (j : ℕ) (hj : j < q) :
      MemLp (S j - S (j+1)) (ENNReal.ofReal p) μ ∧
        eLpNorm (S j - S (j+1)) (ENNReal.ofReal p) μ ≤ C * A := by
    obtain ⟨hdx, hdx'⟩ := hstep hx hx' (hw j hj).1
    obtain ⟨hdy, hdy'⟩ := hstep hy hy' (hw j hj).2
    have h := hn _ _ _ _ (abs_le.mpr (w j).1.property) (abs_le.mpr (w (j+1)).1.property)
      (abs_le.mpr (w j).2.property) (abs_le.mpr (w (j+1)).2.property) hdx hdy μ B hB hind
    refine ⟨h.1, h.2.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) C)⟩
    exact add_le_add (Real.sqrt_le_sqrt hdx') (Real.sqrt_le_sqrt hdy')
  -- Telescope and use the finite-chain seminorm bound.
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have heq : S 0 - S q =
      (fun ω => preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x,y) -
        preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω) (x',y')) := by
    funext ω
    simp only [Pi.sub_apply, S, hw0, hwq, u, v]
  simpa only [heq, mul_assoc, A] using memLp_sub_telescope μ _ hp' S q (C * A) hD
/-- DOV L:Sn-tight: the full-square spatial estimate at exponent twelve
gives the sixth-power increment moment bound under the preliminary sheet law. -/
theorem preliminary_sheet_law_spatial_twelfth_moment (R : ℝ) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (u v : ℝ × ℝ), |u.1| ≤ R → |v.1| ≤ R → |u.2| ≤ R → |v.2| ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
        (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      (∫⁻ f, ENNReal.ofReal (dist (f u) (f v) ^ (12 : ℕ))
        ∂(μ.map (fun ω => preliminaryAirySheet
          (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)))) ≤
        ENNReal.ofReal (A * dist u v ^ (6 : ℕ)) := by
  obtain ⟨C, hC, hspatial⟩ := preliminary_sheet_spatial_memLp R hR 12 (by norm_num)
  refine ⟨(2 * C.toReal) ^ 12 + 1, by positivity, ?_⟩
  filter_upwards [hspatial] with n hn
  intro u v hu₁ hv₁ hu₂ hv₂ Ω _ μ _ B hB hind
  let F (ω : Ω) := preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)
  let Z (ω : Ω) := F ω u - F ω v
  have h := hn u.1 v.1 u.2 v.2 hu₁ hv₁ hu₂ hv₂ μ B hB hind
  change MemLp Z (ENNReal.ofReal 12) μ ∧ _ at h
  -- The two coordinate distances are bounded by the product metric.
  have hd₁ : |u.1-v.1| ≤ dist u v := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hd₂ : |u.2-v.2| ≤ dist u v := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  have hnorm : eLpNorm Z (ENNReal.ofReal 12) μ ≤
      ENNReal.ofReal (2 * C.toReal * Real.sqrt (dist u v)) := by
    calc
      _ ≤ C * ENNReal.ofReal (Real.sqrt |u.1-v.1| + Real.sqrt |u.2-v.2|) := h.2
      _ ≤ C * ENNReal.ofReal (Real.sqrt (dist u v) + Real.sqrt (dist u v)) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal
          (add_le_add (Real.sqrt_le_sqrt hd₁) (Real.sqrt_le_sqrt hd₂))) C
      _ = _ := by
        nth_rewrite 1 [← ENNReal.ofReal_toReal hC.ne]
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        ring_nf
  -- Transfer the moment to the literal field law using measurable evaluations.
  have hmoment := continuousMap_increment_lintegral_map_le μ F
    (aemeasurable_preliminary_sheet_brownian μ B hB n) u v 12
    (2 * C.toReal * Real.sqrt (dist u v)) (by norm_num) (by positivity) h.1 hnorm
  rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num] at hmoment
  simp only [Real.rpow_natCast] at hmoment
  apply hmoment.trans
  rw [mul_pow, show (12 : ℕ) = 2 * 6 by rfl,
    pow_mul (Real.sqrt (dist u v)), Real.sq_sqrt dist_nonneg]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (pow_nonneg dist_nonneg _))
/-- DOV L:Sn-tight: the compact square has a quadratic covering bound,
using `real_window_coveringNumber_le` in each coordinate. -/
theorem preliminary_sheet_square_coveringNumber_le (R : ℝ) (hR : 0 < R) :
    let W := {u : (Set.univ : Set ℝ) // |(u : ℝ)| ≤ R}
    ∀ η : ℝ≥0, 0 < η → (η : ℝ) ≤ Metric.diam (Set.univ : Set (W × W)) →
      (Metric.coveringNumber η (Set.univ : Set (W × W)) : ℝ≥0∞) ≤
        ENNReal.ofReal ((4 * R) ^ (2 : ℕ) * (η : ℝ) ^ (-2 : ℝ)) := by
  intro W η hη hdiam
  obtain ⟨hW, hwindow⟩ := real_window_coveringNumber_le Set.univ isClosed_univ R hR
  -- A distance in the square is the maximum of its coordinate distances.
  have hdiam' : Metric.diam (Set.univ : Set (W × W)) ≤ Metric.diam (Set.univ : Set W) := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro u _ v _
    rw [Prod.dist_eq]
    exact max_le (Metric.dist_le_diam_of_mem hW.isBounded trivial trivial)
      (Metric.dist_le_diam_of_mem hW.isBounded trivial trivial)
  have hbound := hwindow η hη (hdiam.trans hdiam')
  have hfinite : Metric.coveringNumber η (Set.univ : Set W) ≠ ⊤ := by
    intro ht
    rw [ht] at hbound
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hbound)
  obtain ⟨C, _, _, hC, hcard⟩ := Metric.exists_set_encard_eq_coveringNumber hfinite
  -- Take all pairs of centers of the one-dimensional cover.
  have hprod : Metric.IsCover η (Set.univ : Set (W × W)) (C ×ˢ C) := by
    intro u _
    obtain ⟨a, ha, hda⟩ := hC (Set.mem_univ u.1)
    obtain ⟨b, hb, hdb⟩ := hC (Set.mem_univ u.2)
    refine ⟨(a,b), ⟨ha,hb⟩, ?_⟩
    change edist u (a,b) ≤ (η : ℝ≥0∞)
    rw [Prod.edist_eq]
    exact max_le hda hdb
  have he : 0 < (η : ℝ) := hη
  calc
    _ ≤ (((C ×ˢ C).encard : ℕ∞) : ℝ≥0∞) := by
      exact_mod_cast hprod.coveringNumber_le_encard (Set.subset_univ _)
    _ = (Metric.coveringNumber η (Set.univ : Set W) : ℝ≥0∞) ^ (2 : ℕ) := by
      rw [Set.encard_prod, hcard, ENat.toENNReal_mul, pow_two]
    _ ≤ ENNReal.ofReal (4 * R * (η : ℝ) ^ (-1 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left' hbound 2
    _ = _ := by
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow,
        ← Real.rpow_natCast ((η : ℝ) ^ (-1 : ℝ)), ← Real.rpow_mul he.le]
      norm_num

end PathLaws.DL
