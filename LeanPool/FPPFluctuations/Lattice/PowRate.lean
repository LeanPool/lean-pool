/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate
public import Mathlib.Analysis.Convex.Segment
import LeanPool.FPPFluctuations.Lattice.PowRate.Budget
import LeanPool.FPPFluctuations.Lattice.PowRate.Family
import LeanPool.FPPFluctuations.Lattice.PowRate.ChangeMeasure
import LeanPool.FPPFluctuations.Lattice.PowRate.Repeat
import LeanPool.FPPFluctuations.Lattice.CorSavings.Rounding
import LeanPool.FPPFluctuations.Lattice.CorSavings.Secants
import LeanPool.FPPFluctuations.Lattice.CorSavings.Thinning
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.StrictCmp

/-! The improved lower-rate secants of power.tex, lines 669–716. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem powRate_find_cover {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (family : Finset ι) (E : ι → Set Ω)
    {B : ℝ} (hcard : (family.card : ℝ) ≤ Real.exp B)
    (hmass : (2 : ℝ≥0∞)⁻¹ ≤ P (⋃ A ∈ family, E A)) :
    ∃ A ∈ family, ENNReal.ofReal (Real.exp (-(B + Real.log 2))) ≤ P (E A) := by
  classical
  have hnonempty : family.Nonempty := by
    by_contra! h
    simp [h] at hmass
  have hhalf : (1 / 2 : ℝ) ≤ P.real (⋃ A ∈ family, E A) := by
    have hh := ENNReal.toReal_mono (measure_ne_top P _) hmass
    norm_num [measureReal_def] at hh ⊢
    exact hh
  by_contra! h
  have hlt : ∑ A ∈ family, P.real (E A) <
      ∑ _A ∈ family, Real.exp (-(B + Real.log 2)) := by
    apply Finset.sum_lt_sum_of_nonempty hnonempty
    intro A hA
    simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr (h A hA)
  have he : Real.exp B * Real.exp (-(B + Real.log 2)) = 1 / 2 := by
    rw [← Real.exp_add, show B + -(B + Real.log 2) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hsum : ∑ _A ∈ family, Real.exp (-(B + Real.log 2)) ≤ 1 / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← he]
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
  exact (not_lt_of_ge (hhalf.trans (measureReal_biUnion_finset_le family E)))
    (hlt.trans_le hsum)

/-- Uniform small secants, conditional on the published tube and circle regularity results. -/
theorem pow_corRate_secants_of_log_direction_of_inputs
    (h_pow_walk_straight_in_tube_of_log_direction :
      ∀ (μ : PtNorm 1), IsC1HolderOnCircle μ (1 / 4) →
      (∀ γ K : ℝ, 0 < γ → 0 < K →
        ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
          μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K)) →
      ∀ M : ℝ, 0 < M → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
        ∀ (ω : Config 1) (u v : Vertex 1) (γ : (latticeGraph 1).Walk u v),
          walkCost ω γ = passageTime ω u v →
          (s : ℝ) ≤ ‖point v - point u‖ → ‖point v - point u‖ ≤ (s : ℝ) + 1 →
          (∀ i : ℕ, i < γ.length → ‖point (γ.getVert i) - point u‖ ≤ s) →
          (∀ x ∈ γ.support, ∀ y ∈ γ.support,
            |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ (s : ℝ) ^ (3 / 4 : ℝ)) →
          ∀ x ∈ γ.support, ∃ d ∈ segment ℝ (point u) (point v),
            ‖point x - d‖ ≤ (s : ℝ) / Real.log s ^ M)
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ ε : ℝ, 0 < ε →
            ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hdir : ∀ γ K : ℝ, 0 < γ → 0 < K →
      ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
        μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K)) :
    ∀ K : ℝ, 0 < K → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      ∀ k : ℤ, |k| ≤ 1 → ∀ v : {z : Vertex 1 // z ≠ 0},
      ∀ r t : ℝ, 0 ≤ r → r ≤ t → t ≤ 1 / (s : ℝ) →
        let u := corRate P μ k v r
        let w := corRate P μ k v t
        0 ≤ u ∧ u ≤ w ∧ w < ⊤ ∧ w ≤ u + (((Real.log s) ^ (-K) * (t - r) : ℝ) : EReal) := by
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by
        norm_num)
  obtain ⟨aMax, _, haMax, _, hproperties⟩ := corRate_properties F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) (exists_gap_of_atom_lt_half F hatom) P hP μ
    hμ
  obtain ⟨v, θ, C₀, hv, hθ, hC₀, hpaths⟩ :=
    powRate_exists_initial_event F hexp hatom P hP μ hμ
  obtain ⟨L, _, hround⟩ := corSavings_exists_rounded_block F hexp P hP μ hμ
  let u := (minWeight F + v) / 2
  have hv' : (minWeight F : ℝ) < (v : ℝ) := NNReal.coe_lt_coe.mpr hv
  have hu₁ : minWeight F < u := by
    apply NNReal.coe_lt_coe.mp
    change (minWeight F : ℝ) < ((minWeight F : ℝ) + v) / 2
    linarith
  have hu₂ : u < v := by
    apply NNReal.coe_lt_coe.mp
    change ((minWeight F : ℝ) + v) / 2 < (v : ℝ)
    linarith
  let p := F.real (Iic u)
  have hp : 0 < p := reg_measure_Iic_pos_of_minWeight_lt F hu₁
  let κ := ((v : ℝ) - u) * θ * p / 4
  have hκ : 0 < κ := by
    have := sub_pos.mpr (NNReal.coe_lt_coe.mpr hu₂)
    dsimp [κ]
    positivity
  intro K hK
  let J := K + 5
  let M := 2 * J + 3
  have hJ : K + 4 ≤ J := by dsimp [J]; linarith
  have hM : 2 * J + 2 ≤ M := by dsimp [M]; linarith
  have hM₀ : 0 < M := by dsimp [M, J]; linarith
  obtain ⟨sTube, hsTube, htube⟩ :=
    h_pow_walk_straight_in_tube_of_log_direction μ hC1 hdir M hM₀
  obtain ⟨D, hD, sCover, _, hcover⟩ := powRate_exists_cover_family μ hC₀ hM₀
  let C := D + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbudget := powRate_eventual_budget (N := 0) (L := L) hK hJ hM hθ hp hκ haMax hC
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((hpaths.and hbudget).and (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)))
  obtain ⟨sEvents, hsEvents⟩ := eventually_atTop.mp he
  refine ⟨max sTube (max sCover sEvents), hsTube.trans (le_max_left _ _), ?_⟩
  intro s hs k hk z r t hr hrt ht
  obtain ⟨⟨hpaths', hs₂, hn8, _, hα, hα₁, htrial, herr, hcost, ha, hwindow, hprice⟩, hlog⟩ :=
    hsEvents s (((le_max_right sCover sEvents).trans (le_max_right _ _)).trans hs)
  let n : ℕ+ := ⟨s ^ 5, pow_pos (by exact_mod_cast (show (0 : ℝ) < s by linarith)) _⟩
  let N := (s : ℝ) ^ (5 : ℕ)
  have hn : (n.val : ℝ) = N := by exact Nat.cast_pow s 5
  have hs₀ : 0 < (s : ℝ) := by linarith
  have hN : 0 < N := by dsimp [N]; positivity
  have hn8' : 8 ≤ n.val := by exact_mod_cast hn8.trans_eq hn.symm
  obtain ⟨w, hw₁, hw₂, hwcost, hwclose⟩ := hround k hk z n hn8'
  rw [hn] at hw₁ hw₂
  let τ := μ.val (point w) + N ^ (3 / 5 : ℝ)
  let G := powRateGeodesics μ (stripCompareBox 0 ⌈C₀ * N⌉₊) s w v (C₀ * N) (θ * N) τ
  let E (A : Finset (Edge 1)) := corSavingsPaths w v (C₀ * N) (θ * N) τ (↑A)
  obtain ⟨family, hcount, hsize, hfamily⟩ :=
    hcover s (((le_max_left sCover sEvents).trans (le_max_right _ _)).trans hs)
  have hsub : G ⊆ ⋃ A ∈ family, E A := by
    rintro ω ⟨hshape, γ, hpath, hgeo, hlen, hheavy, hcost⟩
    obtain ⟨A, hA, hin⟩ := hfamily ω (htube s ((le_max_left _ _).trans hs) ω)
      hshape w γ hgeo hlen
    exact mem_iUnion₂.mpr ⟨A, hA, γ, hpath, hlen, hheavy, hcost, hin⟩
  obtain ⟨A, hA, hmass⟩ := powRate_find_cover P family E hcount
    ((hpaths' w hw₁ hw₂).trans (measure_mono hsub))
  let B := C * (N / s) * Real.log s
  have hmass' : ENNReal.ofReal (Real.exp (-B)) ≤ P (E A) := by
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))).trans hmass
    have hscale : N / (s : ℝ) = (s : ℝ) ^ (4 : ℕ) := by dsimp [N]; field_simp
    have hl₂ : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hh : 1 ≤ N / s * Real.log s := by
      rw [hscale]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hlog
    dsimp only [B, C]
    rw [add_mul, one_mul, add_mul]
    linarith only [hh, hl₂]
  let αr := Real.log s ^ J / (s : ℝ)
  let α : Icc (0 : ℝ≥0) 1 := ⟨⟨αr, hα.le⟩, ⟨bot_le, by exact_mod_cast hα₁⟩⟩
  let H := κ * αr * N
  have hsave : 2 * H ≤ ((v : ℝ) - u) * (θ * N * ((α.val : ℝ) * p) / 2) := by
    apply le_of_eq
    change 2 * (κ * αr * N) = ((v : ℝ) - u) * (θ * N * (αr * p) / 2)
    dsimp only [κ]
    ring
  have hthin := corSavings_thin_given_cover F P hP A α w v u hu₂.le
    (length := C₀ * N) (cost := τ) (H := 2 * H) (by exact mul_pos hα hp) htrial hsave
  have hprob : ENNReal.ofReal (Real.exp (-(B + Real.log 2))) ≤
      corThinLaw F A α (corFreeEvent 0 w (τ - 2 * H)) := by
    have hhalf : ENNReal.ofReal (Real.exp (-Real.log 2)) = (2 : ℝ≥0∞)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_inv_of_pos]
      · norm_num
      · norm_num
    rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), hhalf]
    exact (mul_le_mul' hmass' le_rfl).trans hthin
  let B' := 2 * (B + Real.log 2) + (A.card : ℝ) * αr ^ 2
  have hbase := powRate_undo_min_thinning F P hP A α _ (corFreeEvent_measurable 0 w _) hprob
  have hblock : ENNReal.ofReal (Real.exp (-B')) ≤ P (corFreeEvent 0 w (μ.val (point w) - H)) :=
    hbase.trans (measure_mono (corFreeEvent_mono _ _ (by dsimp only [τ]; linarith only [herr])))
  have hbudget' : μ.val (point w) + L + H / 2 ≤
      (n.val : ℝ) / (corRadius k z.val : ℝ) * μ.val (point z.val) + H := by
    linarith only [hwcost, hcost]
  have ha' : H / (2 * (n.val : ℝ)) < aMax := by rwa [hn]
  have hlim := ((hproperties k hk z).1 _ ha').2.2
  have hrate := powRate_limit_of_block hP μ k z n w hbudget' hblock hwclose hlim
  rw [hn] at hrate
  have hfin : ∀ b < aMax, corRate P μ k z b < ⊤ := fun _ hb => ((hproperties k hk z).1 _ hb).2.1
  have hsize' : (A.card : ℝ) ≤ C * N * (s : ℝ) / Real.log s ^ M := by
    rw [mul_div_assoc]
    exact (hsize A hA).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hN.le) (by positivity))
  have hprice' : (B' + Real.log 2) / N ≤ Real.log s ^ (-K) * (H / (2 * N) / 2) := by
    have hh := mul_le_mul_of_nonneg_right hsize' (sq_nonneg αr)
    refine le_trans (div_le_div_of_nonneg_right ?_ hN.le) hprice
    exact add_le_add (add_le_add le_rfl hh) le_rfl
  have hrate' : corRate P μ k z (H / (2 * N)) ≤
      ((Real.log s ^ (-K) * (H / (2 * N) / 2) : ℝ) : EReal) :=
    hrate.trans (EReal.coe_le_coe_iff.mpr hprice')
  exact corSavings_secants_of_endpoint P μ k z hfin (hproperties k hk z).2.2.1
    ha (Real.rpow_nonneg (by linarith) _) hr hrt (ht.trans hwindow) hrate'

end FPPLattice
