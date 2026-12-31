/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Translate
import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Cells
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Channel
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Budget
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Scales
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Threshold
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Wop
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiMeasure
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Bounds
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Ratio
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.StripWindow
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The original-weight tests pass with high probability (pl:4469–4480). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph MeasureTheory Filter
open scoped NNReal ENNReal Topology

private theorem old_reindex_connection {μ : PtNorm 1} {t R : ℝ} {ω : Config 1}
    {L : ℕ} {a b : ℤ} {x y x' y' : Vertex 1} (hx : x = x') (hy : y = y')
    (p : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b p)
    (hc : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ R) :
    ∃ p' : (latticeGraph 1).Walk x' y',
      IsLayeredWalk L a b p' ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p' ≤ R := by
  subst x' y'
  exact ⟨p, hp, hc⟩

private theorem old_channel_window_bounds (μ : PtNorm 1) (t D B Dq n r α : ℝ)
    {s L ℓ K : ℕ} (hD : 2 ≤ D) (hB : 0 ≤ B) (hDq : 0 ≤ Dq) (hK₁ : (1 : ℝ) ≤ K)
    (hs₀ : 0 < (s : ℝ)) (hsr : (s : ℝ) ≤ r) (hn₁ : 1 ≤ n) (hrn : r ≤ n)
    (hα : α = 1 ∨ α = 1 / 2) (hℓ : (ℓ : ℝ) * L = α * r) (hsK : α * r = (s : ℝ) * K)
    (hrs : r ≤ 2 * K * s) :
    let W := scaleW μ r t
    let w := scaleW μ s t
    let H := (D + 1) * W + (B + 1) * w
    let Hc := 2 * (D + 1) + (B + 1)
    1 ≤ w → scaleR μ r t ≤ Real.sqrt (r / s) * scaleR μ s t →
    W ≤ Dq * r → w ≤ Dq * s →
    H ≤ Hc * K * w ∧ H ≤ Hc * Dq * n ∧ (ℓ : ℝ) * L = K * s ∧ (ℓ : ℝ) * L ≤ n ∧
      (0 : ℤ) < ℓ ∧ (ℓ : ℝ) * L ≤ 2 * (4 * n ^ (101 / 100 : ℝ)) := by
  intro W w H Hc hw hh h₁ h₂
  have hWw : W ≤ 2 * K * w := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ scaleR μ r t from
      Real.sSup_nonneg fun _ hn => hn.1.le) hh 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hs₀.le.trans hsr) hs₀.le)] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hs₀).mpr hrs) (zero_le_one.trans hw))
  have hHH : H ≤ Hc * K * w := by
    have h₁ := mul_le_mul_of_nonneg_left hWw (show 0 ≤ D + 1 by linarith only [hD])
    have h₂ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (show 0 ≤ B + 1 by positivity) hK₁) (zero_le_one.trans hw)
    dsimp only [H, Hc]
    linarith only [h₁, h₂]
  have hHn : H ≤ Hc * Dq * n := by
    have h₃ := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left hrn hDq))
      (show 0 ≤ D + 1 by linarith only [hD])
    have h₄ := mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left (hsr.trans hrn)
    hDq))
      (show 0 ≤ B + 1 by positivity)
    dsimp only [H, Hc]
    nlinarith only [h₃, h₄, mul_nonneg (show 0 ≤ D + 1 by linarith only [hD]) (mul_nonneg hDq
    (show 0 ≤ n by positivity))]
  have hIs : (ℓ : ℝ) * L = K * s := by
    simpa only [mul_comm (K : ℝ)] using hℓ.trans hsK
  have hIn : (ℓ : ℝ) * L ≤ n := by
    rw [hℓ]
    have hα₁ : α ≤ 1 := by rcases hα with rfl | rfl <;> norm_num
    exact (mul_le_of_le_one_left (hs₀.le.trans hsr) hα₁).trans hrn
  have hℓ₀ : (0 : ℤ) < ℓ := by
    have h : (0 : ℝ) < (ℓ : ℝ) * L := hIs ▸ mul_pos (zero_lt_one.trans_le hK₁) hs₀
    exact_mod_cast (pos_of_mul_pos_left h (Nat.cast_nonneg L))
  have hIntLen : (ℓ : ℝ) * L ≤ 2 * (4 * n ^ (101 / 100 : ℝ)) := by
    refine hIn.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le hn₁ (show (1 : ℝ) ≤ 101 / 100 by norm_num)
    rw [Real.rpow_one] at h
    linarith only [h, hn₁]
  exact ⟨hHH, hHn, hIs, hIn, hℓ₀, hIntLen⟩

private theorem old_channel_cell_tail {P : Measure (Config 1)} {A : Set (Config 1)} {K N : ℕ}
    {V a ε : ℝ} (hK₁ : (1 : ℝ) ≤ K) (hNv : (N : ℝ) ≤ V * K) (ha : 0 ≤ a)
    (hp : P A ≤ (K : ℝ≥0∞) * (K + 1) * N * 2 * ENNReal.ofReal a)
    (hTail : ((K : ℝ) * (2 * K) * (V * K) * 2) * a ≤ ε) :
    P A ≤ ENNReal.ofReal ε := by
  refine hp.trans ?_
  have hnorm : (K : ℝ≥0∞) * (K + 1) * N * 2 * ENNReal.ofReal (a) =
      ENNReal.ofReal ((K : ℝ) * (K + 1) * N * 2 * (a)) := by
    conv_rhs =>
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by norm_num)]
    norm_num
  rw [hnorm]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right (by gcongr; linarith only [hK₁]) ha).trans hTail

private theorem old_channel_failure_mass {P : Measure (Config 1)} {A B C G : Set (Config 1)}
    {ε : ℝ} (hε : 0 ≤ ε / 3) (hA : P A ≤ ENNReal.ofReal (ε / 3))
    (hB : P B ≤ ENNReal.ofReal (ε / 3)) (hC : P C ≤ ENNReal.ofReal (ε / 3))
    (hpass : ∀ ω, ω ∉ A → ω ∉ B → ω ∉ C → ω ∉ G) :
    P G ≤ ENNReal.ofReal ε := by
  have hsub : G ⊆ (A ∪ B) ∪ C := by
    intro ω hω
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact hpass ω h.1.1 h.1.2 h.2 hω
  refine (measure_mono hsub).trans ((measure_union_le ..).trans
    ((add_le_add ((measure_union_le ..).trans (add_le_add hA hB)) hC).trans ?_))
  rw [← ENNReal.ofReal_add hε hε,
    ← ENNReal.ofReal_add (add_nonneg hε hε) hε,
    show ε / 3 + ε / 3 + ε / 3 = ε by ring]

private theorem old_channel_shift_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (L : ℕ) (hL : 0 < L) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ) (K : ℕ)
    (D c PK w B Q : ℝ) (Qm : ℕ → ℝ) (W : ℝ) {ε : ℝ≥0∞}
    (hOrigin : P {ω | ¬ ChannelOldTests μ t L 0 ℓ 0 K D c PK w B Q Qm W ω} ≤ ε) :
    P {ω | ¬ ChannelOldTests μ t L i₀ ℓ y₀ K D c PK w B Q Qm W ω} ≤ ε := by
  let S : Set (Config 1) := {ω | ¬ ChannelOldTests μ t L 0 ℓ 0 K D c PK w B Q Qm W ω}
  have hS : MeasurableSet S := (measurableSet_channelOldTests μ t L 0 ℓ 0 K D c PK w B Q Qm W).compl
  let shift := CurvatureVariance.Infra.FPP.translate (cutSite L i₀ y₀)
  have hp := CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate hP
    (cutSite L i₀ y₀)
  have hset : {ω | ¬ ChannelOldTests μ t L i₀ ℓ y₀ K D c PK w B Q Qm W ω} =
      shift ⁻¹' S := by
    ext ω
    exact not_congr (channelOldTests_translate μ t L hL i₀ ℓ y₀ K D c PK w B Q Qm W ω)
  change P {ω | ¬ ChannelOldTests μ t L i₀ ℓ y₀ K D c PK w B Q Qm W ω} ≤ _
  rw [hset, hp.measure_preimage hS.nullMeasurableSet]
  exact hOrigin

private theorem old_channel_good_at_origin (μ : PtNorm 1) (t : ℝ) {L ℓ K N : ℕ}
    (D D₁ c PK W H Ca v n Hc Dq C Cp p g u ci ρQ ρW : ℝ) (ω : Config 1)
    (hL₂ : 2 ≤ L) (hd : K ∣ ℓ) (hc : 0 < c) (hCa : 0 ≤ Ca)
    (hD : 2 ≤ D) (hD₁ : 1 ≤ D₁) (hn₁ : 1 ≤ n) (hg : 0 < g)
    (hC : 0 < C) (hCp : 0 ≤ Cp) (hp : 0 < p) (hHc : 0 < Hc) (hW : 0 < W)
    (hK₁ : (1 : ℝ) ≤ K) (hz : 1 ≤ Real.log K) (ht : |t| ≤ 1)
    (hIn : (ℓ : ℝ) * L ≤ n) (hHn : H ≤ Hc * Dq * n) (hsize : 1 + Hc * Dq ≤ n) :
    let s := shortLen L ℓ K
    let Q := scaleR μ s t
    let w := scaleW μ s t
    let Qm := fun m : ℕ => scaleR μ (m * (s : ℝ)) t
    let B := max (2 * D + 3) D₁
    let M := g⁻¹
    let C₁ := (3 / 2 : ℝ) * Cp * (1 + 4 * (2 * B + 1)) ^ p
    let C₂ := C * (3 + Real.log 6 + Real.log (2 + 8 * (Hc + 1))) ^ C
    let U := (C₁ + C₂ * Real.log (K : ℝ) ^ C) * M + 2
    let E := Ca * (v + 1)
    (0 ≤ U) → (0 ≤ E) → (max U E ≤ PK) → (B + (U + 2 * E) / c ≤ PK) →
    (1 ≤ w) → (0 < Q) → (16 * L ≤ s) → (0 < (s : ℝ)) → (1 ≤ (s : ℝ)) →
    ((ℓ : ℝ) * L = K * s) → (H ≤ Hc * K * w) →
    ((D + 1) * W + (B + 1) * w ≤ H) → (2 * Hc / g ^ 2 * (K : ℝ) < N) →
    (1 ≤ (s : ℝ) / 4) → (∀ l ≥ (s : ℝ) / 4, scaleU μ l t ≤ u / (4 * (2 * B + 1))) →
    (∀ l ≥ (1 : ℝ), ∀ y, profileK μ t l y ≤ Cp * (1 + |y| / scaleW μ l t) ^ p * scaleR μ l t) →
    (∀ l s : ℝ, 1 ≤ l → l ≤ s →
      g * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / l) * scaleR μ l t ∧
      g * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) →
    IntervalTests μ t 0 L 0 ℓ ci u (1 / 2) C (Real.log K) ω →
    LayerEndsAt μ t L (n ^ 4) ρQ ρW ω → (ρQ ≤ Q) →
    ω ∉ oldCellBadUnion μ t s H v c Ca K N →
    ChannelOldTests μ t L 0 ℓ 0 K D c PK w (D₁ * w) Q Qm W ω := by
  intro s Q w Qm B M C₁ C₂ U E hU hE hPK hrange hw hQ hs₁₆ hs₀ hs₁ hIs hHH hH hNlt
    hs4 hsmall hprofile hgrowth htest hEnds hcost hcω
  have hB : 0 ≤ B := zero_le_one.trans (hD₁.trans (le_max_right ..))
  have hQm (m : ℕ) (hm : 1 ≤ m) : 0 < Qm m := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h := (hgrowth s ((m : ℝ) * s) hs₁ (le_mul_of_one_le_left hs₀.le hm')).2.2
    exact (mul_pos hg (Real.rpow_pos_of_pos (by positivity) _)).trans_le h
  refine old_channel_tests_at_origin μ t L ℓ K (H := H) hL₂ hd hc hU hE hPK hrange ω hs₁₆ hw hQm
    le_rfl ?_ ?_ ?_ ?_ ?_
  · have h₁ := mul_le_mul_of_nonneg_right (show D + 1 / 2 ≤ D + 1 by norm_num) hW.le
    have h₂ := mul_le_mul_of_nonneg_right (show B ≤ B + 1 by simp) (zero_le_one.trans hw)
    exact (add_le_add h₁ h₂).trans hH
  · exact (le_add_of_nonneg_right (by positivity)).trans hH
  · intro i j y y' hi hj hlo hhi hx hy hrel
    have hsmall' : H + w ≤ (Hc + 1) * K * w := by
      have h := le_mul_of_one_le_left (zero_le_one.trans hw) hK₁
      linarith only [hHH, h]
    refine old_cut_tests_budget μ t hL₂ (p := p) (Cp := Cp) (M := M) htest hC hK₁ hz hHc.le hB
      hp.le hCp (by dsimp [M]; positivity) hs₀ hIs.le
      (by dsimp only [U, C₁, C₂]; linarith only)
      ?_ ?_ i j y y' hi hj hlo hhi (hx.trans hsmall') (hy.trans hsmall') hrel
    · intro l hl hls
      have hl₁ := hs4.trans hl
      have hl₀ := zero_lt_one.trans_le hl₁
      obtain ⟨hglo, hghi, _⟩ := hgrowth l s hl₁ hls
      have hql : 0 < scaleR μ l t := (mul_pos hg (Real.rpow_pos_of_pos hl₀ _)).trans_le
        (hgrowth l l hl₁ le_rfl).2.2
      have hrs₁ : 1 ≤ (s : ℝ) / l := (one_le_div hl₀).2 hls
      have hlo : g * scaleR μ l t ≤ Q := (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hg.le (Real.one_le_rpow hrs₁ (by norm_num))) hql.le).trans hglo
      have hh := pow_le_pow_left₀ hQ.le hghi 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hh
      have hw' : w / 4 ≤ scaleW μ l t := by
        have hr₄ : (s : ℝ) / l ≤ 4 := (div_le_iff₀ hl₀).2 (by linarith only [hl])
        have hh' := hh.trans (mul_le_mul_of_nonneg_right hr₄ (sq_nonneg _))
        exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (hh'.trans_eq (mul_comm _ _))
      refine ⟨hql, (le_inv_mul_iff₀ hg).2 hlo, hw', ?_⟩
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (hsmall l hl) (by positivity)).trans_eq (by
      field_simp)
    · intro l hl _ y
      exact hprofile l (hs4.trans hl) y
  · intro i z hh h0 hcol hlow hhigh
    have hz1 : |(z.1 : ℝ)| ≤ n := by
      rw [abs_of_nonneg (by exact_mod_cast h0)]
      exact (show (z.1 : ℝ) ≤ (ℓ : ℝ) * L by exact_mod_cast hcol).trans hIn
    have hz2 : |(z.2 0 : ℝ)| ≤ (1 + Hc * Dq) * n := by
      have hz := abs_mul t (z.1 : ℝ)
      have hlin : (z.2 0 : ℝ) = lineOffset t 0 z + t * z.1 := by unfold lineOffset; ring
      rw [hlin]
      refine (abs_add_le ..).trans ?_
      rw [hz]
      have h := mul_le_mul ht hz1 (abs_nonneg _) zero_le_one
      linarith only [h, hh.trans hHn]
    have hwidth' : (1 + Hc * Dq) * n ≤ n ^ 4 := by
      exact (mul_le_mul_of_nonneg_right hsize (by positivity)).trans (by
        rw [← pow_two]
        exact pow_le_pow_right₀ hn₁ (by decide))
    obtain ⟨⟨p, hp, hpC, _⟩, ⟨q, hq, hqC, _⟩⟩ :=
      hEnds i z (hz1.trans (le_self_pow₀ hn₁ (by norm_num))) (hz2.trans hwidth') hlow hhigh
    have hqEq :
        cutSite L (i + 1) (round ((z.2 0 : ℝ) + t * ((i + 1) * L - z.1))) =
          cutSite L (i + 1) (round ((z.2 0 : ℝ) - t * (z.1 - (i + 1) * L))) := by
      congr 2
      ring
    exact ⟨⟨p, hp, hpC.trans hcost⟩, old_reindex_connection rfl hqEq q hq (hqC.trans hcost)⟩
  · intro m j hm hj x y p hx hy hnear
    let jj : Fin K := ⟨j, by omega⟩
    let mm : Fin (K + 1) := ⟨m - 1, by omega⟩
    have hcast : (mm : ℝ) + 1 = m := by
      change ((m - 1 : ℕ) : ℝ) + 1 = _
      rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hgQ := (hgrowth s ((m : ℝ) * s) hs₁ (le_mul_of_one_le_left hs₀.le hm')).1
    have hlower : g * Q ≤ Qm m := by
      rw [mul_div_cancel_right₀ _ hs₀.ne'] at hgQ
      exact (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hg.le (Real.one_le_rpow hm' (by norm_num))) hQ.le).trans hgQ
    have hsq := pow_le_pow_left₀ (show 0 ≤ g * Q by positivity) hlower 2
    rw [mul_pow] at hsq
    have hN : 2 * H < N * scaleW μ ((m : ℝ) * s) t := by
      have hg2 : 0 < g ^ 2 := by positivity
      have hlt : 2 * Hc * K < (N : ℝ) * g ^ 2 := by
        apply (div_lt_iff₀ hg2).mp
        rw [show (2 * Hc * K) / g ^ 2 = 2 * Hc / g ^ 2 * (K : ℝ) by ring]
        exact hNlt
      calc
        _ ≤ (2 * Hc * K) * w := by linarith only [hHH]
        _ < ((N : ℝ) * g ^ 2) * w := mul_lt_mul_of_pos_right hlt (zero_lt_one.trans_le hw)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    have hxt : (jj : ℝ) * s ≤ x.1 ∧ (x.1 : ℝ) ≤ jj * s + ((mm : ℝ) + 1) * s := by
      rw [hcast, ← add_mul]
      exact hx
    have hyt : (jj : ℝ) * s ≤ y.1 ∧ (y.1 : ℝ) ≤ jj * s + ((mm : ℝ) + 1) * s := by
      rw [hcast, ← add_mul]
      exact hy
    simpa only [hcast] using oldCellBadUnion_reducedCost_le μ t s H v c Ca jj mm hcω hc.le
      hCa hs₀ (by simpa only [hcast] using hQm m hm) (by simpa only [hcast] using hN)
      p hxt hyt hnear

/-- The statement assumed as `h_scaleR_growth` in `channelOldTests_fail_le_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_allwalk_reducedCost_lower_of_useful` in
`channelOldTests_fail_le_of_inputs`. -/
private abbrev AllwalkReducedCostLowerOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
              a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m
              t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π <
                c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
          P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
              a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m
              t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π <
                c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v)))

/-- The statement assumed as `h_intervalZ_tail_and_freq` in `channelOldTests_fail_le_of_inputs`.
-/
private abbrev IntervalZTailAndFreqInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
          (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
            → ∀ h : ℝ,
              Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
              (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
                  ω e = ω' e) →
                intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
                  intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
              ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε
              Cε ω} ≤
                ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
          ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
            ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
              ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
                P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^
                3 ∧
                  δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                    (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                      ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k
                      : ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                        c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
                  ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D))

/-- The statement assumed as `h_layerEnds_holdsWOP` in `channelOldTests_fail_le_of_inputs`. -/
private abbrev LayerEndsHoldsWOPInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
          HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
            {ω | ∀ (i : ℤ) (v : Vertex 1), |(v.1 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
              |(v.2 0 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
              i * ((q.val.1 : ℤ) ^ 19) ≤ v.1 → v.1 ≤ (i + 1) * ((q.val.1 : ℤ) ^ 19) →
              (∃ π : (latticeGraph 1).Walk
                  (cutSite ((q.val.1 ^ 19)) i (round ((v.2 0 : ℝ) - q.val.2 * (v.1 - i * (q.val.1 ^
                  19))))) v,
                IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                  Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
                ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
                  Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
              (∃ π : (latticeGraph 1).Walk v
                  (cutSite ((q.val.1 ^ 19)) (i + 1)
                    (round ((v.2 0 : ℝ) + q.val.2 * ((i + 1) * (q.val.1 ^ 19) - v.1)))),
                IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                  Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
                ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
                  Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2)}

/-- The proof of `channelOldTests_fail_le_of_inputs`, stated with names for its long hypotheses.
-/
private theorem channelOldTests_fail_le_of_inputs_core (h_scaleR_growth : ScaleRGrowthInput)
    (h_allwalk_reducedCost_lower_of_useful : AllwalkReducedCostLowerOfUsefulInput)
    (h_intervalZ_tail_and_freq : IntervalZTailAndFreqInput)
    (h_layerEnds_holdsWOP : LayerEndsHoldsWOPInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ c₁ A : ℝ, 0 < c₁ ∧ 1 ≤ A ∧ ∀ D D₁ η : ℝ, 2 ≤ D → 1 ≤ D₁ → 0 < η →
      ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ r ∈ markRadii h₀ k, ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) →
      ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) → K ∣ ℓ → ∀ y₀ : ℤ,
        P {ω | ¬ ChannelOldTests μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
          (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
          (scaleR μ (shortLen (k ^ 19) ℓ K) t)
          (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) ω} ≤
          ENNReal.ofReal η := by
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨c, Ca, hc, hCa, hamp⟩ := h_allwalk_reducedCost_lower_of_useful F hU P hP μ hμ
  obtain ⟨ci, u, _, hu, _, htail⟩ := h_intervalZ_tail_and_freq F hU P hP μ hμ
  obtain ⟨C, hC, htail⟩ := htail (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨⟨Ct, ct, κ, _, hct, hκ, ki, htail⟩, _⟩ := htail C le_rfl
  obtain ⟨Ce, Be, hCe, _, hEnds⟩ := h_layerEnds_holdsWOP F hU P hP μ hμ
  obtain ⟨Cw, hCw, hEnds⟩ := hEnds 1 one_pos
  obtain ⟨ke, hEndCost⟩ := old_eventually_layer_prefactor (Bp := Be) hg hCe
  obtain ⟨_, p, _, Cp, _, hp, hp', _, hCp, _, hprofile⟩ :=
    profileE_profileK_bounds_of_useful_of_inputs @slopeCost_deriv_adjacent_doubling_of_useful F hU P
    hP μ hμ
  obtain ⟨_, _, _, β, _, Cβ, _, _, _, _, _, hβ, _, hCβ, _, hβrat⟩ :=
    tangent_secondDiff_scaleR_powers_of_useful_of_inputs
      @slopeCost_deriv_adjacent_doubling_of_useful @h_scaleR_growth F hU P hP μ hμ
  obtain ⟨Dq, hDq, hwidth⟩ := posLem_scaleW_le_linear μ
  let A := max C 2 + 1
  refine ⟨c, A, hc, by dsimp [A]; linarith [le_max_right C (2 : ℝ)], ?_⟩
  intro D D₁ η hD hD₁ hη
  let B := max (2 * D + 3) D₁
  let Hc := 2 * (D + 1) + (B + 1)
  let C₁ := (3 / 2 : ℝ) * Cp * (1 + 4 * (2 * B + 1)) ^ p
  let C₂ := C * (3 + Real.log 6 + Real.log (2 + 8 * (Hc + 1))) ^ C
  let M := g⁻¹
  let V := 2 * Hc / g ^ 2 + 2
  have hB : 0 ≤ B := zero_le_one.trans (hD₁.trans (le_max_right ..))
  have hHc : 0 < Hc := by dsimp [Hc]; linarith only [hB, hD]
  have hV : 0 < V := by dsimp [V]; positivity
  have hη₃ : 0 < η / 3 := by positivity
  have hC₂ : 0 ≤ C₂ := mul_nonneg hC.le (Real.rpow_nonneg
    (by have h := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 8 * (Hc + 1) by linarith only [hHc])
        have h' := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)
        linarith only [h, h']) _)
  have hKlarge := old_eventually_channel_budgets
    (by dsimp [A]; linarith : max C 2 < A) hB hc
    (show 0 ≤ C₁ by dsimp [C₁]; positivity) hC₂ hCa.le
    (show 0 ≤ M by dsimp [M]; positivity)
  have hKcells := old_eventually_cell_tail hCa hc hV hη₃
  have hKint := old_eventually_interval_tail (C := Ct) hct hκ hη₃
  obtain ⟨K₀, hK₀⟩ := ends_eventually_pow_nat (p := 1) (by decide)
    (hKlarge.and (hKcells.and hKint))
  refine ⟨K₀, ?_⟩
  intro K hK
  have hlarge := hK₀ K hK
  simp only [pow_one] at hlarge
  obtain ⟨⟨hK₁, hz, hPK, hrange⟩, hcTail, hiTail⟩ := hlarge
  have hKnat : 1 ≤ K := by exact_mod_cast hK₁
  let U := (C₁ + C₂ * Real.log (K : ℝ) ^ C) * M + 2
  let v := Real.log (K : ℝ) ^ (2 : ℝ)
  let E := Ca * (v + 1)
  have hU : 0 ≤ U := by
    have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
    dsimp only [U]
    positivity
  have hE : 0 ≤ E := by dsimp [E, v]; positivity
  obtain ⟨ks, hks, hsizes⟩ := old_shortLen_scale_bounds hh₀ hh₀' hKnat
  obtain ⟨T, hT, hsmall⟩ := profileCost_scaleU_le_eventually μ hCβ hβ
    (fun t ht s hs => by
      simpa only [div_one] using (hβrat t ht).2.2 1 s le_rfl hs |>.2)
    (d := u / (4 * (2 * B + 1))) (by positivity)
  obtain ⟨kg, hkg⟩ := ends_eventually_pow_nat (p := 1) (by decide)
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop (max 16 g⁻¹))
  obtain ⟨kb, hkb⟩ := exists_nat_ge (max (4 * T) (max (1 + Hc * Dq) (Cw / (η / 3))))
  refine ⟨max ks (max ki (max ke (max kg kb))), ?_⟩
  intro k hk t ht r hr α hα i₀ ℓ hℓ hd y₀
  have hkS : ks ≤ k := (le_max_left ..).trans hk
  have hkI : ki ≤ k := (le_max_left ..).trans ((le_max_right ..).trans hk)
  have hkE : ke ≤ k := by omega
  have hkG : kg ≤ k := by omega
  have hkB : kb ≤ k := by omega
  have hkB' := hkb.trans (show (kb : ℝ) ≤ k by exact_mod_cast hkB)
  have hk₂ : 2 ≤ k := hks.trans hkS
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have ht' : |t| ≤ (5 / 4 : ℝ) := ht.trans (by norm_num)
  let L : ℕ := k ^ 19
  let n : ℝ := (k : ℝ) ^ (20 : ℕ)
  let s := shortLen L ℓ K
  let W := scaleW μ r t
  let w := scaleW μ s t
  let Q := scaleR μ s t
  let Qm := fun m : ℕ => scaleR μ (m * (s : ℝ)) t
  let H := (D + 1) * W + (B + 1) * w
  let N := ⌈2 * Hc / g ^ 2 * (K : ℝ)⌉₊ + 1
  let PK := Real.log (K : ℝ) ^ A
  obtain ⟨hsK, hsg, hsr, hrs, hrn⟩ := hsizes k hkS r hr α hα ℓ hℓ hd
  have hL₂ : 2 ≤ L := hk₂.trans (Nat.le_self_pow (by decide) k)
  have hkL : (k : ℝ) ≤ L := by exact_mod_cast (Nat.le_self_pow (n := 19) (by decide) k)
  have hL₁ : (1 : ℝ) ≤ L := hk₁.trans hkL
  have hgn : max 16 g⁻¹ ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by simpa only [pow_one] using hkg k hkG
  have hs₁₆ : 16 * L ≤ s := by
    exact_mod_cast (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hgn) (Nat.cast_nonneg L)
    |>.trans hsg)
  have hsL : (L : ℝ) ≤ s := by exact_mod_cast (show L ≤ s by omega)
  have hs₁ := hL₁.trans hsL
  have hsk := hkL.trans hsL
  have hs₀ := zero_lt_one.trans_le hs₁
  have hr₁ := hs₁.trans hsr
  have hn₁ : 1 ≤ n := one_le_pow₀ hk₁
  have hkn : (k : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (Nat.le_self_pow (n := 20) (by decide) k)
  have hQq := (hgrowth t ht' s s hs₁ le_rfl).2.2
  have hQ : 0 < Q := (mul_pos hg (Real.rpow_pos_of_pos hs₀ _)).trans_le hQq
  have hw : 1 ≤ w := by
    have hgk := (inv_le_iff_one_le_mul₀ hg).mp ((le_max_right _ _).trans hgn)
    have hpow := Real.rpow_le_rpow (zero_le_one.trans hk₁) hsk (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hgk' : 1 ≤ g * (k : ℝ) ^ (1 / 4 : ℝ) := by simpa only [mul_comm] using hgk
    have hq₁ : 1 ≤ Q := (hgk'.trans (mul_le_mul_of_nonneg_left hpow hg.le)).trans hQq
    exact one_le_pow₀ hq₁
  have hW : 0 < W := scaleW_pos μ (zero_lt_one.trans_le hr₁) t
  obtain ⟨hHH, hHn, hIs, hIn, hℓ₀, hIntLen⟩ :=
    old_channel_window_bounds μ t D B Dq n r α hD hB hDq.le hK₁ hs₀ hsr hn₁ hrn hα hℓ
      hsK.symm hrs hw (hgrowth t ht' s r hs₁ hsr).2.1 (hwidth t ht' r hr₁) (hwidth t ht' s hs₁)
  let q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} := ⟨(k, t), hk₂, ht'⟩
  let BadEnd : Set (Config 1) := (fun {S : Set (Config 1)} {a : ℝ≥0∞} (_ : P S ≤ a) => S) (hEnds q)
  let BadInt : Set (Config 1) := {ω | ENNReal.ofReal (Real.log K) < intervalZ μ t 0 L 0 ℓ ci u (1 /
  2) C ω}
  let BadCell := oldCellBadUnion μ t s H v c Ca K N
  have hpEnd : P BadEnd ≤ ENNReal.ofReal (η / 3) := by
    refine (hEnds q).trans (ENNReal.ofReal_le_ofReal ?_)
    change Cw * ((k ^ 20 : ℕ) : ℝ) ^ (-1 : ℝ) ≤ _
    rw [Nat.cast_pow, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_iff₀ (zero_lt_one.trans_le hn₁)).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hη₃).mp ((le_max_right _ _).trans ((le_max_right _ _).trans (hkB'.trans
      hkn))))
  have hpInt : P BadInt ≤ ENNReal.ofReal (η / 3) := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal hiTail)
    exact (htail k hkI t ht' 0 ℓ hℓ₀ (by
      simpa only [Int.cast_natCast, Int.cast_zero, sub_zero, Nat.cast_pow, n, L] using hIntLen)
      0).2.2 _ (Real.log_nonneg hK₁)
  have hNv : (N : ℝ) ≤ V * K := by
    have hce := Nat.ceil_lt_add_one (show 0 ≤ 2 * Hc / g ^ 2 * (K : ℝ) by positivity)
    dsimp only [N, V]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hce, hK₁]
  have hpCell : P BadCell ≤ ENNReal.ofReal (η / 3) := by
    have hv : 1 ≤ v := Real.one_le_rpow hz (by norm_num)
    have hp := oldCellBadUnion_measure_le P μ t s H v c Ca K N (ENNReal.ofReal (Ca * Real.exp (-(c *
    v))))
      (fun l a b hl final => by
        cases final
        · simpa only [oldCellBad, Bool.false_eq_true, ite_false] using (hamp t ht' l hl a b v hv).1
        · simpa only [oldCellBad, ite_true] using (hamp t ht' l hl a b v hv).2) hs₁
    apply old_channel_cell_tail hK₁ hNv (by positivity) hp
    convert hcTail using 1
    ring
  have hsT : T ≤ (s : ℝ) / 4 := by
    linarith only [(le_max_left _ _).trans hkB', hsk]
  have hsize : 1 + Hc * Dq ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hkB'.trans hkn))
  have hNlt : 2 * Hc / g ^ 2 * (K : ℝ) < N := by
    have hceil := Nat.le_ceil (2 * Hc / g ^ 2 * (K : ℝ))
    dsimp only [N]
    push_cast
    linarith only [hceil]
  have hcost : Ce * Real.log n ^ Be * scaleR μ L t ≤ Q := by
    simpa only [L, Nat.cast_pow] using old_layer_cost_le hg hk₁
      (by simpa only [Nat.cast_pow] using hsg) (hEndCost k hkE)
      (by simpa only [L, Nat.cast_pow] using (hgrowth t ht' L s hL₁ hsL).1)
  have hPass (ω : Config 1) (hcω : ω ∉ BadCell) (hiω : ω ∉ BadInt) (heω : ω ∉ BadEnd) :
      ChannelOldTests μ t L 0 ℓ 0 K D c PK w (D₁ * w) Q Qm W ω := by
    have he := heω
    simp only [BadEnd, Set.mem_compl_iff, not_not, Set.mem_ofPred_eq] at he
    have hends : LayerEndsAt μ t L (n ^ 4) (Ce * Real.log n ^ Be * scaleR μ L t)
        (Ce * Real.log n ^ Be * scaleW μ L t) ω := by
      have hcast : ((k ^ 19 : ℕ) : ℝ) = (k : ℝ) ^ 19 := Nat.cast_pow k 19
      simp only [LayerEndsAt, q, L, n, Nat.cast_pow] at he ⊢
      intro i v hx hy hlo hhi
      have h := he i v hx hy hlo hhi
      rw [hcast]
      exact h
    exact old_channel_good_at_origin μ t D D₁ c PK W H Ca v n Hc Dq C Cp p g u ci _ _ ω
      hL₂ hd hc hCa.le hD hD₁ hn₁ hg hC hCp.le (by linarith only [hp, hp']) hHc hW hK₁ hz ht
      hIn hHn hsize hU hE hPK hrange hw hQ hs₁₆ hs₀ hs₁ hIs hHH le_rfl hNlt (hT.trans hsT)
      (fun l hl => hsmall l (hsT.trans hl) t ht') (fun l hl y => ((hprofile t ht' l hl).2 y).2)
      (hgrowth t ht') (intervalTests_of_intervalZ_le μ t 0 L (by omega) 0 ℓ hℓ₀ ci u (1 / 2)
        C hC.le ω (Real.log K) (le_of_not_gt hiω)) hends hcost hcω
  have hOrigin : P {ω | ¬ ChannelOldTests μ t L 0 ℓ 0 K D c PK w (D₁ * w) Q Qm W ω} ≤
      ENNReal.ofReal η := old_channel_failure_mass hη₃.le hpCell hpInt hpEnd
    (fun ω hC hI hE hbad => hbad (hPass ω hC hI hE))
  exact old_channel_shift_bound F P hP μ t L (by omega) i₀ ℓ y₀ K D c PK w (D₁ * w) Q Qm W hOrigin

/-- The probability of failure of the original-weight tests, conditional on the published
scale growth, all-walk, interval and layer-end results (pl:4469–4480). -/
theorem channelOldTests_fail_le_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_allwalk_reducedCost_lower_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
              a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m
              t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π <
                c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
          P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
              a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m
              t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π <
                c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v))))
    (h_intervalZ_tail_and_freq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
          (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
            → ∀ h : ℝ,
              Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
              (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
                  ω e = ω' e) →
                intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
                  intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
              ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε
              Cε ω} ≤
                ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
          ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
            ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
              ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
                P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^
                3 ∧
                  δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                    (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                      ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k
                      : ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                        c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
                  ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)))
    (h_layerEnds_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
          HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
            {ω | ∀ (i : ℤ) (v : Vertex 1), |(v.1 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
              |(v.2 0 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
              i * ((q.val.1 : ℤ) ^ 19) ≤ v.1 → v.1 ≤ (i + 1) * ((q.val.1 : ℤ) ^ 19) →
              (∃ π : (latticeGraph 1).Walk
                  (cutSite ((q.val.1 ^ 19)) i (round ((v.2 0 : ℝ) - q.val.2 * (v.1 - i * (q.val.1 ^
                  19))))) v,
                IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                  Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
                ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
                  Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
              (∃ π : (latticeGraph 1).Walk v
                  (cutSite ((q.val.1 ^ 19)) (i + 1)
                    (round ((v.2 0 : ℝ) + q.val.2 * ((i + 1) * (q.val.1 ^ 19) - v.1)))),
                IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                  Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
                ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
                  Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2)})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ c₁ A : ℝ, 0 < c₁ ∧ 1 ≤ A ∧ ∀ D D₁ η : ℝ, 2 ≤ D → 1 ≤ D₁ → 0 < η →
      ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ r ∈ markRadii h₀ k, ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) →
      ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) → K ∣ ℓ → ∀ y₀ : ℤ,
        P {ω | ¬ ChannelOldTests μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
          (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
          (scaleR μ (shortLen (k ^ 19) ℓ K) t)
          (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) ω} ≤
          ENNReal.ofReal η :=
  channelOldTests_fail_le_of_inputs_core h_scaleR_growth h_allwalk_reducedCost_lower_of_useful
    h_intervalZ_tail_and_freq h_layerEnds_holdsWOP F hU P hP μ hμ h₀ hh₀ hh₀'

end FPPCurvature
