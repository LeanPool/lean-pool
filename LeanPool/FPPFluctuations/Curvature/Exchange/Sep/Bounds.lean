/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Estimates
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Scale
import Mathlib.Tactic.Linarith

/-! Bounds and ordering for approaching witness functions (pl:4706–4725). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem sep_half_cut_window {L : ℕ} (hL : 0 < L) (o : Site) {r B η : ℝ}
    (hr : 0 < r) (hB : 16 ≤ B) (hratio : (L : ℝ) / r ≤ η) (hη : η ≤ 1 / 128) :
    let s := scaledCut L r o (1 / 2)
    let τ (a : ℤ) := (((a - o.1 : ℤ) : ℝ) * (L : ℝ)) / r
    1 / B ≤ τ s ∧ |τ s| ≤ 8 ∧ (o.1 : ℤ) ≤ s := by
  intro s τ
  obtain ⟨hlo, hhi⟩ := sep_scaledCut_bounds hL o hr (1 / 2)
  have hpos : 1 / B ≤ τ s := calc
    _ ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hB
    _ ≤ _ := by change 1 / 2 - (L : ℝ) / r < τ s at hlo; linarith only [hlo, hratio, hη]
  have hτ : 0 ≤ τ s := (one_div_pos.mpr (by linarith : 0 < B)).le.trans hpos
  have habs : |τ s| ≤ 8 := by
    rw [abs_of_nonneg hτ]
    exact (show τ s ≤ 1 / 2 from hhi).trans (by norm_num)
  have hsub := nonneg_of_mul_nonneg_left (by simpa only [zero_mul] using (le_div_iff₀ hr).mp hτ)
    (by exact_mod_cast hL : 0 < (L : ℝ))
  exact ⟨hpos, habs, sub_nonneg.mp (by exact_mod_cast hsub : 0 ≤ (s - o.1 : ℤ))⟩

private theorem sep_suffix_difference_bound {L d : ℕ} {pr : LayerProblem}
    (μ : PtNorm 1) (t : ℝ) (o : Site) (ω : RSample) (π : Cls → FullWalk L pr.m)
    (J : Cls) (c : ℤ) {r D : ℝ}
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (htimeC : |scaledU (siteVertex L d o) r (cutPoint L c (π J).walk)| ≤ 8)
    (htimeO : |scaledU (siteVertex L d o) r (cutPoint L o.1 (π J).walk)| ≤ 8)
    (hcost : ∀ i j : ℕ, i ≤ j → j ≤ (π J).walk.length →
      |scaledU (siteVertex L d o) r ((π J).walk.getVert i)| ≤ 8 →
      |scaledU (siteVertex L d o) r ((π J).walk.getVert j)| ≤ 8 →
      |segmentReduced μ t (primaryField ω) (π J).walk i j| ≤ D * scaleR μ r t) :
    |witZ μ t L pr o ω π J c - witZ μ t L pr o ω π J o.1| ≤ D * scaleR μ r t := by
  simp only [witZ, sub_sub_sub_cancel_right]
  rcases le_total c (o.1 : ℤ) with h | h
  · have hidx := sep_cutIndex_mono (L := L) (π J).walk h
    rw [sep_witSuffix_sub μ t (primaryField ω) (π J) hidx htangent]
    exact hcost _ _ hidx (sep_cutIndex_le_length _ _) htimeC htimeO
  · have hidx := sep_cutIndex_mono (L := L) (π J).walk h
    rw [abs_sub_comm, sep_witSuffix_sub μ t (primaryField ω) (π J) hidx htangent]
    exact hcost _ _ hidx (sep_cutIndex_le_length _ _) htimeO htimeC

private theorem sep_sum_of_witness_bounds {Y X Z Z₀ D Q : ℝ} (hQ : 0 < Q) (hD : 1 ≤ D)
    (hY : |Y| ≤ D) (hZ₀ : |Z₀| ≤ 3 * Q) (hZ : |Z - Z₀| ≤ D * Q) (hXZ : |X + Z| ≤ Q) :
    |Y| + |X| / Q + |Z| / Q ≤ 10 * D + 10 := by
  have hs := abs_add_le (Z - Z₀) Z₀
  rw [sub_add_cancel] at hs
  have hz : |Z| ≤ (D + 3) * Q := by linarith only [hs, hZ, hZ₀]
  have hh := abs_sub (X + Z) Z
  rw [add_sub_cancel_right] at hh
  have hx : |X| ≤ (D + 4) * Q := by linarith only [hh, hXZ, hz]
  linarith only [hY, (div_le_iff₀ hQ).2 hx, (div_le_iff₀ hQ).2 hz, hD]

private theorem sep_change_of_cut_cost {S S' Q C η ρ : ℝ} (hQ : 0 < Q) (hC : 0 < C)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ η) (hη : 0 ≤ η)
    (hsmall : C * (3 * η) ^ (1 / 20 : ℝ) ≤ 1)
    (hdiff : |S' - S| ≤ C * (2 * η + ρ) ^ (1 / 20 : ℝ) * Q) :
    S' - S ≤ Q := by
  have hE : C * (2 * η + ρ) ^ (1 / 20 : ℝ) ≤ 1 := calc
    _ ≤ C * (3 * η) ^ (1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith only [hρ]) (by norm_num)) hC.le
    _ ≤ _ := hsmall
  exact (le_abs_self _).trans (hdiff.trans (mul_le_of_le_one_left hQ.le hE))

/-- The witness estimates for one original sample. -/
theorem witness_bounds_of_useful_of_inputs
    (h_compact_and_short_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ),
        0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
      (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
          (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t) ∧
          (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
            ∀ v : ℝ, v ≤ 1 →
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i
                y)| ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j
                w)| ≤ v →
              ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
      -- (2) walks of scaled cost at most `B`: heights, subwalk costs, motion
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
        →
        InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ r t →
          (∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧
          (∀ i j : ℕ, i ≤ j → j ≤ π.length →
            |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧
          (∀ i j : ℕ, i ≤ π.length → j ≤ π.length → ∀ v : ℝ, v ≤ 1 →
            |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
              |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
                Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) ∧
      -- (l:short) lower bounds on walks between sites of the square
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
        →
        InSq x → InSq y →
          -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
          ∀ v : ℝ, v ≤ 1 → |scaledU o r y - scaledU o r x| ≤ v →
            -(Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
              reducedCost μ t (deriv (slopeCost μ) t) ω π))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_kernelPrice_eq_tangentLine : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
    kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ,
      |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
    ∀ pr : LayerProblem, respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ (D₀ ξ ξ' b : ℝ) (ω : RSample) (π : Cls → FullWalk (k ^ 19) pr.m),
      SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
      IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
        (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
        (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t) ω π →
      ∀ (J : Cls) (c : ℤ), |((c - o.1 : ℤ) : ℝ) * (k ^ 19 : ℕ)| ≤ 3 * r →
        |witY μ t (k ^ 19) (respShift μ k t) pr o r π J c| +
            |witX μ t (k ^ 19) pr o ω π J c| / scaleR μ r t +
            |witZ μ t (k ^ 19) pr o ω π J c| / scaleR μ r t ≤ C₁ := by
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  intro c₁ uStar hc₁ huStar hu
  obtain ⟨ε₀, hε₀, hε⟩ := h_compact_and_short_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar hu
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hεp hεlt Cε hCε
  obtain ⟨lam₀, hlam₀, hlam⟩ := hε ε hεp hεlt Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlamp hlamle h₀ hh₀ hh₀' Z hZ D₁ hD₁
  let B := max 16 D₁
  have hB : 16 ≤ B := le_max_left ..
  obtain ⟨CB, hCB, kC, hcompact⟩ := hlam lam hlamp hlamle B (by linarith)
  let C := CB * (1 + Z) ^ CB
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨η, hη, hηle, hsmall⟩ := sep_small_power hC one_pos
  refine ⟨10 * D₁ + 10, by linarith, ?_⟩
  intro Cpl Bpl hCpl _hBpl
  have herr := sep_mark_polylog μ h₀ Cpl Bpl η g hh₀ hh₀' hCpl hη hg
    (fun t ht l s hl hls => ⟨(hgrowth t ht l s hl hls).1, (hgrowth t ht l s hl hls).2.2⟩)
  have he := (eventually_ge_atTop kC).and
    ((sep_mark_window h₀ B η hh₀ hh₀' (by linarith) hη).and herr)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp he
  refine ⟨k₀, ?_⟩
  intro k hk t ht r hr pr _hm _hm' o ho D₀ ξ ξ' b ω π hInput hπ J c hc
  obtain ⟨hkc, ⟨hk₂, hmarks⟩, herr⟩ := hk₀ k hk
  let L := k ^ 19
  let d := respShift μ k t
  let Q := scaleR μ r t
  let w := primaryField ω
  let x := siteVertex L d o
  let s := scaledCut L r o (1 / 2)
  have hL : 0 < L := pow_pos (by omega : 0 < k) _
  have hL' : 1 ≤ L := hL
  have hLr' : ((L : ℕ) : ℝ) = (k : ℝ) ^ 19 := by simp [L]
  obtain ⟨hLr, hratio, hrN, hmargin⟩ := hmarks r hr
  rw [← hLr'] at hLr hratio
  obtain ⟨ha, hb⟩ := hmargin pr.m d o ho
  rw [← hLr'] at ha hb
  obtain ⟨hQ, hW, hεQ, hεW⟩ := herr t ht r hr
  have hrp : 0 < (r : ℝ) := (by exact_mod_cast hL : (0 : ℝ) < L).trans_le hLr
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v :=
    h_kernelPrice_eq_tangentLine F hU P hP μ hμ t ht'
  obtain ⟨hShell, hfinite, _, _, _, hCenter, _, _⟩ := hInput
  have hshell := sep_shellZ_le hL hrp μ t _ c₁ uStar ε Cε lam Z o ω hShell
  have hcut := (hcompact k hkc t ht' r (hLr' ▸ hLr) hrN o.1 (o.2 * d) w
    Z (by linarith) (by simpa only [Int.cast_natCast, ← hLr'] using hshell)).1
  let τ (a : ℤ) := (((a - o.1 : ℤ) : ℝ) * (L : ℝ)) / (r : ℝ)
  let y (K : Cls) (a : ℤ) := walkCutHeight L a (π K).walk
  have htime (a z : ℤ) : scaledU x r (cutSite L a z) = τ a := sep_scaledU_cutSite o r a z
  have hcenterTime : τ o.1 = 0 := by simp [τ]
  obtain ⟨hspos, hs8, hos⟩ := sep_half_cut_window hL o hrp hB hratio hηle
  have hc8 : |τ c| ≤ 8 := by
    change |(((c - o.1 : ℤ) : ℝ) * (L : ℝ)) / (r : ℝ)| ≤ _
    rw [abs_div, abs_of_pos hrp, div_le_iff₀ hrp]
    exact hc.trans (by linarith)
  have hin (a : ℤ) (h : |τ a| ≤ 8) := sep_cut_in_problem hL o hrp ha hb h
  have ho8 : |τ o.1| ≤ 8 := by rw [hcenterTime, abs_zero]; norm_num
  have hoin := hin o.1 ho8
  have hom : o.1 ≤ pr.m := by exact_mod_cast hoin.2
  have hsin := hin s hs8
  have hpoint (K : Cls) (a : ℤ) (h : |τ a| ≤ 8) :
      cutPoint L a (π K).walk = cutSite L a (y K a) :=
    sep_cutPoint_eq hL' (π K) (hin a h).1 (hin a h).2
  have hslack (K : Cls) :
      fullValue μ t L pr K w (π K) ≤ levelMin μ t L pr K w + ((η * Q : ℝ) : EReal) :=
    (hπ.1 K).1.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hεQ))
  have hstart (K : Cls) : (π K).y₀ ∈ pr.grp K :=
    sep_start_mem_of_slack μ t pr K w (π K) _ (hfinite K).2.2 (hslack K)
  have hreal (K : Cls) := sep_real_slack hL' μ t pr K w (π K) (hstart K)
    (hfinite K).2.1 (hfinite K).2.2
  have hnear (K : Cls) := (hreal K).2 _ |>.mp (hslack K)
  have hcentralHeight (K : Cls) : |scaledY μ t x r (cutPoint L o.1 (π K).walk)| ≤ η :=
    sep_center_height μ t o hW ((hπ.1 K).2.trans hεW)
  have hctr (K : Cls) := sep_center_visit hL' hrp μ t pr o ω D₁ hom K (π K) hCenter
    ((hslack K).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
      (mul_le_of_le_one_left hQ.le (hηle.trans (by norm_num))))))
    ((hcentralHeight K).trans (hηle.trans (by norm_num)))
  have htpoint (K : Cls) (a : ℤ) (h : |τ a| ≤ 8) :
      scaledU x r (cutPoint L a (π K).walk) = τ a := by rw [hpoint K a h, htime]
  have hh (K : Cls) (a : ℤ) (h : |τ a| ≤ 8) :
      |scaledY μ t x r (cutPoint L a (π K).walk)| ≤ D₁ :=
    (hctr K).1 _ (sep_cutIndex_le_length _ _) (by rwa [← cutPoint, htpoint K a h])
  have hbox (K : Cls) (a : ℤ) (h : |τ a| ≤ 8) :
      |scaledU x r (cutSite L a (y K a))| ≤ B ∧
        |scaledY μ t x r (cutSite L a (y K a))| ≤ B :=
    ⟨(htime a _ ▸ h).trans (by linarith), (hpoint K a h ▸ hh K a h).trans (le_max_right ..)⟩
  have hgap (K K' : Cls) :
      |scaledY μ t x r (cutSite L o.1 (y K o.1)) -
        scaledY μ t x r (cutSite L o.1 (y K' o.1))| ≤ 2 * η :=
    (abs_sub _ _).trans (by
      rw [← hpoint K _ ho8, ← hpoint K' _ ho8]
      linarith only [hcentralHeight K, hcentralHeight K'])
  have hex (K K' : Cls) :
      witSuffix μ t L pr w (π K) o.1 - witSuffix μ t L pr w (π K') o.1 ≤ 3 * Q := by
    have hspos' : 1 / B ≤ ((s : ℝ) - (o.1 : ℝ)) * (k : ℝ) ^ 19 / r := by
      simpa only [τ, Int.cast_sub, Int.cast_natCast, hLr'] using hspos
    have hbase := hcut o.1 s (y K' o.1) (y K' s) (hbox K' _ ho8) (hbox K' _ hs8) hspos'
    obtain ⟨S, hS, _⟩ := hbase.1
    obtain ⟨S', hS', _⟩ :=
      (hcut o.1 s (y K o.1) (y K' s) (hbox K _ ho8) (hbox K' _ hs8) hspos').1
    have hdiff := hbase.2 (y K o.1) (y K' s) (hbox K _ ho8) (hbox K' _ hs8)
      (2 * η) (by linarith only [hηle]) (hgap K K') (by rw [sub_self, abs_zero]; positivity)
      S S' hS hS'
    have hchange := sep_change_of_cut_cost hQ hC (by positivity) hratio hη.le hsmall
      (by simpa only [← hLr'] using hdiff)
    obtain ⟨V, hV, _, _, hv⟩ := sep_exchange_cut hL' μ t pr K w (π K) (π K')
      hoin.1 hos hsin.2 htangent hQ hS hS' hchange
    have hVmem : V.y₀ ∈ pr.grp K := hV ▸ hstart K
    have hVmin := (sep_real_slack hL' μ t pr K w V hVmem (hfinite K).2.1 (hfinite K).2.2).1
    have hn := hnear K
    have hηQ := mul_le_of_le_one_left hQ.le (hηle.trans (by norm_num))
    linarith only [hv, hVmin, hn, hηQ]
  have hZ0 : |witZ μ t L pr o ω π J o.1| ≤ 3 * Q := by
    unfold witZ witC0
    exact abs_le.mpr ⟨by linarith only [hex .A J], hex J .A⟩
  have hZc := sep_suffix_difference_bound μ t o ω π J c htangent
    (htpoint J c hc8 ▸ hc8) (htpoint J o.1 ho8 ▸ ho8) (hctr J).2
  refine sep_sum_of_witness_bounds hQ hD₁ (hh J c hc8) hZ0 hZc ?_
  rw [sep_wit_sum μ t pr o ω π J c, abs_of_nonneg (hreal J).1]
  exact (hnear J).trans (mul_le_of_le_one_left hQ.le (hηle.trans (by norm_num)))

end FPPCurvature
