/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.CoreSides
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.WitnessCore
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Replacement
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Windows
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Error
import Mathlib.Tactic.Linarith

/-! Compactness and endpoint adjustment of the original annular pieces. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem upper_small_scale_powers {m s p β : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1)
    (hs : 0 ≤ s) (hsm : s ≤ m) (hp : 0 ≤ p) (hβp : β ≤ p) (hβ : β ≤ 1) :
    s ^ p ≤ m ^ β ∧ s ≤ m ^ β := by
  constructor
  · exact (Real.rpow_le_rpow hs hsm hp).trans (Real.rpow_le_rpow_of_exponent_ge hm hm₁ hβp)
  · exact hsm.trans ((Real.rpow_one m).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hm hm₁ hβ))

/-- Apply the cut continuity, short lower bound, and confinement clauses in the original sample. -/
theorem upper_analytic_core
    (μ : PtNorm 1) (t r h εv η D₁ B₀ B₁ T₀ T₁ ρ : ℝ) (L d : ℕ) (hL : 1 ≤ L)
    (pr : LayerProblem) (o : Site) (ω : RSample) (π : Cls → FullWalk L pr.m)
    (lCut nCut pCut rCut : ℤ)
    (hL0 : 0 ≤ lCut) (hLn : lCut ≤ nCut) (hN0 : nCut ≤ (o.1 : ℤ))
    (h0P : (o.1 : ℤ) ≤ pCut) (hPR : pCut ≤ rCut) (hRend : rCut ≤ pr.m)
    (hh : 0 < h) (hh' : h < 1 / 16) (hhη : h ≤ η) (hη : 0 < η) (_hη' : η ≤ 1 / 128)
    (hεv : 0 < εv) (hD₁ : 1 ≤ D₁) (hB₀ : 2 ≤ B₀)
    (hT₀ : 0 < T₀) (hB0B1 : B₀ ≤ B₁) (hT1B : T₀ + 1 ≤ B₁)
    (hQ : 0 < scaleR μ r t) (hW : 0 < scaleW μ r t) (hRound : 1 / scaleW μ r t ≤ h)
    (huv : 0 ≤ (L : ℝ) / r) (hratη : (L : ℝ) / r ≤ η)
    (hmle : h + εv + (L : ℝ) / r ≤ 1)
    (hηPow : (D₁ + 4) * (3 * η) ^ (1 / 20 : ℝ) ≤ 1 / 8)
    (hρ : ρ ≤ h * scaleR μ r t)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (hstart : ∀ J, (π J).y₀ ∈ pr.grp J)
    (hbot : ∀ J, levelMin μ t L pr J (primaryField ω) ≠ ⊥)
    (htop : ∀ J, levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    (hslack : ∀ J, fullValue μ t L pr J (primaryField ω) (π J) ≤
      levelMin μ t L pr J (primaryField ω) + (ρ : EReal)) :
    let Q := scaleR μ r t
    let loc := siteVertex L d o
    let uF := fun c : ℤ => (((c - o.1 : ℤ) : ℝ) * L) / r
    let SqF := fun x : Vertex 1 => |scaledU loc r x| ≤ B₀ ∧ |scaledY μ t loc r x| ≤ B₀
    let Yf := witY μ t L d pr o r π
    let oldHeight := fun J i => walkCutHeight L i (π J).walk
    let ωf := primaryField ω
    ∀ (_hUN : uF nCut = -h) (_hUP : uF pCut = h)
      (_hspL : 1 / B₀ ≤ ((nCut - lCut : ℤ) : ℝ) * L / r)
      (_hspR : 1 / B₀ ≤ ((rCut - pCut : ℤ) : ℝ) * L / r)
      (_hsp0 : 1 / B₀ ≤ ((rCut - o.1 : ℤ) : ℝ) * L / r)
      (_hSqL : ∀ J, SqF (cutSite L lCut (oldHeight J lCut)))
      (_hSqR : ∀ J, SqF (cutSite L rCut (oldHeight J rCut)))
      (_hSqN : ∀ J, SqF (cutSite L nCut (oldHeight J nCut)))
      (_hSqP : ∀ J, SqF (cutSite L pCut (oldHeight J pCut)))
      (_hSq0 : ∀ J, SqF (cutSite L o.1 (oldHeight J o.1)))
      (_hcent : ∀ J, |Yf J o.1| ≤ h)
      (_hMotionN : ∀ J, |Yf J nCut - Yf J o.1| ≤ D₁ * (h + (L : ℝ) / r) ^ (1 / 20 : ℝ))
      (_hMotionP : ∀ J, |Yf J pCut - Yf J o.1| ≤ D₁ * (h + (L : ℝ) / r) ^ (1 / 20 : ℝ))
      (_hAbs : ∀ i j y w : ℤ, SqF (cutSite L i y) → SqF (cutSite L j w) →
        1 / B₀ ≤ ((j - i : ℤ) : ℝ) * L / r →
        (∃ S : ℝ, cutReduced μ t L ωf i j y w = (S : EReal) ∧ |S| ≤ T₀ * Q) ∧
        ∀ y' w' : ℤ, SqF (cutSite L i y') → SqF (cutSite L j w') →
          ∀ v : ℝ, v ≤ 1 →
            |scaledY μ t loc r (cutSite L i y') - scaledY μ t loc r (cutSite L i y)| ≤ v →
            |scaledY μ t loc r (cutSite L j w') - scaledY μ t loc r (cutSite L j w)| ≤ v →
            ∀ S S' : ℝ, cutReduced μ t L ωf i j y w = (S : EReal) →
              cutReduced μ t L ωf i j y' w' = (S' : EReal) →
              |S' - S| ≤ T₀ * (v + (L : ℝ) / r) ^ (1 / 20 : ℝ) * Q)
      (_hWalk : ∀ (a b : ℤ) (x y : Vertex 1) (p : (latticeGraph 1).Walk x y), IsLayeredWalk L a b p
        →
        |scaledU loc r x| ≤ B₁ ∧ |scaledY μ t loc r x| ≤ B₁ →
        |scaledU loc r y| ≤ B₁ ∧ |scaledY μ t loc r y| ≤ B₁ →
        reducedCost μ t (deriv (slopeCost μ) t) ωf p ≤ B₁ * Q →
        ∀ v ∈ p.support, |scaledY μ t loc r v| ≤ T₁)
      (_hShort : ∀ (a b : ℤ) (x y : Vertex 1) (p : (latticeGraph 1).Walk x y), IsLayeredWalk L a b
        p →
        SqF x → SqF y → ∀ v : ℝ, v ≤ 1 → |scaledU loc r y - scaledU loc r x| ≤ v →
          -(T₀ * (v + (L : ℝ) / r) ^ (1 / 20 : ℝ) * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) ωf
            p)
      (J : Cls) (zHeight : ℝ) (_hzHeight : |zHeight| ≤ 1 / 8),
      let yN := upperAnchorHeight μ t r L d o nCut zHeight
      let yP := upperAnchorHeight μ t r L d o pCut zHeight
      let m := h + εv + (L : ℝ) / r
      ∃ (l : (latticeGraph 1).Walk (cutSite L lCut (oldHeight J lCut)) (cutSite L nCut yN))
        (w : (latticeGraph 1).Walk (cutSite L pCut yP) (cutSite L rCut (oldHeight .A rCut))),
        IsLayeredWalk L lCut nCut l ∧ IsLayeredWalk L pCut rCut w ∧
        (∀ x ∈ l.support, |scaledY μ t loc r x| ≤ T₁) ∧
        (∀ x ∈ w.support, |scaledY μ t loc r x| ≤ T₁) ∧
        reducedCost μ t (deriv (slopeCost μ) t) ωf l + reducedCost μ t (deriv (slopeCost μ) t) ωf w
          ≤
          -witX μ t L pr o ω π J lCut - witZ μ t L pr o ω π .A rCut +
            ((5 + 2 * T₀ + 3 * T₀ * (2 : ℝ)^(1 / 20 : ℝ) * (D₁ + 4)^(1 / 20 : ℝ)) * m^(1 / 400 : ℝ)
              +
              2 * T₀ * (2 : ℝ)^(1 / 20 : ℝ) * |zHeight|^(1 / 400 : ℝ)) * Q := by
  dsimp only
  intro hUN hUP hspL hspR hsp0 hSqL hSqR hSqN hSqP hSq0 hcent hMotionN hMotionP hAbs hWalk hShort J
    zHeight hzHeight
  let Q := scaleR μ r t
  let W := scaleW μ r t
  let loc := siteVertex L d o
  let uF := fun c : ℤ => (((c - o.1 : ℤ) : ℝ) * L) / r
  change uF nCut = -h at hUN
  change uF pCut = h at hUP
  let SqF := fun x : Vertex 1 => |scaledU loc r x| ≤ B₀ ∧ |scaledY μ t loc r x| ≤ B₀
  let Yf := witY μ t L d pr o r π
  let oldHeight := fun J i => walkCutHeight L i (π J).walk
  let ωf := primaryField ω
  let zeroCut : ℤ := o.1
  let p : ℝ := 1 / 20
  let β : ℝ := 1 / 400
  let u := (L : ℝ) / r
  let m := h + εv + u
  let δ := h * Q
  have hhup : h ≤ 1 := by linarith only [hh']
  have hδ : 0 < δ := mul_pos hh hQ
  have hmh : h ≤ m := by dsimp [m]; linarith only [hεv, huv]
  have hmhU : h + u ≤ m := by dsimp [m]; linarith only [hεv]
  have hmpos := hh.trans_le hmh
  have hpowers (s : ℝ) (hs : 0 ≤ s) (hsm : s ≤ m) :=
    upper_small_scale_powers hmpos hmle hs hsm (by norm_num [p] : 0 ≤ p)
      (by norm_num [p, β] : β ≤ p) (by norm_num [β] : β ≤ 1)
  let hSmall := fun s hs hsm => (hpowers s hs hsm).1
  let hPow := fun s hs hsm => (hpowers s hs hsm).2
  have htimeZ (i : ℤ) (y : ℤ) : scaledU loc r (cutSite L i y) = uF i :=
    sep_scaledU_cutSite o r i y
  have hU0 : uF zeroCut = 0 := by simp [uF, zeroCut]
  have hOld (J : Cls) {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ pr.m) :
      scaledY μ t loc r (cutSite L i (oldHeight J i)) = Yf J i :=
    congrArg (scaledY μ t loc r) (sep_cutPoint_eq hL (π J) hi hi').symm
  let yN := upperAnchorHeight μ t r L d o nCut zHeight
  let yP := upperAnchorHeight μ t r L d o pCut zHeight
  have hround (i : ℤ) : |scaledY μ t loc r
      (cutSite L i (upperAnchorHeight μ t r L d o i zHeight)) - zHeight| ≤ h := by
    have hh := upper_anchor_rounding μ t r L d o i zHeight
    have he :
        lineOffset t 0 (cutSite L i (upperAnchorHeight μ t r L d o i zHeight) - loc) / W -
          zHeight =
        (lineOffset t 0 (cutSite L i (upperAnchorHeight μ t r L d o i zHeight) - loc) -
          zHeight * W) / W := by
      rw [sub_div, mul_div_cancel_right₀ _ hW.ne']
    rw [scaledY, he, abs_div, abs_of_pos hW]
    exact (div_le_div_of_nonneg_right hh hW.le).trans
      ((div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) hW.le).trans hRound)
  have hYSq (i : ℤ) (hi : |uF i| ≤ 1) :
      SqF (cutSite L i (upperAnchorHeight μ t r L d o i zHeight)) := by
    refine ⟨(by rw [htimeZ]; exact hi.trans (by linarith only [hB₀])), ?_⟩
    have ht := abs_add_le
      (scaledY μ t loc r (cutSite L i (upperAnchorHeight μ t r L d o i zHeight)) - zHeight)
      zHeight
    rw [sub_add_cancel] at ht
    exact ht.trans (by linarith only [hround i, hzHeight, hh', hB₀])
  have hSn : SqF (cutSite L nCut yN) :=
    hYSq _ (by rw [hUN, abs_neg, abs_of_pos hh]; linarith only [hh'])
  have hSp : SqF (cutSite L pCut yP) :=
    hYSq _ (by rw [hUP, abs_of_pos hh]; linarith only [hh'])
  let E₁ := T₀ * (|zHeight| + 2 * h + D₁ * (h + u)^p + u) ^ p * Q
  let v := |zHeight| + 2 * h + D₁ * (h + u)^p
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hpSmall : (h + u) ^ p ≤ (3 * η) ^ p :=
    Real.rpow_le_rpow (by positivity) (by dsimp [u]; linarith only [hhη, hratη, hη]) (by norm_num
      [p])
  have hMoveSmall : D₁ * (h + u) ^ p ≤ 1 / 8 := calc
    _ ≤ (D₁ + 4) * (3 * η) ^ p := by gcongr; norm_num
    _ ≤ _ := hηPow
  have hv₁ : v ≤ 1 := by dsimp [v, u] at *; linarith only [hzHeight, hh', hMoveSmall]
  have hNMove :
      |scaledY μ t loc r (cutSite L nCut yN) -
        scaledY μ t loc r (cutSite L nCut (oldHeight J nCut))| ≤ v := by
    rw [hOld J (hL0.trans hLn) ((hN0.trans (h0P.trans hPR)).trans hRend)]
    have hm' := hMotionN J
    have ht := abs_add_le (zHeight - Yf J nCut)
      (scaledY μ t loc r (cutSite L nCut yN) - zHeight)
    rw [show zHeight - Yf J nCut +
      (scaledY μ t loc r (cutSite L nCut yN) - zHeight) =
        scaledY μ t loc r (cutSite L nCut yN) - Yf J nCut by ring] at ht
    have ht' := abs_add_le (zHeight - Yf J zeroCut) (Yf J zeroCut - Yf J nCut)
    rw [sub_add_sub_cancel, abs_sub_comm (Yf J zeroCut)] at ht'
    have ht'' := abs_sub zHeight (Yf J zeroCut)
    dsimp only [v]
    linarith only [ht, ht', ht'', hm', hcent J, hround nCut]
  have hPMove :
      |scaledY μ t loc r (cutSite L pCut yP) -
        scaledY μ t loc r (cutSite L pCut (oldHeight .A pCut))| ≤ v := by
    rw [hOld .A (hL0.trans (hLn.trans (hN0.trans h0P))) (hPR.trans hRend)]
    have hm' := hMotionP .A
    have ht := abs_add_le (zHeight - Yf .A pCut)
      (scaledY μ t loc r (cutSite L pCut yP) - zHeight)
    rw [show zHeight - Yf .A pCut +
      (scaledY μ t loc r (cutSite L pCut yP) - zHeight) =
        scaledY μ t loc r (cutSite L pCut yP) - Yf .A pCut by ring] at ht
    have ht' := abs_add_le (zHeight - Yf .A zeroCut) (Yf .A zeroCut - Yf .A pCut)
    rw [sub_add_sub_cancel, abs_sub_comm (Yf .A zeroCut)] at ht'
    have ht'' := abs_sub zHeight (Yf .A zeroCut)
    dsimp only [v]
    linarith only [ht, ht', ht'', hm', hcent .A, hround pCut]
  obtain ⟨⟨SL, hSL, _⟩, hLC⟩ := hAbs lCut nCut _ _ (hSqL J) (hSqN J) hspL
  obtain ⟨⟨TL, hTL, hTLa⟩, _⟩ := hAbs lCut nCut _ _ (hSqL J) hSn hspL
  obtain ⟨⟨SR, hSR, _⟩, hRC⟩ := hAbs pCut rCut _ _ (hSqP .A) (hSqR .A) hspR
  obtain ⟨⟨TR, hTR, hTRa⟩, _⟩ := hAbs pCut rCut _ _ hSp (hSqR .A) hspR
  have hLdiff : |TL - SL| ≤ E₁ := by
    simpa only [E₁, v, u, p, Q] using
      hLC _ _ (hSqL J) hSn v hv₁ (by rw [sub_self, abs_zero]; exact hv0) hNMove SL TL hSL hTL
  have hRdiff : |TR - SR| ≤ E₁ := by
    simpa only [E₁, v, u, p, Q] using
      hRC _ _ hSp (hSqR .A) v hv₁ hPMove (by rw [sub_self, abs_zero]; exact hv0) SR TR hSR hTR
  obtain ⟨⟨S, hS, _⟩, hCenterCont⟩ :=
    hAbs zeroCut rCut _ _ (hSq0 J) (hSqR J) hsp0
  obtain ⟨⟨T, hT, _⟩, _⟩ :=
    hAbs zeroCut rCut _ _ (hSq0 .A) (hSqR J) hsp0
  let EC := T₀ * (2 * h + u)^p * Q
  have hcenterMove :
      |scaledY μ t loc r (cutSite L zeroCut (oldHeight .A zeroCut)) -
        scaledY μ t loc r (cutSite L zeroCut (oldHeight J zeroCut))| ≤ 2 * h := by
    rw [hOld .A (hL0.trans (hLn.trans hN0)) ((h0P.trans hPR).trans hRend),
      hOld J (hL0.trans (hLn.trans hN0)) ((h0P.trans hPR).trans hRend)]
    exact (abs_sub ..).trans (by linarith only [hcent .A, hcent J])
  have hdiff : T - S ≤ EC := by
    apply (le_abs_self _).trans
    simpa only [EC, u, p, Q] using (hCenterCont _ _ (hSq0 .A) (hSqR J) (2 * h)
      (by linarith only [hh']) hcenterMove (by rw [sub_self, abs_zero]; positivity) S T hS hT)
  have hZc := upper_witness_suffix_comparison hL μ t pr o ω π J
    (h0P.trans hPR) hRend htangent (hstart .A) (hbot .A) (htop .A)
    hδ (hslack .A) hS hT hdiff
  let Eshort := T₀ * (h + u)^p * Q
  obtain ⟨left, hleft, hleftCost⟩ := upper_cut_piece μ t L ωf (π J) hL
    (hL0.trans hLn) hN0 ((h0P.trans hPR).trans hRend) htangent
  obtain ⟨right, hright, hrightCost⟩ := upper_cut_piece μ t L ωf (π .A) hL
    (hL0.trans (hLn.trans hN0)) h0P (hPR.trans hRend) htangent
  have hLeftLow : -Eshort ≤ segmentReduced μ t ωf (π J).walk
      (cutIndex L nCut (π J).walk) (cutIndex L zeroCut (π J).walk) := by
    rw [← hleftCost]
    exact (hShort _ _ _ _ left hleft (hSqN J) (hSq0 J)) h hhup
      (by rw [htimeZ, htimeZ, hU0, hUN, zero_sub, neg_neg, abs_of_pos hh])
  have hRightLow : -Eshort ≤ segmentReduced μ t ωf (π .A).walk
      (cutIndex L zeroCut (π .A).walk) (cutIndex L pCut (π .A).walk) := by
    rw [← hrightCost]
    exact (hShort _ _ _ _ right hright (hSq0 .A) (hSqP .A)) h hhup
      (by rw [htimeZ, htimeZ, hUP, hU0, sub_zero, abs_of_pos hh])
  have hRhoSlack := (sep_real_slack hL μ t pr J ωf (π J)
    (hstart J) (hbot J) (htop J)).2 ρ |>.mp (hslack J)
  obtain ⟨l, w, hl, hw, hlUB, hwUB, hcost⟩ :=
    upper_original_core_sides hL μ t pr o ω π J
      hL0 hLn hN0 h0P hPR hRend htangent yN yP hδ hRhoSlack hZc hLeftLow hRightLow
      hSL hTL hSR hTR hLdiff hRdiff hTLa hTRa
  have hi (x : Vertex 1) (hx : SqF x) :
      |scaledU loc r x| ≤ B₁ ∧ |scaledY μ t loc r x| ≤ B₁ :=
    ⟨hx.1.trans hB0B1, hx.2.trans hB0B1⟩
  have hcostUB : T₀ * Q + δ ≤ B₁ * Q := by
    rw [show T₀ * Q + δ = (T₀ + h) * Q by dsimp [δ]; ring]
    exact mul_le_mul_of_nonneg_right ((add_le_add_right hhup _).trans hT1B) hQ.le
  refine ⟨l, w, hl, hw,
    hWalk _ _ _ _ l hl (hi _ (hSqL J)) (hi _ hSn) (hlUB.trans hcostUB),
    hWalk _ _ _ _ w hw (hi _ hSp) (hi _ (hSqR .A)) (hwUB.trans hcostUB), ?_⟩
  have hpowh := hSmall (h + u) (by positivity) hmhU
  have hEsh : Eshort ≤ T₀ * m^β * Q := by
    dsimp [Eshort]
    gcongr
  have hEC : EC ≤ T₀ * (2 : ℝ)^p * m^β * Q := by
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * h + u)
      (show 2 * h + u ≤ 2 * (h + u) by linarith only [huv]) (by norm_num [p] : 0 ≤ p)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ h + u)] at hp
    dsimp [EC]
    calc
      _ ≤ T₀ * ((2 : ℝ)^p * (h + u)^p) * Q := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  have hhu : h + u ≤ (h + u)^p := by
    conv_lhs => rw [← Real.rpow_one (h + u)]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (hmhU.trans hmle) (by norm_num [p])
  have hArg : 0 ≤ |zHeight| + 2 * h + D₁ * (h + u)^p + u := by positivity
  have hArg' : |zHeight| + 2 * h + D₁ * (h + u)^p + u ≤ |zHeight| + (D₁ + 4) * (h + u)^p := by
    have hp₀ : 0 ≤ (h + u)^p := Real.rpow_nonneg (by positivity) _
    nlinarith only [hhu, huv, hp₀]
  have hRate := upper_endpoint_rate (h := h + u) (b := |zHeight|)
    (K := D₁ + 4) (by positivity) (abs_nonneg _) (hzHeight.trans (by norm_num))
    (by positivity) hArg hArg'
  have hCompose : (h + u)^ (1 / 400 : ℝ) ≤ m^β :=
    Real.rpow_le_rpow (by positivity) hmhU (by norm_num)
  have hE₁ : E₁ ≤ T₀ * (2 : ℝ)^p * (|zHeight|^β + (D₁ + 4)^p * m^β) * Q := calc
    _ ≤ T₀ * ((2 : ℝ)^p * (|zHeight|^β + (D₁ + 4)^p * (h + u)^β)) * Q := by
      dsimp only [E₁, p, β]
      gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr
  have hρ' : ρ ≤ m^β * Q := hρ.trans (mul_le_mul_of_nonneg_right (hPow h hh.le hmh) hQ.le)
  have hδ' : δ ≤ m^β * Q := mul_le_mul_of_nonneg_right (hPow h hh.le hmh) hQ.le
  have hKlarge := Real.one_le_rpow (by linarith only [hD₁] : 1 ≤ D₁ + 4) (by norm_num [p] : 0 ≤ p)
  have hEC' : EC ≤ T₀ * (2 : ℝ)^p * (D₁ + 4)^p * m^β * Q := hEC.trans (by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hKlarge) (Real.rpow_nonneg hmpos.le _)) hQ.le)
  change _ ≤ -witX μ t L pr o ω π J lCut - witZ μ t L pr o ω π .A rCut +
    ((5 + 2 * T₀ + 3 * T₀ * (2 : ℝ)^p * (D₁ + 4)^p) * m^β + 2 * T₀ * (2 : ℝ)^p * |zHeight|^β) * Q
  change _ ≤ -witX μ t L pr o ω π J lCut - witZ μ t L pr o ω π .A rCut + (ρ + (ρ + EC + δ) + Eshort
    + Eshort + E₁ + E₁ + 2 * δ) at hcost
  linarith only [hcost, hρ', hδ', hEC', hEsh, hE₁]

end FPPCurvature
