/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameFields
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameCosts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.PastedComparison
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.RetainedPieces
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameTransfer
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameFinish
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameCutTimes
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.TranslatedCuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.ScalarBounds
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.RoundingAllowance
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.WitnessScalars
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Witness
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Pointwise restoration from the exterior comparison and both samples' deterministic tests. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

section

variable {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem}
  {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
  {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
  {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
  {z z' ζ : PairSample} {e f : Bool} {κ : OptionKind} {σ : ℕ}
  {Co βo K A A' Cr C₂ : ℝ}

local notation "L" => (k ^ 19 : ℕ)
local notation "d" => (respShift μ k t)
local notation "pe" => (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
local notation "pf" => (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
local notation "oe" => (pairSite o ō e)
local notation "ofSite" => (pairSite o ō f)
local notation "scaleCost" => (scaleR μ r t)
local notation "scaleHeight" => (scaleW μ r t)
local notation "B" => (max 20 (max (K + 2) (C₂ + 2)))
local notation "Bbig" => (B + 10 + 2 * K + 2 * A + Cr)
local notation "M" => (100 * (1 + K + A + A' + Cr))
local notation "delta" => (h + εv + (L : ℝ) / r)
local notation "rate" => (delta ^ (1 / 20 : ℝ))
local notation "err" => ((2 * Co + 100 * M ^ (4 : ℕ)) * delta ^ (min βo (1 / 400)) * scaleCost)
local notation "outerErr" => (Co * delta ^ βo * scaleCost)
local notation "joinErr" => (A * (2 * εv + L / r) ^ (1 / 20 : ℝ) * scaleCost)
local notation "region" => (scaledBox t r scaleHeight 1 D (siteVertex L d o))
local notation "shift" => (siteShift L d o ō)
local notation "changedField" => (restoreCompletedAssignment μ t r D h L d o ō z' ζ e f)
local notation "oldField" => (assignment region shift e f z)
local notation "pasted" => (restorePastedField t L d oe σ κ changedField oldField)
local notation "Ue" => (scaledU (siteVertex L d oe) r)
local notation "Ye" => (scaledY μ t (siteVertex L d oe) r)
local notation "Uf" => (scaledU (siteVertex L d ofSite) r)
local notation "Yf" => (scaledY μ t (siteVertex L d ofSite) r)
local notation "orig" => (primaryField (sampleOf f z))

/-- The frame at one fixed radius and pair of samples yields the restored walk. -/
theorem restore_key_at_frame
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (J : Cls) (W : OptionWalk L d (pe).m oe.1 κ)
    {l : Fin 2} {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hd : IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f
      (primaryField changedField) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃)
    (hcomp : optionValue μ t L d pe J (primaryField changedField) (auxField changedField) W ≤
      levelMin μ t L pe J (primaryField (sampleOf e z)) + (((-(∑ i, S i) + 1) * scaleCost : ℝ) :
        EReal))
    (hheightCore : (∀ m : ℕ, b₁ ≤ m → m ≤ W.pre.length → |Ye (W.pre.getVert m)| ≤ C₂) ∧
      (∀ v ∈ W.mid.support, |Ye v| ≤ C₂) ∧
      (∀ m : ℕ, m ≤ a₂ → |Ye (W.post.getVert m)| ≤ C₂))
    (hL : 1 ≤ L) (hr : 0 < (r : ℝ)) (hQ : 0 < scaleCost) (hW : 0 < scaleHeight)
    (hunit : 1 ≤ h * scaleHeight) (hshift : (d : ℝ) ≤ h * scaleHeight)
    {s s₁₆ : ℕ} (hs : 0 < s) (hrs : (r : ℝ) = 2 * s * L) (hr₁₆ : (r : ℝ) = 16 * s₁₆ * L)
    (hσ : 0 < σ) (hσr : h * r = (σ : ℝ) * L)
    (hh : 0 < h) (hh16 : h < 1 / 16) (he : 0 < εv)
    (hCo : 0 < Co) (hβo : 0 < βo) (hK : 1 ≤ K) (hA : 0 ≤ A) (hA' : 0 ≤ A') (hCr : 0 ≤ Cr)
    {η ηo : ℝ} (hη' : η ≤ 1 / 128) (hηpow : M * (3 * η) ^ (1 / 20 : ℝ) ≤ 1 / 2)
    (hηo : ηo = (1 / Co) ^ (1 / βo) / 3)
    (hhη : h ≤ η) (heη : εv ≤ η) (hho : h ≤ ηo) (heo : εv ≤ ηo)
    (hsmall : (L : ℝ) / r ≤ min h (min η ηo))
    (hD₂ : C₂ ≤ D₀) (hD₃ : A' ≤ D₀) (hD' : D₀ + 2 ≤ D) (hD₁ : D₁ ≤ D₀) (hξ : 0 < ξ)
    (htangent : ∀ x, kernelPrice μ t x = tangentLine μ t (deriv (slopeCost μ) t) x)
    (hSpanE : 8 * r ≤ (oe.1 : ℝ) * L)
    (hSpanF : 8 * r ≤ (ofSite.1 : ℝ) * L ∧ (ofSite.1 : ℝ) * L + 8 * r ≤ ((pf).m : ℝ) * L)
    (hslack : Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (L : ℝ) t ≤ scaleCost)
    (hoffset : Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (L : ℝ) t ≤ scaleHeight)
    (hwit : ∀ (g : Bool) (J : Cls) (u : ℝ), |u| ≤ 2 →
      let prg := pairProblem pr (refProblem μ t (h₀ / 100) k) g
      let og := pairSite o ō g
      let cut := scaledCut L r og u
      |witX μ t L prg og (sampleOf g z) (πw g) J cut| / scaleCost +
      |witZ μ t L prg og (sampleOf g z) (πw g) J cut| / scaleCost +
      |witY μ t L d prg og r (πw g) J cut| ≤ K) :
    let penalty := (if clsOf l = J then 0 else ξ / 2) * scaleCost
    let Me := levelMin μ t L pe J (primaryField (sampleOf e z))
    let c₀ := witC0 μ t L pe oe (sampleOf e z) (πw e)
    let sq := fun x : Vertex 1 => |Uf x| ≤ B ∧ |Yf x| ≤ B
    let sqBig := fun x : Vertex 1 => |Uf x| ≤ Bbig ∧ |Yf x| ≤ Bbig
    witX μ t L pe oe (sampleOf e z) (πw e) (clsOf l) (scaledCut L r oe (-2)) +
      penalty - outerErr ≤ optPrefix μ t L d pe J (primaryField changedField) W a₀ - (Me.toReal -
        c₀) →
    witZ μ t L pe oe (sampleOf e z) (πw e) .A (scaledCut L r oe 2) -
      outerErr ≤ optSuffix μ t L d pe (primaryField changedField) W b₃ - c₀ →
    (∀ (i j : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y), IsLayeredWalk L i j q →
      (|Ue x| ≤ B ∧ |Ye x| ≤ B) → (|Ue y| ≤ B ∧ |Ye y| ≤ B) →
      -(A * scaleCost) ≤ reducedCost μ t (deriv (slopeCost μ) t) pasted q ∧
      (∀ w : ℝ, w ≤ 1 → |Ue y - Ue x| ≤ w →
      -(A * (w + (L : ℝ) / r) ^ (1 / 20 : ℝ) * scaleCost) ≤ reducedCost μ t (deriv (slopeCost μ) t)
        pasted q)) →
    (∀ (i j : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y), IsLayeredWalk L i j q →
      (|Ue x| ≤ Bbig ∧ |Ye x| ≤ Bbig) → (|Ue y| ≤ Bbig ∧ |Ye y| ≤ Bbig) →
      reducedCost μ t (deriv (slopeCost μ) t) pasted q ≤ Bbig * scaleCost →
      ∀ i j : ℕ, i ≤ q.length → j ≤ q.length →
        |Ue (q.getVert j) - Ue (q.getVert i)| ≤ 2 * h + εv →
        |Ye (q.getVert j) - Ye (q.getVert i)| ≤ A' * (2 * h + εv + (L : ℝ) / r) ^ (1 / 20 : ℝ)) →
    (∀ i l x w : ℤ, sq (cutSite L i x) → sq (cutSite L l w) →
      1 / B ≤ ((l - i : ℤ) : ℝ) * L / r →
      (∃ S : ℝ, cutReduced μ t L orig i l x w = (S : EReal) ∧ |S| ≤ A * scaleCost) ∧
      (∀ x' w' : ℤ, sq (cutSite L i x') → sq (cutSite L l w') →
        ∀ v' : ℝ, v' ≤ 1 →
        |Yf (cutSite L i x') - Yf (cutSite L i x)| ≤ v' →
        |Yf (cutSite L l w') - Yf (cutSite L l w)| ≤ v' →
        ∀ S S' : ℝ, cutReduced μ t L orig i l x w = (S : EReal) →
          cutReduced μ t L orig i l x' w' = (S' : EReal) →
          |S' - S| ≤ A * (v' + L / r) ^ (1 / 20 : ℝ) * scaleCost)) →
    (∀ y w : ℤ, |lineOffset t 0 (cutSite L ((ofSite.1 : ℤ) + σ) w - cutSite L ((ofSite.1 : ℤ) - σ)
      y)| ≤ 1 →
      |Yf (cutSite L ((ofSite.1 : ℤ) - σ) y)| ≤ C₂ →
      |Yf (cutSite L ((ofSite.1 : ℤ) + σ) w)| ≤ C₂ + 1 →
      ∃ q : (latticeGraph 1).Walk (cutSite L ((ofSite.1 : ℤ) - σ) y) (cutSite L ((ofSite.1 : ℤ) +
        σ) w), IsLayeredWalk L ((ofSite.1 : ℤ) - σ) ((ofSite.1 : ℤ) + σ) q ∧
        reducedCost μ t (deriv (slopeCost μ) t) orig q ≤ Cr * (2 * h) ^ (1 / 20 : ℝ) * scaleCost) →
    (∀ (i l : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y), IsLayeredWalk L i l q →
      sqBig x → sqBig y → reducedCost μ t (deriv (slopeCost μ) t) orig q ≤ Bbig * scaleCost →
      (∀ x ∈ q.support, |Yf x| ≤ A') ∧
      (∀ i j : ℕ, i ≤ q.length → j ≤ q.length →
        |Uf (q.getVert j) - Uf (q.getVert i)| ≤ 2 * h →
        |Yf (q.getVert j) - Yf (q.getVert i)| ≤ A' * (2 * h + (L : ℝ) / r) ^ (1 / 20 : ℝ))) →
        ∃ R : FullWalk (k ^ 19) (pf).m,
          (∀ y : Edge 1, InBands (k ^ 19) r oe y →
            (y ∈ walkEdgeSet W.pre ∨ y ∈ walkEdgeSet W.post ↔
              edgeShift (siteShift (k ^ 19) (respShift μ k t) oe ofSite) y ∈ walkEdgeSet R.walk)) ∧
          (∀ v ∈ R.walk.support, |scaledU (siteVertex (k ^ 19) (respShift μ k t) ofSite) r v| ≤ 8 →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) ofSite) r v| ≤ D₀) ∧
          walkCutHeight (k ^ 19) ((ofSite.1 : ℤ) - ⌊h * r / (k ^ 19 : ℕ)⌋₊) R.walk =
            W.cutHeight (oe.1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊) + (ofSite.2 - oe.2) * respShift μ k t ∧
          (∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) ofSite) r
                (cutPoint (k ^ 19) ofSite.1 R.walk) -
              scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r
                (cutSite (k ^ 19) ((oe.1 : ℤ) + σ * ⌊h * r / (k ^ 19 : ℕ)⌋₊)
                  (W.cutHeight ((oe.1 : ℤ) + σ * ⌊h * r / (k ^ 19 : ℕ)⌋₊).toNat))| ≤
              err / scaleR μ r t) ∧
          fullValue μ t (k ^ 19) pf (clsOf l) (primaryField (sampleOf f z)) R +
              levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) +
              (((if clsOf l = J then 0 else ξ / 2) * scaleR μ r t - err : ℝ) : EReal) ≤
            levelMin μ t (k ^ 19) pf (clsOf l) (primaryField (sampleOf f z)) +
              optionValue μ t (k ^ 19) (respShift μ k t) pe J (primaryField changedField) (auxField
                changedField) W +
              (((∑ i, S i) * scaleR μ r t : ℝ) : EReal) := by
  intro penalty Me c₀ sq sqBig hpre hpost hshort hmotion hcut hcross hcompact
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hσr' : h * r = ((σ : ℤ) : ℝ) * L := by simpa only [Int.cast_natCast] using hσr
  have hηq := le_min_iff.mp (le_min_iff.mp hsmall).2
  obtain ⟨hδ, hgap, heε, heK, hEo, hE, hj, herr, hcenter⟩ :=
    restore_scalar_error_bounds (K := K) (A := A) (A' := A') (Cr := Cr)
      hCo hβo hK hA hA' hCr rfl (hη'.trans (by norm_num)) hηpow hηo hh he
      (div_nonneg hL₀.le hr.le) hQ hhη heη hηq.1 hho heo hηq.2
  have hB : 2 ≤ (B : ℝ) := (by norm_num : (2 : ℝ) ≤ 20).trans (le_max_left ..)
  have hB_K : K + 1 ≤ B := (by linarith : K + 1 ≤ K + 2).trans
    ((le_max_left ..).trans (le_max_right ..))
  have hC₂B : C₂ + 2 ≤ B := (le_max_right ..).trans (le_max_right ..)
  have hBB : B ≤ Bbig := by linarith only [hK, hA, hCr]
  have hIn := restore_witness_scalar_estimates hQ (hwit f (clsOf l) (-1 / 2) (by norm_num))
  have hOut := restore_witness_scalar_estimates hQ (hwit f .A (1 / 2) (by norm_num))
  have hYe := (restore_witness_scalar_estimates hQ (hwit e (clsOf l) (-2) (by norm_num))).1
  have hZe := (restore_witness_scalar_estimates hQ (hwit e .A 2 (by norm_num))).1
  obtain ⟨hjoin, hcostPre, hcostMid, hcostPost⟩ :=
    restore_frame_pasted_costs hF hL (by linarith only [hh16]) hσr' s hs hrs κ W l a₀ b₀ a₁ b₁ a₂
      b₂ a₃ b₃
      htangent K B A hK hB_K hB he.le heε heK hd hYe hIn.1 hOut.1 hZe
      (fun a b x y p hp hx hy hU => (hshort a b x y p hp hx hy).2 (2 * εv) heε hU)
  have hMe₀ := ((hF.1.1 e).2.1 J).2.1
  have hMe₁ := ((hF.1.1 e).2.1 J).2.2
  obtain ⟨hVe, hcore, hprice⟩ := restore_pasted_core_comparison
    (primaryField changedField) (auxField changedField) pasted J W hd htangent hQ penalty outerErr
    (2 * joinErr) K hMe₀ hMe₁ hcomp hpre hpost hjoin hIn.2.1 hOut.2.2
    hcostPre hcostMid hcostPost (by dsimp [penalty]; split <;> positivity)
    hEo (by linarith only [heε]) hE
  have hbox (i : Fin 4) : edgesWithin L (box i) ⊆
      layerBand L (rowCut L r oe i) (rowCut L r oe i + rowLayers L r i) :=
    fun x hx => (hF.2.2.2.2.2.2.1 i x hx).1
  obtain ⟨hab, hbn, hni, hip, hpu, huv, hvz, pieces, hno, hstay, hbandL, hbandR, hfaceL, hfaceR,
    htrimL, htrimR, hhole, htrim⟩ := restore_extract_retained_pieces hL hr hh16 hs hrs hr₁₆
      (by exact_mod_cast hσ) hσr' μ t S Hs εv box _ _ _ _ _ _ _ _
      (primaryField changedField) W l hbox hd K hK hYe hIn.1 hOut.1 hZe pasted htangent
      hA hA' hQ.le hW hB (by linarith only [hC₂B]) hBB (by linarith only [hB, hCr])
      hh.le he.le hgap ((le_min_iff.mp hsmall).1) hheightCore.1 hheightCore.2.1 hheightCore.2.2
      hcore hshort hmotion
  obtain ⟨ha, hb, hn, hp, hu, hv, hz⟩ := restore_frame_cut_times («d» := d) hL₀ oe oe hr hr₁₆ hσr'
  simp only [sub_self, add_zero] at ha hb hn hp hu hv hz
  obtain ⟨hfC, hlC, haC, hrC, hzC⟩ := restore_transfer_retained_pieces hF hL hW hr
    (by linarith only [hh16]) hσr' κ pieces hno hbn hni hip hpu huv hh.le hh16 ha hb hn hp hu hv hz
    (fun x hx => (hstay x hx).trans (by linarith only [hD₂, hD']))
  have hσo : σ ≤ oe.1 := by
    have hhσ : (σ : ℝ) ≤ oe.1 := (mul_le_mul_iff_left₀ hL₀).mp (by
      rw [← hσr]
      exact (mul_le_of_le_one_left hr.le (by linarith only [hh16])).trans
        ((by linarith only [hr] : (r : ℝ) ≤ 8 * r).trans hSpanE))
    exact_mod_cast hhσ
  have hof : ofSite.1 ≤ (pf).m := by
    have hf := hSpanF.2
    have hf' : (ofSite.1 : ℝ) ≤ (pf).m := (mul_le_mul_iff_left₀ hL₀).mp (by linarith only [hf, hr])
    exact_mod_cast hf'
  have hsf (J : Cls) := ((hF.1.1 f).2.1 J).2
  have hwf (J : Cls) := restore_witness_center hL μ t r D₁ pf ofSite (sampleOf f z) (πw f) hof
    hW hslack hoffset (hF.2.1 f) (hF.1.1 f).2.2.2.2.2.1 J (hsf J).2
  have hhδ : h ≤ (delta : ℝ) := by linarith only [he, div_nonneg hL₀.le hr.le]
  have heδ : εv ≤ (delta : ℝ) := by linarith only [hh, div_nonneg hL₀.le hr.le]
  have hδ₀ : 0 ≤ (delta : ℝ) := by positivity
  have hM : 0 ≤ (M : ℝ) := by positivity
  have hanchorRate := restore_anchor_sum_rate hδ₀ hδ heδ (zero_le_one.trans hK) hA'
    (show 2 * A' + (1 + 4 * K) ≤ M by linarith only [hK, hA, hA', hCr])
  have hcoef : 6 * A' + 3 ≤ M := by linarith only [hK, hA, hA', hCr]
  obtain ⟨hholeRate, hhfit⟩ := restore_hole_rounding_allowance hδ₀ hδ hhδ hW hunit hshift hA' hcoef
  have hpow : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hcenter' : 2 * A' * rate + (6 * A' + 2) * rate ≤ err / scaleCost := by
    rw [mul_div_cancel_right₀ _ hQ.ne']
    exact hcenter
  have hnY : |Yf (cutSite L ((ofSite.1 : ℤ) - σ) (pieces.yn + (ofSite.2 - oe.2) * d))| ≤ C₂ := by
    have heq : ((ofSite.1 : ℤ) - σ) = ((oe.1 : ℤ) - σ) + ((ofSite.1 : ℤ) - oe.1) := by omega
    rw [heq, (restore_cut_coords_shift («d» := d) μ t r oe ofSite _ _).2]
    exact hstay _ (Or.inr (Or.inl (Walk.end_mem_support pieces.left)))
  have hW₁ : 1 ≤ scaleHeight := hunit.trans (mul_le_of_le_one_left hW.le (by linarith only [hh16]))
  have htrimBudget : 5 * (A * ((2 : ℝ) ^ (1 / 20 : ℝ) * rate) * scaleCost) ≤
      5 * (2 * A * rate * scaleCost) := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hδ₀ (1 / 20 : ℝ))) (mul_nonneg hA hQ.le)
    linarith only [hh]
  obtain ⟨R, hband, hDR, heq, hclose, hvalue⟩ := restore_finish_at_frame hL μ t r h εv hr hh hh16
    he.le
    pf (clsOf l) oe ofSite (sampleOf f z) (πw f) W hσ hσo hσr hr₁₆ hSpanF.1 hSpanF.2 hW₁ hQ
    hA hA' hCr hM (by linarith only [hB_K]) (by linarith only [hC₂B])
    ((by norm_num : (16 : ℝ) ≤ 20).trans (le_max_left ..)) hBB (by linarith only [hB, hA, hK])
    (by linarith only [hB, hA, hK, hCr]) hD₃ hD₂ htangent pasted
    Me.toReal _ _ ((∑ i, S i) * scaleCost) penalty (2 * outerErr + 4 * εv * scaleCost + 2 *
      joinErr) err
    pieces hab hbn hpu huv hvz (hwf (clsOf l)).1 (hsf _).1 (hsf _).2
    (fun x hx hu => ((hwf (clsOf l)).2.1 x hx hu).trans hD₁)
    (fun x hx hu => ((hwf .A).2.1 x hx hu).trans hD₁)
    hstay hbandL hbandR hfaceL hfaceR hδ hj hIn.1 hOut.1 (htrimL.trans hanchorRate)
    (htrimR.trans hanchorRate) (hhole.trans hholeRate) (by positivity) hhfit hcenter' _ htrim
    htrimBudget hfC hlC haC hrC hzC hprice (by linarith only [herr]) hcut
    (fun w hdisp hY => by
      have hnear : (oe.1 : ℤ) - σ + ((ofSite.1 : ℤ) - oe.1) = (ofSite.1 : ℤ) - σ := by omega
      have hfar : (oe.1 : ℤ) + σ + ((ofSite.1 : ℤ) - oe.1) = (ofSite.1 : ℤ) + σ := by omega
      let crosses (i j : ℤ) := ∃ q : (latticeGraph 1).Walk
          (cutSite L i (pieces.yn + (ofSite.2 - oe.2) * d)) (cutSite L j w),
        IsLayeredWalk L i j q ∧ reducedCost μ t (deriv (slopeCost μ) t) orig q ≤
          Cr * (2 * h) ^ (1 / 20 : ℝ) * scaleCost
      change crosses ((oe.1 : ℤ) - σ + ((ofSite.1 : ℤ) - oe.1))
        ((oe.1 : ℤ) + σ + ((ofSite.1 : ℤ) - oe.1))
      rw [hnear, hfar]
      exact hcross _ w (by simpa only [restoreColumns, hnear, hfar] using hdisp) hnY
        (by simpa only [restoreColumns, hfar] using hY))
    hcompact
  refine ⟨R, hband, hDR, heq, hclose, ?_⟩
  have hMe : levelMin μ t L pe J (primaryField (sampleOf e z)) = (Me.toReal : EReal) :=
    (EReal.coe_toReal hMe₁ hMe₀).symm
  rw [hMe, hVe]
  exact hvalue

end

end FPPCurvature
