/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.RetainedPieces
public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.AssembleRetained
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameConnectors
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameCutTimes
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.OriginalAnchors
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.TranslatedCuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutGeometry
import Mathlib.Tactic.Linarith

/-! Finish a pointwise restoration from the trimmed pieces and the original-sample tests. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Use the original-sample tests for the four replacements, then attach both witnesses. -/
theorem restore_finish_at_frame {L d m : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t r h εv : ℝ) (hr : 0 < r) (hh : 0 < h) (hh16 : h < 1 / 16) (he : 0 ≤ εv)
    (pr : LayerProblem) (J : Cls) (o o' : Site) (ω : RSample) (π : Cls → FullWalk L pr.m)
    {κ : OptionKind} (W : OptionWalk L d m o.1 κ) {σ s₁₆ : ℕ}
    (hσ : 0 < σ) (hσo : σ ≤ o.1) (hσr : h * r = (σ : ℝ) * L) (hr₁₆ : r = 16 * s₁₆ * L)
    (hleft : 8 * r ≤ (o'.1 : ℝ) * L) (hright : (o'.1 : ℝ) * L + 8 * r ≤ (pr.m : ℝ) * L)
    (hW : 1 ≤ scaleW μ r t) (hQ : 0 < scaleR μ r t)
    {A A' B B' C₂ K Cr M D Ehole : ℝ}
    (hA : 0 ≤ A) (hA' : 0 ≤ A') (hCr : 0 ≤ Cr) (hM : 0 ≤ M) (hK : K ≤ B)
    (hC₂B : C₂ + 1 ≤ B) (hmin : 16 ≤ B) (hBB' : B ≤ B') (hCrB : Cr ≤ B') (hAB : A + 1 ≤ B')
    (hAD : A' ≤ D) (hC₂D : C₂ ≤ D)
    (htangent : ∀ x, kernelPrice μ t x = tangentLine μ t (deriv (slopeCost μ) t) x)
    (field : Config 1) (Me V oldCore gain penalty errOuter err : ℝ) :
    let cuts := restoreColumns L r o σ
    let k : ℤ := (o'.1 : ℤ) - o.1
    let wShift : ℤ := (o'.2 - o.2) * d
    let U := scaledU (siteVertex L d o') r
    let Ye := scaledY μ t (siteVertex L d o) r
    let Y := scaledY μ t (siteVertex L d o') r
    let Q := scaleR μ r t
    let δ := h + εv + (L : ℝ) / r
    let rate := δ ^ (1 / 20 : ℝ)
    let InSq := fun x : Vertex 1 => |U x| ≤ B ∧ |Y x| ≤ B
    let InBigSq := fun x : Vertex 1 => |U x| ≤ B' ∧ |Y x| ≤ B'
    let trimBudget := 5 * (2 * A * rate * Q)
    let repairErr := 2 * Cr * rate * Q + 3 * ((A * (M + 1) ^ (1 / 20 : ℝ) + 1) *
      δ ^ (1 / 400 : ℝ) * Q)
    ∀ (pieces : RestoreRetainedPieces L cuts.leftTrim cuts.leftCorrection cuts.nearFace
      cuts.farFace cuts.rightAdjust cuts.rightCorrection cuts.rightTrim),
    cuts.leftTrim ≤ cuts.leftCorrection → cuts.leftCorrection ≤ cuts.nearFace → cuts.farFace ≤
      cuts.rightAdjust → cuts.rightAdjust ≤ cuts.rightCorrection → cuts.rightCorrection ≤
      cuts.rightTrim →
    (π J).y₀ ∈ pr.grp J →
    levelMin μ t L pr J (primaryField ω) ≠ ⊥ →
    levelMin μ t L pr J (primaryField ω) ≠ ⊤ →
    (∀ x ∈ (π J).walk.support, |U x| ≤ 8 → |Y x| ≤ D) →
    (∀ x ∈ (π .A).walk.support, |U x| ≤ 8 → |Y x| ≤ D) →
    (∀ x, x ∈ pieces.first.support ∨ x ∈ pieces.left.support ∨ x ∈ pieces.adjust.support ∨
      x ∈ pieces.right.support ∨ x ∈ pieces.last.support → |Ye x| ≤ C₂) →
    (∀ x, cuts.leftCorrection ≤ layerOf L x → layerOf L x < cuts.nearFace →
      (x ∈ walkEdgeSet W.pre ↔ x ∈ walkEdgeSet pieces.left)) →
    (∀ x, cuts.rightAdjust ≤ layerOf L x → layerOf L x < cuts.rightCorrection →
      (x ∈ walkEdgeSet W.post ↔ x ∈ walkEdgeSet pieces.right)) →
    walkCutHeight L cuts.nearFace W.pre = pieces.yn → walkCutHeight L cuts.farFace W.post =
      pieces.yp →
    δ ≤ 1 → M * rate ≤ 1 →
    |witY μ t L d pr o' r π J (scaledCut L r o' (-1 / 2))| ≤ K →
    |witY μ t L d pr o' r π .A (scaledCut L r o' (1 / 2))| ≤ K →
    |Ye (cutSite L cuts.leftTrim pieces.ya) - witY μ t L d pr o' r π J (scaledCut L r o' (-1 / 2))|
      ≤ M * rate →
    |Ye (cutSite L cuts.rightTrim pieces.yz) - witY μ t L d pr o' r π .A (scaledCut L r o' (1 /
      2))| ≤ M * rate →
    |Ye (cutSite L cuts.farFace pieces.yp) - Ye (cutSite L cuts.nearFace pieces.yn)| ≤ Ehole →
    0 ≤ Ehole → Ehole + 1 / (2 * scaleW μ r t) ≤ M * rate →
    2 * A' * rate + Ehole ≤ err / Q →
    ∀ trimErr : ℝ,
    kernelCost μ t field pieces.first + kernelCost μ t field pieces.left +
      kernelCost μ t field pieces.adjust + kernelCost μ t field pieces.right +
      kernelCost μ t field pieces.last ≤ oldCore + trimErr →
    trimErr ≤ trimBudget →
    kernelCost μ t (primaryField ω) (restoreShiftWalk k wShift pieces.first) = kernelCost μ t field
      pieces.first →
    kernelCost μ t (primaryField ω) (restoreShiftWalk k wShift pieces.left) = kernelCost μ t field
      pieces.left →
    kernelCost μ t (primaryField ω) (restoreShiftWalk k wShift pieces.adjust) = kernelCost μ t
      field pieces.adjust →
    kernelCost μ t (primaryField ω) (restoreShiftWalk k wShift pieces.right) = kernelCost μ t field
      pieces.right →
    kernelCost μ t (primaryField ω) (restoreShiftWalk k wShift pieces.last) = kernelCost μ t field
      pieces.last →
    Me + penalty - (gain + errOuter) + witX μ t L pr o' ω π J (scaledCut L r o' (-1 / 2)) +
      witZ μ t L pr o' ω π .A (scaledCut L r o' (1 / 2)) + oldCore ≤ V →
    errOuter + (trimBudget + repairErr) ≤ err →
    (∀ i l x w : ℤ, InSq (cutSite L i x) → InSq (cutSite L l w) →
      1 / B ≤ ((l - i : ℤ) : ℝ) * L / r →
      (∃ S : ℝ, cutReduced μ t L (primaryField ω) i l x w = (S : EReal) ∧ |S| ≤ A * Q) ∧
      (∀ x' w' : ℤ, InSq (cutSite L i x') → InSq (cutSite L l w') →
        ∀ v' : ℝ, v' ≤ 1 →
        |Y (cutSite L i x') - Y (cutSite L i x)| ≤ v' →
        |Y (cutSite L l w') - Y (cutSite L l w)| ≤ v' →
        ∀ S S' : ℝ, cutReduced μ t L (primaryField ω) i l x w = (S : EReal) →
          cutReduced μ t L (primaryField ω) i l x' w' = (S' : EReal) →
          |S' - S| ≤ A * (v' + L / r) ^ (1 / 20 : ℝ) * Q)) →
    (∀ w : ℤ, |lineOffset t 0 (cutSite L (cuts.farFace + k) w - cutSite L (cuts.nearFace + k)
      (pieces.yn + wShift))| ≤ 1 →
      |Y (cutSite L (cuts.farFace + k) w)| ≤ C₂ + 1 →
      ∃ q : (latticeGraph 1).Walk (cutSite L (cuts.nearFace + k) (pieces.yn + wShift)) (cutSite L
        (cuts.farFace + k) w), IsLayeredWalk L (cuts.nearFace + k) (cuts.farFace + k) q ∧
        reducedCost μ t (deriv (slopeCost μ) t) (primaryField ω) q ≤ Cr * (2 * h) ^ (1 / 20 : ℝ) *
          Q) →
    (∀ (i l : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y), IsLayeredWalk L i l q →
      InBigSq x → InBigSq y → reducedCost μ t (deriv (slopeCost μ) t) (primaryField ω) q ≤ B' * Q →
      (∀ x ∈ q.support, |Y x| ≤ A') ∧
      (∀ i j : ℕ, i ≤ q.length → j ≤ q.length →
        |U (q.getVert j) - U (q.getVert i)| ≤ 2 * h →
        |Y (q.getVert j) - Y (q.getVert i)| ≤ A' * (2 * h + (L : ℝ) / r) ^ (1 / 20 : ℝ))) →
    ∃ R : FullWalk L pr.m,
      (∀ x : Edge 1, InBands L r o x →
        (x ∈ walkEdgeSet W.pre ∨ x ∈ walkEdgeSet W.post ↔
          edgeShift (siteShift L d o o') x ∈ walkEdgeSet R.walk)) ∧
      (∀ x ∈ R.walk.support, |U x| ≤ 8 → |Y x| ≤ D) ∧
      walkCutHeight L ((o'.1 : ℤ) - ⌊h * r / L⌋₊) R.walk =
        W.cutHeight (o.1 - ⌊h * r / L⌋₊) + wShift ∧
      (∀ σ : ℤ, σ = 1 ∨ σ = -1 →
        |Y (cutPoint L o'.1 R.walk) -
          Ye (cutSite L ((o.1 : ℤ) + σ * ⌊h * r / L⌋₊)
            (W.cutHeight ((o.1 : ℤ) + σ * ⌊h * r / L⌋₊).toNat))| ≤ err / Q) ∧
      fullValue μ t L pr J (primaryField ω) R + (Me : EReal) + ((penalty - err : ℝ) : EReal) ≤
        levelMin μ t L pr J (primaryField ω) + (V : EReal) + (gain : EReal) := by
  intro cuts k wShift U Ye Y Q δ rate InSq InBigSq trimBudget repairErr
    pieces hab hbn hpu huv hvz hstart hbot htop hJ hA_support hstay hbandL hbandR hfaceL hfaceR
    hδ hj hYf hYz htrimL htrimR hhole hhole₀ hhfit hcenter trimErr htrim hallow
    hfC hlC haC hrC hzC hV herr hcut hcross hcompact
  let z := cuts.rightTrim
  let p := cuts.farFace
  let n := cuts.nearFace
  let a := cuts.leftTrim
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hσr' : h * r = ((σ : ℤ) : ℝ) * L := by simpa only [Int.cast_natCast] using hσr
  obtain ⟨ha, hb, hn, hp, hu, hv, hz⟩ :=
    restore_frame_cut_times (d := d) hL₀ o o' hr hr₁₆ hσr'
  have ha' : |U (cutSite L (a + k) 0)| ≤ 8 := (congrArg abs (ha 0)).trans_le (by norm_num)
  have hz' : |U (cutSite L (z + k) 0)| ≤ 8 := (congrArg abs (hz 0)).trans_le (by norm_num)
  obtain ⟨haIn, _, hya⟩ := restore_shifted_witness_cut (d := d) hL μ t r (-1 / 2)
    hr o o' pr π J hleft hright ha'
  obtain ⟨_, hzIn, hyz⟩ := restore_shifted_witness_cut (d := d) hL μ t r (1 / 2)
    hr o o' pr π .A hleft hright hz'
  have hleftHeight : scaledY μ t (siteVertex L d o') r
      (cutSite L (cuts.leftTrim + ((o'.1 : ℤ) - o.1))
        (walkCutHeight L (cuts.leftTrim + ((o'.1 : ℤ) - o.1)) (π J).walk)) =
      witY μ t L d pr o' r π J (scaledCut L r o' (-1 / 2)) := hya
  have hrightHeight : scaledY μ t (siteVertex L d o') r
      (cutSite L (cuts.rightTrim + ((o'.1 : ℤ) - o.1))
        (walkCutHeight L (cuts.rightTrim + ((o'.1 : ℤ) - o.1)) (π .A).walk)) =
      witY μ t L d pr o' r π .A (scaledCut L r o' (1 / 2)) := hyz
  have hshift (i y : ℤ) : Y (cutSite L (i + k) (y + wShift)) = Ye (cutSite L i y) :=
    (restore_cut_coords_shift (d := d) μ t r o o' i y).2
  have hY (i y : ℤ) (hy : |Ye (cutSite L i y)| ≤ C₂) :
      |Y (cutSite L (i + k) (y + wShift))| ≤ B := by
    rw [hshift]
    exact hy.trans (by linarith only [hC₂B])
  have hnY : |Y (cutSite L (n + k) (pieces.yn + wShift))| ≤ C₂ := by
    rw [hshift]
    exact hstay _ (Or.inr (Or.inl (Walk.end_mem_support pieces.left)))
  have hhole' : |Y (cutSite L (p + k) (pieces.yp + wShift)) -
      Y (cutSite L (n + k) (pieces.yn + wShift))| ≤ Ehole := by
    rwa [hshift, hshift]
  have hnp : n < p := by dsimp [n, p, cuts, restoreColumns]; omega
  obtain ⟨ys, first, crossing, adjust, last, hf, hc, hadj, hl, hnewD, hcent, hnewC⟩ :=
    restore_replace_at_frame_cuts hL μ t r h εv (siteVertex L d o') (primaryField ω)
      (c := (o'.1 : ℤ)) pieces hnp hr hh hh16 he hW hQ
      hA' hA hCr hM hC₂B hmin hBB' hCrB hAB htangent hδ hj hhfit ha hb hn hp hu hv hz
      hnY (hY _ _ (hstay _ (Or.inl (Walk.start_mem_support pieces.first))))
      (by rw [hleftHeight]; exact hYf.trans hK)
      (hY _ _ (hstay _ (Or.inl (Walk.end_mem_support pieces.first))))
      (hY _ _ (hstay _ (Or.inr (Or.inr (Or.inl (Walk.start_mem_support pieces.adjust))))))
      (hY _ _ (hstay _ (Or.inr (Or.inr (Or.inl (Walk.end_mem_support pieces.adjust))))))
      (hY _ _ (hstay _ (Or.inr (Or.inr (Or.inr (Or.inl (Walk.end_mem_support pieces.right)))))))
      (hY _ _ (hstay _ (Or.inr (Or.inr (Or.inr (Or.inr (Walk.end_mem_support pieces.last)))))))
      (by rw [hrightHeight]; exact hYz.trans hK)
      (by rw [hleftHeight, show scaledY μ t (siteVertex L d o') r
          (cutSite L (cuts.leftTrim + ((o'.1 : ℤ) - o.1)) (pieces.ya + wShift)) = Ye (cutSite L
            cuts.leftTrim pieces.ya) from hshift _ _,
          abs_sub_comm]; exact htrimL)
      (by rw [hrightHeight, show scaledY μ t (siteVertex L d o') r
          (cutSite L (cuts.rightTrim + ((o'.1 : ℤ) - o.1)) (pieces.yz + wShift)) = Ye (cutSite L
            cuts.rightTrim pieces.yz) from hshift _ _,
          abs_sub_comm]; exact htrimR)
      hhole' hcut hcross hcompact
  have hrepair : kernelCost μ t (primaryField ω) first + kernelCost μ t (primaryField ω) crossing +
      kernelCost μ t (primaryField ω) adjust + kernelCost μ t (primaryField ω) last ≤
        kernelCost μ t field pieces.first + kernelCost μ t field pieces.adjust +
          kernelCost μ t field pieces.last + repairErr := by
    rw [hfC, haC, hzC] at hnewC
    change _ ≤ _ + 2 * Cr * rate * Q + 3 * _ at hnewC
    simp only [repairErr, ← add_assoc]
    exact hnewC
  have hVa : Me + penalty - (gain + errOuter) + witX μ t L pr o' ω π J (a + k) +
      witZ μ t L pr o' ω π .A (z + k) + oldCore ≤ V := by
    rw [show a + k = scaledCut L r o' (-1 / 2) from restore_scaledCut_shift L r (-1 / 2) o o',
      show z + k = scaledCut L r o' (1 / 2) from restore_scaledCut_shift L r (1 / 2) o o']
    exact hV
  exact restore_assemble_retained_comparison hL μ t r h hr.le hh16 pr J o o' ω π W hσ hσo hσr
    haIn hab hbn hpu huv hvz hzIn hstart hbot htop pieces ys first crossing adjust last hf hc hadj
      hl
    hbandL hbandR hfaceL hfaceR D Me V oldCore gain penalty errOuter trimErr trimBudget repairErr
    err (2 * A' * rate) Ehole (err / Q) C₂ A' field hJ hA_support hnewD
    (fun x hx => hstay x (hx.elim (fun h => Or.inr (Or.inl h))
      (fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))))) hAD hC₂D hcent hhole hhole₀ hcenter
    htrim hallow hlC hrC hrepair hVa herr

end FPPCurvature
