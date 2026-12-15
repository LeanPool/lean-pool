/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.BoundedCrossing
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CorrectionAtCuts
import Mathlib.Tactic.Linarith

/-! The three cut corrections and short rounded crossing in the original sample. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Construct the new pieces using the original sample's joined upper, cut-continuity, and
compactness tests. The witness ends and rounded exit are the only adjusted endpoints. -/
theorem restore_build_original_connectors {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t r : ℝ) (O : Vertex 1) (ω : Config 1)
    {a b n c p u v z : ℤ} {ya ya' yb yn yp yu yv yz yz' : ℤ}
    (first : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L b yb))
    (adjust : (latticeGraph 1).Walk (cutSite L p yp) (cutSite L u yu))
    (last : (latticeGraph 1).Walk (cutSite L v yv) (cutSite L z yz))
    (hf : IsLayeredWalk L a b first) (ha : IsLayeredWalk L p u adjust) (hl : IsLayeredWalk L v z
    last)
    (hnp : n < p) (hr : 0 < r) (hW : 1 ≤ scaleW μ r t) (hQ : 0 < scaleR μ r t)
    {A Amin B Bmin C₂ Cr K s δ Ehole : ℝ}
    (hA : 0 ≤ A) (hAmin : 0 ≤ Amin) (hCr : 0 ≤ Cr) (hK : 0 ≤ K) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hLr : 0 ≤ (L : ℝ) / r) (hLδ : (L : ℝ) / r ≤ δ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hs₂ : s ≤ 2 * δ)
    (hsδ : s + (L : ℝ) / r ≤ 2 * δ)
    (hC₂B : C₂ + 1 ≤ Bmin) (hBmin : Bmin ≤ B) (hCrB : Cr ≤ B) (hAB : Amin + 1 ≤ B)
    (htangent : ∀ x, kernelPrice μ t x = tangentLine μ t (deriv (slopeCost μ) t) x) :
    let U := scaledU O r
    let Y := scaledY μ t O r
    let Q := scaleR μ r t
    let InSq := fun x : Vertex 1 => |U x| ≤ Bmin ∧ |Y x| ≤ Bmin
    let InBigSq := fun x : Vertex 1 => |U x| ≤ B ∧ |Y x| ≤ B
    let j := K * δ ^ (1 / 20 : ℝ)
    let E := (Amin * (K + 1) ^ (1 / 20 : ℝ) + 1) * δ ^ (1 / 400 : ℝ) * Q
    j ≤ 1 → Ehole + 1 / (2 * scaleW μ r t) ≤ j →
    |Y (cutSite L n yn)| ≤ C₂ → |U (cutSite L n yn)| ≤ Bmin →
    ((p - n : ℤ) : ℝ) * L / r ≤ s →
    InSq (cutSite L a ya) → InSq (cutSite L a ya') → InSq (cutSite L b yb) →
    InSq (cutSite L p yp) → InSq (cutSite L u yu) → InSq (cutSite L v yv) →
    InSq (cutSite L z yz) → InSq (cutSite L z yz') →
    1 / Bmin ≤ U (cutSite L b yb) - U (cutSite L a ya) →
    1 / Bmin ≤ U (cutSite L u yu) - U (cutSite L p yp) →
    1 / Bmin ≤ U (cutSite L z yz) - U (cutSite L v yv) →
    |Y (cutSite L a ya') - Y (cutSite L a ya)| ≤ j →
    |Y (cutSite L z yz') - Y (cutSite L z yz)| ≤ j →
    |Y (cutSite L p yp) - Y (cutSite L n yn)| ≤ Ehole →
    (∀ i l x w : ℤ, InSq (cutSite L i x) → InSq (cutSite L l w) →
      1 / Bmin ≤ ((l - i : ℤ) : ℝ) * L / r →
      (∃ S : ℝ, cutReduced μ t L ω i l x w = (S : EReal) ∧ |S| ≤ Amin * Q) ∧
      (∀ x' w' : ℤ, InSq (cutSite L i x') → InSq (cutSite L l w') →
        ∀ v' : ℝ, v' ≤ 1 →
        |Y (cutSite L i x') - Y (cutSite L i x)| ≤ v' →
        |Y (cutSite L l w') - Y (cutSite L l w)| ≤ v' →
        ∀ S S' : ℝ, cutReduced μ t L ω i l x w = (S : EReal) →
          cutReduced μ t L ω i l x' w' = (S' : EReal) →
          |S' - S| ≤ Amin * (v' + L / r) ^ (1 / 20 : ℝ) * Q)) →
    (∀ w : ℤ, |lineOffset t 0 (cutSite L p w - cutSite L n yn)| ≤ 1 →
      |Y (cutSite L p w)| ≤ C₂ + 1 →
      ∃ q : (latticeGraph 1).Walk (cutSite L n yn) (cutSite L p w), IsLayeredWalk L n p q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ Cr * s ^ (1 / 20 : ℝ) * Q) →
    (∀ (i l : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y), IsLayeredWalk L i l q →
      InBigSq x → InBigSq y → reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ B * Q →
      (∀ x ∈ q.support, |Y x| ≤ A) ∧
      (∀ i j : ℕ, i ≤ q.length → j ≤ q.length →
        |U (q.getVert j) - U (q.getVert i)| ≤ s →
        |Y (q.getVert j) - Y (q.getVert i)| ≤ A * (s + (L : ℝ) / r) ^ (1 / 20 : ℝ))) →
    ∃ (ys : ℤ)
      (first' : (latticeGraph 1).Walk (cutSite L a ya') (cutSite L b yb))
      (crossing : (latticeGraph 1).Walk (cutSite L n yn) (cutSite L p ys))
      (adjust' : (latticeGraph 1).Walk (cutSite L p ys) (cutSite L u yu))
      (last' : (latticeGraph 1).Walk (cutSite L v yv) (cutSite L z yz')),
      IsLayeredWalk L a b first' ∧ IsLayeredWalk L n p crossing ∧
      IsLayeredWalk L p u adjust' ∧ IsLayeredWalk L v z last' ∧
      (∀ x, x ∈ first'.support ∨ x ∈ crossing.support ∨ x ∈ adjust'.support ∨ x ∈ last'.support →
        |Y x| ≤ A) ∧
      |Y (cutPoint L c crossing) - Y (cutSite L n yn)| ≤ 2 * A * δ ^ (1 / 20 : ℝ) ∧
      kernelCost μ t ω first' + kernelCost μ t ω crossing + kernelCost μ t ω adjust' +
        kernelCost μ t ω last' ≤ kernelCost μ t ω first + kernelCost μ t ω adjust +
        kernelCost μ t ω last + 2 * Cr * δ ^ (1 / 20 : ℝ) * Q + 3 * E := by
  intro U Y Q InSq InBigSq j E hj hEhole hn hUn hnp' hya hya' hyb hyp hyu hyv hyz hyz' htf hta htl
    hef hel hhole hcut hcross hcompact
  have hj₀ : 0 ≤ j := mul_nonneg hK (Real.rpow_nonneg hδ.le _)
  have hz (x : ℝ) : |x - x| ≤ j := by rw [sub_self, abs_zero]; exact hj₀
  have hb (x : Vertex 1) (hx : InSq x) : InBigSq x := ⟨hx.1.trans hBmin, hx.2.trans hBmin⟩
  obtain ⟨ys, crossing, hc, hcc, hround, hcrossheight, hcent⟩ :=
    restore_crossing_with_compactness hL μ t r O ω (c := c) hnp hr hW hQ.le
      hA hCr hδ.le hs hs₁ hs₂ hLr hsδ (hC₂B.trans hBmin) hCrB htangent
      hn (hUn.trans hBmin) (hyp.1.trans hBmin) hnp' hcross (fun y q hq h₀ h₁ hc => hcompact n p _ _
      q hq h₀ h₁ hc)
  have hys : InSq (cutSite L p ys) := by
    refine ⟨hyp.1, ?_⟩
    have hh := abs_sub_le (Y (cutSite L p ys)) (Y (cutSite L n yn)) 0
    simp only [sub_zero] at hh
    have hb : 1 / (2 * scaleW μ r t) ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith only [hW])
    linarith only [hh, hround, hn, hb, hC₂B]
  have hadj : |Y (cutSite L p ys) - Y (cutSite L p yp)| ≤ j := by
    rw [abs_sub_comm] at hhole
    exact (abs_sub_le _ (Y (cutSite L n yn)) _).trans ((add_le_add hround hhole).trans
      (by simpa only [add_comm] using hEhole))
  obtain ⟨first', hf', hcf, hbf⟩ := restore_connector_correction μ t r O ω first hf hQ
    hAmin hK hδ hδ₁ hLr hLδ hj₀ hj le_rfl htangent htf hya hyb hya' hyb hef (hz _) hcut
  obtain ⟨adjust', ha', hca, hba⟩ := restore_connector_correction μ t r O ω adjust ha hQ
    hAmin hK hδ hδ₁ hLr hLδ hj₀ hj le_rfl htangent hta hyp hyu hys hyu hadj (hz _) hcut
  obtain ⟨last', hl', hcl, hbl⟩ := restore_connector_correction μ t r O ω last hl hQ
    hAmin hK hδ hδ₁ hLr hLδ hj₀ hj le_rfl htangent htl hyv hyz hyv hyz' (hz _) hel hcut
  have hAB' := mul_le_mul_of_nonneg_right hAB hQ.le
  refine ⟨ys, first', crossing, adjust', last', hf', hc, ha', hl', ?_, hcent, ?_⟩
  · intro x hx
    rcases hx with hx | hx | hx | hx
    · exact (hcompact a b _ _ _ hf' (hb _ hya') (hb _ hyb) (hbf.trans hAB')).1 x hx
    · exact hcrossheight x hx
    · exact (hcompact p u _ _ _ ha' (hb _ hys) (hb _ hyu) (hba.trans hAB')).1 x hx
    · exact (hcompact v z _ _ _ hl' (hb _ hyv) (hb _ hyz') (hbl.trans hAB')).1 x hx
  · change kernelCost μ t ω first' ≤ kernelCost μ t ω first + E at hcf
    change kernelCost μ t ω adjust' ≤ kernelCost μ t ω adjust + E at hca
    change kernelCost μ t ω last' ≤ kernelCost μ t ω last + E at hcl
    linarith only [hcf, hca, hcl, hcc]

end FPPCurvature
