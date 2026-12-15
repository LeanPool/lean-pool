/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Final
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.BudgetSchedule
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Crossing
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameCase
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameShells
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.HoleTestAtCuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.OriginalCutEstimates
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.OriginalMotion
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.RadiusSchedule
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.TestThresholds
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.ScheduledWitness
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Finw09
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Useful
import Mathlib.Tactic.Linarith

/-! Restore a competitive option to an ordinary walk in the original sample, preserving its
bands and controlling the priced comparison. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- **y:restore, y:slack, y:key** (pl:4842–4863): for an option of y:comp with its y:hit
decomposition (incoming index `l`), there is an ordinary full walk `R` in the ORIGINAL sample `f`
which coincides with the option (translated by `a`) on the two bands y:bands, has the translated
height at the cut `−h`, has central height within `ω` of the option's heights at `∓h`, and
`V − (M_J^e − S_*) ≥ s_f + (ξ/2) 1{l ≠ J} Q_r − ω` with `s_f` the slack of `R` for class `l` in `f`.
Given the central height bound `C₂` of y:hit (premise), `R` stays within `|y| ≤ D₀` on `|u| ≤
  8` (the
range of `IsPassTestWalk` at `T₀ = 4`; AUD-P4c P6, pl:4856). -/
theorem restore_key_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ → ∀ C₂ : ℝ, 0 < C₂ →
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ,
    k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1))
      (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m)
      (z z' ζ : PairSample) (e f : Bool),
      (∀ i, 10 * Hs ≤ S i ∧ S i ≤ Smax) →
      MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō πw z z'
      ζ
        e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
      o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ)
      let err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) oe.2) →
      ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ,
        optionValue μ t (k ^ 19) (respShift μ k t) pe J (primaryField ω) (auxField ω) W ≤
          levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) +
            (((-Sstar + 1) * scaleR μ r t : ℝ) : EReal) →
        ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S
        Hs εv box e f (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
          (∀ m : ℕ, b₁ ≤ m → m ≤ W.pre.length →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.pre.getVert m)| ≤ C₂) ∧
          (∀ v ∈ W.mid.support, |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r v| ≤ C₂) ∧
          (∀ m : ℕ, m ≤ a₂ →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.post.getVert m)| ≤ C₂) →
        ∃ R : FullWalk (k ^ 19) pf.m,
          (∀ y : Edge 1, InBands (k ^ 19) r oe y →
            (y ∈ walkEdgeSet W.pre ∨ y ∈ walkEdgeSet W.post ↔
              edgeShift (siteShift (k ^ 19) (respShift μ k t) oe of) y ∈ walkEdgeSet R.walk)) ∧
          (∀ v ∈ R.walk.support, |scaledU (siteVertex (k ^ 19) (respShift μ k t) of) r v| ≤ 8 →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) of) r v| ≤ D₀) ∧
          walkCutHeight (k ^ 19) ((of.1 : ℤ) - ⌊h * r / (k ^ 19 : ℕ)⌋₊) R.walk =
            W.cutHeight (oe.1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊) + (of.2 - oe.2) * respShift μ k t ∧
          (∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) of) r
                (cutPoint (k ^ 19) of.1 R.walk) -
              scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r
                (cutSite (k ^ 19) ((oe.1 : ℤ) + σ * ⌊h * r / (k ^ 19 : ℕ)⌋₊)
                  (W.cutHeight ((oe.1 : ℤ) + σ * ⌊h * r / (k ^ 19 : ℕ)⌋₊).toNat))| ≤
              err / scaleR μ r t) ∧
          fullValue μ t (k ^ 19) pf (clsOf l) (primaryField (sampleOf f z)) R +
              levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) +
              (((if clsOf l = J then 0 else ξ / 2) * scaleR μ r t - err : ℝ) : EReal) ≤
            levelMin μ t (k ^ 19) pf (clsOf l) (primaryField (sampleOf f z)) +
              optionValue μ t (k ^ 19) (respShift μ k t) pe J (primaryField ω) (auxField ω) W +
              ((Sstar * scaleR μ r t : ℝ) : EReal) := by
  intro c₁ uStar hc₁ huStar hu
  obtain ⟨ε₀, hε₀, htests⟩ := restore_shared_test_thresholds
    (restore_shared_test_thresholds (outside_bounds_of_useful F hU P hP μ hμ c₁ uStar hc₁ huStar hu)
      (compact_and_short_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar hu))
    (restore_shared_test_thresholds (restore_crossing_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁
    huStar hu)
      (witness_bounds_of_useful F hU P hP μ hμ c₁ uStar hc₁ huStar hu))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lam₀, hlam₀, htests⟩ := htests ε hε hε' Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam' h₀ hh₀ hh₀' Cpl Bpl hCpl hBpl Z hZ D₁ hD₁ C₂ hC₂
  obtain ⟨⟨hout, hcpt⟩, hcross, hwit⟩ := htests lam hlam hlam'
  obtain ⟨Co, βo, hCo, hβo, Do, hout⟩ := hout h₀ hh₀ hh₀' Cpl Bpl hCpl hBpl Z hZ D₁ hD₁
  obtain ⟨K₀, _, hwit⟩ := hwit h₀ hh₀ hh₀' Z hZ D₁ hD₁
  obtain ⟨kw, hwit⟩ := hwit Cpl Bpl hCpl hBpl
  let K := max 1 K₀
  let B := max 20 (max (K + 2) (C₂ + 2))
  have hK : 1 ≤ K := le_max_left ..
  obtain ⟨Cr, hCr, kr, hcross⟩ := hcross Z (C₂ + 1) (by linarith only [hZ]) (by positivity)
  obtain ⟨Cb, ⟨kc, hcpt₀⟩, hA, hB, hBB, Cb', ⟨kc', hcpt₁⟩, hA'⟩ :=
    restore_choose_compactness_budgets hcpt hK hZ hCr.le
  let A := Cb * (1 + Z) ^ Cb
  let A' := Cb' * (1 + Z) ^ Cb'
  let Bbig := B + 10 + 2 * K + 2 * A + Cr
  let M := 100 * (1 + K + A + A' + Cr)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨2 * Co + 100 * M ^ (4 : ℕ), min βo (1 / 400), by positivity, lt_min hβo (by norm_num),
    max Do (max C₂ A' + 2), ?_⟩
  intro D₀ hD₀ hD₁₀
  obtain ⟨hDo, hD₂, hD₃⟩ := restore_common_height_bounds hD₀
  obtain ⟨Dbar, hout⟩ := hout D₀ hDo hD₁₀
  refine ⟨Dbar, ?_⟩
  intro D hD hD'
  obtain ⟨Hbar, hout⟩ := hout D hD hD'
  refine ⟨Hbar, ?_⟩
  intro Hs hHs ξ hξ hξ'
  obtain ⟨bbar, hbbar, hout⟩ := hout Hs hHs ξ hξ hξ'
  refine ⟨bbar, hbbar, ?_⟩
  intro b hb hb' hbq ξ' hξ'₀ hξ'₁
  obtain ⟨hbar, hhbar, hout⟩ := hout b hb hb' hbq ξ' hξ'₀ hξ'₁
  obtain ⟨η, ηo, hη, hη', hηpow, hηo, hηo', hbar'⟩ := restore_choose_error_thresholds hCo hβo hM
    hhbar
  refine ⟨min hbar (min η ηo), hbar', ?_⟩
  intro h εv hh hh' hh16 hdyad he he' Smax
  obtain ⟨ko, hout⟩ := hout h εv hh (hh'.trans (min_le_left ..)) hh16 hdyad he (he'.trans
  (min_le_left ..)) Smax
  obtain ⟨kg, hg⟩ := restore_radius_schedule F hU P hP μ hμ h₀ h η ηo B Bbig Cpl Bpl
    hh₀ hh₀' hh hh16 hη hηo hB hBB hCpl hdyad
  refine ⟨max ko (max kg (max kw (max kr (max kc kc')))), ?_⟩
  intro k hk t ht r hr x hx pr hq hm₁ hm₂ hgroups hheight hspacing hprices hzeros
    o ho ō hō S box πw z z' ζ e f hS hF pe pf oe ofSite ω err Sstar
    J κ hκ W hcomp l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hd hheightCore
  obtain ⟨hL, hr₀, hLr, hratio, hrB, hrN, hrBig, hsites, hQ, hW, hunit, hshift, hslack, hoffset,
    s, s₁₆, q, hs, hrs, hr₁₆, hqs, hσr, hσr'⟩ := hg k (by omega) t ht r hr
  obtain ⟨hsite, hwitness⟩ := restore_frame_witness_bounds hF hL hr₀
    (hratio.trans ((min_le_left ..).trans (by linarith only [hh16]))) ho hō hm₁ hm₂
    (hwit k (by omega) t ht r hr)
  obtain ⟨hpre, hpost⟩ := hout k (by omega) t ht r hr x hx pr hq hm₁ hm₂ hgroups hheight hspacing
    hprices hzeros o ho ō hō S box πw z z' ζ e f hS hF J κ hκ W hcomp l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hd
  obtain ⟨hPasted, hOrig⟩ := restore_frame_shells hF hL hr₀ q hqs κ hκ
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have hZ₀ := zero_le_one.trans hZ
  let d := respShift μ k t
  have hs₀ := hcpt₀ k (by omega) t ht' r hLr hrB oe.1 (oe.2 * d) _ Z hZ₀ hPasted
  have hs₁ := hcpt₁ k (by omega) t ht' r hLr hrN oe.1 (oe.2 * d) _ Z hZ₀ hPasted
  have hf₀ := hcpt₀ k (by omega) t ht' r hLr hrB ofSite.1 (ofSite.2 * d) _ Z hZ₀ hOrig
  have hf₁ := hcpt₁ k (by omega) t ht' r hLr hrN ofSite.1 (ofSite.2 * d) _ Z hZ₀ hOrig
  have hcross' := restore_joined_at_hole_faces (C₂ := C₂) ofSite d (by exact_mod_cast hL) hr₀ hh16
    (one_le_pow₀ (by norm_num)) hσr'
    (hcross k (by omega) t ht r hLr hrBig ofSite.1 (ofSite.2 * d) _ hOrig)
  have hhη := le_min_iff.mp (le_min_iff.mp hh').2
  have heη := le_min_iff.mp (le_min_iff.mp he').2
  refine restore_key_at_frame hF J W hd hcomp hheightCore hL hr₀ hQ hW hunit hshift hs hrs hr₁₆ (by
  positivity) hσr
    hh hh16 he hCo hβo hK hA hA' hCr.le hη' hηpow hηo' hhη.1 heη.1 hhη.2 heη.2 hratio
    hD₂ hD₃ hD' hD₁₀ hξ (kernelPrice_eq_tangentLine F hU P hP μ hμ t ht')
    (hsites _ _ _ (hsite e)).1 (hsites _ _ _ (hsite f)) hslack hoffset hwitness hpre hpost ?_ ?_ ?_
    ?_ ?_
  · intro i j x y p hp hx hy
    simpa only [Nat.cast_pow, Int.natCast_pow, Nat.cast_ofNat, siteVertex] using hs₀.2.2 i j x y p
      hp hx hy
  · intro i j x y p hp hx hy hpCost u v hu hv ht
    simpa only [Nat.cast_pow, siteVertex] using (hs₁.2.1 i j x y p hp hx hy hpCost).2.2
      u v hu hv (2 * h + εv) (by linarith only [hhη.1, heη.1, hη']) ht
  · exact restore_original_cut_estimates (μ := μ) (k := k) (t := t) (r := r) (B := B) (Cst := A)
      (o := siteVertex (k ^ 19) d ofSite) (ω := primaryField (sampleOf f z))
      (fun x => |scaledU (siteVertex (k ^ 19) d ofSite) r x| ≤ B ∧
        |scaledY μ t (siteVertex (k ^ 19) d ofSite) r x| ≤ B) hf₀.1
  · simpa only [Int.natCast_pow, Nat.cast_ofNat] using hcross'
  · intro i j x y p hp hx hy hpCost
    exact restore_original_support_and_motion p (by linarith only [hh16]) (hf₁.2.1 i j x y p hp hx
    hy hpCost)

end FPPCurvature
