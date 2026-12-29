/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Drop
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Scale
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Rows
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Confinement
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Windows
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.FiniteCosts
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.RestorationBounds
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.RadiusTests
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Height
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Dyadic
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Field
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Localization and the minimum drop in the matching frame (pl:4869), conditional on y:upper, y:hit
and y:key.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The conclusion of `splice_confined_and_minimum_drop`. -/
private abbrev SpliceConfinedAndMinimumDropConclusion : Prop :=
    ∀ (F : Measure ℝ≥0),
    ∀ [IsProbabilityMeasure F],
    ∀ (_ : UsefulLaw F),
    ∀ (P : Measure (Config 1)),
    ∀ [IsProbabilityMeasure P],
    ∀ (_ : IsIIDWeights P F),
    ∀ (μ : PtNorm 1),
    ∀ (_ : IsTimeConstant P μ),
    ∀ (c₁ : ℝ),
    ∀ (uStar : ℝ),
    ∀ (ε : ℝ),
    ∀ (Cε : ℝ),
    ∀ (lam : ℝ),
    ∀ (h₀ : ℝ),
    ∀ (B₀ : ℝ),
    ∀ (Cpl : ℝ),
    ∀ (Bpl : ℝ),
    ∀ (Z : ℝ),
    ∀ (D₁ : ℝ),
    ∀ (C : ℝ),
    ∀ (β : ℝ),
    ∀ (C₂ : ℝ),
    ∀ (Cr : ℝ),
    ∀ (βr : ℝ),
    ∀ (D₀ : ℝ),
    ∀ (_ : D₁ ≤ D₀),
    ∀ (D : ℝ),
    ∀ (_ : C₂ < D / 2),
    ∀ (Hs : ℝ),
    ∀ (ξ : ℝ),
    ∀ (_ : 0 < ξ),
    ∀ (b : ℝ),
    ∀ (_ : 0 < b),
    ∀ (ξ' : ℝ),
    ∀ (_ : 0 < ξ'),
    ∀ (_ : ξ' ≤ 1),
    ∀ (aE : ℝ),
    ∀ (_ : aE ≤ min (min ξ ξ') (min b 1) / 20),
    ∀ (h : ℝ),
    ∀ (εv : ℝ),
    ∀ (_ : h < 1 / 16),
    ∀ (k : ℕ),
    ∀ (t : ℝ),
    ∀ (_ : |t| ≤ 1),
    ∀ (r : ℕ),
    ∀ (pr : LayerProblem),
    ∀ (o : Site),
    ∀ (ō : Site),
    ∀ (S : Fin 4 → ℝ),
    ∀ (box : Fin 4 → Set (Vertex 1)),
    ∀ (πw : (g : Bool) →
        Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m),
    ∀ (z : PairSample),
    ∀ (z' : PairSample),
    ∀ (ζ : PairSample),
    ∀ (e : Bool),
    ∀ (f : Bool),
    ∀ (_ : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō
        πw z z' ζ e f),
    let L := k ^ 19;
    let d := respShift μ k t;
    let pb := pairProblem pr (refProblem μ t (h₀ / 100) k);
    let os := pairSite o ō;
    let Q := scaleR μ (↑r) t;
    let g := (∑ i, S i) * Q;
    let A := siteShift L d o ō;
    let Cbox := scaledBox t (↑r) (scaleW μ (↑r) t) 1 D (siteVertex L d o);
    let Hbox := scaledBox t (↑r) (scaleW μ (↑r) t) h D (siteVertex L d o);
    let ω := assignment Cbox A e f (completion Hbox A z' ζ);
    let M := fun g J ↦ levelMin μ t L (pb g) J (primaryField (sampleOf g z));
    let Walk := fun κ => OptionWalk L d (pb e).m (os e).1 κ;
    let priced := fun (J : Cls) {κ : OptionKind} (V : Walk κ) =>
      optionValue μ t L d (pb e) J (primaryField ω) (auxField ω) V;
    let affordable := fun (J : Cls) {κ : OptionKind} (V : Walk κ) =>
      priced J V ≤ M e J + (((-(∑ i, S i) + 1) * Q : ℝ) : EReal);
    let decomp := fun {κ : OptionKind} (V : Walk κ) l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =>
      IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f
        (primaryField ω) V l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃;
    let heightBound := fun {κ : OptionKind} (V : Walk κ) b₁ a₂ =>
      (∀ m : ℕ, b₁ ≤ m → m ≤ V.pre.length →
        |scaledY μ t (siteVertex L d (os e)) r (V.pre.getVert m)| ≤ C₂) ∧
      (∀ v ∈ V.mid.support, |scaledY μ t (siteVertex L d (os e)) r v| ≤ C₂) ∧
      (∀ m : ℕ, m ≤ a₂ → |scaledY μ t (siteVertex L d (os e)) r (V.post.getVert m)| ≤ C₂);
    ∀ (_ : ∀ (J : Cls) (κ : OptionKind),
        κ.IsAdmissible (siteCell d (os e).2) → ∀ V : Walk κ, affordable J V →
        (∃ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), decomp V l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) ∧
        ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), decomp V l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
          heightBound V b₁ a₂),
    ∀ (_ : ∀ (J : Cls) (κ : OptionKind),
        κ.IsAdmissible (siteCell d (os e).2) → ∀ V : Walk κ, affordable J V →
        ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), decomp V l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
        heightBound V b₁ a₂ →
        ∃ R : FullWalk L (pb f).m,
          (∀ y : Edge 1, InBands L r (os e) y →
            (y ∈ walkEdgeSet V.pre ∨ y ∈ walkEdgeSet V.post ↔
              edgeShift (siteShift L d (os e) (os f)) y ∈ walkEdgeSet R.walk)) ∧
          (∀ v ∈ R.walk.support, |scaledU (siteVertex L d (os f)) r v| ≤ 8 →
            |scaledY μ t (siteVertex L d (os f)) r v| ≤ D₀) ∧
          walkCutHeight L (((os f).1 : ℤ) - ⌊h * r / L⌋₊) R.walk =
            V.cutHeight ((os e).1 - ⌊h * r / L⌋₊) + ((os f).2 - (os e).2) * d ∧
          (∀ σ : ℤ, σ = 1 ∨ σ = -1 →
            |scaledY μ t (siteVertex L d (os f)) r (cutPoint L (os f).1 R.walk) -
              scaledY μ t (siteVertex L d (os e)) r
                (cutSite L ((os e).1 + σ * ⌊h * r / L⌋₊)
                  (V.cutHeight ((os e).1 + σ * ⌊h * r / L⌋₊ : ℤ).toNat))| ≤
              Cr * (h + εv + (L : ℝ) / r) ^ βr * Q / Q) ∧
          fullValue μ t L (pb f) (clsOf l) (primaryField (sampleOf f z)) R + M e J +
              (((if clsOf l = J then 0 else ξ / 2) * Q -
                Cr * (h + εv + (L : ℝ) / r) ^ βr * Q : ℝ) : EReal) ≤
            M f (clsOf l) + priced J V + (g : EReal)),
    ∀ (_ : 0 < scaleR μ (↑r) t),
    ∀ (_ : 0 < scaleW μ (↑r) t),
    ∀ (_ : Cpl * Real.log (↑k ^ 20) ^ Bpl * scaleR μ (↑L) t ≤ aE * scaleR μ (↑r) t),
    ∀ (_ : Cpl * Real.log (↑k ^ 20) ^ Bpl * scaleW μ (↑L) t ≤ aE * scaleW μ (↑r) t),
    ∀ (_ : 1 ≤ L),
    ∀ (_ : C * (h + εv + ↑L / ↑r) ^ β * Q ≤ Q),
    ∀ (_ : Cr * (h + εv + ↑L / ↑r) ^ βr * Q ≤ Q),
    ∀ (_ : ∀ (g : Bool), (os g).1 < (pb g).m),
    ∀ (_ : ∀ (g : Bool) (J : Cls),
        (∃! W,
            IsLexOptimal μ t L (pb g) J
              (sampleOf g z) W) ∧
          levelMin μ t L (pb g) J
                (primaryField (sampleOf g z)) ≠
              ⊥ ∧
            levelMin μ t L (pb g) J
                (primaryField (sampleOf g z)) ≠
              ⊤),
    ∀ (_ : ∀ (g : Bool) (J : Cls), M g J = ↑(M g J).toReal),
    ∀ (_ : ∀ (J : Cls),
        (∃! W,
            IsLexOptimal μ t L (pb e) J
              ω
              W) ∧
          levelMin μ t L (pb e) J
                (primaryField
                  ω) ≠
              ⊥ ∧
            levelMin μ t L (pb e) J
                (primaryField
                  ω) ≠
              ⊤),
    ∀ (n : ℕ),
    ∀ (_ : ℕ),
    ∀ (_ : (r : ℝ) = 2 * n * L),
    ∀ (_ : (0 : ℝ) < L),
    ∀ (_ : (0 : ℝ) < r),
    let s : ℕ := ⌊h * ↑r / ↑L⌋₊;
    ∀ (_ : (s : ℝ) * L = h * r),
    ∀ (_ : ∀ (g : Bool),
        1 ≤ (os g).1 - ⌊h * ↑r / ↑L⌋₊ ∧
          (os g).1 - ⌊h * ↑r / ↑L⌋₊ < (os g).1 ∧
            (os g).1 < (os g).1 + ⌊h * ↑r / ↑L⌋₊ ∧ (os g).1 + ⌊h * ↑r / ↑L⌋₊ ≤ (pb g).m),
    let η : ℝ := min (min ξ ξ') (min b 1) / 20;
    ∀ (_ : η ≤ ξ / 20),
    ∀ (_ : η ≤ ξ' / 20),
    ∀ (_ : η ≤ b / 20),
    ∀ (_ : η ≤ 1 / 20),
    ∀ (_ : 4 * lagWindow μ t B₀ (k ^ 20) L ≤ η * Q),
    ∀ (_ : C * (h + εv + ↑L / ↑r) ^ β * Q ≤ η * Q),
    ∀ (_ : Cr * (h + εv + ↑L / ↑r) ^ βr * Q ≤ η * Q),
    ∀ (_ : ∀ (J : Cls),
        ∃ V,
          fullValue μ t L (pb e) J (primaryField ω) V ≤
            ↑((M e J).toReal - g + C * (h + εv + ↑L / ↑r) ^ β * Q)),
    ShortConfined μ t L d
        (pb e)
        (lagWindow μ t B₀ (k ^ 20) L) (os e)
        ((os e).1 - ⌊h * ↑r / ↑L⌋₊)
        ((os e).1 + ⌊h * ↑r / ↑L⌋₊)
        ((fun x ↦ x + if e = true then (ō.2 - o.2) * ↑d else 0) ''
          windowHeights t L d o (↑r) h b (scaleW μ (↑r) t) (-1))
        ((fun x ↦ x + if e = true then (ō.2 - o.2) * ↑d else 0) ''
          windowHeights t L d o (↑r) h b (scaleW μ (↑r) t) 1)
        ((if e = true then ⇑(edgeShift A)
          else ⇑(Equiv.refl (Edge 1))) ''
          {x |
            |relHeight t (siteVertex L d o) (edgeMidpoint x)| <
              D / 2 * scaleW μ (↑r) t})
        ω ∧
      ∀ (J : Cls),
        |(levelMin μ t L (pb e) J
                  (primaryField
                    ω)).toReal -
              ((M e J).toReal -
                (∑ i, S i) * scaleR μ (↑r) t)| ≤
          scaleR μ (↑r) t

/-- The proof of `splice_confined_and_minimum_drop`, stated with names for its long hypotheses and
its conclusion. -/
private theorem splice_confined_and_minimum_drop_core :
    SpliceConfinedAndMinimumDropConclusion := by
  unfold SpliceConfinedAndMinimumDropConclusion
  intro F probabilityF hU P probabilityP hP μ hμ c₁ uStar ε Cε lam h₀ B₀ Cpl Bpl Z D₁
    C β C₂ Cr βr D₀ hD₀'
    D hDC₂ Hs ξ hξ b hb ξ' hξp hξp' aE haE' h εv hh' k t ht r pr o ō S box πw z z' ζ e f hF L d
    pb os Q g A Cbox Hbox ω M Walk priced affordable decomp heightBound hH' hR' hQ hWpos hπslack
    hπoffset hL hEU hER hs hsample hM
    hcomplete n q hrs hLpos hrpos s hsr hwc η hηξ hηξ' hηb hη₁ hlag' herrU herrR hupper'
  constructor
  · intro J κ hadm V hshort
    let ve := siteVertex L d (os e)
    let vf := siteVertex L d (os f)
    let W := scaleW μ r t
    let cLeft := (os e).1 - s
    let cRight := (os e).1 + s
    have hcLeft : (cLeft : ℤ) = ((os e).1 : ℤ) - s := Int.ofNat_sub (by have := (hwc e).1; omega)
    have hcRight : (cRight : ℤ) = ((os e).1 : ℤ) + s := Nat.cast_add _ _
    have hv := splice_option_le_budget μ t (pb e) J (primaryField ω) (auxField ω) V (hupper' J)
      hshort
    obtain ⟨v, hV, hv'⟩ := splice_optionValue_coe_of_le μ t (pb e) J (primaryField ω) (auxField ω)
      V hv
    have hexcess : v - ((M e J).toReal - g) ≤ 2 * η * Q := by
      linarith only [hv', herrU, hlag']
    have hbound : optionValue μ t L d (pb e) J (primaryField ω) (auxField ω) V ≤
        M e J + (((-(∑ i, S i) + 1) * Q : ℝ) : EReal) := by
      rw [hV, hM e J, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hηQ := mul_le_mul_of_nonneg_right hη₁ hQ.le
      linarith only [hexcess, hηQ, hQ, show g = (∑ i, S i) * Q from rfl]
    obtain ⟨⟨l, a₀, b₀, a₁, b₁, a₂, b₂, a₃, b₃, hdec⟩, hheight⟩ := hH' J κ hadm V hbound
    have hheight := hheight l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hdec
    obtain ⟨R, _, hRrange, _, hRmotion, hRkey⟩ :=
      hR' J κ hadm V hbound l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hdec hheight
    change fullValue μ t L (pb f) (clsOf l) (primaryField (sampleOf f z)) R + M e J +
      (((if clsOf l = J then 0 else ξ / 2) * Q - Cr * (h + εv + (L : ℝ) / r) ^ βr * Q : ℝ) : EReal)
        ≤
      M f (clsOf l) + optionValue μ t L d (pb e) J (primaryField ω) (auxField ω) V + (g : EReal)
      at hRkey
    rw [hM e J] at hRkey
    have hsmall : v - ((M e J).toReal - g) + Cr * (h + εv + (L : ℝ) / r) ^ βr * Q < ξ / 2 * Q := by
      have hh := mul_le_mul_of_nonneg_right hηξ hQ.le
      have hpos := mul_pos hξ hQ
      linarith only [hexcess, herrR, hh, hpos]
    obtain ⟨hl, hRcost⟩ := (splice_restore_class_slack hL μ t (pb f) J (clsOf l) (primaryField
      (sampleOf f z))
      R hQ.le hξ.le hV (hM f (clsOf l)) hRkey).2 hsmall
    rw [hl] at hRcost
    have hRcost' : fullValue μ t L (pb f) J (primaryField (sampleOf f z)) R ≤
        M f J + ((ξ' * Q : ℝ) : EReal) := by
      refine hRcost.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr ?_) _)
      have hh := mul_le_mul_of_nonneg_right hηξ' hQ.le
      have hpos := mul_pos hξp hQ
      linarith only [hexcess, herrR, hh, hpos.le]
    have hcenter := (hF.1.1 f).2.2.2.2.2.1
    have hπ := (hF.2.1 f).1 J
    have hπQ : Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ L t ≤ ξ' * Q :=
      hπslack.trans (mul_le_mul_of_nonneg_right (haE'.trans (hηξ'.trans (by linarith only [hξp])))
        hQ.le)
    have hπcost : fullValue μ t L (pb f) J (primaryField (sampleOf f z)) (πw f J) ≤
      M f J + ((ξ' * Q : ℝ) : EReal) :=
      hπ.1.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr hπQ) _)
    have hπheight : |scaledY μ t vf r (cutPoint L (os f).1 (πw f J).walk)| ≤ η := by
      rw [scaledY, abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
      exact hπ.2.trans (hπoffset.trans (mul_le_mul_of_nonneg_right haE' hWpos.le))
    have hπrange := splice_test_range_at_cut μ t r D₀ D₁ hL (pb f) (os f) (sampleOf f z)
      hcenter hD₀' J (πw f J) (hs f).le
      (hπcost.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr (mul_le_of_le_one_left hQ.le hξp'))
        _))
      (by rw [sep_scaledU_cutSite, sub_self]; simp)
      (by rw [← sep_cutPoint_eq hL _ (Int.natCast_nonneg _) (by exact_mod_cast (hs f).le)]
          exact hπheight.trans (hη₁.trans (by norm_num)))
    let J' : Fin 2 := match J with | .A => 0 | .B => 1
    have hJ' : problemCls J' = J := by cases J <;> rfl
    have hstartR := sep_start_mem_of_slack μ t (pb f) J (primaryField (sampleOf f z)) R _
      (hsample f J).2.2 hRcost'
    have hstartπ := sep_start_mem_of_slack μ t (pb f) J (primaryField (sampleOf f z)) (πw f J) _
      (hsample f J).2.2 hπcost
    obtain ⟨jR, hrR, _, hdiam⟩ := (hF.1.1 f).2.2.2.2.2.2.2
    have hrR' : (r : ℝ) = ((2 ^ jR : ℕ) : ℝ) * L := by exact_mod_cast hrR
    have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
    have pass (U : FullWalk L (pb f).m) (hu : U.y₀ ∈ (pb f).grp J)
        (hc : fullValue μ t L (pb f) J (primaryField (sampleOf f z)) U ≤ M f J + ((ξ' * Q : ℝ) :
          EReal))
        (hy : ∀ v ∈ U.walk.support, |scaledU vf r v| ≤ 8 → |scaledY μ t vf r v| ≤ D₀) :=
      splice_isPassTestWalk_of_slack F hU P hP μ hμ t ht' hL (pb f) J'
        (by rw [hJ']; exact ⟨_, hu⟩) (primaryField (sampleOf f z)) vf hrR' hrpos hWpos U
        (by rwa [hJ']) (by rwa [hJ']) hy
    have hdiam := hdiam J' _ _ _ _ R.walk (πw f J).walk
      (pass R hstartR hRcost' hRrange) (pass _ hstartπ hπcost hπrange)
      (os f).1 (Int.natCast_nonneg _) (by exact_mod_cast (hs f).le) (by
        change |((((os f).1 : ℤ) * L - ((os f).1 : ℤ) * L : ℤ) : ℝ)| ≤ _
        rw [sub_self, Int.cast_zero, abs_zero]
        positivity)
    have hdiff : |scaledY μ t vf r (cutPoint L (os f).1 R.walk) -
        scaledY μ t vf r (cutPoint L (os f).1 (πw f J).walk)| ≤ b / 10 := by
      rw [splice_scaledY_cutPoint_sub hL μ t r (os f) R (πw f J)
        (Int.natCast_nonneg _) (by exact_mod_cast (hs f).le),
        abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
      change |((walkCutHeight L (os f).1 R.walk - walkCutHeight L (os f).1 (πw f J).walk : ℤ) : ℝ)|
        ≤
        b / 10 * scaleW μ (((2 ^ jR : ℕ) : ℝ) * L) t at hdiam
      rwa [← hrR'] at hdiam
    have hwins (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
        |scaledY μ t ve r (cutSite L ((os e).1 + σ * s)
          (V.cutHeight ((os e).1 + σ * s : ℤ).toNat))| ≤ b := by
      have hmotion := hRmotion σ hσ
      change |_ - scaledY μ t ve r (cutSite L ((os e).1 + σ * s)
        (V.cutHeight ((os e).1 + σ * s : ℤ).toNat))| ≤ _ at hmotion
      rw [abs_sub_comm] at hmotion
      apply splice_window_height_of_diameter _ hdiff hπheight hηb hb.le
      exact hmotion.trans ((div_le_iff₀ hQ).mpr herrR)
    refine ⟨?_, ?_, ?_⟩
    · apply (splice_window_mem_pair t r h b W L d o ō e (-1) _).mp
      apply (splice_window_iff_scaledY μ t r h b L d (os e) (-1) _ hWpos).mpr
      have hw := hwins (-1) (Or.inr rfl)
      simp only [neg_one_mul] at hw ⊢
      rw [← sub_eq_add_neg, ← hcLeft, Int.toNat_natCast] at hw
      rw [← sub_eq_add_neg, ← hcLeft]
      exact hw
    · apply (splice_window_mem_pair t r h b W L d o ō e 1 _).mp
      apply (splice_window_iff_scaledY μ t r h b L d (os e) 1 _ hWpos).mpr
      have hw := hwins 1 (Or.inl rfl)
      simp only [one_mul, ← hcRight, Int.toNat_natCast] at hw ⊢
      exact hw
    · have hrow₁ := outside_row_geometry (show 0 < L from hL) (os e) n 1
      have hrow₂ := outside_row_geometry (show 0 < L from hL) (os e) n 2
      have hsn : s ≤ n := by
        have hsr' := hsr
        rw [hrs] at hsr'
        have hh := mul_le_mul_of_nonneg_right (show h ≤ 1 / 2 by linarith only [hh'])
          (show 0 ≤ 2 * (n : ℝ) * L by positivity)
        have hmul : (s : ℝ) * L ≤ (n : ℝ) * L := by linarith only [hh, hsr']
        exact_mod_cast (le_of_mul_le_mul_right hmul hLpos)
      have hdec₁ := hdec.2.2.2.1
      have hdec₂ := hdec.2.2.2.2.1
      have hlength₁ : b₁ ≤ V.pre.darts.length := by
        simpa only [SimpleGraph.Walk.length_darts] using hdec₁.2.1
      have hlength₂ : b₂ ≤ V.post.darts.length := by
        simpa only [SimpleGraph.Walk.length_darts] using hdec₂.2.1
      have hlast := (splice_segment_boundary_layers V.pre hdec₁.1 hlength₁ hdec₁.2.2.1).2
      have hfirst := (splice_segment_boundary_layers V.post hdec₂.1 hlength₂ hdec₂.2.2.1).1
      have hrowEnd : rowCut L r (os e) 1 + (rowLayers L r 1 : ℤ) = ((os e).1 : ℤ) - n := by
        rw [hrs, hrow₁.1, hrow₁.2]
        norm_num
        omega
      have hrowStart : rowCut L r (os e) 2 = ((os e).1 : ℤ) + n := by
        rw [hrs, hrow₂.1]
        norm_num
      have hlast' := hlast.trans_le (show rowCut L r (os e) 1 + (rowLayers L r 1 : ℤ) ≤ cLeft by
        rw [hcLeft, hrowEnd]; omega)
      have hfirst' := (show (cRight : ℤ) ≤ rowCut L r (os e) 2 by
        rw [hcRight, hrowStart]; omega).trans hfirst
      have hlocal := splice_inRegion_of_height_bounds μ t r C₂ D ve hWpos hDC₂ V
        (show 0 < b₁ from by have := hdec₁.1; omega) hlength₁
        (hdec₂.1.trans_le hlength₂)
        (c₁ := cLeft) (c₂ := cRight)
        hlast' hfirst'
        hheight.1 hheight.2.1 hheight.2.2
      have hm (x : Edge 1) := (splice_edge_region_pair t (D / 2 * W) L d o ō e x).mp
      exact ⟨fun x hx hl => hm _ (hlocal.1 x hx hl),
        fun x hx => hm _ (hlocal.2.1 x hx), fun x hx hl => hm _ (hlocal.2.2 x hx hl)⟩
  · intro J
    obtain ⟨W, hW, _⟩ := (hcomplete J).1
    change |(levelMin μ t L (pb e) J (primaryField ω)).toReal - ((M e J).toReal - g)| ≤ Q
    refine splice_minimum_drop μ t (d := d) hL (pb e) (pb f) J ω (sampleOf f z) (hs e)
      W hQ.le hξ.le hEU hER hW (hcomplete J).2.2 ?_ ?_
    · exact hupper' J
    · intro V hV
      have hbound : optionValue μ t L d (pb e) J (primaryField ω) (auxField ω) V ≤
          M e J + (((-(∑ i, S i) + 1) * Q : ℝ) : EReal) := by
        nth_rw 1 [hM e J]
        rw [← EReal.coe_add]
        exact hV.trans_eq (congrArg (fun x : ℝ => (x : EReal)) (by dsimp only [g]; ring))
      have hadm : OptionKind.IsAdmissible (siteCell d (os e).2) ⟨none, false, false⟩ :=
        Or.inl ⟨rfl, rfl⟩
      obtain ⟨⟨l, a₀, b₀, a₁, b₁, a₂, b₂, a₃, b₃, hdec⟩, hheight⟩ := hH' J _ hadm V hbound
      obtain ⟨R, _, _, _, _, hkey⟩ :=
        hR' J _ hadm V hbound l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hdec
          (hheight l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hdec)
      refine ⟨clsOf l, (M f (clsOf l)).toReal, R, hM f (clsOf l), ?_⟩
      rw [← hM e J]
      exact hkey

private theorem splice_confined_and_minimum_drop :
    ∀ (F : Measure ℝ≥0),
    ∀ [IsProbabilityMeasure F],
    ∀ (_ : UsefulLaw F),
    ∀ (P : Measure (Config 1)),
    ∀ [IsProbabilityMeasure P],
    ∀ (_ : IsIIDWeights P F),
    ∀ (μ : PtNorm 1),
    ∀ (_ : IsTimeConstant P μ),
    ∀ (c₁ : ℝ),
    ∀ (uStar : ℝ),
    ∀ (ε : ℝ),
    ∀ (Cε : ℝ),
    ∀ (lam : ℝ),
    ∀ (h₀ : ℝ),
    ∀ (B₀ : ℝ),
    ∀ (Cpl : ℝ),
    ∀ (Bpl : ℝ),
    ∀ (Z : ℝ),
    ∀ (D₁ : ℝ),
    ∀ (C : ℝ),
    ∀ (β : ℝ),
    ∀ (C₂ : ℝ),
    ∀ (Cr : ℝ),
    ∀ (βr : ℝ),
    ∀ (D₀ : ℝ),
    ∀ (_ : D₁ ≤ D₀),
    ∀ (D : ℝ),
    ∀ (_ : C₂ < D / 2),
    ∀ (Hs : ℝ),
    ∀ (ξ : ℝ),
    ∀ (_ : 0 < ξ),
    ∀ (b : ℝ),
    ∀ (_ : 0 < b),
    ∀ (ξ' : ℝ),
    ∀ (_ : 0 < ξ'),
    ∀ (_ : ξ' ≤ 1),
    ∀ (aE : ℝ),
    ∀ (_ : aE ≤ min (min ξ ξ') (min b 1) / 20),
    ∀ (h : ℝ),
    ∀ (εv : ℝ),
    ∀ (_ : h < 1 / 16),
    ∀ (k : ℕ),
    ∀ (t : ℝ),
    ∀ (_ : |t| ≤ 1),
    ∀ (r : ℕ),
    ∀ (pr : LayerProblem),
    ∀ (o : Site),
    ∀ (ō : Site),
    ∀ (S : Fin 4 → ℝ),
    ∀ (box : Fin 4 → Set (Vertex 1)),
    ∀ (πw : (g : Bool) →
        Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m),
    ∀ (z : PairSample),
    ∀ (z' : PairSample),
    ∀ (ζ : PairSample),
    ∀ (e : Bool),
    ∀ (f : Bool),
    ∀ (_ : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv box r o ō
        πw z z' ζ e f),
    let L := k ^ 19;
    let d := respShift μ k t;
    let pb := pairProblem pr (refProblem μ t (h₀ / 100) k);
    let os := pairSite o ō;
    let Q := scaleR μ (↑r) t;
    let g := (∑ i, S i) * Q;
    let A := siteShift L d o ō;
    let Cbox := scaledBox t (↑r) (scaleW μ (↑r) t) 1 D (siteVertex L d o);
    let Hbox := scaledBox t (↑r) (scaleW μ (↑r) t) h D (siteVertex L d o);
    let ω := assignment Cbox A e f (completion Hbox A z' ζ);
    let M := fun g J ↦ levelMin μ t L (pb g) J (primaryField (sampleOf g z));
    let Walk := fun κ => OptionWalk L d (pb e).m (os e).1 κ;
    let priced := fun (J : Cls) {κ : OptionKind} (V : Walk κ) =>
      optionValue μ t L d (pb e) J (primaryField ω) (auxField ω) V;
    let affordable := fun (J : Cls) {κ : OptionKind} (V : Walk κ) =>
      priced J V ≤ M e J + (((-(∑ i, S i) + 1) * Q : ℝ) : EReal);
    let decomp := fun {κ : OptionKind} (V : Walk κ) l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =>
      IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f
        (primaryField ω) V l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃;
    let heightBound := fun {κ : OptionKind} (V : Walk κ) b₁ a₂ =>
      (∀ m : ℕ, b₁ ≤ m → m ≤ V.pre.length →
        |scaledY μ t (siteVertex L d (os e)) r (V.pre.getVert m)| ≤ C₂) ∧
      (∀ v ∈ V.mid.support, |scaledY μ t (siteVertex L d (os e)) r v| ≤ C₂) ∧
      (∀ m : ℕ, m ≤ a₂ → |scaledY μ t (siteVertex L d (os e)) r (V.post.getVert m)| ≤ C₂);
    ∀ (_ : ∀ (J : Cls) (κ : OptionKind),
        κ.IsAdmissible (siteCell d (os e).2) → ∀ V : Walk κ, affordable J V →
        (∃ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), decomp V l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) ∧
        ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), decomp V l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
          heightBound V b₁ a₂),
    ∀ (_ : ∀ (J : Cls) (κ : OptionKind),
        κ.IsAdmissible (siteCell d (os e).2) → ∀ V : Walk κ, affordable J V →
        ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), decomp V l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
        heightBound V b₁ a₂ →
        ∃ R : FullWalk L (pb f).m,
          (∀ y : Edge 1, InBands L r (os e) y →
            (y ∈ walkEdgeSet V.pre ∨ y ∈ walkEdgeSet V.post ↔
              edgeShift (siteShift L d (os e) (os f)) y ∈ walkEdgeSet R.walk)) ∧
          (∀ v ∈ R.walk.support, |scaledU (siteVertex L d (os f)) r v| ≤ 8 →
            |scaledY μ t (siteVertex L d (os f)) r v| ≤ D₀) ∧
          walkCutHeight L (((os f).1 : ℤ) - ⌊h * r / L⌋₊) R.walk =
            V.cutHeight ((os e).1 - ⌊h * r / L⌋₊) + ((os f).2 - (os e).2) * d ∧
          (∀ σ : ℤ, σ = 1 ∨ σ = -1 →
            |scaledY μ t (siteVertex L d (os f)) r (cutPoint L (os f).1 R.walk) -
              scaledY μ t (siteVertex L d (os e)) r
                (cutSite L ((os e).1 + σ * ⌊h * r / L⌋₊)
                  (V.cutHeight ((os e).1 + σ * ⌊h * r / L⌋₊ : ℤ).toNat))| ≤
              Cr * (h + εv + (L : ℝ) / r) ^ βr * Q / Q) ∧
          fullValue μ t L (pb f) (clsOf l) (primaryField (sampleOf f z)) R + M e J +
              (((if clsOf l = J then 0 else ξ / 2) * Q -
                Cr * (h + εv + (L : ℝ) / r) ^ βr * Q : ℝ) : EReal) ≤
            M f (clsOf l) + priced J V + (g : EReal)),
    ∀ (_ : 0 < scaleR μ (↑r) t),
    ∀ (_ : 0 < scaleW μ (↑r) t),
    ∀ (_ : Cpl * Real.log (↑k ^ 20) ^ Bpl * scaleR μ (↑L) t ≤ aE * scaleR μ (↑r) t),
    ∀ (_ : Cpl * Real.log (↑k ^ 20) ^ Bpl * scaleW μ (↑L) t ≤ aE * scaleW μ (↑r) t),
    ∀ (_ : 1 ≤ L),
    ∀ (_ : C * (h + εv + ↑L / ↑r) ^ β * Q ≤ Q),
    ∀ (_ : Cr * (h + εv + ↑L / ↑r) ^ βr * Q ≤ Q),
    ∀ (_ : ∀ (g : Bool), (os g).1 < (pb g).m),
    ∀ (_ : ∀ (g : Bool) (J : Cls),
        (∃! W,
            IsLexOptimal μ t L (pb g) J
              (sampleOf g z) W) ∧
          levelMin μ t L (pb g) J
                (primaryField (sampleOf g z)) ≠
              ⊥ ∧
            levelMin μ t L (pb g) J
                (primaryField (sampleOf g z)) ≠
              ⊤),
    ∀ (_ : ∀ (g : Bool) (J : Cls), M g J = ↑(M g J).toReal),
    ∀ (_ : ∀ (J : Cls),
        (∃! W,
            IsLexOptimal μ t L (pb e) J
              ω
              W) ∧
          levelMin μ t L (pb e) J
                (primaryField
                  ω) ≠
              ⊥ ∧
            levelMin μ t L (pb e) J
                (primaryField
                  ω) ≠
              ⊤),
    ∀ (n : ℕ),
    ∀ (_ : ℕ),
    ∀ (_ : (r : ℝ) = 2 * n * L),
    ∀ (_ : (0 : ℝ) < L),
    ∀ (_ : (0 : ℝ) < r),
    let s : ℕ := ⌊h * ↑r / ↑L⌋₊;
    ∀ (_ : (s : ℝ) * L = h * r),
    ∀ (_ : ∀ (g : Bool),
        1 ≤ (os g).1 - ⌊h * ↑r / ↑L⌋₊ ∧
          (os g).1 - ⌊h * ↑r / ↑L⌋₊ < (os g).1 ∧
            (os g).1 < (os g).1 + ⌊h * ↑r / ↑L⌋₊ ∧ (os g).1 + ⌊h * ↑r / ↑L⌋₊ ≤ (pb g).m),
    let η : ℝ := min (min ξ ξ') (min b 1) / 20;
    ∀ (_ : η ≤ ξ / 20),
    ∀ (_ : η ≤ ξ' / 20),
    ∀ (_ : η ≤ b / 20),
    ∀ (_ : η ≤ 1 / 20),
    ∀ (_ : 4 * lagWindow μ t B₀ (k ^ 20) L ≤ η * Q),
    ∀ (_ : C * (h + εv + ↑L / ↑r) ^ β * Q ≤ η * Q),
    ∀ (_ : Cr * (h + εv + ↑L / ↑r) ^ βr * Q ≤ η * Q),
    ∀ (_ : ∀ (J : Cls),
        ∃ V,
          fullValue μ t L (pb e) J (primaryField ω) V ≤
            ↑((M e J).toReal - g + C * (h + εv + ↑L / ↑r) ^ β * Q)),
    ShortConfined μ t L d
        (pb e)
        (lagWindow μ t B₀ (k ^ 20) L) (os e)
        ((os e).1 - ⌊h * ↑r / ↑L⌋₊)
        ((os e).1 + ⌊h * ↑r / ↑L⌋₊)
        ((fun x ↦ x + if e = true then (ō.2 - o.2) * ↑d else 0) ''
          windowHeights t L d o (↑r) h b (scaleW μ (↑r) t) (-1))
        ((fun x ↦ x + if e = true then (ō.2 - o.2) * ↑d else 0) ''
          windowHeights t L d o (↑r) h b (scaleW μ (↑r) t) 1)
        ((if e = true then ⇑(edgeShift A)
          else ⇑(Equiv.refl (Edge 1))) ''
          {x |
            |relHeight t (siteVertex L d o) (edgeMidpoint x)| <
              D / 2 * scaleW μ (↑r) t})
        ω ∧
      ∀ (J : Cls),
        |(levelMin μ t L (pb e) J
                  (primaryField
                    ω)).toReal -
              ((M e J).toReal -
                (∑ i, S i) * scaleR μ (↑r) t)| ≤
          scaleR μ (↑r) t :=
  splice_confined_and_minimum_drop_core

/-- The statement assumed as `h_upper_competitor_of_useful` in `splice_localization_of_inputs`. -/
private abbrev UpperCompetitorOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k :
      ℕ, k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q =
      respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k → (∀
      J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) *
      scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ /
      20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J
      y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)) (πw : (g : Bool) → Cls → FullWalk (k ^ 19)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m) (z z' ζ : PairSample) (e f : Bool), (∀
      i, 10 * Hs ≤ S i ∧ S i ≤ Smax) → MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
      ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let _pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let _of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
        o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f (completion (scaledBox t r (scaleW μ r
          t) h D (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t)
          o ō) z' ζ)
      let err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ J : Cls, (∃ W : FullWalk (k ^ 19) pe.m, fullValue μ t (k ^ 19) pe J (primaryField ω) W ≤
        levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) + ((-(Sstar * scaleR μ r t) + err
        : ℝ) : EReal)) ∧ ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ w ∈ windowHeights t (k ^ 19) (respShift μ k
        t) oe r h b (scaleW μ r t) σ, ∃ W : FullWalk (k ^ 19) pe.m, walkCutHeight (k ^ 19) ((oe.1
        : ℤ) + σ * ⌊h * r / (k ^ 19 : ℕ)⌋₊) W.walk = w ∧ fullValue μ t (k ^ 19) pe J (primaryField
        ω) W ≤ levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) + ((-(Sstar * scaleR μ r
        t) + C * b ^ β * scaleR μ r t + err : ℝ) : EReal)

/-- The statement assumed as `h_row_hit_of_useful` in `splice_localization_of_inputs`. -/
private abbrev RowHitOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∃ C β C₂ : ℝ, 0 < C ∧ 0 < β ∧ 0 < C₂ ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar :
      ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k :
      ℕ, k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q =
      respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k → (∀
      J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) *
      scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ /
      20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J
      y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)) (πw : (g : Bool) → Cls → FullWalk (k ^ 19)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m) (z z' ζ : PairSample) (e f : Bool), (∀
      i, 10 * Hs ≤ S i ∧ S i ≤ Smax) → MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
      ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let _pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let _of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
        o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f (completion (scaledBox t r (scaleW μ r
          t) h D (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t)
          o ō) z' ζ)
      let _err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) oe.2) → ∀ W :
        OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ, optionValue μ t (k ^ 19) (respShift μ k
        t) pe J (primaryField ω) (auxField ω) W ≤ levelMin μ t (k ^ 19) pe J (primaryField
        (sampleOf e z)) + (((-Sstar + 1) * scaleR μ r t : ℝ) : EReal) → (∃ (l : Fin 2) (a₀ b₀ a₁
        b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f
        (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) ∧ ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ :
        ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f (primaryField ω) W l a₀ b₀
        a₁ b₁ a₂ b₂ a₃ b₃ → (∀ m : ℕ, b₁ ≤ m → m ≤ W.pre.length → |scaledY μ t (siteVertex (k ^
        19) (respShift μ k t) oe) r (W.pre.getVert m)| ≤ C₂) ∧ (∀ v ∈ W.mid.support, |scaledY μ t
        (siteVertex (k ^ 19) (respShift μ k t) oe) r v| ≤ C₂) ∧ (∀ m : ℕ, m ≤ a₂ → |scaledY μ t
        (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.post.getVert m)| ≤ C₂)

/-- The statement assumed as `h_restore_key_of_useful` in `splice_localization_of_inputs`. -/
private abbrev RestoreKeyOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ → ∀ C₂ : ℝ, 0 < C₂ →
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k :
      ℕ, k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q =
      respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k → (∀
      J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) *
      scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ /
      20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J
      y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)) (πw : (g : Bool) → Cls → FullWalk (k ^ 19)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m) (z z' ζ : PairSample) (e f : Bool), (∀
      i, 10 * Hs ≤ S i ∧ S i ≤ Smax) → MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
      ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
        o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f (completion (scaledBox t r (scaleW μ r
          t) h D (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t)
          o ō) z' ζ)
      let err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) oe.2) → ∀ W :
        OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ, optionValue μ t (k ^ 19) (respShift μ k
        t) pe J (primaryField ω) (auxField ω) W ≤ levelMin μ t (k ^ 19) pe J (primaryField
        (sampleOf e z)) + (((-Sstar + 1) * scaleR μ r t : ℝ) : EReal) → ∀ (l : Fin 2) (a₀ b₀ a₁ b₁
        a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f
        (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ → (∀ m : ℕ, b₁ ≤ m → m ≤ W.pre.length →
        |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.pre.getVert m)| ≤ C₂) ∧ (∀ v
        ∈ W.mid.support, |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r v| ≤ C₂) ∧ (∀ m
        : ℕ, m ≤ a₂ → |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.post.getVert
        m)| ≤ C₂) → ∃ R : FullWalk (k ^ 19) pf.m, (∀ y : Edge 1, InBands (k ^ 19) r oe y → (y ∈
        walkEdgeSet W.pre ∨ y ∈ walkEdgeSet W.post ↔ edgeShift (siteShift (k ^ 19) (respShift μ k
        t) oe of) y ∈ walkEdgeSet R.walk)) ∧ (∀ v ∈ R.walk.support, |scaledU (siteVertex (k ^ 19)
        (respShift μ k t) of) r v| ≤ 8 → |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) of) r
        v| ≤ D₀) ∧ walkCutHeight (k ^ 19) ((of.1 : ℤ) - ⌊h * r / (k ^ 19 : ℕ)⌋₊) R.walk =
        W.cutHeight (oe.1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊) + (of.2 - oe.2) * respShift μ k t ∧ (∀ σ : ℤ,
        (σ = 1 ∨ σ = -1) → |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) of) r (cutPoint (k
        ^ 19) of.1 R.walk) - scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (cutSite (k
        ^ 19) ((oe.1 : ℤ) + σ * ⌊h * r / (k ^ 19 : ℕ)⌋₊) (W.cutHeight ((oe.1 : ℤ) + σ * ⌊h * r /
        (k ^ 19 : ℕ)⌋₊).toNat))| ≤ err / scaleR μ r t) ∧ fullValue μ t (k ^ 19) pf (clsOf l)
        (primaryField (sampleOf f z)) R + levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z))
        + (((if clsOf l = J then 0 else ξ / 2) * scaleR μ r t - err : ℝ) : EReal) ≤ levelMin μ t
        (k ^ 19) pf (clsOf l) (primaryField (sampleOf f z)) + optionValue μ t (k ^ 19) (respShift
        μ k t) pe J (primaryField ω) (auxField ω) W + ((Sstar * scaleR μ r t : ℝ) : EReal)

/-- The conclusion of `splice_localization_of_inputs`. -/
private abbrev SpliceLocalizationOfInputsConclusion (μ : PtNorm 1) : Prop :=
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ B₀ : ℝ, 0 < B₀ → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
 ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k :
      ℕ, k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q =
      respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k → (∀
      J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) *
      scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ /
      20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J
      y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)) (πw : (g : Bool) → Cls → FullWalk (k ^ 19)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m) (z z' ζ : PairSample) (e f : Bool), (∀
      i, 10 * Hs ≤ S i ∧ S i ≤ Smax) → MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
      ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
        o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f (completion (scaledBox t r (scaleW μ r
          t) h D (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t)
          o ō) z' ζ)
    ShortConfined μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
        (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) (pairSite o ō e) ((pairSite o ō e).1 - ⌊h * r / (k ^
        19 : ℕ)⌋₊) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊) ((· + if e then (ō.2 - o.2) *
        respShift μ k t else 0) '' windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r
        t) (-1)) ((· + if e then (ō.2 - o.2) * respShift μ k t else 0) '' windowHeights t (k ^ 19)
        (respShift μ k t) o r h b (scaleW μ r t) 1) ((if e then edgeShift (siteShift (k ^ 19)
        (respShift μ k t) o ō) else Equiv.refl _) '' {x | |relHeight t (siteVertex (k ^ 19)
        (respShift μ k t) o) (edgeMidpoint x)| < D / 2 * scaleW μ r t}) ω ∧ (∀ J : Cls, |(levelMin
        μ t (k ^ 19) pe J (primaryField ω)).toReal - ((levelMin μ t (k ^ 19) pe J (primaryField
        (sampleOf e z))).toReal - (∑ i, S i) * scaleR μ r t)| ≤ scaleR μ r t)

/-- The proof of `splice_localization_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem splice_localization_of_inputs_core
    (h_upper_competitor_of_useful : UpperCompetitorOfUsefulInput)
    (h_row_hit_of_useful : RowHitOfUsefulInput)
    (h_restore_key_of_useful : RestoreKeyOfUsefulInput) (F :
        Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    SpliceLocalizationOfInputsConclusion μ := by
  unfold SpliceLocalizationOfInputsConclusion
  intro c₁ uStar hc₁ huStar huStar'
  obtain ⟨εU, hεU, hupper⟩ :=
    h_upper_competitor_of_useful F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  obtain ⟨εH, hεH, hhit⟩ :=
    h_row_hit_of_useful F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  obtain ⟨εR, hεR, hrestore⟩ :=
    h_restore_key_of_useful F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  refine ⟨min εU (min εH εR), lt_min hεU (lt_min hεH hεR), ?_⟩
  intro ε hε hεbar Cε hCε
  obtain ⟨lamU, hlamU, hupper⟩ := hupper ε hε (hεbar.trans_le (min_le_left ..)) Cε hCε
  obtain ⟨lamH, hlamH, hhit⟩ :=
    hhit ε hε (hεbar.trans_le ((min_le_right ..).trans (min_le_left ..))) Cε hCε
  obtain ⟨lamR, hlamR, hrestore⟩ :=
    hrestore ε hε (hεbar.trans_le ((min_le_right ..).trans (min_le_right ..))) Cε hCε
  refine ⟨min lamU (min lamH lamR), lt_min hlamU (lt_min hlamH hlamR), ?_⟩
  intro lam hlam hlam₀ h₀ hh₀ hh₀' B₀ hB₀ Cpl Bpl hCpl hBpl Z hZ D₁ hD₁
  obtain ⟨C, β, hC, hβ, DU, hupper⟩ :=
    hupper lam hlam (hlam₀.trans (min_le_left ..)) h₀ hh₀ hh₀' Cpl Bpl hCpl hBpl Z hZ D₁ hD₁
  obtain ⟨_, _, C₂, _, _, hC₂, DH, hhit⟩ :=
    hhit lam hlam (hlam₀.trans ((min_le_right ..).trans (min_le_left ..)))
      h₀ hh₀ hh₀' Cpl Bpl hCpl hBpl Z hZ D₁ hD₁
  obtain ⟨Cr, βr, hCr, hβr, DR, hrestore⟩ :=
    hrestore lam hlam (hlam₀.trans ((min_le_right ..).trans (min_le_right ..)))
      h₀ hh₀ hh₀' Cpl Bpl hCpl hBpl Z hZ D₁ hD₁ C₂ hC₂
  refine ⟨max DU (max DH DR), ?_⟩
  intro D₀ hD₀ hD₀'
  obtain ⟨DU, hupper⟩ := hupper D₀ ((le_max_left ..).trans hD₀) hD₀'
  obtain ⟨DH, hhit⟩ := hhit D₀ ((le_max_left ..).trans ((le_max_right ..).trans hD₀)) hD₀'
  obtain ⟨DR, hrestore⟩ := hrestore D₀ ((le_max_right ..).trans ((le_max_right ..).trans hD₀)) hD₀'
  refine ⟨max (max DU (max DH DR)) (4 * C₂ + 10), ?_⟩
  intro D hDbar hD'
  have hD := (le_max_left ..).trans hDbar
  have hDC₂ : C₂ < D / 2 := by
    have := (le_max_right ..).trans hDbar
    linarith only [this, hC₂]
  obtain ⟨HU, hupper⟩ := hupper D ((le_max_left ..).trans hD) hD'
  obtain ⟨HH, hhit⟩ := hhit D ((le_max_left ..).trans ((le_max_right ..).trans hD)) hD'
  obtain ⟨HR, hrestore⟩ := hrestore D ((le_max_right ..).trans ((le_max_right ..).trans hD)) hD'
  refine ⟨max HU (max HH HR), ?_⟩
  intro Hs hHs ξ hξ hξ'
  obtain ⟨bU, hbU, hupper⟩ := hupper Hs ((le_max_left ..).trans hHs) ξ hξ hξ'
  obtain ⟨bH, hbH, hhit⟩ := hhit Hs ((le_max_left ..).trans ((le_max_right ..).trans hHs)) ξ hξ hξ'
  obtain ⟨bR, hbR, hrestore⟩ :=
    hrestore Hs ((le_max_right ..).trans ((le_max_right ..).trans hHs)) ξ hξ hξ'
  obtain ⟨bE, hbE, herror⟩ := splice_error_thresholds hC hβ hCr hβr hξ
  refine ⟨min (min bU bH) (min bR bE), lt_min (lt_min hbU hbH) (lt_min hbR hbE), ?_⟩
  intro b hb hbbar hb' ξ' hξp hξp'
  obtain ⟨aU, haU, hupper⟩ := hupper b hb (hbbar.trans ((min_le_left ..).trans (min_le_left ..)))
    hb' ξ' hξp hξp'
  obtain ⟨aH, haH, hhit⟩ := hhit b hb (hbbar.trans ((min_le_left ..).trans (min_le_right ..))) hb'
    ξ' hξp hξp'
  obtain ⟨aR, haR, hrestore⟩ := hrestore b hb (hbbar.trans ((min_le_right ..).trans (min_le_left
    ..))) hb' ξ' hξp hξp'
  obtain ⟨aE, haE, haE', herror⟩ :=
    (herror b hb (hbbar.trans ((min_le_right ..).trans (min_le_right ..)))).2 ξ' hξp
  refine ⟨min (min aU aH) (min aR aE), lt_min (lt_min haU haH) (lt_min haR haE), ?_⟩
  intro h εv hh hhbar hh' hdyadic hεv hεvbar Smax
  obtain ⟨j, hj⟩ := hdyadic
  obtain ⟨kD, hkD⟩ := upper_mark_dyadic_offsets h₀ hh₀ hh₀' j
  obtain ⟨kU, hupper⟩ := hupper h εv hh (hhbar.trans ((min_le_left ..).trans (min_le_left ..)))
    hh' ⟨j, hj⟩ hεv (hεvbar.trans ((min_le_left ..).trans (min_le_left ..))) Smax
  obtain ⟨kH, hhit⟩ := hhit h εv hh (hhbar.trans ((min_le_left ..).trans (min_le_right ..)))
    hh' ⟨j, hj⟩ hεv (hεvbar.trans ((min_le_left ..).trans (min_le_right ..))) Smax
  obtain ⟨kR, hrestore⟩ := hrestore h εv hh (hhbar.trans ((min_le_right ..).trans (min_le_left ..)))
    hh' ⟨j, hj⟩ hεv (hεvbar.trans ((min_le_right ..).trans (min_le_left ..))) Smax
  obtain ⟨kE, hscale⟩ := eventually_atTop.mp
    (splice_mark_bounds F hU P hP μ hμ h₀ B₀ Cpl Bpl aE hh₀ hh₀' hCpl haE)
  refine ⟨max (max (max kU kH) (max kR kE)) kD, ?_⟩
  intro k hk t ht r hr x hx pr hpr hm hm' hgrp hsize horder hprice hzero o ho ō hō S box πw z z' ζ
    e f hS hF
  have hkD := hkD k ((le_max_right ..).trans hk)
  replace hk := (le_max_left ..).trans hk
  have hkU := (le_max_left kU kH).trans ((le_max_left ..).trans hk)
  have hkH := (le_max_right kU kH).trans ((le_max_left ..).trans hk)
  have hkR := (le_max_left kR kE).trans ((le_max_right ..).trans hk)
  have hkE := (le_max_right kR kE).trans ((le_max_right ..).trans hk)
  have hU' := hupper k hkU t ht r hr x hx pr hpr hm hm' hgrp hsize horder hprice hzero o ho ō hō S
    box πw z z' ζ e f hS hF
  have hH' := hhit k hkH t ht r hr x hx pr hpr hm hm' hgrp hsize horder hprice hzero o ho ō hō S
    box πw z z' ζ e f hS hF
  have hR' := hrestore k hkR t ht r hr x hx pr hpr hm hm' hgrp hsize horder hprice hzero o ho ō hō
    S box πw z z' ζ e f hS hF
  dsimp only at hU' hH' hR' ⊢
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  let pb := pairProblem pr (refProblem μ t (h₀ / 100) k)
  let os := pairSite o ō
  let Q := scaleR μ r t
  let g := (∑ i, S i) * Q
  let A := siteShift L d o ō
  let Cbox := scaledBox t r (scaleW μ r t) 1 D (siteVertex L d o)
  let Hbox := scaledBox t r (scaleW μ r t) h D (siteVertex L d o)
  let ω := assignment Cbox A e f (completion Hbox A z' ζ)
  let M := fun g J => levelMin μ t L (pb g) J (primaryField (sampleOf g z))
  obtain ⟨hk₂, hsc⟩ := hscale k hkE
  obtain ⟨hQ, hWpos, hlag, hπslack, hπoffset, hratio, hsites⟩ := hsc t ht r hr
  have hL : 1 ≤ L := Nat.pow_pos (by omega : 0 < k)
  have harg : h + εv + (L : ℝ) / r ≤ 3 * aE := by
    have hhE := hhbar.trans ((min_le_right ..).trans (min_le_right ..))
    have hεvE := hεvbar.trans ((min_le_right ..).trans (min_le_right ..))
    have hrE : (L : ℝ) / r ≤ aE := by simpa only [L, Nat.cast_pow] using hratio
    linarith only [hhE, hεvE, hrE]
  obtain ⟨hE, hEr⟩ := herror _ (by positivity) harg
  have hη : min (min ξ ξ') (min b 1) / 20 ≤ 1 := by
    have := (min_le_right (min ξ ξ') (min b 1)).trans (min_le_right b 1)
    linarith
  have hEU : C * (h + εv + (L : ℝ) / r) ^ β * Q ≤ Q :=
    mul_le_of_le_one_left hQ.le (hE.trans hη)
  have hER : Cr * (h + εv + (L : ℝ) / r) ^ βr * Q ≤ Q :=
    mul_le_of_le_one_left hQ.le (hEr.trans hη)
  have hs : ∀ g, (os g).1 < (pb g).m := by
    intro g
    cases g
    · exact Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp ho).1).1
    · exact Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hō).1).1
  have hsample (g : Bool) := (hF.1.1 g).2.1
  have hM (g : Bool) (J : Cls) : M g J = ((M g J).toReal : EReal) :=
    (EReal.coe_toReal (hsample g J).2.2 (hsample g J).2.1).symm
  have hcomplete := (hF.2.2.2.2.1 e f).2.1
  obtain ⟨n, q, hrs, hq⟩ := hkD r hr
  change (r : ℝ) = 2 * (n : ℝ) * (L : ℝ) at hrs
  rw [← hj] at hq
  change h * r = (2 : ℝ) ^ q * (L : ℝ) at hq
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast hL
  have hrpos : 0 < (r : ℝ) := by
    have := hq.symm ▸ (show 0 < (2 : ℝ) ^ q * (L : ℝ) by positivity)
    exact pos_of_mul_pos_right this hh.le
  let s := ⌊h * r / (L : ℝ)⌋₊
  have hsd : s = 2 ^ q := by
    dsimp only [s]
    rw [hq, mul_div_cancel_right₀ _ hLpos.ne', ← show ((2 : ℕ) : ℝ) = 2 from rfl,
      ← Nat.cast_pow, Nat.floor_natCast]
  have hs₁ : 1 ≤ s := by rw [hsd]; exact Nat.pow_pos (by decide)
  have hsr : (s : ℝ) * L = h * r := by rw [hsd, Nat.cast_pow, Nat.cast_ofNat, hq]
  have hn : 1 ≤ n := by
    by_contra hn
    obtain rfl : n = 0 := by omega
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hrs
    exact hrpos.ne' hrs
  have hLr : (L : ℝ) ≤ r := by
    rw [hrs]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 2 * n by linarith only [hnR]) hLpos.le
  have hsites' (g : Bool) : 8 * (r : ℝ) ≤ (os g).1 * (L : ℝ) ∧
      (os g).1 * (L : ℝ) + 8 * r ≤ (pb g).m * (L : ℝ) := by
    cases g
    · simpa only [L, Nat.cast_pow, os, pb, pairSite, pairProblem, Bool.false_eq_true, ite_false,
      ite_true, refProblem] using hsites _ _ o ho
    · simpa only [L, Nat.cast_pow, os, pb, pairSite, pairProblem, Bool.false_eq_true, ite_false,
      ite_true, refProblem] using hsites _ _ ō hō
  have hwc (g : Bool) := splice_window_cut_bounds (show 0 < L from hL) (os g)
    hLr hh.le (hh'.le.trans (by norm_num)) hs₁ (hsites' g).1 (hsites' g).2
  let η := min (min ξ ξ') (min b 1) / 20
  have hηξ : η ≤ ξ / 20 := by
    exact div_le_div_of_nonneg_right ((min_le_left ..).trans (min_le_left ..)) (by norm_num)
  have hηξ' : η ≤ ξ' / 20 := by
    exact div_le_div_of_nonneg_right ((min_le_left ..).trans (min_le_right ..)) (by norm_num)
  have hηb : η ≤ b / 20 := by
    exact div_le_div_of_nonneg_right ((min_le_right ..).trans (min_le_left ..)) (by norm_num)
  have hη₁ : η ≤ 1 / 20 := by
    exact div_le_div_of_nonneg_right ((min_le_right ..).trans (min_le_right ..)) (by norm_num)
  have hlag' : 4 * lagWindow μ t B₀ (k ^ 20) L ≤ η * Q :=
    hlag.trans (mul_le_mul_of_nonneg_right haE' hQ.le)
  have herrU : C * (h + εv + (L : ℝ) / r) ^ β * Q ≤ η * Q :=
    mul_le_mul_of_nonneg_right hE hQ.le
  have herrR : Cr * (h + εv + (L : ℝ) / r) ^ βr * Q ≤ η * Q :=
    mul_le_mul_of_nonneg_right hEr hQ.le
  have hupper' (J : Cls) : ∃ V : FullWalk L (pb e).m,
      fullValue μ t L (pb e) J (primaryField ω) V ≤
        (((M e J).toReal - g + C * (h + εv + (L : ℝ) / r) ^ β * Q : ℝ) : EReal) := by
    obtain ⟨V, hV⟩ := (hU' J).1
    refine ⟨V, ?_⟩
    change fullValue μ t L (pb e) J (primaryField ω) V ≤
      M e J + ((-g + C * (h + εv + (L : ℝ) / r) ^ β * Q : ℝ) : EReal) at hV
    rw [hM e J, ← EReal.coe_add] at hV
    exact hV.trans_eq (congrArg (fun x : ℝ => (x : EReal)) (by ring))
  exact @splice_confined_and_minimum_drop F inferInstance hU P inferInstance hP μ hμ c₁ uStar ε Cε
    lam h₀ B₀ Cpl Bpl Z D₁ C β C₂ Cr βr D₀ hD₀' D hDC₂ Hs ξ hξ b hb ξ' hξp hξp' aE haE' h εv hh' k
    t ht r pr o ō S box πw z z' ζ e f hF hH' hR' hQ hWpos hπslack hπoffset hL hEU hER hs hsample
    hM hcomplete n q hrs hLpos hrpos hsr hwc hηξ hηξ' hηb hη₁ hlag' herrU herrR hupper'

/-- Confinement and the matching-frame minimum drop, with the three cost and restoration inputs
explicit.
-/
theorem splice_localization_of_inputs
    (h_upper_competitor_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k :
      ℕ, k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q =
      respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k → (∀
      J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) *
      scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ /
      20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J
      y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)) (πw : (g : Bool) → Cls → FullWalk (k ^ 19)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m) (z z' ζ : PairSample) (e f : Bool), (∀
      i, 10 * Hs ≤ S i ∧ S i ≤ Smax) → MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
      ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let _pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let _of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
        o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f (completion (scaledBox t r (scaleW μ r
          t) h D (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t)
          o ō) z' ζ)
      let err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ J : Cls, (∃ W : FullWalk (k ^ 19) pe.m, fullValue μ t (k ^ 19) pe J (primaryField ω) W ≤
        levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) + ((-(Sstar * scaleR μ r t) + err
        : ℝ) : EReal)) ∧ ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ w ∈ windowHeights t (k ^ 19) (respShift μ k
        t) oe r h b (scaleW μ r t) σ, ∃ W : FullWalk (k ^ 19) pe.m, walkCutHeight (k ^ 19) ((oe.1
        : ℤ) + σ * ⌊h * r / (k ^ 19 : ℕ)⌋₊) W.walk = w ∧ fullValue μ t (k ^ 19) pe J (primaryField
        ω) W ≤ levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z)) + ((-(Sstar * scaleR μ r
        t) + C * b ^ β * scaleR μ r t + err : ℝ) : EReal))
    (h_row_hit_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∃ C β C₂ : ℝ, 0 < C ∧ 0 < β ∧ 0 < C₂ ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar :
      ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k :
      ℕ, k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q =
      respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k → (∀
      J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) *
      scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ /
      20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J
      y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)) (πw : (g : Bool) → Cls → FullWalk (k ^ 19)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m) (z z' ζ : PairSample) (e f : Bool), (∀
      i, 10 * Hs ≤ S i ∧ S i ≤ Smax) → MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
      ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let _pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let _of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
        o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f (completion (scaledBox t r (scaleW μ r
          t) h D (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t)
          o ō) z' ζ)
      let _err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) oe.2) → ∀ W :
        OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ, optionValue μ t (k ^ 19) (respShift μ k
        t) pe J (primaryField ω) (auxField ω) W ≤ levelMin μ t (k ^ 19) pe J (primaryField
        (sampleOf e z)) + (((-Sstar + 1) * scaleR μ r t : ℝ) : EReal) → (∃ (l : Fin 2) (a₀ b₀ a₁
        b₁ a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f
        (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) ∧ ∀ (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ :
        ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f (primaryField ω) W l a₀ b₀
        a₁ b₁ a₂ b₂ a₃ b₃ → (∀ m : ℕ, b₁ ≤ m → m ≤ W.pre.length → |scaledY μ t (siteVertex (k ^
        19) (respShift μ k t) oe) r (W.pre.getVert m)| ≤ C₂) ∧ (∀ v ∈ W.mid.support, |scaledY μ t
        (siteVertex (k ^ 19) (respShift μ k t) oe) r v| ≤ C₂) ∧ (∀ m : ℕ, m ≤ a₂ → |scaledY μ t
        (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.post.getVert m)| ≤ C₂))
    (h_restore_key_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ → ∀ C₂ : ℝ, 0 < C₂ →
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k :
      ℕ, k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q =
      respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k → (∀
      J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) *
      scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ /
      20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J
      y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)) (πw : (g : Bool) → Cls → FullWalk (k ^ 19)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m) (z z' ζ : PairSample) (e f : Bool), (∀
      i, 10 * Hs ≤ S i ∧ S i ≤ Smax) → MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
      ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
      let oe := pairSite o ō e
      let of := pairSite o ō f
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
        o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f (completion (scaledBox t r (scaleW μ r
          t) h D (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t)
          o ō) z' ζ)
      let err := C * (h + εv + ((k ^ 19 : ℕ) : ℝ) / r) ^ β * scaleR μ r t
      let Sstar := ∑ i, S i
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) oe.2) → ∀ W :
        OptionWalk (k ^ 19) (respShift μ k t) pe.m oe.1 κ, optionValue μ t (k ^ 19) (respShift μ k
        t) pe J (primaryField ω) (auxField ω) W ≤ levelMin μ t (k ^ 19) pe J (primaryField
        (sampleOf e z)) + (((-Sstar + 1) * scaleR μ r t : ℝ) : EReal) → ∀ (l : Fin 2) (a₀ b₀ a₁ b₁
        a₂ b₂ a₃ b₃ : ℕ), IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f
        (primaryField ω) W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ → (∀ m : ℕ, b₁ ≤ m → m ≤ W.pre.length →
        |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.pre.getVert m)| ≤ C₂) ∧ (∀ v
        ∈ W.mid.support, |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r v| ≤ C₂) ∧ (∀ m
        : ℕ, m ≤ a₂ → |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (W.post.getVert
        m)| ≤ C₂) → ∃ R : FullWalk (k ^ 19) pf.m, (∀ y : Edge 1, InBands (k ^ 19) r oe y → (y ∈
        walkEdgeSet W.pre ∨ y ∈ walkEdgeSet W.post ↔ edgeShift (siteShift (k ^ 19) (respShift μ k
        t) oe of) y ∈ walkEdgeSet R.walk)) ∧ (∀ v ∈ R.walk.support, |scaledU (siteVertex (k ^ 19)
        (respShift μ k t) of) r v| ≤ 8 → |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) of) r
        v| ≤ D₀) ∧ walkCutHeight (k ^ 19) ((of.1 : ℤ) - ⌊h * r / (k ^ 19 : ℕ)⌋₊) R.walk =
        W.cutHeight (oe.1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊) + (of.2 - oe.2) * respShift μ k t ∧ (∀ σ : ℤ,
        (σ = 1 ∨ σ = -1) → |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) of) r (cutPoint (k
        ^ 19) of.1 R.walk) - scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) oe) r (cutSite (k
        ^ 19) ((oe.1 : ℤ) + σ * ⌊h * r / (k ^ 19 : ℕ)⌋₊) (W.cutHeight ((oe.1 : ℤ) + σ * ⌊h * r /
        (k ^ 19 : ℕ)⌋₊).toNat))| ≤ err / scaleR μ r t) ∧ fullValue μ t (k ^ 19) pf (clsOf l)
        (primaryField (sampleOf f z)) R + levelMin μ t (k ^ 19) pe J (primaryField (sampleOf e z))
        + (((if clsOf l = J then 0 else ξ / 2) * scaleR μ r t - err : ℝ) : EReal) ≤ levelMin μ t
        (k ^ 19) pf (clsOf l) (primaryField (sampleOf f z)) + optionValue μ t (k ^ 19) (respShift
        μ k t) pe J (primaryField ω) (auxField ω) W + ((Sstar * scaleR μ r t : ℝ) : EReal)) (F :
        Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ B₀ : ℝ, 0 < B₀ → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
 ∃ D₀bar : ℝ, ∀ D₀ : ℝ, D₀bar ≤ D₀ → D₁ ≤ D₀ → ∃ Dbar : ℝ,
    ∀ D : ℝ, Dbar ≤ D → D₀ + 2 ≤ D → ∃ Hbar : ℝ, ∀ Hs : ℝ, Hbar ≤ Hs →
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar → b < 1 / 4 →
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h εv : ℝ, 0 < h → h ≤ hbar →
    h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) → 0 < εv → εv ≤ hbar → ∀ Smax : ℝ, ∃ k₀ : ℕ, ∀ k :
      ℕ, k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q =
      respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k → (∀
      J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) *
      scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ /
      20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J
      y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∀ (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1)) (πw : (g : Bool) → Cls → FullWalk (k ^ 19)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m) (z z' ζ : PairSample) (e f : Bool), (∀
      i, 10 * Hs ≤ S i ∧ S i ≤ Smax) → MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
      ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f →
      let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
      let ω := assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t)
        o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f (completion (scaledBox t r (scaleW μ r
          t) h D (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t)
          o ō) z' ζ)
    ShortConfined μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
        (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) (pairSite o ō e) ((pairSite o ō e).1 - ⌊h * r / (k ^
        19 : ℕ)⌋₊) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊) ((· + if e then (ō.2 - o.2) *
        respShift μ k t else 0) '' windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r
        t) (-1)) ((· + if e then (ō.2 - o.2) * respShift μ k t else 0) '' windowHeights t (k ^ 19)
        (respShift μ k t) o r h b (scaleW μ r t) 1) ((if e then edgeShift (siteShift (k ^ 19)
        (respShift μ k t) o ō) else Equiv.refl _) '' {x | |relHeight t (siteVertex (k ^ 19)
        (respShift μ k t) o) (edgeMidpoint x)| < D / 2 * scaleW μ r t}) ω ∧ (∀ J : Cls, |(levelMin
        μ t (k ^ 19) pe J (primaryField ω)).toReal - ((levelMin μ t (k ^ 19) pe J (primaryField
        (sampleOf e z))).toReal - (∑ i, S i) * scaleR μ r t)| ≤ scaleR μ r t) :=
  splice_localization_of_inputs_core h_upper_competitor_of_useful h_row_hit_of_useful
    h_restore_key_of_useful F hU P hP μ hμ

end FPPCurvature
