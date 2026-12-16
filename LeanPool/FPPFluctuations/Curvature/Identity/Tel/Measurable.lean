/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint measurability of the layer replacements and of the site contributions (pl:3372–3458). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem tel_measurableSet_labelOne (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (i : ℕ) (y : ℤ) :
    MeasurableSet {q : Config 1 × ℝ | LabelOne μ t L pr q.1 i q.2 y} := by
  by_cases hi : i = 0
  · simpa only [LabelOne, hi, ne_eq, true_and, not_true_eq_false, false_and, or_false] using
      (MeasurableSet.const (α := Config 1 × ℝ) (y ≤ initCutoff pr))
  · simpa only [LabelOne, hi, ne_eq, false_and, not_false_eq_true, true_and, false_or,
    Function.comp_apply, Pi.add_apply] using
      measurableSet_lt ((measurable_arrival μ t L pr .A i y).comp measurable_fst)
        (((measurable_arrival μ t L pr .B i y).comp measurable_fst).add
          measurable_snd.coe_real_ereal)

theorem tel_measurable_cutoff (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (i : ℕ) :
    Measurable (fun q : Config 1 × ℝ => cutoff μ t L pr q.1 i q.2) := by
  classical
  by_cases hi : i = 0
  · simpa only [cutoff, ite_eq_left hi] using (measurable_const : Measurable (fun _ : Config 1 × ℝ
    => ((initCutoff pr : ℝ) : EReal)))
  · have heq (q : Config 1 × ℝ) :
        cutoff μ t L pr q.1 i q.2 =
          ⨆ y : ℤ, if LabelOne μ t L pr q.1 i q.2 y then ((y : ℝ) : EReal) else ⊥ := by
      rw [cutoff, ite_eq_right hi]
      refine le_antisymm (sSup_le ?_) (iSup_le ?_)
      · rintro _ ⟨y, hy, rfl⟩
        have h := le_iSup (fun w : ℤ =>
          if LabelOne μ t L pr q.1 i q.2 w then ((w : ℝ) : EReal) else ⊥) y
        rwa [ite_eq_left hy] at h
      · intro y
        split_ifs with hy
        · exact le_sSup ⟨y, hy, rfl⟩
        · exact bot_le
    simp_rw [heq]
    exact Measurable.iSup fun y =>
      Measurable.ite (tel_measurableSet_labelOne μ t L pr i y) measurable_const measurable_const

theorem tel_measurable_truncCut (n : ℕ) : Measurable (truncCut n) := by
  unfold truncCut
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_id)

private theorem tel_measurable_classMin (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (i : ℕ) (y : ℤ) :
    Measurable (fun q : Config 1 × ℝ => classMin μ t L pr q.1 i q.2 y) :=
  ((measurable_arrival μ t L pr .A i y).comp measurable_fst).min
    (((measurable_arrival μ t L pr .B i y).comp measurable_fst).add measurable_snd.coe_real_ereal)

private theorem tel_measurable_displaced_height (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (pr : LayerProblem) (i : ℕ) (y : ℤ) :
    Measurable (fun q : Config 1 × ℝ => y - labelShift μ t L d pr q.1 i q.2 y) := by
  classical
  unfold labelShift
  simp_rw [sub_ite]
  exact Measurable.ite (tel_measurableSet_labelOne μ t L pr i y) measurable_const measurable_const

private theorem tel_measurable_at_height {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {h : α → ℤ} (hh : Measurable h) {f : ℤ → α → β} (hf : ∀ y, Measurable (f y)) :
    Measurable (fun a => f (h a) a) := by
  intro s hs
  rw [show (fun a => f (h a) a) ⁻¹' s =
      ⋃ y : ℤ, h ⁻¹' {y} ∩ f y ⁻¹' s by
    ext a
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun ha => ⟨h a, rfl, ha⟩, fun ⟨y, hy, ha⟩ => hy ▸ ha⟩]
  exact MeasurableSet.iUnion fun y => (hh (measurableSet_singleton y)).inter (hf y hs)

theorem tel_measurable_dispMin (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (pr : LayerProblem) (i : ℕ) :
    Measurable (fun q : Config 1 × ℝ => dispMin μ t L d pr q.1 i q.2) :=
  Measurable.iInf fun y => (tel_measurable_classMin μ t L pr i y).add
    (tel_measurable_at_height (tel_measurable_displaced_height μ t L d pr i y)
      fun w => (measurable_continuation μ t L pr i w).comp measurable_fst)

theorem tel_measurable_modLayer {α : Type*} [MeasurableSpace α]
    (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ) {z : α → EReal} {ω aux : α → Config 1}
    (hz : Measurable z) (hω : Measurable ω) (haux : Measurable aux) :
    Measurable (fun a => modLayer L t d i (z a) (ω a) (aux a)) := by
  classical
  apply Measurable.of_eval
  intro e
  by_cases he : InLayer L i e
  · simp only [modLayer, ite_eq_left he]
    have hbelow (f : Edge 1) :
        MeasurableSet {a | BelowCutoff L t i (z a) f} :=
      measurableSet_le measurable_const (hz.add_const _)
    exact Measurable.ite (hbelow _) ((measurable_pi_apply _).comp hω)
      (Measurable.ite (hbelow _) ((measurable_pi_apply _).comp haux)
        ((measurable_pi_apply _).comp hω))
  · simp only [modLayer, ite_eq_right he]
    exact (measurable_pi_apply _).comp hω

private theorem tel_measurable_primary_lag :
    Measurable (fun q : RSample × ℝ => (primaryField q.1, q.2)) :=
  (measurable_primaryField.comp measurable_fst).prodMk measurable_snd

private theorem tel_measurable_lagModField (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr : LayerProblem) (i : ℕ) :
    Measurable (fun q : RSample × ℝ => lagModField μ t L d n pr q.1 i q.2) :=
  tel_measurable_modLayer L t d i
    ((tel_measurable_truncCut n).comp ((tel_measurable_cutoff μ t L pr i).comp
      tel_measurable_primary_lag))
    (measurable_primaryField.comp measurable_fst) (measurable_auxField.comp measurable_fst)

theorem tel_measurable_vPlus (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (i : ℕ) :
    Measurable (fun q : RSample × ℝ => vPlus μ t L d pr q.1 i q.2) := by
  unfold vPlus
  change Measurable ((fun q : Config 1 × ℝ => dispMin μ t L d pr q.1 (i + 1) q.2) ∘
    (fun q : RSample × ℝ => (primaryField q.1, q.2)))
  exact (tel_measurable_dispMin μ t L d pr (i + 1)).comp tel_measurable_primary_lag

theorem tel_measurable_vMinus (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (i : ℕ) :
    Measurable (fun q : RSample × ℝ => vMinus μ t L d n pr q.1 i q.2) := by
  unfold vMinus
  refine Measurable.iInf fun y => Measurable.iInf fun w => ?_
  have hc : Measurable (fun q : RSample × ℝ => classMin μ t L pr (primaryField q.1) i q.2 y) :=
    (tel_measurable_classMin μ t L pr i y).comp tel_measurable_primary_lag
  have hh : Measurable (fun q : RSample × ℝ => y - labelShift μ t L d pr (primaryField q.1) i q.2
    y) :=
    (tel_measurable_displaced_height μ t L d pr i y).comp tel_measurable_primary_lag
  have hk (z : ℤ) :
      Measurable (fun q : RSample × ℝ => layerKernel μ t L i (lagModField μ t L d n pr q.1 i q.2) z
        w) :=
    (measurable_layerKernel μ t L i z w).comp (tel_measurable_lagModField μ t L d n pr i)
  have ht : Measurable (fun q : RSample × ℝ => continuation μ t L pr (primaryField q.1) (i + 1) w)
    :=
    (measurable_continuation μ t L pr (i + 1) w).comp (measurable_primaryField.comp measurable_fst)
  exact (hc.add (tel_measurable_at_height hh hk)).add ht

/-- Joint measurability of the layer increment in the sample and lag. -/
theorem measurable_dStar_uncurry (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (i : ℕ) :
    Measurable (fun q : RSample × ℝ => dStar μ t L d n pr q.1 i q.2) :=
  (tel_measurable_vPlus μ t L d pr i).ereal_toReal.sub
    (tel_measurable_vMinus μ t L d n pr i).ereal_toReal

private theorem tel_measurableSet_finiteEReal {α : Type*} [MeasurableSpace α] {f : α → EReal}
    (hf : Measurable f) : MeasurableSet {a | f a ≠ ⊤ ∧ f a ≠ ⊥} :=
  (measurableSet_eq_fun hf measurable_const).compl.inter
    (measurableSet_eq_fun hf measurable_const).compl

private theorem tel_measurableSet_contribOK (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr : LayerProblem) (bL : ℝ) (o : Site) :
    MeasurableSet {q : RSample × ℝ | ContribOK μ t L d n pr bL q.1 o q.2} := by
  let primary (q : RSample × ℝ) := primaryField q.1
  have hp : Measurable primary := measurable_primaryField.comp measurable_fst
  have harr (J : Cls) (i : ℕ) (y : ℤ) :
      Measurable (fun q : RSample × ℝ => arrival μ t L pr J (primary q) i y) :=
    (measurable_arrival μ t L pr J i y).comp hp
  have hlev (J : Cls) : Measurable (fun q : RSample × ℝ => levelMin μ t L pr J (primary q)) :=
    (measurable_levelMin μ t L pr J).comp hp
  have hcont (y : ℤ) :
      Measurable (fun q : RSample × ℝ => continuation μ t L pr (primary q) o.1 y) :=
    (measurable_continuation μ t L pr o.1 y).comp hp
  have hsep (i : ℕ) : MeasurableSet {q : RSample × ℝ | ∀ y : ℤ,
      arrival μ t L pr .A (primary q) i y ≠ arrival μ t L pr .B (primary q) i y + (q.2 : EReal)} :=
        by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      (measurableSet_eq_fun (harr .A i y) ((harr .B i y).add measurable_snd.coe_real_ereal)).compl
  have hcut : Measurable (fun q : RSample × ℝ => cutoff μ t L pr (primary q) o.1 q.2) :=
    (tel_measurable_cutoff μ t L pr o.1).comp tel_measurable_primary_lag
  have hpos (J : Cls) (y : ℤ) : MeasurableSet {q : RSample × ℝ |
      arrival μ t L pr J (primary q) o.1 y + continuation μ t L pr (primary q) o.1 y ≤
        levelMin μ t L pr J (primary q) + (bL : EReal)} :=
    measurableSet_le ((harr J o.1 y).add (hcont y)) ((hlev J).add_const _)
  have hlag : Measurable (fun q : RSample × ℝ => lagMin μ t L pr (primary q) q.2) :=
    (hlev .A).min ((hlev .B).add measurable_snd.coe_real_ereal)
  have hvp := tel_measurable_vPlus μ t L d pr o.1
  have hvm := tel_measurable_vMinus μ t L d n pr o.1
  unfold ContribOK
  rw [Set.ofPred_and, Set.ofPred_exists]
  refine MeasurableSet.inter (MeasurableSet.iUnion fun z => ?_) ?_
  · have hm : MeasurableSet {q : RSample × ℝ | cutoff μ t L pr (primary q) o.1 q.2 =
        ((z : ℝ) : EReal)} := measurableSet_eq_fun hcut measurable_const
    simp only [Set.ofPred_and]
    refine (MeasurableSet.const _).inter (hm.inter ?_)
    exact (hsep o.1).inter ((hsep (o.1 + 1)).inter ((hpos .A z).inter (hpos .B (z + 1))))
  · let V (q : RSample × ℝ) := lagMin μ t L pr (primary q) q.2
    let A (q : RSample × ℝ) := vPlus μ t L d pr q.1 o.1 q.2
    let B (q : RSample × ℝ) := vMinus μ t L d n pr q.1 o.1 q.2
    change MeasurableSet {q | ∃ r rp rm : ℝ, V q = (r : EReal) ∧ A q = (rp : EReal) ∧
      B q = (rm : EReal) ∧ |rp - r| ≤ bL ∧ |rm - r| ≤ bL}
    have hiff (q : RSample × ℝ) :
        (∃ r rp rm : ℝ, V q = (r : EReal) ∧ A q = (rp : EReal) ∧ B q = (rm : EReal) ∧
          |rp - r| ≤ bL ∧ |rm - r| ≤ bL) ↔
        (V q ≠ ⊤ ∧ V q ≠ ⊥) ∧ (A q ≠ ⊤ ∧ A q ≠ ⊥) ∧ (B q ≠ ⊤ ∧ B q ≠ ⊥) ∧
          |(A q).toReal - (V q).toReal| ≤ bL ∧ |(B q).toReal - (V q).toReal| ≤ bL := by
      constructor
      · rintro ⟨r, rp, rm, hV, hA, hB, hAp, hBp⟩
        rw [hV, hA, hB]
        simp only [EReal.toReal_coe]
        exact ⟨⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
          ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, hAp, hBp⟩
      · rintro ⟨hV, hA, hB, hAp, hBp⟩
        exact ⟨_, _, _, (EReal.coe_toReal hV.1 hV.2).symm, (EReal.coe_toReal hA.1 hA.2).symm,
          (EReal.coe_toReal hB.1 hB.2).symm, hAp, hBp⟩
    simp_rw [hiff]
    exact (tel_measurableSet_finiteEReal hlag).inter ((tel_measurableSet_finiteEReal hvp).inter
      ((tel_measurableSet_finiteEReal hvm).inter
        ((measurableSet_le (by simpa only [Real.norm_eq_abs] using (hvp.ereal_toReal.sub
          hlag.ereal_toReal).norm) measurable_const).inter
          (measurableSet_le (by simpa only [Real.norm_eq_abs] using (hvm.ereal_toReal.sub
            hlag.ereal_toReal).norm) measurable_const))))

private theorem tel_measurable_siteR (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr : LayerProblem) (bL : ℝ) (o : Site) :
    Measurable (fun q : RSample × ℝ => siteR μ t L d n pr bL q.1 o q.2) := by
  let shift (q : RSample × ℝ) := (q.1, levelGap μ t L pr (primaryField q.1) + q.2)
  have hgap : Measurable (fun ω : RSample => levelGap μ t L pr (primaryField ω)) := by
    unfold levelGap
    exact ((measurable_levelMin μ t L pr .A).ereal_toReal.sub
      (measurable_levelMin μ t L pr .B).ereal_toReal).comp measurable_primaryField
  have hs : Measurable shift :=
    measurable_fst.prodMk ((hgap.comp measurable_fst).add measurable_snd)
  have hcond : MeasurableSet (shift ⁻¹' {q | ContribOK μ t L d n pr bL q.1 o q.2}) :=
    hs (tel_measurableSet_contribOK μ t L d n pr bL o)
  have hstar : Measurable (fun q => dStar μ t L d n pr (shift q).1 o.1 (shift q).2) :=
    (measurable_dStar_uncurry μ t L d n pr o.1).comp hs
  unfold siteR
  exact Measurable.ite hcond hstar measurable_const

private theorem tel_measurable_intervalIntegral {α : Type*} [MeasurableSpace α]
    {f : α × ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    Measurable (fun x => ∫ y in a..b, f (x, y)) := by
  unfold intervalIntegral
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable.sub
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc b a))).measurable

/-- Measurability of the signed and absolute integrated contributions at a site. -/
theorem measurable_siteX (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ) (o : Site)
  :
    Measurable (fun ω : RSample => siteX μ t L d n pr bL ω o) ∧
      Measurable (fun ω : RSample => siteXabs μ t L d n pr bL ω o) := by
  unfold siteX siteXabs
  have hr := tel_measurable_siteR μ t L d n pr bL o
  have habs : Measurable (fun q : RSample × ℝ => |siteR μ t L d n pr bL q.1 o q.2|) := by
    simpa only [Real.norm_eq_abs] using Measurable.norm hr
  exact ⟨(tel_measurable_intervalIntegral hr _ _).const_mul _,
    (tel_measurable_intervalIntegral habs _ _).const_mul _⟩


end FPPCurvature
