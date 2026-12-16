/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Sites
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Linarith

/-! Localizing the lag integrals to the cut cells (pl:4371–4376). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem mass_measurableSet_finiteEReal {α : Type*} [MeasurableSpace α] {f : α → EReal}
    (hf : Measurable f) : MeasurableSet {a | f a ≠ ⊤ ∧ f a ≠ ⊥} :=
  (measurableSet_eq_fun hf measurable_const).compl.inter
    (measurableSet_eq_fun hf measurable_const).compl

private theorem mass_measurableSet_contribOK (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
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
    (tel_measurable_cutoff μ t L pr o.1).comp (measurable_primaryField.comp measurable_fst
      |>.prodMk measurable_snd)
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
    have hsm := (hsep o.1).inter ((hsep (o.1 + 1)).inter ((hpos .A z).inter (hpos .B (z + 1))))
    by_cases hz : z ∈ siteCell d o.2
    · simp only [hz, true_and]
      rw [Set.ofPred_and]
      refine hm.inter ?_
      rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
      exact hsm
    · simp only [hz, false_and, Set.ofPred_false, MeasurableSet.empty]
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
    exact (mass_measurableSet_finiteEReal hlag).inter ((mass_measurableSet_finiteEReal hvp).inter
      ((mass_measurableSet_finiteEReal hvm).inter
        ((measurableSet_le (by simpa only [Real.norm_eq_abs] using (hvp.ereal_toReal.sub
          hlag.ereal_toReal).norm) measurable_const).inter
          (measurableSet_le (by simpa only [Real.norm_eq_abs] using (hvm.ereal_toReal.sub
            hlag.ereal_toReal).norm) measurable_const))))

private theorem mass_measurable_siteR (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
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
    hs (mass_measurableSet_contribOK μ t L d n pr bL o)
  have hstar : Measurable (fun q => dStar μ t L d n pr (shift q).1 o.1 (shift q).2) :=
    (measurable_dStar_uncurry μ t L d n pr o.1).comp hs
  unfold siteR
  exact Measurable.ite hcond hstar measurable_const

/-- For real arrival values, every individual height excludes one lag. -/
theorem mass_strict_lags_ae (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (ω : Config 1)
    (i : ℕ) (h : ∀ J y, arrival μ t L pr J ω i y ≠ ⊥ ∧ arrival μ t L pr J ω i y ≠ ⊤) :
    ∀ᵐ b : ℝ ∂volume, ∀ y : ℤ,
      arrival μ t L pr .A ω i y ≠ arrival μ t L pr .B ω i y + (b : EReal) := by
  let f (y : ℤ) := (arrival μ t L pr .A ω i y).toReal - (arrival μ t L pr .B ω i y).toReal
  have hn : volume (Set.range f) = 0 := (Set.countable_range f).measure_zero _
  refine (ae_iff.mpr (show volume {b | ¬ b ∉ Set.range f} = 0 by simpa only [not_not,
    Set.ofPred_mem_eq] using hn)).mono ?_
  intro b hb y heq
  apply hb
  refine ⟨y, ?_⟩
  have hA := EReal.coe_toReal (h .A y).2 (h .A y).1
  have hB := EReal.coe_toReal (h .B y).2 (h .B y).1
  rw [← hA, ← hB, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
  exact sub_eq_iff_eq_add.mpr (heq.trans (add_comm _ _))

private theorem mass_site_indices_unique {d : ℕ} {a b z : ℤ}
    (ha : z ∈ siteCell d a) (hb : z ∈ siteCell d b) : a = b := by
  simp only [siteCell, Finset.mem_Ico, add_mul, one_mul] at ha hb
  have hd : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  rcases lt_trichotomy a b with h | h | h
  · have hm := mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) hd
    rw [add_mul, one_mul] at hm
    omega
  · exact h
  · have hm := mul_le_mul_of_nonneg_right (show b + 1 ≤ a by omega) hd
    rw [add_mul, one_mul] at hm
    omega

/-- A localized cutoff lies in a site cell whose left endpoint is in the allowed range. -/
theorem mass_mem_cell_of_cutoff_bound {n d : ℕ} (hn : 6 ≤ n) (hd : 0 < d)
    (hdn : (d : ℝ) ≤ (n : ℝ) ^ 2) {z : ℤ} (hz : |(z : ℝ)| ≤ 2 * (n : ℝ) ^ 2) :
    ∃ j ∈ (Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)).filter
        (fun j => |((j * d : ℤ) : ℝ)| ≤ (n : ℝ) ^ 3 / 2), z ∈ siteCell d j := by
  classical
  let j := z / (d : ℤ)
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hmod := Int.emod_add_mul_ediv z (d : ℤ)
  have hmod₀ := Int.emod_nonneg z hd'.ne'
  have hmodu := Int.emod_lt_of_pos z hd'
  have h₁ : j * (d : ℤ) ≤ z := by dsimp [j]; rw [mul_comm]; omega
  have h₂ : z < (j + 1) * (d : ℤ) := by
    rw [add_mul, one_mul]
    dsimp [j]
    rw [mul_comm (z / (d : ℤ))]
    omega
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hjz : (j : ℝ) * d ≤ z := by exact_mod_cast h₁
  have hzj : (z : ℝ) < ((j : ℝ) + 1) * d := by exact_mod_cast h₂
  have hbound : |(j : ℝ) * d| ≤ (n : ℝ) ^ 3 / 2 := by
    rw [abs_le]
    have hpow := mul_le_mul_of_nonneg_right hn' (sq_nonneg (n : ℝ))
    constructor <;> nlinarith only [hjz, hzj, hdn, hpow, (abs_le.mp hz).1, (abs_le.mp hz).2]
  have hjb : |(j : ℝ)| ≤ (n : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)] at hbound
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h := le_mul_of_one_le_right (abs_nonneg (j : ℝ)) hd₁
    linarith only [h, hbound, show 0 ≤ (n : ℝ) ^ 3 by positivity]
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩, Finset.mem_Ico.mpr ⟨h₁, h₂⟩⟩
  · exact ⟨by exact_mod_cast (abs_le.mp hjb).1, by exact_mod_cast (abs_le.mp hjb).2⟩
  · simpa only [Int.cast_mul, Int.cast_natCast] using hbound

/-- The signed site mass is bounded by the full nonnegative site mass. -/
theorem mass_abs_siteX_le_siteLambda (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    {bL : ℝ} (hbL : 0 ≤ bL) (ω : RSample) (o : Site) :
    |siteX μ t L d n pr bL ω o| ≤ siteLambda μ t L d n pr bL ω o := by
  rw [siteX, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)⁻¹), siteLambda, siteXabs]
  have h := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := fun v => siteR μ t L d n pr bL ω o v) (by linarith only [hbL] : -bL ≤ bL)
  have hY : 0 ≤ siteY μ t L d pr ω o := by
    unfold siteY
    split <;> norm_num
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_add_of_nonneg_right hY)

private theorem mass_siteR_bound (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    {bL : ℝ} (hbL : 0 ≤ bL) (ω : RSample) (o : Site) (v : ℝ) :
    |siteR μ t L d n pr bL ω o v| ≤ 2 * bL := by
  unfold siteR
  split_ifs with h
  · obtain ⟨r, rp, rm, _, hp, hm, hrp, hrm⟩ := h.2
    rw [dStar, hp, hm, EReal.toReal_coe, EReal.toReal_coe]
    have he := abs_sub_le rp r rm
    rw [abs_sub_comm r rm] at he
    linarith only [he, hrp, hrm]
  · rw [abs_zero]
    positivity

/-- The nonzero localized integrands occupy a unique cell and lie in the lag window. -/
theorem mass_layer_integral_localized (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    {bL T : ℝ} (hbL : 0 ≤ bL) (hT : 0 ≤ T) (ω : RSample) (i : ℕ) (S : Finset ℤ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hφ₁ : ∀ b, |φ b| ≤ 1)
    (hwindow : |levelGap μ t L pr (primaryField ω)| + bL ≤ T)
    (hcover : ∀ᵐ b : ℝ ∂volume, dStar μ t L d n pr ω i b ≠ 0 →
      |b - levelGap μ t L pr (primaryField ω)| ≤ bL ∧
        ∃ j ∈ S, ContribOK μ t L d n pr bL ω (i, j) b) :
    (∫ b in (-T)..T, φ b * dStar μ t L d n pr ω i b) =
    ∑ j ∈ S, ∫ v in (-bL)..bL, φ (levelGap μ t L pr (primaryField ω) + v) *
      siteR μ t L d n pr bL ω (i, j) v := by
  classical
  let Δ := levelGap μ t L pr (primaryField ω)
  let s := Ioc (Δ - bL) (Δ + bL)
  let f (j : ℤ) (b : ℝ) := φ b * siteR μ t L d n pr bL ω (i, j) (b - Δ)
  have hs : s ⊆ Ioc (-T) T := by
    intro b hb
    exact ⟨lt_of_le_of_lt (by linarith only [hwindow, neg_abs_le Δ]) hb.1,
      hb.2.trans (by linarith only [hwindow, le_abs_self Δ])⟩
  have hpoint : ∀ᵐ b : ℝ ∂volume, φ b * dStar μ t L d n pr ω i b =
      ∑ j ∈ S, s.indicator (f j) b := by
    have hne : ∀ᵐ b : ℝ ∂volume, b ≠ Δ - bL :=
      ae_iff.mpr (by simp only [not_not, Set.ofPred_eq_eq_singleton, measure_singleton])
    filter_upwards [hcover, hne] with b hb hne
    have eval (j : ℤ) : f j b = φ b * (if ContribOK μ t L d n pr bL ω (i, j) b
        then dStar μ t L d n pr ω i b else 0) := by
      have hgap : levelGap μ t L pr (primaryField ω) + (b - Δ) = b := by
        change Δ + (b - Δ) = b
        ring
      simp only [f, siteR, hgap]
    by_cases hstar : dStar μ t L d n pr ω i b = 0
    · simp [eval, hstar, Set.indicator_apply]
    · obtain ⟨hnear, j, hj, hjok⟩ := hb hstar
      have hbs : b ∈ s := ⟨lt_of_le_of_ne (by linarith only [(abs_le.mp hnear).1]) hne.symm,
        by linarith only [(abs_le.mp hnear).2]⟩
      rw [Finset.sum_eq_single_of_mem j hj, Set.indicator_of_mem hbs, eval, ite_eq_left hjok]
      intro k _ hkj
      rw [Set.indicator_of_mem hbs, eval, ite_eq_right, mul_zero]
      intro hkok
      obtain ⟨z, hz, hez, _⟩ := hjok.1
      obtain ⟨w, hw, hew, _⟩ := hkok.1
      have he : z = w := by exact_mod_cast EReal.coe_eq_coe_iff.mp (hez.symm.trans hew)
      exact hkj (mass_site_indices_unique hw (he ▸ hz))
  have hf (j : ℤ) : Measurable (f j) :=
    hφ.mul ((mass_measurable_siteR μ t L d n pr bL (i, j)).comp
      (measurable_const.prodMk (measurable_id.sub_const Δ)))
  have hi (j : ℤ) : IntegrableOn (s.indicator (f j)) (Ioc (-T) T) := by
    refine Integrable.of_bound ((hf j).indicator measurableSet_Ioc).aestronglyMeasurable (2 * bL) ?_
    exact ae_of_all _ fun b => by
      rw [Real.norm_eq_abs]
      by_cases hb : b ∈ s
      · rw [Set.indicator_of_mem hb]
        exact (abs_mul _ _).trans_le ((mul_le_mul (hφ₁ b)
          (mass_siteR_bound μ t L d n pr hbL ω (i, j) (b - Δ)) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _))
      · rw [Set.indicator_of_notMem hb, abs_zero]
        positivity
  rw [intervalIntegral.integral_of_le (by linarith only [hT])]
  rw [setIntegral_congr_ae measurableSet_Ioc (hpoint.mono fun b hb _ => hb)]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr hs, ← intervalIntegral.integral_of_le (show Δ - bL ≤ Δ + bL by linarith)]
  have he := intervalIntegral.integral_comp_add_left (f := f j) (a := -bL) (b := bL) Δ
  rw [show Δ + -bL = Δ - bL by ring] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro b _
  simp only [f, add_sub_cancel_left, Δ]

/-- Freezing the lag weight costs its maximum oscillation times the absolute site mass. -/
theorem mass_site_weight_error (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    {bL : ℝ} (hbL : 0 ≤ bL) (ω : RSample) (o : Site) (φ : ℝ → ℝ)
    (hφ : Measurable φ) {a E : ℝ} (hE : 0 ≤ E)
    (hbound : ∀ v ∈ Icc (-bL) bL, |φ v - a| ≤ E) :
    |(d : ℝ)⁻¹ * (∫ v in (-bL)..bL, φ v * siteR μ t L d n pr bL ω o v) -
      a * siteX μ t L d n pr bL ω o| ≤ E * siteLambda μ t L d n pr bL ω o := by
  let f v := siteR μ t L d n pr bL ω o v
  have hm : Measurable f :=
    (mass_measurable_siteR μ t L d n pr bL o).comp (measurable_const.prodMk measurable_id)
  have hlen : -bL ≤ bL := by linarith only [hbL]
  have hi {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ x ∈ Icc (-bL) bL, |g x| ≤ K) :
      IntervalIntegrable g volume (-bL) bL := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hlen).2
      (Integrable.of_bound hg.aestronglyMeasurable K ?_)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (-bL) bL) measurableSet_Ioc] with v hv
    simpa only [Real.norm_eq_abs] using hK v (Ioc_subset_Icc_self hv)
  have hfi : IntervalIntegrable f volume (-bL) bL :=
    hi hm fun v _ => mass_siteR_bound μ t L d n pr hbL ω o v
  have hφfi : IntervalIntegrable (fun v => φ v * f v) volume (-bL) bL := by
    apply hi (hφ.mul hm) (K := (E + |a|) * (2 * bL))
    intro v hv
    have hh := abs_sub_abs_le_abs_sub (φ v) a
    have h := hbound v hv
    change |φ v * f v| ≤ _
    rw [abs_mul]
    exact mul_le_mul (by linarith only [hh, h]) (mass_siteR_bound μ t L d n pr hbL ω o v)
      (abs_nonneg _) (by positivity)
  have hdiff := (hφfi.sub (hfi.const_mul a)).abs
  have hpoint : ∀ v ∈ Icc (-bL) bL, |φ v * f v - a * f v| ≤ E * |f v| := by
    intro v hv
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound v hv) (abs_nonneg _)
  have h := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hlen).trans
    (intervalIntegral.integral_mono_on hlen hdiff (hfi.abs.const_mul E) hpoint)
  rw [intervalIntegral.integral_sub hφfi (hfi.const_mul a), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have hy : 0 ≤ siteY μ t L d pr ω o := by unfold siteY; split <;> norm_num
  rw [siteX, siteLambda, siteXabs]
  change |(d : ℝ)⁻¹ * (∫ v in (-bL)..bL, φ v * f v) -
    a * ((d : ℝ)⁻¹ * ∫ v in (-bL)..bL, f v)| ≤
      E * ((d : ℝ)⁻¹ * (∫ v in (-bL)..bL, |f v|) + _)
  rw [mul_left_comm a, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [mul_left_comm (d : ℝ)⁻¹]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) hE

end FPPCurvature
