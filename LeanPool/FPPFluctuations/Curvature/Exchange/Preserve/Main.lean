/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Finw08
import LeanPool.FPPFluctuations.Curvature.Exchange.Preserve.Events
import LeanPool.FPPFluctuations.Curvature.Exchange.Preserve.Geometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Preserve.Vector
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.IntervalMeasurable
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.SuccessMeasurable
import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Transport
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Lattice.RegInputs.Scale
import LeanPool.FPPFluctuations.Lattice.Scale

/-! The exchange change preserves each original site's vector and the decisions at larger radii. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem preserve_site_margins {h₀ h : ℝ} (hh₀ : 0 < h₀) (hh : h ≤ 1) {k r d m : ℕ}
    (hk : 0 < k) (hr : r ∈ markRadii h₀ k) {o : Site}
    (ho : o ∈ siteSet h₀ (k ^ 20) (k ^ 19) d m)
    (hq : (⌊h * r / (k ^ 19 : ℕ)⌋₊ : ℝ) * (k ^ 19 : ℕ) = h * r) :
    ⌊h * r / (k ^ 19 : ℕ)⌋₊ ≤ o.1 ∧ o.1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊ ≤ m := by
  classical
  have hs := (Finset.mem_filter.mp (by simpa only [siteSet] using ho)).2
  obtain ⟨_, _, _, _, hrhi⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (1 : ℝ) ≤ (k : ℝ) ^ 20 := one_le_pow₀ hk'
  have hL : (0 : ℝ) < (k ^ 19 : ℕ) := by exact_mod_cast pow_pos hk 19
  have he : 1 - h₀ / 8 ≤ 1 - h₀ / 16 := by linarith only [hh₀]
  have hrad : (r : ℝ) ≤ (o.1 : ℝ) * (k ^ 19 : ℕ) := hrhi.trans
    ((Real.rpow_le_rpow_of_exponent_le hn he).trans
      (by simpa only [Nat.cast_pow] using hs.1))
  have hcut : (⌊h * r / (k ^ 19 : ℕ)⌋₊ : ℝ) ≤ o.1 := by
    refine le_of_mul_le_mul_right ?_ hL
    rw [hq]
    have hhr : h * (r : ℝ) ≤ r := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r)
    exact hhr.trans hrad
  have hcenter : 2 * (o.1 : ℝ) ≤ m := by
    have hhcenter : (o.1 : ℝ) * (k ^ 19 : ℕ) < (m : ℝ) * (k ^ 19 : ℕ) / 2 := by
      simpa only [Nat.cast_pow] using hs.2.1
    refine le_of_mul_le_mul_right ?_ hL
    linarith only [hhcenter]
  have hcut' : ⌊h * r / (k ^ 19 : ℕ)⌋₊ ≤ o.1 := by exact_mod_cast hcut
  have hcenter' : 2 * o.1 ≤ m := by exact_mod_cast hcenter
  exact ⟨hcut', by omega⟩

private theorem preserve_siteCell_bound {h₀ : ℝ} {n L d m : ℕ} {o : Site}
    (ho : o ∈ siteSet h₀ n L d m) (hd : (d : ℝ) ≤ (n : ℝ) ^ 3 / 2)
    {z : ℤ} (hz : z ∈ siteCell d o.2) : |(z : ℝ)| ≤ (n : ℝ) ^ 3 := by
  classical
  have hs : |(o.2 * d : ℝ)| ≤ (n : ℝ) ^ 3 / 2 := by
    unfold siteSet at ho
    exact (Finset.mem_filter.mp ho).2.2.2
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (show z ∈ Finset.Ico _ _ from hz)
  have hlo' : (o.2 : ℝ) * d ≤ (z : ℝ) := by exact_mod_cast hlo
  have hhi' : (z : ℝ) < ((o.2 : ℝ) + 1) * d := by exact_mod_cast hhi
  have hlo₀ := (abs_le.mp hs).1
  have hhi₀ := (abs_le.mp hs).2
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  exact abs_le.mpr ⟨by linarith only [hlo', hlo₀, hn], by linarith only [hhi', hhi₀, hd]⟩

private theorem preserve_shift_size (μ : PtNorm 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → (respShift μ k t : ℝ) ≤ ((k : ℝ) ^ 20) ^ 3 / 2 := by
  obtain ⟨C, hC, hshift⟩ := reg_scaleR_shift μ
  have hR₁ := (FPPLattice.Provider.scaleR_spec μ one_pos 0).1
  let A := C * (scaleR μ 1 0 + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * A ^ 2)
  refine ⟨max 1 K, fun k hk t ht => ?_⟩
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  let L : ℝ := (k : ℝ) ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hR : scaleR μ 1 t ≤ A := by
    have hs := hshift 0 t (by norm_num) (ht.trans (by norm_num)) 1 le_rfl
    simp only [sub_zero, one_mul] at hs
    have ht' : Real.sqrt |t| ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht
    exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add_right ht' _) hC.le)
  have hRlarge := (scaleR_le_sqrt_mul μ one_pos hL t).trans
    (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg (L / 1)))
  have hW : scaleW μ L t ≤ A ^ 2 * L := by
    have hsq := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hL)
      t).1.le hRlarge 2
    simpa only [scaleW, div_one, mul_pow, Real.sq_sqrt (zero_le_one.trans hL), mul_comm L] using hsq
  have hLn : L ≤ n := pow_le_pow_right₀ hk₁ (by decide)
  have hkn : (k : ℝ) ≤ n := by
    simpa only [pow_one] using pow_le_pow_right₀ hk₁ (show 1 ≤ 20 by decide)
  have hnn : n ≤ n ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (hk₁.trans hkn) (show 1 ≤ 2 by decide)
  have hKA : 2 * A ^ 2 ≤ k := hK.trans (by exact_mod_cast (show K ≤ k by omega))
  calc
    (respShift μ k t : ℝ) ≤ scaleW μ L t := Nat.floor_le (sq_nonneg _)
    _ ≤ A ^ 2 * L := hW
    _ ≤ A ^ 2 * n := mul_le_mul_of_nonneg_left hLn (sq_nonneg _)
    _ ≤ n ^ 3 / 2 := by
      have hh := mul_le_mul_of_nonneg_right ((hKA.trans hkn).trans hnn) (by linarith : 0 ≤ n)
      nlinarith only [hh]

private theorem preserve_refProblem_nonempty (μ : PtNorm 1) (t ζ : ℝ) (k : ℕ) :
    ∀ J, ((refProblem μ t ζ k).grp J).Nonempty := by
  intro J
  cases J <;> exact Finset.singleton_nonempty _

private theorem preserve_refProblem_layers {μ : PtNorm 1} {t ζ : ℝ} {k : ℕ}
    (hk : 0 < k) : 1 ≤ (refProblem μ t ζ k).m := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  change 1 ≤ ⌈((k : ℝ) ^ 20) ^ (1 + ζ) / (k : ℝ) ^ 19⌉₊
  have hp : 0 < ((k : ℝ) ^ 20) ^ (1 + ζ) / (k : ℝ) ^ 19 := by positivity
  have hh := hp.trans_le (Nat.le_ceil _)
  exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hh.ne')

private theorem preserve_refProblem_order {μ : PtNorm 1} {t ζ : ℝ} {k : ℕ}
    (hk : 0 < k) (hd : 1 ≤ respShift μ k t) :
    ∀ z ∈ (refProblem μ t ζ k).grp .A, ∀ w ∈ (refProblem μ t ζ k).grp .B, z < w := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hW : scaleW μ ((k : ℝ) ^ 19) t ≤ scaleW μ ((k : ℝ) ^ 20) t :=
    pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ (by positivity) t).1.le
      (scaleR_mono μ (by positivity) (pow_le_pow_right₀ hk' (by decide)) t) 2
  have hfloor : (1 : ℤ) ≤ ⌊scaleW μ ((k : ℝ) ^ 20) t⌋ := by
    apply Int.le_floor.mpr
    rw [Int.cast_one]
    exact (by exact_mod_cast hd : (1 : ℝ) ≤ (respShift μ k t : ℝ)).trans
      ((Nat.floor_le (sq_nonneg _)).trans hW)
  intro z hz w hw
  change z ∈ ({0} : Finset ℤ) at hz
  change w ∈ ({⌊scaleW μ ((k : ℝ) ^ 20) t⌋} : Finset ℤ) at hw
  rw [Finset.mem_singleton.mp hz, Finset.mem_singleton.mp hw]
  omega

/-- **Lemma x:preserve** (pl:5053–5067). On `𝒰 ∩ L_r`, with fresh probability at least `p_*/2`,
the change `T_r`: (1) gives `G_r`; (2) preserves the two vectors y:vector of the original
assignments individually; (3) keeps the truth values of `L_s` and `G_s` for every `s ∈ 𝒟`,
`s ≥ 2^B r`. The hole size `h` is dyadic (AUD-P4d P5): for large `k` the windows `site ± ⌊h s / L⌋`
lie exactly at `|u| = h`, so the exterior arrays of `ℋ_s` read no coordinate of `ℋ_s`. -/
theorem change_preserve_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (_hB₀ : 0 < B₀) :
    ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
    0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
    0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) →
    ∀ η pstar : ℝ, 0 < η → 0 < pstar → ∀ CT : ℝ≥0∞, CT ≠ ⊤ → ∀ B : ℕ, (2 : ℝ) ^ (1 - (B : ℤ)) ≤ h →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ (Test : Site → Site → ℕ → Set PairSample)
        (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
        (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^
        19) (respShift μ k t) (respLayers (h₀ / 100) k),
          ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
            ξ ξ' b h η pstar CT (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r)) →
      ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19)
      (respShift μ k t) (respLayers (h₀ / 100) k), ∀ r ∈ markRadii h₀ k,
        ∀ᵐ z ∂pairLaw F, z ∈ TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b
        h B pstar o ō (Test o ō) (T o ō) → z ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε
        lam Z D h b B pstar o ō (r) (T o ō (r)) →
          ENNReal.ofReal pstar / 2 ≤ freshLaw {u |
            (T o ō r).toFun (z, u) ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō
            (r) ∧
            (∀ e : Bool, pairVector μ t k h₀ B₀ pr o ō e (sampleOf e ((T o ō r).toFun (z, u))) =
              pairVector μ t k h₀ B₀ pr o ō e (sampleOf e z)) ∧
            ∀ s ∈ markRadii h₀ k, 2 ^ B * r ≤ s →
              ((T o ō r).toFun (z, u) ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h
              b B pstar o ō (s) (T o ō (s)) ↔ z ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε
              lam Z D h b B pstar o ō (s) (T o ō (s))) ∧
              ((T o ō r).toFun (z, u) ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b
              o ō (s) ↔ z ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (s))} :=
              by
  intro c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h _hc₁ _hu _hε _hCε _hlam _hZ
    _hCpl _hBpl hD₁ hD₀ hD _hξ _hξ' _hb _hb' hh hh' ⟨j, hj⟩ η pstar _hη _hpstar CT hCT B hB
  have hD' : 1 ≤ D := by linarith only [hD₁, hD₀, hD]
  have hh'' : h < 1 / 2 := hh'.trans (by norm_num)
  obtain ⟨kAlign, hAlign⟩ := preserve_mark_alignment hh₀ hh₀' j
  obtain ⟨kShift, hShift⟩ := one_le_respShift_of_useful F hU P hP μ hμ
  obtain ⟨kSize, hSize⟩ := preserve_shift_size μ
  obtain ⟨kUniq, hUniq⟩ := ae_existsUnique_isLexOptimal F hU P hP μ hμ
  refine ⟨max 2 (max kAlign (max kShift (max kSize kUniq))), ?_⟩
  intro k hk t ht x hx pr hpr hm _hm' hgrp _hheights hgap _hprice _hzero Test T E Sstar hmatch
    o ho ō hō r hr
  have hk₂ : 2 ≤ k := by omega
  have hk' : 0 < k := by omega
  have hd := hShift k (by omega) t ht
  have hsize := hSize k (by omega) t ht
  have hAlign' (s : ℕ) (hs : s ∈ markRadii h₀ k) :
      ∃ a : ℕ, s = 2 ^ (a + 1) * k ^ 19 ∧
        ∃ v : ℕ, 1 ≤ v ∧ (2 : ℝ) ^ v * (k ^ 19 : ℕ) = h * s ∧
          ⌊h * s / (k ^ 19 : ℕ)⌋₊ = 2 ^ v := by
    rw [hj]
    exact hAlign k (by omega) s hs
  obtain ⟨ar, har, v, hv, hvr, hq⟩ := hAlign' r hr
  have hr' : 0 < r := by rw [har]; positivity
  have hq' : (⌊h * r / (k ^ 19 : ℕ)⌋₊ : ℝ) * (k ^ 19 : ℕ) = h * r := by
    rw [hq, Nat.cast_pow, Nat.cast_ofNat, hvr]
  have hq₂ : 2 ≤ ⌊h * r / (k ^ 19 : ℕ)⌋₊ := by
    rw [hq, ← pow_one 2]
    exact Nat.pow_le_pow_right (by decide) hv
  let pref := refProblem μ t (h₀ / 100) k
  let L := k ^ 19
  let d := respShift μ k t
  let X := swapRegion μ t k D o r
  let a := siteShift L d o ō
  let A := innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r
  let J := successTest μ t k h₀ B₀ pr D h b o ō r
  let H := holeRegion μ t k D h o ō r
  let G := exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō r
  let K := changeSuccess F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B o ō r (T o ō r)
  have hrefm : 1 ≤ pref.m := preserve_refProblem_layers hk'
  have hprefq : pref.q = respTilt μ k t 0 := by
    simp only [pref, refProblem, respTilt, zero_div, add_zero]
  have hgrpRef := preserve_refProblem_nonempty μ t (h₀ / 100) k
  have huniq (e : Bool) : ∀ᵐ ω ∂sampleLaw F,
      ∀ J : Cls, ∃! W : FullWalk L (pairProblem pr pref e).m,
        IsLexOptimal μ t L (pairProblem pr pref e) J ω W := by
    cases e
    · exact (hUniq k (by omega) t ht x hx pr hpr (hrefm.trans hm) hgrp).mono
        (fun _ hw J => (hw J).1)
    · exact (hUniq k (by omega) t ht 0 (by norm_num) pref hprefq hrefm hgrpRef).mono
        (fun _ hw J => (hw J).1)
  have hold := ae_assignment_of_ae F huniq X a
  have hnew := Measure.ae_ae_of_ae_prod (ae_assignment_change_of_ae F huniq X a hCT (T o ō r))
  have hσold := ae_assignment_of_ae F (fun _ => ae_one_le_secondaryField F) X a
  have hσnew := Measure.ae_ae_of_ae_prod
    (ae_assignment_change_of_ae F (fun _ => ae_one_le_secondaryField F) X a hCT (T o ō r))
  have hA : MeasurableSet A := by
    refine measurableSet_setOfPred.mpr (Measurable.forall fun I => measurable_const.imp
      (measurable_const.imp (measurableSet_setOfPred.mp ?_)))
    exact xDefs_measurableSet_intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r
  have hJ : MeasurableSet J := measurableSet_successTest μ t k h₀ B₀ pr D h b o ō r
  have hG := Measure.ae_ae_of_ae_prod (ae_comp_mem_of_mem_decisionSet F H hA hJ hCT (T o ō r))
  have hlag : 0 < lagWindow μ t B₀ (k ^ 20) L := by
    have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have hlog : 0 < Real.log ((k ^ 20 : ℕ) : ℝ) := Real.log_pos (by
      push_cast
      exact one_lt_pow₀ hkR (by decide))
    exact mul_pos (Real.rpow_pos_of_pos hlog _) (FPPLattice.Provider.scaleR_spec μ (by
      exact_mod_cast pow_pos hk' 19) t).1
  have hOrder : ∀ e : Bool, ∀ z ∈ (pairProblem pr pref e).grp .A,
      ∀ w ∈ (pairProblem pr pref e).grp .B, z < w := by
    intro e
    cases e
    · intro z hz w hw
      have h := hgap z hz w hw
      have hp : 0 < ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t := by
        have hkR : (0 : ℝ) < k := by exact_mod_cast hk'
        exact mul_pos (by positivity)
          (pow_pos (FPPLattice.Provider.scaleR_spec μ (by positivity) t).1 2)
      exact_mod_cast (sub_pos.mp (hp.trans_le h))
    · exact preserve_refProblem_order hk' hd
  filter_upwards [hold, hnew, hσold, hσnew, hG] with z hOld hNew hσOld hσNew hGz hTypical hOpp
  refine hOpp.2.trans (measure_mono_ae ?_)
  filter_upwards [hNew, hσNew, hGz] with u huNew huσ huG hu
  change (z, u) ∈ K at hu
  let y := (T o ō r).toFun (z, u)
  have hEq : EqOn y z (preserveSupport μ t k D o ō r)ᶜ := fun c hc =>
    (T o ō r).apply_of_notMem (z, u) c hc
  have hyG : y ∈ G :=
    ⟨(preserve_inner_at_change hk' hr' hh'' hEq).mpr hOpp.1.1.1, hu.1⟩
  refine ⟨hyG, ?_, ?_⟩
  · intro e
    have hShell : z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r := by
      intro I hI
      by_cases hI' : InHole L h r I
      · exact hOpp.1.1.1 I hI hI'
      · exact hOpp.1.1.2 I hI hI'
    have hgroups : ∀ J, ((pairProblem pr pref e).grp J).Nonempty := by
      cases e
      · exact hgrp
      · exact hgrpRef
    have hsite : pairSite o ō e ∈ siteSet h₀ (k ^ 20) L d (pairProblem pr pref e).m := by
      cases e
      · exact ho
      · exact hō
    obtain ⟨hm₁, hm₂⟩ := preserve_site_margins hh₀ (hh''.le.trans (by norm_num)) hk' hr hsite hq'
    have hcell (w : ℤ) (hw : w ∈ siteCell d (pairSite o ō e).2) : |(w : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 :=
    by
      simpa only [Nat.cast_pow] using preserve_siteCell_bound hsite
        (by simpa only [Nat.cast_pow] using hsize) hw
    exact preserve_pairVector_eq hk' hr' hh'' hlag hd hq' hq₂ hEq.symm hu.2.2 (huG hyG)
      (hTypical.1.2.1 r hr hShell) e hgroups (hOrder e) hm₁ hm₂ hcell
      (by simpa only [assignment_self] using hOld e e)
      (by simpa only [assignment_self] using huNew e e)
      (by simpa only [assignment_self] using hσOld e e)
      (by simpa only [assignment_self] using huσ e e)
  · intro s hs hrs
    obtain ⟨as', has', w, _, hws, hqs⟩ := hAlign' s hs
    have hOutside : EqOn y z (holeRegion μ t k D h o ō s)ᶜ :=
      fun c hc => hEq (fun hmem => hc (preserve_change_subset_hole hD' hh hr' hB hrs hmem))
    exact preserve_events_at_larger F hk' hh'' har has' hws hqs (T o ō s)
      (hmatch o ho ō hō s hs).2.2.2.2.1 hEq hOutside hu.2.1 hOpp.1.2 hs hrs

end FPPCurvature
