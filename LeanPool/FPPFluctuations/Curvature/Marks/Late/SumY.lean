/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.SiteMeasurable
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Marks.Late.BadEvent
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Scales
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Sites
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws

/-! The sum of the meeting marks gives the unmarked expectation up to the late-layer error. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem late_reducedCost_le_of_isLexOptimal {μ : PtNorm 1} {t tq : ℝ} {L : ℕ}
    {pr : LayerProblem} {ω : RSample} {J : Cls} (W : FullWalk L pr.m)
    (hW : IsLexOptimal μ t L pr J ω W) (hy : W.y₀ ∈ pr.grp J)
    (htq : deriv (slopeCost μ) tq = pr.q) (w : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L pr.m w))
    (hp : IsLayeredWalk L 0 pr.m p) :
    reducedCost μ tq (deriv (slopeCost μ) tq) (primaryField ω) W.walk ≤
      reducedCost μ tq (deriv (slopeCost μ) tq) (primaryField ω) p := by
  classical
  have hh := hW.1.le.trans (late_levelMin_le_fullValue μ t pr J (primaryField ω) ⟨W.y₀, w, p, hp⟩)
  simp only [late_fullValue_eq, ite_eq_left hy, EReal.coe_le_coe_iff] at hh
  have he (V : FullWalk L pr.m) :
      reducedCost μ tq (deriv (slopeCost μ) tq) (primaryField ω) V.walk =
        (walkCost (primaryField ω) V.walk : ℝ) - pr.q * ((V.y₁ : ℝ) - V.y₀) -
          (pr.m * (L : ℝ) * (slopeCost μ tq - pr.q * tq)) := by
    simp only [reducedCost, tangentLine, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      zero_mul, sub_zero, Int.cast_mul, Int.cast_natCast, Int.cast_sub, htq]
    ring
  change _ ≤ reducedCost μ tq (deriv (slopeCost μ) tq) (primaryField ω)
    (show (FullWalk L pr.m) from ⟨W.y₀, w, p, hp⟩).walk
  rw [he W, he ⟨W.y₀, w, p, hp⟩]
  linarith only [hh]

private theorem late_height_envelope {n Cp K y₀ y d x N tq logR W : ℝ}
    (hn : 1 ≤ n) (hCp : 0 ≤ Cp) (hM : 2 * (K ^ 2 + 5 + 3 * Cp * K ^ 2 + K ^ 2) ≤ n)
    (hay : |y₀| ≤ K ^ 2 * n ^ 2) (hx : 0 ≤ x) (hxN : x ≤ N)
    (htq : |tq| ≤ 5 / 4) (hW : W ≤ K ^ 2 * N) (hN : N ≤ 3 * n ^ (3 / 2 : ℝ))
    (hlog : logR ≤ n ^ (1 / 2 : ℝ)) (hd : d ≤ K ^ 2 * n ^ 2)
    (hoff : |y - (y₀ + tq * x)| ≤ Cp * logR * W) (hW₀ : 0 ≤ W) :
    |y| + d ≤ n ^ 3 / 2 := by
  have hn' := zero_lt_one.trans_le hn
  have hNp : N ≤ 3 * n ^ 2 := by
    refine hN.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast n 2]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have he : |y - (y₀ + tq * x)| ≤ 3 * Cp * K ^ 2 * n ^ 2 := by
    calc
      _ ≤ Cp * logR * W := hoff
      _ ≤ Cp * n ^ (1 / 2 : ℝ) * (K ^ 2 * N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog hCp) hW
          (by positivity : 0 ≤ W) (mul_nonneg hCp (Real.rpow_nonneg hn'.le _))
      _ ≤ Cp * n ^ (1 / 2 : ℝ) * (K ^ 2 * (3 * n ^ (3 / 2 : ℝ))) := by gcongr
      _ = _ := by
        rw [show Cp * n ^ (1 / 2 : ℝ) * (K ^ 2 * (3 * n ^ (3 / 2 : ℝ))) =
            3 * Cp * K ^ 2 * (n ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ)) by ring,
          ← Real.rpow_add hn', show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
  have hfall : |tq * x| ≤ 5 * n ^ 2 := by
    rw [abs_mul, abs_of_nonneg hx]
    have h := mul_le_mul htq (hxN.trans hNp) hx (by norm_num)
    nlinarith only [h, sq_nonneg n]
  have htri := abs_add_le y₀ (tq * x)
  have htotal := abs_sub_le y (y₀ + tq * x) 0
  rw [sub_zero, sub_zero] at htotal
  have htot : |y| + d ≤ (K ^ 2 + 5 + 3 * Cp * K ^ 2 + K ^ 2) * n ^ 2 := by
    nlinarith only [htri, htotal, he, hay, hfall, hd]
  exact htot.trans (by nlinarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg n)])

private theorem late_power_scales {k : ℕ} (hk₁ : 1 ≤ k) :
    0 < k ^ 19 ∧ 1 ≤ (k : ℝ) ^ 20 ∧ (k : ℝ) ≤ (k : ℝ) ^ 20 ∧
      (k : ℝ) ≤ ((k ^ 19 : ℕ) : ℝ) ∧ 1 ≤ ((k ^ 19 : ℕ) : ℝ) ∧
      ((k ^ 19 : ℕ) : ℝ) ≤ (k : ℝ) ^ 20 := by
  let L : ℕ := k ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  have hL : 0 < L := pow_pos (by omega) _
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
  have hkn : (k : ℝ) ≤ n := le_self_pow₀ (by exact_mod_cast hk₁) (by norm_num)
  have hkL : (k : ℝ) ≤ (L : ℝ) := by
    dsimp only [L]
    rw [Nat.cast_pow]
    exact le_self_pow₀ (by exact_mod_cast hk₁) (by norm_num)
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLn : (L : ℝ) ≤ n := by
    dsimp only [L, n]
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast hk₁) (by decide)
  exact ⟨hL, hn, hkn, hkL, hL₁, hLn⟩

private theorem late_respShift_pos (μ : PtNorm 1) (t : ℝ) {k : ℕ} {cg : ℝ}
    (hcg : 0 < cg) (hkL : (k : ℝ) ≤ (k : ℝ) ^ 19)
    (hRk : max 1 (max 4 ((2 / cg) ^ 4)) ≤ (k : ℝ))
    (hg : cg * ((k : ℝ) ^ 19) ^ (1 / 4 : ℝ) ≤ scaleR μ ((k : ℝ) ^ 19) t) :
    0 < respShift μ k t := by
  have hb : (2 / cg) ^ 4 ≤ ((k : ℝ) ^ 19) :=
    (le_max_right 4 _).trans ((le_max_right 1 _).trans (hRk.trans hkL))
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (2 / cg) ^ 4) hb
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 / cg)] at hr
  norm_num at hr
  have h₂ : (2 : ℝ) ≤ scaleR μ ((k : ℝ) ^ 19) t := by
    calc
      2 = cg * (2 / cg) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left hr hcg.le).trans hg
  unfold respShift
  apply (Nat.le_floor_iff (by unfold scaleW; positivity)).mpr
  simp only [Nat.cast_one, scaleW]
  nlinarith only [h₂, sq_nonneg (scaleR μ ((k : ℝ) ^ 19) t - 2)]

private theorem late_good_intersection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Cb Cg Cw Ce x : ℝ} {gb gg ge gw gl : Set Ω}
    (hb : 0 ≤ Cb * x) (hg : 0 ≤ Cg * x) (he : 0 ≤ Ce * x) (hw : 0 ≤ Cw * x)
    (hgb : MeasurableSet gb) (hgg : MeasurableSet gg) (hge : MeasurableSet ge)
    (hgw : MeasurableSet gw) (hgl : MeasurableSet gl)
    (hgb' : P gbᶜ ≤ ENNReal.ofReal (Cb * x)) (hgg' : P ggᶜ ≤ ENNReal.ofReal (Cg * x))
    (hge' : P geᶜ ≤ ENNReal.ofReal (Ce * x)) (hgw₀ : P gwᶜ ≤ ENNReal.ofReal (Cw * x))
    (hgl₀ : P glᶜ = 0) :
    let G := (((gb ∩ gg) ∩ ge) ∩ gw) ∩ gl
    MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((Cb + Cg + Cw + Ce) * x) := by
  obtain ⟨hgbg, hgbg'⟩ := repair_measurableWitness_inter
    hb hg hgb hgg hgb' hgg'
  obtain ⟨hgbge, hgbge'⟩ := repair_measurableWitness_inter
    (add_nonneg hb hg) he hgbg hge hgbg' hge'
  obtain ⟨hgbgew, hgbgew'⟩ := repair_measurableWitness_inter
    (add_nonneg (add_nonneg hb hg) he) hw hgbge hgw hgbge' hgw₀
  let G := (((gb ∩ gg) ∩ ge) ∩ gw) ∩ gl
  have hGr : P Gᶜ ≤ ENNReal.ofReal ((Cb + Cg + Cw + Ce) * x) := by
    dsimp only [G]
    rw [compl_inter]
    refine (measure_union_le _ _).trans ?_
    rw [hgl₀, add_zero]
    convert hgbgew' using 2
    ring
  exact ⟨hgbgew.inter hgl, hGr⟩

private theorem late_common_cut {L : ℕ} {pr : LayerProblem} (A : FullWalk L pr.m)
    (hL : 0 < L) (hm₆ : 6 ≤ pr.m) {edge : Edge 1}
    (heA : edge ∈ walkEdgeSet A.walk) (hmid : (edgeMidpoint edge).1 ≤ (pr.m : ℝ) * L / 3) :
    ∃ c : ℕ, (c : ℤ) = layerOf L edge + 1 ∧ c ≤ pr.m ∧
      (c : ℝ) * L ≤ (pr.m : ℝ) * L / 2 := by
  have hLayer := late_edge_layer A.layered heA
  let j := layerOf L edge
  change ¬ IsJoiningVertical L edge ∧ 0 ≤ j ∧ j < (pr.m : ℤ) at hLayer
  let cCut := (j + 1).toNat
  have hcCut : (cCut : ℤ) = j + 1 := Int.toNat_of_nonneg (by omega)
  have hcCutm : cCut ≤ pr.m := by omega
  have htCut : (cCut : ℝ) * L ≤ (pr.m : ℝ) * (L : ℝ) / 2 := by
    have hm' := (late_edgeMidpoint_bounds hL ⟨hLayer.1, rfl⟩).1.trans hmid
    push_cast at hm'
    have hcast : (cCut : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hcCut
    have hmR : (6 : ℝ) ≤ pr.m := by exact_mod_cast hm₆
    have haux := mul_le_mul_of_nonneg_right hmR (by positivity : 0 ≤ (L : ℝ))
    rw [hcast, add_mul, one_mul]
    linarith only [hm', haux]
  exact ⟨cCut, hcCut, hcCutm, htCut⟩

private theorem late_relative_gap {n Cu cu ζ h₀ B e Q R g : ℝ}
    (hn : 1 ≤ n) (hCu : 0 < Cu) (hQn : 0 < Q)
    (h : Real.log n ^ B * n ^ (h₀ / 40000) +
        Real.log n ^ (0 : ℝ) * (Cu * n ^ (-(1 / 200 : ℝ))) ≤ n ^ (-e) * (cu * n ^ (ζ / 10)))
    (hQN : cu * n ^ (ζ / 10) * Q ≤ R)
    (hgap : |g| ≤ Real.log n ^ B * n ^ (h₀ / 40000) * Q) :
    |g| ≤ n ^ (-e) * R := by
  have hn' := zero_lt_one.trans_le hn
  have hadd : 0 ≤ Real.log n ^ (0 : ℝ) * (Cu * n ^ (-(1 / 200 : ℝ))) := by positivity
  have h₁ := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hadd).trans h) hQn.le
  rw [show n ^ (-e) * (cu * n ^ (ζ / 10)) * Q =
    n ^ (-e) * (cu * n ^ (ζ / 10) * Q) from mul_assoc _ _ _] at h₁
  exact hgap.trans (h₁.trans (mul_le_mul_of_nonneg_left hQN (Real.rpow_nonneg hn'.le _)))

private theorem late_height_at_start {y n W h₀ K Cp : ℝ}
    (hn : 1 ≤ n) (hh₀' : h₀ < 1 / 10000) (hCp : 0 ≤ Cp)
    (hM : 2 * (K ^ 2 + 5 + 3 * Cp * K ^ 2 + K ^ 2) ≤ n)
    (hW₀ : 0 ≤ W) (hW : W ≤ K ^ 2 * n) (hy : |y| ≤ n ^ (h₀ / 20000) * W) :
    |y| ≤ K ^ 2 * n ^ 2 ∧ |y| ≤ n ^ 3 := by
  have hpow : n ^ (h₀ / 20000) ≤ n := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hn (show h₀ / 20000 ≤ 1 by linarith))
  have hay : |y| ≤ K ^ 2 * n ^ 2 := calc
    _ ≤ _ := hy
    _ ≤ n * (K ^ 2 * n) := mul_le_mul hpow hW hW₀ (by positivity)
    _ = _ := by ring
  have hK' : K ^ 2 ≤ K ^ 2 + 5 + 3 * Cp * K ^ 2 + K ^ 2 := by
    have := mul_nonneg (by positivity : 0 ≤ 3 * Cp) (sq_nonneg K)
    linarith only [this, sq_nonneg K]
  have haux := mul_le_mul_of_nonneg_right
    (show K ^ 2 ≤ n by linarith only [hM, hK', sq_nonneg K]) (sq_nonneg n)
  exact ⟨hay, hay.trans (by simpa only [pow_succ' n 2] using haux)⟩

private theorem late_near_minimum {μ : PtNorm 1} {t tq : ℝ} {L : ℕ} {pr : LayerProblem}
    {ω : RSample} {r : ℝ} (htqq : deriv (slopeCost μ) tq = pr.q)
    (hdisj : Disjoint (pr.grp .A) (pr.grp .B))
    (hf : ∀ J, ∃ a : ℝ, levelMin μ t L pr J (primaryField ω) = (a : EReal))
    (hrel : |levelGap μ t L pr (primaryField ω)| ≤ r)
    (J : Cls) (W : FullWalk L pr.m) (hW : IsLexOptimal μ t L pr J ω W) (hy : W.y₀ ∈ pr.grp J) :
    pricedCost μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) (primaryField ω) W.walk ≤
      layeredValue μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) (primaryField ω) +
        (r : EReal) :=
  calc
    _ ≤ _ := late_le_combinedValue_add μ t tq L pr htqq hdisj J (primaryField ω) W hy hf 0
      (by simpa only [EReal.coe_zero, add_zero] using hW.1.le)
    _ ≤ _ := by
      rw [add_zero]
      exact add_le_add_right (EReal.coe_le_coe_iff.mpr hrel) _

private theorem late_width_upper {μ : PtNorm 1} {s t K : ℝ} (hs : 1 ≤ s)
    (hQ : 0 ≤ scaleR μ s t) (hR : scaleR μ s t ≤ Real.sqrt s * scaleR μ 1 t)
    (hR₁ : scaleR μ 1 t ≤ K) : scaleW μ s t ≤ K ^ 2 * s := by
  have h := pow_le_pow_left₀ hQ (hR.trans (mul_le_mul_of_nonneg_left hR₁ (Real.sqrt_nonneg s))) 2
  simpa only [scaleW, mul_pow, Real.sq_sqrt (zero_le_one.trans hs), mul_comm s] using h

private abbrev LateWalkTightness : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ e : ℝ, 0 < e → ∃ he : ℝ, 0 < he ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ t' : ℝ, |t'| ≤ 5 / 4 → deriv (slopeCost μ) t' = respTilt μ k t x →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ f : ℤ → EReal, (∀ y, f y ≠ ⊥) → (∃ y, f y = 0) → {y : ℤ | f y ≠ ⊤}.Finite →
      (∀ y, f y ≠ ⊤ → 0 ≤ f y ∧ |(y : ℝ)| ≤ scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') →
      P {ω | ¬ ∀ (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^
        19) m b))
          (π' : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) m b')),
          IsLayeredWalk (k ^ 19) 0 m π → IsLayeredWalk (k ^ 19) 0 m π' →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
            => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π' ≤ layeredValue μ t' (k ^ 19) 0 m f (fun
            _ => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          (∀ c : ℤ, ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) ≤ ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) →
            ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤
              ((m * k ^ 19 : ℕ) : ℝ) - ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) →
            |((walkCutHeight (k ^ 19) c π - walkCutHeight (k ^ 19) c π' : ℤ) : ℝ)| ≤
              ((k : ℝ) ^ 20) ^ (-he) * scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') ∧
          ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧
            ((m * k ^ 19 : ℕ) : ℝ) / 4 ≤ (edgeMidpoint e).1 ∧
            (edgeMidpoint e).1 ≤ ((m * k ^ 19 : ℕ) : ℝ) / 3} ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-he))

private abbrev LateLevelGapBound : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000),
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
          Real.log ((k : ℝ) ^ 20) ^ B' * ((k : ℝ) ^ 20) ^ (h₀ / 40000) * scaleR μ ((k : ℝ) ^ 20) t

private abbrev EarlySiteLambdaVanishing : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          ((o.1 * k ^ 19 : ℕ) : ℝ) < ((k : ℝ) ^ 20) ^ (1 - h₀ / 16) →
          siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o = 0

private abbrev LexOptimalWalkUniqueness : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤

private abbrev LateMarksUnits : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ζ : ℝ) (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ tq : ℝ, deriv (slopeCost μ) tq = respTilt μ k t x →
        scaleR μ ((k : ℝ) ^ 19) t / scaleR μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) ∧
        (respShift μ k t : ℝ) / scaleW μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) ∧
        c * ((k : ℝ) ^ 20) ^ (ζ / 10) * scaleR μ ((k : ℝ) ^ 20) t ≤
          scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ∧
        scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ≤
          C * ((k : ℝ) ^ 20) ^ (ζ / 2) * scaleR μ ((k : ℝ) ^ 20) t ∧
        |respTilt μ k t x - deriv (slopeCost μ) t| * respShift μ k t ≤
          C * scaleR μ ((k : ℝ) ^ 19) t

private abbrev UsefulTiltScaling : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t)

private abbrev WholeHoldsWOPBound : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0
                (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight ((q.val.1 ^ 19)) c
                π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)}

private abbrev ScaleRGrowthBound : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

private abbrev LateSumYConclusion (F : Measure ℝ≥0) (μ : PtNorm 1) : Prop :=
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤
        1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |(∫ ω, φ (levelGap μ t (k ^ 19) pr (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw
        F) -
        ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteY μ t (k ^ 19) (respShift μ k t) pr ω o * φ (levelGap μ t (k ^ 19) pr
            (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw F| ≤
        C * ((k : ℝ) ^ 20) ^ (-c₁)

private theorem lateSumYBound
    (h_long_tight : LateWalkTightness) (h_levelGap_le_holdsWOP : LateLevelGapBound)
    (h_siteLambda_early_eq_zero : EarlySiteLambdaVanishing)
    (h_ae_existsUnique_isLexOptimal : LexOptimalWalkUniqueness)
    (h_marks_units : LateMarksUnits) (h_respTilt_slope_scales_of_useful : UsefulTiltScaling)
    (h_whole_holdsWOP : WholeHoldsWOPBound) (h_scaleR_growth : ScaleRGrowthBound)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) : LateSumYConclusion F μ := by
  classical
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  have hp : MeasurePreserving primaryField (sampleLaw F) P := measurePreserving_primaryField F hP
  obtain ⟨ku, hu⟩ := h_ae_existsUnique_isLexOptimal F hU P hP μ hμ
  obtain ⟨_, _, _, _, kq, htilt⟩ := h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨cg, hcg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨K, hK, hR₁⟩ := profileCost_scaleR_one_upper μ
  have hR (t : ℝ) (ht : |t| ≤ 5 / 4) (s : ℝ) (hs : 1 ≤ s) := hgrowth t ht 1 s le_rfl hs
  have hQ (t : ℝ) (ht : |t| ≤ 5 / 4) (s : ℝ) (hs : 1 ≤ s) :
      0 < scaleR μ s t := (mul_pos hcg (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _)).trans_le
        (hR t ht s hs).2.2
  have hW t ht s hs := late_width_upper hs (hQ t ht s hs).le
    (by simpa only [div_one] using (hR t ht s hs).2.1) (hR₁ t ht)
  refine ⟨1 / 10000, by norm_num, fun h₀ hh₀ hh₀' => ?_⟩
  let ζ := h₀ / 100
  let e := ζ / 40
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζ' : ζ < 1 / 100 := by dsimp [ζ]; linarith
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨cu, Cu, hcu, hCu, ks, hs⟩ := h_marks_units F hU P hP μ hμ ζ hζ hζ'
  obtain ⟨c, hc, hbad⟩ := late_measure_bad_of_inputs h_long_tight F hU P hP μ hμ e he
  obtain ⟨Cb, hCb, kb, hbad⟩ := hbad ζ hζ hζ'
  obtain ⟨B', _, hgap⟩ := h_levelGap_le_holdsWOP F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨Cg, hCg, kg, hgap⟩ := hgap c hc
  obtain ⟨Cp, Bp, hCp, _, hwopt⟩ := h_whole_holdsWOP F hU P hP μ hμ 1 zero_lt_one ζ hζ hζ'
  obtain ⟨Cw, hCw, hwhole⟩ := repair_measurableWitness_of_holdsWOP hwopt c hc
  obtain ⟨km, hkm⟩ := late_respLayers_upper hζ
  have htol₀ := late_tolerance hh₀ hcu hCu B' 0
  obtain ⟨kT, hkT⟩ := repair_eventually_pow_nat (p := 20) (by decide) htol₀
  obtain ⟨kW, hkW⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (repair_eventually_log_rpow_le Bp (show (0 : ℝ) < 1 / 2 by norm_num) (c := 1) zero_lt_one)
  have hpower : (0 : ℝ) < ζ / 5 - h₀ / 20000 := by dsimp [ζ]; linarith
  obtain ⟨kD, hkD⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((tendsto_rpow_atTop hpower).eventually_ge_atTop (1 / cu ^ 2))
  obtain ⟨kR, hkR⟩ := exists_nat_ge (max 1 (max 4 ((2 / cg) ^ 4)))
  let M := K ^ 2 + 5 + 3 * Cp * K ^ 2 + K ^ 2
  obtain ⟨kH, hkH⟩ := exists_nat_ge (max 1 (2 * M))
  refine ⟨1, fun B₀ hB₀ => ?_⟩
  obtain ⟨Ce, hCe, ke, hearly⟩ := h_siteLambda_early_eq_zero F hU P hP μ hμ h₀ hh₀ hh₀'
    B₀ (zero_lt_one.trans_le hB₀) c hc
  let k₀ := max 6 (max ku (max kq (max ks (max kb (max kg
    (max km (max kT (max kW (max kD (max kR (max kH ke)))))))))))
  refine ⟨c, Cb + Cg + Cw + Ce, hc, by positivity, k₀, ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hstart hsep hprice hzero φ hφ hLip
  simp only [k₀, max_le_iff] at hk
  obtain ⟨hk6, hku, hkq, hks, hkb, hkg, hkm', hkT', hkW', hkD', hkR', hkH', hke⟩ := hk
  have hk₂ : 2 ≤ k := by omega
  have hk₁ : 1 ≤ k := by omega
  let L := k ^ 19
  let n := (k : ℝ) ^ 20
  let N := (pr.m : ℝ) * (L : ℝ)
  let d := respShift μ k t
  let bL := lagWindow μ t B₀ (k ^ 20) L
  obtain ⟨hL, hn, hkn, hkL, hL₁, hLn⟩ := late_power_scales hk₁
  have hn' := zero_lt_one.trans_le hn
  have hm₆ : 6 ≤ pr.m := hk6.trans ((late_respLayers_large hk₁ hζ.le).trans hm)
  have hm₁ : 1 ≤ pr.m := by omega
  have hN₁ : 1 ≤ N := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm₁) hL₁
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have hNup : N ≤ 3 * n ^ (1 + ζ) := by
    have h := hkm k hkm'
    have hmr : pr.m ≤ 2 * respLayers ζ k := hm'.le
    rw [← Nat.cast_pow] at h
    exact (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hmr) (by positivity)).trans h
  have hRk : max 1 (max 4 ((2 / cg) ^ 4)) ≤ (k : ℝ) :=
    hkR.trans (Nat.cast_le.mpr hkR')
  have hd := late_respShift_pos μ t hcg (by simpa only [Nat.cast_pow] using hkL) hRk
    (by simpa only [L, Nat.cast_pow] using (hR t ht' L hL₁).2.2)
  have hbL : 0 ≤ bL := by
    dsimp only [bL, lagWindow]
    rw [Nat.cast_pow]
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn) _) (hQ t ht' L hL₁).le
  obtain ⟨tq, htq, _, _, htq', _, _⟩ := htilt k hkq t ht x hx
  have htqq := htq.trans hq.symm
  have hQn := hQ t ht' n hn
  obtain ⟨_, _, hQN, _, _⟩ := hs k hks t ht pr.m hm hm' x hx tq htq
  rw [Nat.cast_mul] at hQN
  have hwstart (J) (y) (hy : y ∈ pr.grp J) :=
    (hstart J y hy).trans (late_start_width hn hcu hQn hQN (hkD k hkD'))
  have hdisj : Disjoint (pr.grp .A) (pr.grp .B) :=
    late_groups_disjoint (mul_pos (Real.rpow_pos_of_pos hn' _) (sq_pos_of_pos hQn)) hsep
  have hWB : ∀ ω ∈ (toMeasurable P (lateBad μ tq L pr (n ^ (-e) * scaleR μ N tq)))ᶜ,
      ω ∉ lateBad μ tq L pr (n ^ (-e) * scaleR μ N tq) :=
    fun ω hω hmem => hω (subset_toMeasurable P _ hmem)
  let bad := lateBad μ tq L pr (n ^ (-e) * scaleR μ N tq)
  let gb := primaryField ⁻¹' (toMeasurable P bad)ᶜ
  have hgb : MeasurableSet gb := measurable_primaryField (measurableSet_toMeasurable P _).compl
  have hgb' : sampleLaw F gbᶜ ≤ ENNReal.ofReal (Cb * n ^ (-c)) := by
    dsimp only [gb]
    rw [← preimage_compl, compl_compl, hp.measure_preimage (measurableSet_toMeasurable P
      _).nullMeasurableSet,
      measure_toMeasurable]
    simpa only [bad, N, Nat.cast_mul] using hbad k hkb t ht x hx tq htq' htq pr hm hm'
      hdisj (by simpa only [Nat.cast_mul] using hwstart) hprice hzero
  obtain ⟨gg, hgg, hgg', hgapω⟩ := hgap k hkg t ht x hx pr hq hm hm' hgrp hstart hsep hprice hzero
  obtain ⟨ge, hge, hge', hearlyω⟩ := hearly k hke t ht x hx pr hq hm hm' hgrp hstart hsep hprice
    hzero
  obtain ⟨gw', hgw', hw', hwω⟩ := hwhole ⟨(k, tq), hk₂, htq'⟩
  let gw := primaryField ⁻¹' gw'
  have hgw : MeasurableSet gw := measurable_primaryField hgw'
  have hgw₀ : sampleLaw F gwᶜ ≤ ENNReal.ofReal (Cw * n ^ (-c)) := by
    dsimp only [gw]
    rw [← preimage_compl, hp.measure_preimage hgw'.compl.nullMeasurableSet]
    simpa only [n, Nat.cast_pow] using hw'
  have hau := hu k hku t ht x hx pr hq hm₁ hgrp
  obtain ⟨gl, hgl, hgl₀, hlω⟩ := repair_measurableWitness_of_ae hau
  let G := (((gb ∩ gg) ∩ ge) ∩ gw) ∩ gl
  obtain ⟨hG, hGr⟩ :=
    late_good_intersection (sampleLaw F) (by positivity) (by positivity)
      (by positivity) (by positivity) hgb hgg hge hgw hgl hgb' hgg' hge' hgw₀ hgl₀
  let integrand := fun ω : RSample => φ (levelGap μ t L pr (primaryField ω) / scaleR μ n t)
  have hI : Measurable integrand := hLip.continuous.measurable.comp
    ((((measurable_levelMin μ t L pr .A).ereal_toReal.sub
      (measurable_levelMin μ t L pr .B).ereal_toReal).comp measurable_primaryField).div_const _)
  have hsI := late_integral_sub_siteY_sum_le F μ t L d pr
    (siteSet h₀ (k ^ 20) L d pr.m) integrand hI (fun ω => hφ _)
    (fun o _ => measurable_siteY μ t L d pr o) (hau.mono (fun ω hw J => (hw J).1)) hG
  refine (hsI ?_).trans ?_
  · intro ω hω
    have hl := hlω ω hω.2
    have hu' (J : Cls) := (hl J).1
    obtain ⟨A, hA, _⟩ := hu' .A
    obtain ⟨B, hB, _⟩ := hu' .B
    have ha := late_isLexOptimal_start μ t pr .A ω A hA (hl .A).2.2
    have hb := late_isLexOptimal_start μ t pr .B ω B hB (hl .B).2.2
    have hf (J : Cls) : ∃ a : ℝ, levelMin μ t L pr J (primaryField ω) = (a : EReal) :=
      ⟨_, (EReal.coe_toReal (hl J).2.2 (hl J).2.1).symm⟩
    have hrel :=
      late_relative_gap hn hCu hQn (hkT k hkT') hQN (hgapω ω hω.1.1.1.2)
    have hnear := late_near_minimum htqq hdisj hf hrel
    have hgood := not_not.mp (hWB (primaryField ω) hω.1.1.1.1)
    obtain ⟨edge, heA, heB, _, hmid⟩ := hgood A B (hnear .A A hA ha) (hnear .B B hB hb)
    obtain ⟨cCut, hcCut, hcCutm, htCut⟩ := late_common_cut A hL hm₆ heA hmid
    have hCut := late_cutHeight_eq_of_common_edge μ t pr ω hL A B hA hB ha hb (hu' .A) heA heB
    have hstart' : walkCutHeight L 0 A.walk ≠ walkCutHeight L 0 B.walk := by
      rw [(compact_walkCutHeight_endpoints hL A.walk A.layered).1,
        (compact_walkCutHeight_endpoints hL B.walk B.layered).1]
      exact fun he => Finset.disjoint_left.mp hdisj ha (he ▸ hb)
    have hBound : ∀ i : ℕ, i < cCut →
        |(walkCutHeight L (i : ℤ) A.walk : ℝ)| + d ≤ n ^ 3 / 2 := by
      intro i hi
      have hM : 2 * M ≤ n := (le_max_right 1 _).trans
        (hkH.trans ((Nat.cast_le.mpr hkH').trans hkn))
      obtain ⟨hay, hay'⟩ := late_height_at_start hn hh₀' hCp.le hM (sq_nonneg _)
        (hW t ht' n hn) (hstart .A _ ha)
      have hwholeω := hwω hω.1.2
      have hh := hwholeω 0 pr.m le_rfl (by exact_mod_cast (show 0 < pr.m by omega))
        (by simp only [← Nat.cast_pow]; gcongr; exact_mod_cast hm'.le)
        A.y₀ hay' (L : ℝ)
        (by simpa only [Subtype.coe_mk, Prod.fst, L, Nat.cast_pow] using (le_refl ((k : ℝ) ^ 19)))
        (by
          have hmR : 1 ≤ (pr.m : ℝ) := by exact_mod_cast hm₁
          simpa only [Subtype.coe_mk, Prod.fst, L, Nat.cast_pow, Int.cast_natCast, Int.cast_zero,
            sub_zero] using le_mul_of_one_le_left (pow_nonneg (by positivity : 0 ≤ (k : ℝ)) 19) hmR)
        A.y₁ A.walk A.layered (fun w p hπ =>
          (late_reducedCost_le_of_isLexOptimal A hA ha htqq w p hπ).trans
            (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn) _)
              (hQ tq htq' L hL₁).le)))
      let v := cutSite L i (walkCutHeight L (i : ℤ) A.walk)
      have hv : v ∈ A.walk.support := compact_walkCutHeight_mem_support hL (by omega)
        (by exact_mod_cast hi.le.trans hcCutm) A.walk A.layered
      have hoff := hh.2.2 v hv
      have htime : 0 ≤ (i : ℝ) * L ∧ (i : ℝ) * L ≤ N :=
        ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le.trans hcCutm) (by
          positivity)⟩
      simp only [Int.cast_natCast, Int.cast_zero, zero_mul, mul_zero, sub_zero] at hoff
      have hlog := hkW k hkW'
      rw [one_mul] at hlog
      apply late_height_envelope hn hCp.le hM hay htime.1 htime.2 htq' (hW tq htq' N hN₁)
        (hNup.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by norm_num))) hlog
      · simpa only [d, respShift, scaleW, L, Nat.cast_pow] using
          (Nat.floor_le (sq_nonneg (scaleR μ L t))).trans
          ((hW t ht' L hL₁).trans (mul_le_mul_of_nonneg_left
            (hLn.trans (show n ≤ n ^ 2 from le_self_pow₀ hn (by norm_num))) (sq_nonneg K)))
      · rw [show (walkCutHeight L (i : ℤ) A.walk : ℝ) - ((A.y₀ : ℝ) + tq * ((i : ℝ) * L)) =
          lineOffset tq A.y₀ v by
            simp only [v, lineOffset, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
            ring]
        simpa only [N, L, Nat.cast_pow] using hoff
      · exact sq_nonneg _
    refine late_sum_siteY_eq_one μ t h₀ L d (k ^ 20) pr bL hbL ω hd hu' A B hA hB hstart'
      cCut hcCutm htCut (hcCut ▸ hCut) ?_ ?_ hL
    · simpa only [Nat.cast_pow] using hBound
    · intro o ho hHeight hTime
      exact hearlyω ω hω.1.1.2 o ho (by exact_mod_cast hHeight)
        (by simpa only [Nat.cast_mul, Nat.cast_pow, L] using hTime)
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hGr

theorem sumY_bound_of_useful_of_inputs
    (h_long_tight : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ e : ℝ, 0 < e → ∃ he : ℝ, 0 < he ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ t' : ℝ, |t'| ≤ 5 / 4 → deriv (slopeCost μ) t' = respTilt μ k t x →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ f : ℤ → EReal, (∀ y, f y ≠ ⊥) → (∃ y, f y = 0) → {y : ℤ | f y ≠ ⊤}.Finite →
      (∀ y, f y ≠ ⊤ → 0 ≤ f y ∧ |(y : ℝ)| ≤ scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') →
      P {ω | ¬ ∀ (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^
        19) m b))
          (π' : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) m b')),
          IsLayeredWalk (k ^ 19) 0 m π → IsLayeredWalk (k ^ 19) 0 m π' →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
            => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π' ≤ layeredValue μ t' (k ^ 19) 0 m f (fun
            _ => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          (∀ c : ℤ, ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) ≤ ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) →
            ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤
              ((m * k ^ 19 : ℕ) : ℝ) - ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) →
            |((walkCutHeight (k ^ 19) c π - walkCutHeight (k ^ 19) c π' : ℤ) : ℝ)| ≤
              ((k : ℝ) ^ 20) ^ (-he) * scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') ∧
          ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧
            ((m * k ^ 19 : ℕ) : ℝ) / 4 ≤ (edgeMidpoint e).1 ∧
            (edgeMidpoint e).1 ≤ ((m * k ^ 19 : ℕ) : ℝ) / 3} ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-he)))
    (h_levelGap_le_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000),
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
          Real.log ((k : ℝ) ^ 20) ^ B' * ((k : ℝ) ^ 20) ^ (h₀ / 40000) * scaleR μ ((k : ℝ) ^ 20) t)
    (h_siteLambda_early_eq_zero : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          ((o.1 * k ^ 19 : ℕ) : ℝ) < ((k : ℝ) ^ 20) ^ (1 - h₀ / 16) →
          siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o = 0)
    (h_ae_existsUnique_isLexOptimal : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤)
    (h_marks_units : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ζ : ℝ) (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ tq : ℝ, deriv (slopeCost μ) tq = respTilt μ k t x →
        scaleR μ ((k : ℝ) ^ 19) t / scaleR μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) ∧
        (respShift μ k t : ℝ) / scaleW μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) ∧
        c * ((k : ℝ) ^ 20) ^ (ζ / 10) * scaleR μ ((k : ℝ) ^ 20) t ≤
          scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ∧
        scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ≤
          C * ((k : ℝ) ^ 20) ^ (ζ / 2) * scaleR μ ((k : ℝ) ^ 20) t ∧
        |respTilt μ k t x - deriv (slopeCost μ) t| * respShift μ k t ≤
          C * scaleR μ ((k : ℝ) ^ 19) t)
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (h_whole_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0
                (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight ((q.val.1 ^ 19)) c
                π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)})
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤
        1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |(∫ ω, φ (levelGap μ t (k ^ 19) pr (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw
        F) -
        ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteY μ t (k ^ 19) (respShift μ k t) pr ω o * φ (levelGap μ t (k ^ 19) pr
            (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw F| ≤
        C * ((k : ℝ) ^ 20) ^ (-c₁) := by
  exact lateSumYBound h_long_tight h_levelGap_le_holdsWOP h_siteLambda_early_eq_zero
    h_ae_existsUnique_isLexOptimal h_marks_units h_respTilt_slope_scales_of_useful h_whole_holdsWOP
    h_scaleR_growth F hU P hP μ hμ

end FPPCurvature
