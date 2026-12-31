/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Marks.Good.Prices
public import LeanPool.FPPFluctuations.Curvature.Marks.Good.Walks
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Marks.Good.CloseScales
import LeanPool.FPPFluctuations.Curvature.Marks.Good.Failures
import LeanPool.FPPFluctuations.Curvature.Marks.Good.Mass
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Scales
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Sites
import LeanPool.FPPFluctuations.Curvature.Marks.Late.DiscardBounds
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.SiteMeasurable
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Good marks up to a polynomially small discarded mass (pl:4381–4400). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace FPPCurvature

open CurvatureVariance FPPLattice

private noncomputable def goodStripBad (μ : PtNorm 1) (k m : ℕ) (t' e he : ℝ)
    (f : ℤ → EReal) : Set (Config 1) :=
  {ω | ¬ ∀ (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19) m b))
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
            (edgeMidpoint e).1 ≤ ((m * k ^ 19 : ℕ) : ℝ) / 3}

private theorem good_class_price_ne_bot (pr : LayerProblem) (J : Cls) (a : ℤ) :
    goodClassPrice pr J a ≠ ⊥ := by
  unfold goodClassPrice
  split
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

private theorem good_class_price_zero (pr : LayerProblem) (J : Cls)
    (h : ∃ a ∈ pr.grp J, pr.price J a = 0) : ∃ a, goodClassPrice pr J a = 0 := by
  obtain ⟨a, ha, hp⟩ := h
  exact ⟨a, by simp only [goodClassPrice, ite_eq_left ha, hp, EReal.coe_zero]⟩

private theorem good_class_price_finite (pr : LayerProblem) (J : Cls) :
    {a | goodClassPrice pr J a ≠ ⊤}.Finite := by
  convert (pr.grp J).finite_toSet using 1
  ext a
  by_cases ha : a ∈ pr.grp J <;> simp [goodClassPrice, ha]

private theorem good_class_price_bounds (pr : LayerProblem) (J : Cls) {W : ℝ}
    (hprice : ∀ a ∈ pr.grp J, 0 ≤ pr.price J a)
    (hstart : ∀ a ∈ pr.grp J, |(a : ℝ)| ≤ W) (a : ℤ) (ha : goodClassPrice pr J a ≠ ⊤) :
    0 ≤ goodClassPrice pr J a ∧ |(a : ℝ)| ≤ W := by
  classical
  by_cases h : a ∈ pr.grp J
  · rw [goodClassPrice, ite_eq_left h]
    exact ⟨EReal.coe_nonneg.mpr (hprice a h), hstart a h⟩
  · exact (ha (by rw [goodClassPrice, ite_eq_right h])).elim

private theorem good_close_radius_bound (μ : PtNorm 1) (k : ℕ) (h₀ he gl C A t tq N : ℝ) (hA : 0 ≤
  A)
    (hL : 1 ≤ k ^ 19) (hn : 1 ≤ (k : ℝ) ^ 20) (hh₀ : 0 < h₀) (hgl : 0 < gl)
    (hQ : ∀ l r : ℝ, 1 ≤ l → l ≤ r →
      gl * (r / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ r t ∧
      scaleR μ r t ≤ Real.sqrt (r / l) * scaleR μ l t)
    (hQNhi : scaleR μ N tq ≤ C * ((k : ℝ) ^ 20) ^ (h₀ / 100 / 2) * scaleR μ ((k : ℝ) ^ 20) t)
    (haClose : let n := (k : ℝ) ^ 20
      n ^ (-he) * (C ^ 2 * n ^ (h₀ / 100 + h₀ / 4)) +
        (A + 1) * ((gl ^ 2)⁻¹ * n ^ (-(1 / 20 - h₀ / 4) / 5)) ≤ n ^ (-(h₀ / 2)))
    (j : ℕ) (hj : j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4)) :
    let r : ℝ := (2 : ℝ) ^ j * (k : ℝ) ^ 19
    ((k : ℝ) ^ 20) ^ (-he) * scaleW μ N tq + (A + 1) * scaleW μ ((k : ℝ) ^ 19) t ≤
      ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ r t := by
  let n : ℝ := (k : ℝ) ^ 20
  let ζ := h₀ / 100
  let WL := scaleW μ ((k : ℝ) ^ 19) t
  have hn₀ := zero_lt_one.trans_le hn
  have hQNhi' := good_scaleW_le_of_scaleR_le μ hQNhi
  let r : ℝ := (2 : ℝ) ^ j * (k : ℝ) ^ 19
  have hL₁ : 1 ≤ (k : ℝ) ^ 19 := by exact_mod_cast hL
  have hlr : (k : ℝ) ^ 19 ≤ r := by
    dsimp only [r]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (by positivity : 0 ≤ (k : ℝ) ^ 19)
  have hr₁ := hL₁.trans hlr
  have hr := zero_lt_one.trans_le hr₁
  have ⟨hjr₁, hjr₂⟩ := good_radius_bounds hj
  have hrn : r ≤ n := (by simpa only [r, n, Nat.cast_pow] using hjr₂ : r ≤ n ^ (1 - h₀ / 8)).trans
    ((Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hh₀] : 1 - h₀ / 8 ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hWrn := good_scaleW_le_of_scaleR_le μ (hQ r n hr₁ hrn).2
  rw [Real.sq_sqrt (by positivity)] at hWrn
  have hratio : n / r ≤ n ^ (h₀ / 4) := by
    apply (div_le_iff₀ hr).mpr
    calc
      _ = n ^ (h₀ / 4) * n ^ (1 - h₀ / 4) := by rw [← Real.rpow_add hn₀, show h₀ / 4 + (1 - h₀ / 4)
        = 1 by ring, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [r, n, Nat.cast_pow] using hjr₁) (by
        positivity)
  have hWidthN : scaleW μ N tq ≤ (C ^ 2 * n ^ (ζ + h₀ / 4)) * scaleW μ r t := by
    have hp : (n ^ (ζ / 2)) ^ (2 : ℕ) = n ^ ζ := by
      rw [← Real.rpow_natCast (n ^ (ζ / 2)) 2, ← Real.rpow_mul hn₀.le]
      congr 1
      ring
    calc
      _ ≤ (C * n ^ (ζ / 2)) ^ 2 * scaleW μ n t := hQNhi'
      _ ≤ (C * n ^ (ζ / 2)) ^ 2 * (n ^ (h₀ / 4) * scaleW μ r t) :=
        mul_le_mul_of_nonneg_left (hWrn.trans (mul_le_mul_of_nonneg_right hratio (sq_nonneg _)))
          (sq_nonneg _)
      _ = _ := by
        rw [mul_pow, hp, ← mul_assoc, mul_assoc (C ^ 2), ← Real.rpow_add hn₀]
  have hWidthL : WL ≤ ((gl ^ 2)⁻¹ * n ^ (-(1 / 20 - h₀ / 4) / 5)) * scaleW μ r t := by
    have hLn : n ^ (19 / 20 : ℝ) = (k : ℝ) ^ 19 := by
      dsimp only [n]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ))]
      norm_num
    have hratio' : n ^ (1 / 20 - h₀ / 4) ≤ r / (k : ℝ) ^ 19 := by
      apply (le_div_iff₀ (zero_lt_one.trans_le hL₁)).mpr
      rw [← hLn, ← Real.rpow_add hn₀, show 1 / 20 - h₀ / 4 + 19 / 20 = 1 - h₀ / 4 by ring]
      simpa only [r, n, Nat.cast_pow] using hjr₁
    have hg := good_scaleW_lower μ (by positivity : 0 ≤ gl * (r / (k : ℝ) ^ 19) ^ (1 / 10 : ℝ))
      (hQ ((k : ℝ) ^ 19) r hL₁ hlr).1
    have hgg : (gl ^ 2 * n ^ ((1 / 20 - h₀ / 4) / 5)) * WL ≤ scaleW μ r t := by
      refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans hg
      have hpow : ((r / (k : ℝ) ^ 19) ^ (1 / 10 : ℝ)) ^ (2 : ℕ) =
          (r / (k : ℝ) ^ 19) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [mul_pow, hpow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg gl)
      rw [show (1 / 20 - h₀ / 4) / 5 = (1 / 20 - h₀ / 4) * (1 / 5) by ring, Real.rpow_mul hn₀.le]
      exact Real.rpow_le_rpow (by positivity) hratio' (by norm_num)
    have hd : 0 < gl ^ 2 * n ^ ((1 / 20 - h₀ / 4) / 5) := by positivity
    have hh := (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hgg)
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn₀.le, mul_comm (scaleW μ r t)] at hh
    simpa only [neg_div] using hh
  change n ^ (-he) * scaleW μ N tq + (A + 1) * WL ≤
      n ^ (-(h₀ / 2)) * scaleW μ r t
  calc
    _ ≤ n ^ (-he) * ((C ^ 2 * n ^ (ζ + h₀ / 4)) * scaleW μ r t) +
        (A + 1) * (((gl ^ 2)⁻¹ * n ^ (-(1 / 20 - h₀ / 4) / 5)) * scaleW μ r t) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hWidthN (by positivity))
        (mul_le_mul_of_nonneg_left hWidthL (by linarith only [hA]))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right haClose (show 0 ≤ scaleW μ r t from sq_nonneg _)
      simpa only [n, ζ, add_mul, mul_assoc] using h

private theorem good_mass_finish {n he cf K Cm Cf B₀ I : ℝ} {p q : ℝ≥0∞}
    (hn : 1 ≤ n) (hhe : 0 < he) (_hcf : 0 < cf) (hK : 0 < K) (hCm : 0 < Cm) (hCf : 0 < Cf)
    (htE : p ≤ ENNReal.ofReal (K * n ^ (-he)))
    (hIm : I ≤ Cm * n ^ (he / 8))
    (hiBad : q ≤ ENNReal.ofReal (Cf * n ^ (-cf)))
    (haCost : Real.log n ^ (2 * B₀) ≤ n ^ (cf / 2)) :
    let c₅ := min (he / 4) (cf / 2)
    let a := n ^ (he / 2)
    let M := 9 * Real.log n ^ (2 * B₀)
    ENNReal.ofReal a * p + ENNReal.ofReal (a⁻¹ * I) + ENNReal.ofReal M * q ≤
      ENNReal.ofReal ((K + Cm + 9 * Cf) * n ^ (-c₅)) := by
  let c₅ := min (he / 4) (cf / 2)
  let a := n ^ (he / 2)
  let M := 9 * Real.log n ^ (2 * B₀)
  have hn₀ := zero_lt_one.trans_le hn
  have h₁ : ENNReal.ofReal a * p ≤ ENNReal.ofReal (K * n ^ (-c₅)) := by
    refine (mul_le_mul_right htE _).trans ?_
    rw [← ENNReal.ofReal_mul (show 0 ≤ a by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [a]
    rw [mul_left_comm, ← Real.rpow_add hn₀]
    gcongr
    have hc₅ := min_le_left (he / 4) (cf / 2)
    linarith only [hc₅, hhe]
  have h₂ : ENNReal.ofReal (a⁻¹ * I) ≤
      ENNReal.ofReal (Cm * n ^ (-c₅)) := by
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left hIm (by positivity : 0 ≤ a⁻¹)).trans ?_
    dsimp only [a]
    rw [← Real.rpow_neg hn₀.le, mul_left_comm, ← Real.rpow_add hn₀]
    gcongr
    have hc₅ := min_le_left (he / 4) (cf / 2)
    linarith only [hc₅, hhe]
  have h₃ : ENNReal.ofReal M * q ≤
      ENNReal.ofReal (9 * Cf * n ^ (-c₅)) := by
    refine (mul_le_mul_right hiBad _).trans ?_
    rw [← ENNReal.ofReal_mul (show 0 ≤ M from mul_nonneg (by norm_num) (Real.rpow_nonneg
      (Real.log_nonneg hn) _))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (9 * n ^ (cf / 2)) * (Cf * n ^ (-cf)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haCost (by norm_num)) (by positivity)
      _ = 9 * Cf * n ^ (cf / 2 - cf) := by rw [mul_mul_mul_comm, ← Real.rpow_add hn₀,
        sub_eq_add_neg]
      _ ≤ _ := by
        gcongr
        have hc₅ := min_le_right (he / 4) (cf / 2)
        linarith only [hc₅]
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem good_close_pointwise (μ : PtNorm 1) (k : ℕ) (pr : LayerProblem)
    (t tq h₀ B₀ he Br A R U : ℝ) (ω : RSample) (o : Site)
    (hk₁ : 1 ≤ k) (htq : deriv (slopeCost μ) tq = pr.q)
    (hUupper : scaleR μ 1 t ≤ U)
    (hgrowth : ∀ l r : ℝ, 1 ≤ l → l ≤ r → scaleR μ r t ≤ Real.sqrt (r / l) * scaleR μ l t)
    (hUlarge : 2 * U ^ 2 ≤ (k : ℝ) ^ 20) (hlog : 2 ≤ Real.log ((k : ℝ) ^ 20))
    (ho : o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m)
    (hiEnc : IsEncounter μ t (k ^ 19) 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
      A R o.1 (o.2 * (respShift μ k t : ℤ)) (primaryField ω))
    (hLex : ∀ J : Cls, ∃! V : FullWalk (k ^ 19) pr.m, IsLexOptimal μ t (k ^ 19) pr J ω V)
    (hlongA : primaryField ω ∉ goodStripBad μ k pr.m tq (1 / 1000) he (goodClassPrice pr .A))
    (hlongB : primaryField ω ∉ goodStripBad μ k pr.m tq (1 / 1000) he (goodClassPrice pr .B))
    (htimes : let N := ((pr.m * k ^ 19 : ℕ) : ℝ)
      let n := (k : ℝ) ^ 20
      N * n ^ (-he) ≤ (o.1 : ℝ) * (k ^ 19 : ℕ) ∧ (o.1 : ℝ) * (k ^ 19 : ℕ) ≤ N - N * n ^ (-he))
    (hslt : max A (Real.log ((k : ℝ) ^ 20) ^ Br) * scaleR μ ((k : ℝ) ^ 19) t ≤
      ((k : ℝ) ^ 20) ^ (-(1 / 1000 : ℝ)) * scaleR μ ((pr.m * k ^ 19 : ℕ) : ℝ) tq)
    (hwidth : ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4),
      let n := (k : ℝ) ^ 20
      let r := (2 : ℝ) ^ j * (k : ℝ) ^ 19
      n ^ (-he) * scaleW μ ((pr.m * k ^ 19 : ℕ) : ℝ) tq + (A + 1) * scaleW μ ((k : ℝ) ^ 19) t ≤
        n ^ (-(h₀ / 2)) * scaleW μ r t)
    (hrepair :
        ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
        ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m o.1 κ, ∀ v M : ℝ,
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W =
            (v : EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) →
          v ≤ M + Real.log ((k : ℝ) ^ 20) ^ (B₀ + 2) * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) o.1 (W.y₁ - boolShift (respShift μ k t)
              κ.dispCut))| ≤ Real.log ((k : ℝ) ^ 20) ^ Br * scaleW μ ((k : ℝ) ^ 19) t) ∧
          ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) o.1 W.y₁)
              (cutSite (k ^ 19) (o.1 + 1) (W.y₂ - boolShift (respShift μ k t) κ.dispNext)),
            IsLayeredWalk (k ^ 19) o.1 (o.1 + 1) ρ ∧
            arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ +
                ((kernelCost μ t (primaryField ω) W.pre + kernelCost μ t (primaryField ω) ρ +
                  kernelCost μ t (primaryField ω) W.post -
                  (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
              ((M + Real.log ((k : ℝ) ^ 20) ^ Br * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal)) :
    ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) o.2) →
          ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m o.1 κ,
            IsShortOption μ t (k ^ 19) (respShift μ k t) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) J
              (primaryField ω) (auxField ω) W →
            ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4),
              |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
              |((W.y₁ - boolShift (respShift μ k t) κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) :
                ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t := by
  let L : ℕ := k ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  let N : ℝ := ((pr.m * L : ℕ) : ℝ)
  let d := respShift μ k t
  let QL := scaleR μ ((k : ℝ) ^ 19) t
  let WL := scaleW μ ((k : ℝ) ^ 19) t
  let bL := lagWindow μ t B₀ (k ^ 20) L
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
  have hn₀ := zero_lt_one.trans_le hn
  intro J κ hκ W hshort j hj
  obtain ⟨v, M, hv, hM, hslack⟩ := hshort
  obtain ⟨hi, _, _, hy⟩ := good_site_bounds ho
  have hLd : (k : ℝ) ^ 19 ≤ n := pow_le_pow_right₀ (by exact_mod_cast hk₁) (by decide)
  have hD : (d : ℝ) ≤ n ^ 3 / 2 := by
    have hR : scaleR μ ((k : ℝ) ^ 19) t ≤ Real.sqrt ((k : ℝ) ^ 19) * U := by
      have h := hgrowth 1 ((k : ℝ) ^ 19) le_rfl (one_le_pow₀ (by exact_mod_cast hk₁))
      rw [div_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left hUupper (Real.sqrt_nonneg _))
    calc
      _ ≤ WL := repair_respShift_le μ k t
      _ ≤ U ^ 2 * (k : ℝ) ^ 19 := repair_scaleW_upper_linear (by positivity) (Real.sSup_nonneg fun
        _ h => h.1.le) hR
      _ ≤ U ^ 2 * n := by gcongr
      _ ≤ n * n / 2 := by nlinarith only [mul_le_mul_of_nonneg_right hUlarge hn₀.le]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg n)]
  have hkext : κ.IsExtAdmissible (k ^ 20) :=
    good_admissible_extended (by simpa only [Nat.cast_pow] using hD) hy hκ
  have hLag : 4 * bL ≤ Real.log n ^ (B₀ + 2) * QL := by
    have hhlog : 0 < Real.log n := by linarith only [hlog]
    have hsq : 4 ≤ (Real.log n) ^ 2 := by
      nlinarith only [hlog, mul_le_mul_of_nonneg_right hlog hhlog.le]
    simp only [bL, L, lagWindow, Nat.cast_pow, QL]
    change 4 * (Real.log n ^ B₀ * scaleR μ ((k : ℝ) ^ 19) t) ≤ _
    rw [Real.rpow_add hhlog, Real.rpow_ofNat]
    calc
      _ = (Real.log n ^ B₀ * scaleR μ ((k : ℝ) ^ 19) t) * 4 := mul_comm _ _
      _ ≤ (Real.log n ^ B₀ * scaleR μ ((k : ℝ) ^ 19) t) * (Real.log n) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (Real.rpow_nonneg hhlog.le _)
          (Real.sSup_nonneg fun _ h => h.1.le))
      _ = _ := by ring
  obtain ⟨_, _, _, _, ρ, hρ, hρv⟩ := hrepair J κ hkext W v M hv hM
    (hslack.trans (add_le_add le_rfl hLag))
  obtain ⟨V, _, hcut, _, hV⟩ := good_replacement_walk (J := J) hL hi W ρ hρ
  let J' : Fin 2 := match J with | .A => 0 | .B => 1
  have hJ' : problemCls J' = J := by cases J <;> rfl
  obtain ⟨V', hV', hcut'⟩ := good_walk_of_encounter μ t L hL pr ω o.1 hi.le
    (o.2 * (d : ℤ)) A R J' M (hJ'.symm ▸ hM) (ExistsUnique.exists (hLex (problemCls J'))) hiEnc
  rw [hJ'] at hV'
  let s := n ^ (-(1 / 1000 : ℝ)) * scaleR μ N tq
  have hQL₀ : 0 ≤ QL := Real.sSup_nonneg fun _ h => h.1.le
  have hslA : A * QL ≤ s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hQL₀).trans hslt
  have hslR : Real.log n ^ Br * QL ≤ s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hQL₀).trans hslt
  have hnearV := good_class_near μ t tq L pr htq J (primaryField ω) V s M hM
    ((hV.trans_le hρv).trans (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl hslR)))
  have hnearV' := good_class_near μ t tq L pr htq J (primaryField ω) V' s M hM
    (hV'.trans (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl (by simpa only [L, Nat.cast_pow] using
      hslA))))
  obtain ⟨hlt, hut⟩ := htimes
  have hdist : |((walkCutHeight L o.1 V.walk - walkCutHeight L o.1 V'.walk : ℤ) : ℝ)| ≤
      n ^ (-he) * scaleW μ N tq := by
    cases J
    · have hl := not_not.mp hlongA
      exact (hl V.y₀ V.y₁ V'.y₀ V'.y₁ V.walk V'.walk V.layered V'.layered hnearV hnearV').1
        o.1 (by simpa only [Int.cast_mul, Int.cast_natCast] using hlt)
        (by simpa only [Int.cast_mul, Int.cast_natCast] using hut)
    · have hl := not_not.mp hlongB
      exact (hl V.y₀ V.y₁ V'.y₀ V'.y₁ V.walk V'.walk V.layered V'.layered hnearV hnearV').1
        o.1 (by simpa only [Int.cast_mul, Int.cast_natCast] using hlt)
        (by simpa only [Int.cast_mul, Int.cast_natCast] using hut)
  rw [hcut] at hdist
  have hOne : |((W.y₁ - o.2 * (d : ℤ) : ℤ) : ℝ)| ≤ n ^ (-he) * scaleW μ N tq + A * WL := by
    have hcut'' : |((walkCutHeight L o.1 V'.walk - o.2 * (d : ℤ) : ℤ) : ℝ)| ≤ A * WL := by
      simpa only [L, Nat.cast_pow] using hcut'
    have hsplit : W.y₁ - o.2 * (d : ℤ) =
        (W.y₁ - walkCutHeight L o.1 V'.walk) + (walkCutHeight L o.1 V'.walk - o.2 * (d : ℤ)) :=
          by ring
    rw [hsplit, Int.cast_add]
    exact (abs_add_le ..).trans (add_le_add hdist hcut'')
  have hTwo : |((W.y₁ - boolShift d κ.dispCut - o.2 * (d : ℤ) : ℤ) : ℝ)| ≤
      n ^ (-he) * scaleW μ N tq + (A + 1) * WL := by
    have hb : |(boolShift d κ.dispCut : ℝ)| ≤ WL := by
      cases κ.dispCut
      · change |((0 : ℤ) : ℝ)| ≤ _
        simp only [Int.cast_zero, abs_zero]
        exact sq_nonneg _
      · change |((d : ℤ) : ℝ)| ≤ _
        simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
          using repair_respShift_le μ k t
    have h' : W.y₁ - boolShift d κ.dispCut - o.2 * (d : ℤ) =
        (W.y₁ - o.2 * (d : ℤ)) - boolShift d κ.dispCut := by ring
    rw [h', Int.cast_sub]
    exact (abs_sub _ _).trans ((add_le_add hOne hb).trans_eq (by ring))
  have hTotal := hwidth j hj
  have hOne' := hOne.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    zero_le_one) (sq_nonneg _))).trans hTotal)
  exact ⟨by simpa only [n, Nat.cast_pow] using hOne', by
    simpa only [n, Nat.cast_pow] using hTwo.trans hTotal⟩

private theorem good_common_event {F : Measure ℝ≥0} {P : Measure (Config
  1)}
    (hmp : MeasurePreserving primaryField (sampleLaw F) P)
    {n he Ce Cr Cl : ℝ} (_hn : 1 ≤ n) (hCe : 0 < Ce) (hCr : 0 < Cr) (hCl : 0 < Cl)
    {Ge Gr Gu : Set RSample} {Ga Gb : Set (Config 1)}
    (hGe : MeasurableSet Ge) (hGr : MeasurableSet Gr) (hGa : MeasurableSet Ga)
    (hGb : MeasurableSet Gb) (hGu : MeasurableSet Gu)
    (hte : (sampleLaw F) Geᶜ ≤ ENNReal.ofReal (Ce * n ^ (-he)))
    (htr : (sampleLaw F) Grᶜ ≤ ENNReal.ofReal (Cr * n ^ (-he)))
    (hta : P Gaᶜ ≤ ENNReal.ofReal (Cl * n ^ (-he)))
    (htb : P Gbᶜ ≤ ENNReal.ofReal (Cl * n ^ (-he)))
    (htu : (sampleLaw F) Guᶜ = 0) :
    let E := (((Ge ∩ Gr) ∩ (primaryField ⁻¹' Ga ∩ primaryField ⁻¹' Gb)) ∩ Gu)
    MeasurableSet E ∧ (sampleLaw F) Eᶜ ≤ ENNReal.ofReal ((Ce + Cr + 2 * Cl) * n ^ (-he)) := by
  have hGpa := hmp.measurable hGa
  have hGpb := hmp.measurable hGb
  have htp (G : Set (Config 1)) (hG : MeasurableSet G) :
      sampleLaw F (primaryField ⁻¹' G)ᶜ = P Gᶜ := by
    rw [← preimage_compl, hmp.measure_preimage hG.compl.nullMeasurableSet]
  let E := (((Ge ∩ Gr) ∩ (primaryField ⁻¹' Ga ∩ primaryField ⁻¹' Gb)) ∩ Gu)
  have haNonneg : 0 ≤ Cl * n ^ (-he) := by positivity
  obtain ⟨hGear, htear⟩ := repair_measurableWitness_inter
    (by positivity : 0 ≤ Ce * n ^ (-he)) (by positivity : 0 ≤ Cr * n ^ (-he)) hGe hGr hte htr
  obtain ⟨hGab, htab⟩ := repair_measurableWitness_inter haNonneg haNonneg hGpa hGpb
    (by rw [htp Ga hGa]; exact hta) (by rw [htp Gb hGb]; exact htb)
  obtain ⟨hGₑ, htₑ⟩ := repair_measurableWitness_inter
    (by positivity : 0 ≤ Ce * n ^ (-he) + Cr * n ^ (-he))
    (by positivity : 0 ≤ Cl * n ^ (-he) + Cl * n ^ (-he)) hGear hGab htear htab
  have hE : MeasurableSet E := hGₑ.inter hGu
  refine ⟨hE, ?_⟩
  change sampleLaw F Eᶜ ≤ ENNReal.ofReal ((Ce + Cr + 2 * Cl) * n ^ (-he))
  dsimp only [E]
  rw [compl_inter]
  refine (measure_union_le _ _).trans ?_
  rw [htu, add_zero]
  refine htₑ.trans_eq ?_
  congr 1
  ring

private theorem good_bad_count_pullback {Ω Ω' ι κ : Type*} [DecidableEq κ]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω → Ω'} (hmp : MeasurePreserving f P P') (S : Finset ι) (V : Finset κ)
    (B : Ω' → Finset κ) (idx : ι → κ) (hinj : Function.Injective idx)
    (hBV : ∀ ω, B ω ⊆ V) (hBadMem : ∀ o, MeasurableSet {ω | o ∈ B ω}) :
    let bad : Ω → Finset ι := fun ω => S.filter (fun o => idx o ∈ B (f ω))
    (∀ o, MeasurableSet {ω | o ∈ bad ω}) ∧
      Measurable (fun ω => ((bad ω).card : ℝ≥0∞)) ∧
      (∫⁻ ω, ((bad ω).card : ℝ≥0∞) ∂P) ≤ ∫⁻ ω, ((B ω).card : ℝ≥0∞) ∂P' := by
  classical
  let bad : Ω → Finset ι := fun ω => S.filter (fun o => idx o ∈ B (f ω))
  have hBcard : Measurable (fun ω => ((B ω).card : ℝ≥0∞)) := by
    have hk := good_measurable_filter_card V (fun o ω => o ∈ B ω) (fun o _ => hBadMem o)
    convert hk using 1
    funext ω
    congr 1
    apply congrArg Finset.card
    ext o
    simp only [Finset.mem_filter]
    exact ⟨fun ho => ⟨hBV ω ho, ho⟩, And.right⟩
  have hbadMem (o : ι) : MeasurableSet {ω | o ∈ bad ω} := by
    simp only [bad, Finset.mem_filter]
    exact (MeasurableSet.const _).inter (hmp.measurable (hBadMem (idx o)))
  have hbadCount := good_measurable_filter_card S (fun o ω => idx o ∈ B (f ω))
    (fun o _ => hmp.measurable (hBadMem (idx o)))
  have hbadCount' : Measurable (fun ω => ((bad ω).card : ℝ≥0∞)) := by
    convert hbadCount using 1
    funext ω
    congr 1
    apply congrArg Finset.card
    ext o
    simp only [bad, Finset.mem_filter]
  refine ⟨hbadMem, hbadCount', ?_⟩
  have hcount (ω : Ω) : (bad ω).card ≤ (B (f ω)).card := by
    exact Finset.card_le_card_of_injOn idx (fun o ho => (Finset.mem_filter.mp ho).2)
      (fun a _ b _ hab => hinj hab)
  calc
    _ ≤ ∫⁻ ω, ((B (f ω)).card : ℝ≥0∞) ∂P :=
      lintegral_mono fun ω => Nat.cast_le.mpr (hcount ω)
    _ = _ := hmp.lintegral_comp hBcard

private theorem good_short_long_slack {n A₀ Br C c ζ QL Qn QN : ℝ}
    (hn : 1 ≤ n) (hQn : 0 < Qn) (hQL : QL / Qn ≤ C * n ^ (-(1 / 200 : ℝ)))
    (hQNlo : c * n ^ (ζ / 10) * Qn ≤ QN)
    (hSlack : max (Real.log n ^ A₀) (Real.log n ^ Br) * (C * n ^ (-(1 / 200 : ℝ))) ≤
      n ^ (-(1 / 1000 : ℝ)) * (c * n ^ (ζ / 10))) :
    max (Real.log n ^ A₀) (Real.log n ^ Br) * QL ≤ n ^ (-(1 / 1000 : ℝ)) * QN := by
  have hLogs : 0 ≤ max (Real.log n ^ A₀) (Real.log n ^ Br) :=
    (Real.rpow_nonneg (Real.log_nonneg hn) _).trans (le_max_left ..)
  calc
    _ ≤ max (Real.log n ^ A₀) (Real.log n ^ Br) *
        ((C * n ^ (-(1 / 200 : ℝ))) * Qn) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hQn).mp hQL) hLogs
    _ = (max (Real.log n ^ A₀) (Real.log n ^ Br) * (C * n ^ (-(1 / 200 : ℝ)))) * Qn :=
      (mul_assoc ..).symm
    _ ≤ (n ^ (-(1 / 1000 : ℝ)) * (c * n ^ (ζ / 10))) * Qn :=
      mul_le_mul_of_nonneg_right hSlack hQn.le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hQNlo (Real.rpow_nonneg (by linarith only [hn]) _)

private theorem good_start_comparison (μ : PtNorm 1) {n N h₀ c t tq : ℝ}
    (hn : 0 < n) (hStart : n ^ (h₀ / 20000) ≤ c ^ 2 * n ^ (h₀ / 100 / 5))
    (hLong : (c * n ^ (h₀ / 100 / 10)) ^ 2 * scaleW μ n t ≤ scaleW μ N tq) :
    n ^ (h₀ / 20000) * scaleW μ n t ≤ scaleW μ N tq := by
  have hpow : (n ^ (h₀ / 100 / 10)) ^ (2 : ℕ) = n ^ (h₀ / 100 / 5) := by
    rw [← Real.rpow_natCast (n ^ (h₀ / 100 / 10)) 2, ← Real.rpow_mul hn.le]
    congr 1
    ring
  have hW : 0 ≤ scaleW μ n t := sq_nonneg _
  exact (mul_le_mul_of_nonneg_right hStart hW).trans (by simpa only [mul_pow, hpow] using hLong)

private theorem good_layers_upper {k m : ℕ} {ζ : ℝ}
    (hm : m ≤ 2 * respLayers ζ k)
    (hUpper : 2 * (respLayers ζ k : ℝ) * (k : ℝ) ^ 19 ≤
      3 * ((k : ℝ) ^ 20) ^ (1 + ζ)) :
    ((m * k ^ 19 : ℕ) : ℝ) ≤ 3 * ((k : ℝ) ^ 20) ^ (1 + ζ) := by
  have H : (m : ℝ) ≤ 2 * (respLayers ζ k : ℝ) := by exact_mod_cast hm
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    (mul_le_mul_of_nonneg_right H (pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 19)).trans hUpper

section

variable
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
    (h_siteLambda_sum_moment_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
      ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      Integrable (fun ω => (∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, siteLambda μ
        t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o) ^ j)
        (sampleLaw F) ∧
      ∫ ω, (∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, siteLambda μ t (k ^ 19)
        (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o) ^ j ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ ε)
    (h_siteLambda_pos_mem_encounterSet : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ lam₁ υ : ℝ, 0 < lam₁ → lam₁ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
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
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) : ℝ) →
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o →
          ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
            (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
            (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) (primaryField ω))
    (h_optionWalk_repair : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₁ : ℝ) (_hB₁ : 0 < B₁),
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
        ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
        ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m i κ, ∀ v M : ℝ,
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W =
            (v : EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) →
          v ≤ M + Real.log ((k : ℝ) ^ 20) ^ B₁ * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ - boolShift (respShift μ k t)
              κ.dispCut))| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleW μ ((k : ℝ) ^ 19) t) ∧
          ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) i W.y₁)
              (cutSite (k ^ 19) (i + 1) (W.y₂ - boolShift (respShift μ k t) κ.dispNext)),
            IsLayeredWalk (k ^ 19) i (i + 1) ρ ∧
            arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ +
                ((kernelCost μ t (primaryField ω) W.pre + kernelCost μ t (primaryField ω) ρ +
                  kernelCost μ t (primaryField ω) W.post -
                  (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
              ((M + Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal))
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
    (h_encounter_many_fail_le_of_useful : by
      classical
      exact (∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁) (_hlam₁₂ :
      lam₁ < lam₂)
      (_hlam₂ : lam₂ < 1 / 20) (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2) (_hA₀ : 1 ≤ A₀)
      (T₀ : ℕ) (_hT₀ : 4 ≤ T₀) (D₀ τ : ℝ) (_hD₀ : 1 ≤ D₀) (_hτ : 0 < τ) (_hτ' : τ < 1 / 4),
      ∀ δ : ℝ, 0 < δ → ∃ σ c₁ C : ℝ, 0 < σ ∧ 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal),
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∫⁻ ω, (((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).filter
          fun ij => δ * ((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).card : ℝ) <
            (((radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂).filter fun j : ℕ =>
              ¬ RadiusPasses μ t (k ^ 19) i₀ i₁ f g σ D₀ τ T₀ (2 ^ j)
                (cutSite (k ^ 19) ij.1 (ij.2 * ⌊scaleW μ (k ^ 19 : ℕ) t⌋₊)) ω).card : ℝ)).card :
        ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-c₁))))
    (h_ae_existsUnique_isLexOptimal : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤)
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
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)

private theorem good_encounter_exponents {h : ℝ} (hh : 0 < h) (hsmall : h < 1 / 10000) :
    0 < h / 8 ∧ h / 8 < h / 4 ∧ h / 4 < 1 / 20 ∧ 0 < h / 32 ∧ h / 32 < h / 8 / 2 := by
  exact ⟨by positivity, by linarith, by linarith, by positivity, by linarith⟩

private theorem good_mark_size_scales {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : |t| ≤ 1) :
    1 ≤ k ∧ 1 ≤ k ^ 19 ∧ 1 ≤ (k : ℝ) ^ 20 ∧ 0 < (k : ℝ) ^ 20 ∧ |t| ≤ 5 / 4 := by
  have hk₁ : 1 ≤ k := by omega
  have hn : 1 ≤ (k : ℝ) ^ 20 := one_le_pow₀ (by exact_mod_cast hk₁)
  exact ⟨hk₁, one_le_pow₀ hk₁, hn, zero_lt_one.trans_le hn, ht.trans (by norm_num)⟩

private theorem good_mark_eventual_scales {h₀ he C c gl A₀ Br B₀ cf U : ℝ}
    (hh₀ : 0 < h₀) (hhₑ : h₀ < he / 2) (hh₀' : h₀ < 1 / 10000) (hC : 0 < C) (hc : 0 < c)
    (hgl : 0 < gl) (hcf : 0 < cf) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      let n := (k : ℝ) ^ 20
      (max (Real.log n ^ A₀) (Real.log n ^ Br) * (C * n ^ (-(1 / 200 : ℝ))) ≤
        n ^ (-(1 / 1000 : ℝ)) * (c * n ^ (h₀ / 100 / 10))) ∧
      (∀ N u : ℝ, N ≤ 3 * n ^ (1 + h₀ / 100) → n ^ (1 - h₀ / 16) ≤ u → u < N / 2 →
        N * n ^ (-he) ≤ u ∧ u ≤ N - N * n ^ (-he)) ∧
      (n ^ (h₀ / 20000) ≤ c ^ 2 * n ^ (h₀ / 100 / 5)) ∧
      (n ^ (-he) * (C ^ 2 * n ^ (h₀ / 100 + h₀ / 4)) +
        (Real.log n ^ A₀ + 1) * ((gl ^ 2)⁻¹ * n ^ (-(1 / 20 - h₀ / 4) / 5)) ≤ n ^ (-(h₀ / 2))) ∧
      (Real.log n ^ (2 * B₀) ≤ 1 * n ^ (cf / 2)) ∧
      ((2 ≤ Real.log n) ∧ (2 ≤ n ^ (h₀ / 32))) ∧ (2 * U ^ 2 ≤ n) :=
  repair_eventually_pow_nat (p := 20) (by decide) <|
    (good_long_slack hC hc hh₀ A₀ Br).and <|
    (good_long_cut_times hh₀ hhₑ).and <|
    (good_long_start_width hh₀ hc).and <|
    (good_long_modulus hh₀ hhₑ hh₀' hgl hC A₀).and <|
    (repair_eventually_log_rpow_le (2 * B₀) (show 0 < cf / 2 by positivity) one_pos).and <|
    ((Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)).and
      ((tendsto_rpow_atTop (show 0 < h₀ / 32 by positivity)).eventually_ge_atTop (2 : ℝ))).and
      (eventually_ge_atTop (2 * U ^ 2))

private theorem good_encounter_at_site {k : ℕ} {h₀ A₀ : ℝ}
    (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (ω : RSample) (o : Site)
    (hn₀ : 0 < (k : ℝ) ^ 20) (haMargin : 2 ≤ ((k : ℝ) ^ 20) ^ (h₀ / 32))
    (ho : o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m) :
    let n := (k : ℝ) ^ 20
    let L := k ^ 19
    let R := 2 * n ^ (1 - h₀ / 8 + h₀ / 32)
    let d := respShift μ k t
    let A := Real.log n ^ A₀
    let encounter := encounterSet μ t (k ^ 20) L 0 pr.m (problemInitPrice μ t pr)
      (problemFinalPrice μ t pr) A R (primaryField ω)
    (o.1 < pr.m → |((o.2 * d : ℤ) : ℝ)| ≤ n ^ 3 / 2 →
      R ≤ ((o.1 * L : ℕ) : ℝ) → R ≤ (((pr.m - o.1) * L : ℕ) : ℝ) →
      ((o.1 : ℤ), o.2) ∈ encounter) → ((o.1 : ℤ), o.2) ∈ encounter := by
  intro n L R d A encounter hopen
  obtain ⟨hi, hlo, hhi, hy⟩ := good_site_bounds ho
  have hu : R ≤ (o.1 : ℝ) * L := by
    have hh : R ≤ n ^ (1 - h₀ / 16) := by
      change 2 * n ^ (1 - h₀ / 8 + h₀ / 32) ≤ _
      calc
        _ ≤ n ^ (h₀ / 32) * n ^ (1 - h₀ / 8 + h₀ / 32) :=
          mul_le_mul_of_nonneg_right haMargin (Real.rpow_nonneg hn₀.le _)
        _ = n ^ (1 - h₀ / 16) := by
          rw [← Real.rpow_add hn₀, show h₀ / 32 + (1 - h₀ / 8 + h₀ / 32) = 1 - h₀ / 16 by ring]
    exact hh.trans (by simpa only [L, n, Nat.cast_pow] using hlo)
  have hv : R ≤ ((pr.m : ℝ) - o.1) * L := by
    have hhi' : (o.1 : ℝ) * L < (pr.m : ℝ) * L / 2 := hhi
    rw [sub_mul]
    exact hu.trans (by linarith only [hhi'])
  exact hopen hi (by push_cast; simpa only [Nat.cast_pow] using hy)
    (by simpa only [Nat.cast_mul] using hu)
    (by simpa only [Nat.cast_mul, Nat.cast_sub hi.le] using hv)

open Classical in
private theorem good_failed_encounters_pullback {F : Measure ℝ≥0} {P : Measure (Config 1)}
    (hmp : MeasurePreserving primaryField (sampleLaw F) P) (S : Finset Site)
    (μ : PtNorm 1) (t : ℝ) (k L : ℕ) (pr : LayerProblem) (A R : ℝ)
    (fails : (ℤ × ℤ) → Config 1 → Prop) (hfail : ∀ o, MeasurableSet {ω | fails o ω}) :
    let B := fun ω => (encounterSet μ t (k ^ 20) L 0 pr.m (problemInitPrice μ t pr)
      (problemFinalPrice μ t pr) A R ω).filter (fun o => fails o ω)
    let bad : RSample → Finset Site :=
      fun ω => S.filter (fun o => ((o.1 : ℤ), o.2) ∈ B (primaryField ω))
    (∀ o, MeasurableSet {ω | o ∈ bad ω}) ∧
      Measurable (fun ω => ((bad ω).card : ℝ≥0∞)) ∧
      (∫⁻ ω, ((bad ω).card : ℝ≥0∞) ∂sampleLaw F) ≤ ∫⁻ ω, ((B ω).card : ℝ≥0∞) ∂P :=
  have hInj : Function.Injective (fun o : Site => ((o.1 : ℤ), o.2)) := fun a b hab =>
    Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst hab)) (congrArg (fun p : ℤ × ℤ => p.2) hab)
  let encounter (ω : Config 1) :=
    encounterSet μ t (k ^ 20) L 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr) A R ω
  let B (ω : Config 1) := (encounter ω).filter (fun o => fails o ω)
  let V := Finset.Icc (0 : ℤ) (pr.m : ℤ) ×ˢ
    Finset.Icc (-(((k ^ 20 : ℕ) : ℤ) ^ 3)) (((k ^ 20 : ℕ) : ℤ) ^ 3)
  good_bad_count_pullback hmp S V B (fun o => ((o.1 : ℤ), o.2)) hInj
    (fun ω _ ho => (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).1)
    (fun o => by
      simp only [B, Finset.mem_filter, Set.ofPred_and]
      exact (good_measurableSet_encounter_mem μ t (k ^ 20) L pr.m pr A R o).inter (hfail o))

private theorem good_mark_lag_nonneg (μ : PtNorm 1) (t B : ℝ) {k : ℕ}
    (hn : 1 ≤ (k : ℝ) ^ 20) : 0 ≤ lagWindow μ t B (k ^ 20) (k ^ 19) := by
  simp only [lagWindow, Nat.cast_pow]
  exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn) _) (Real.sSup_nonneg fun _ h => h.1.le)

private theorem good_mark_length_bound {N n ζ : ℝ} (hn : 1 ≤ n) (hζ : ζ < 1 / 100)
    (hN : N ≤ 3 * n ^ (1 + ζ)) : N ≤ 3 * n ^ (1.01 : ℝ) :=
  hN.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    (by norm_num))

include h_long_tight h_siteLambda_sum_moment_le h_siteLambda_pos_mem_encounterSet
  h_optionWalk_repair
  h_marks_units h_encounter_many_fail_le_of_useful h_ae_existsUnique_isLexOptimal
    h_respTilt_slope_scales_of_useful h_scaleR_growth in
open Classical in
/-- The good-mark estimate, conditional on the published strip, repair and encounter estimates. -/
theorem marks_good_of_inputs
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
    ∀ (T₀ : ℕ) (D₀ τ ω₀ : ℝ), 4 ≤ T₀ → 1 ≤ D₀ → 0 < τ → τ < 1 / 4 → 0 < ω₀ →
    ∃ σ c₅ C : ℝ, 0 < σ ∧ 0 < c₅ ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Site → Set RSample, (∀ o, MeasurableSet (G o)) ∧
      (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ω ∈ G o,
        ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
          (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
          (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 8 + h₀ / 32)) (primaryField ω) ∧
        (1 - ω₀) * ((radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4)).card : ℝ) ≤
          (((radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4)).filter fun j =>
            RadiusPasses μ t (k ^ 19) 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr) σ
              D₀ τ T₀
              (2 ^ j) (siteVertex (k ^ 19) (respShift μ k t) o) (primaryField ω)).card : ℝ) ∧
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) o.2) →
          ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m o.1 κ,
            IsShortOption μ t (k ^ 19) (respShift μ k t) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) J
              (primaryField ω) (auxField ω) W →
            ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4),
              |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
              |((W.y₁ - boolShift (respShift μ k t) κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) :
                ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t)) ∧
      ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∫⁻ ω in (G o)ᶜ,
          ENNReal.ofReal (siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀
            (k ^ 20) (k ^ 19)) ω o) ∂sampleLaw F ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-c₅)) := by
  classical
  obtain ⟨he, hhe, hlong⟩ := h_long_tight F hU P hP μ hμ (1 / 1000) (by norm_num)
  let h₁ : ℝ := min (1 / 10000) (he / 2)
  refine ⟨h₁, lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro h₀ hh₀ hh₁
  have hh₀' : h₀ < 1 / 10000 := hh₁.trans_le (min_le_left _ _)
  have hhₑ : h₀ < he / 2 := hh₁.trans_le (min_le_right _ _)
  let ζ := h₀ / 100
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζ' : ζ < 1 / 100 := by dsimp [ζ]; linarith
  refine ⟨1, ?_⟩
  intro B₀ hB₀
  have hB : 0 < B₀ := zero_lt_one.trans_le hB₀
  obtain ⟨A₀, hA₀, henc⟩ := h_siteLambda_pos_mem_encounterSet F hU P hP μ hμ h₀ hh₀ hh₀' B₀ hB
  refine ⟨A₀, hA₀, ?_⟩
  intro T₀ D₀ τ ω₀ hT₀ hD₀ hτ hτ' hω₀
  obtain ⟨hlam₁, hlam₁₂, hlam₂, hυ, hυ'⟩ := good_encounter_exponents hh₀ hh₀'
  obtain ⟨σ, cf, Cf, hσ, hcf, hCf, kf, hmany⟩ :=
    h_encounter_many_fail_le_of_useful F hU P hP μ hμ (h₀ / 8) (h₀ / 4) (h₀ / 32) A₀
      hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀ D₀ τ hD₀ hτ hτ' ω₀ hω₀
  obtain ⟨Ce, hCe, ke, henc⟩ := henc (h₀ / 8) (h₀ / 32) hlam₁
    (hlam₁₂.trans hlam₂) hυ hυ' he hhe
  obtain ⟨Br, hBr, hrepair⟩ := h_optionWalk_repair F hU P hP μ hμ h₀ hh₀ hh₀' (B₀ + 2) (by
    positivity)
  obtain ⟨Cr, hCr, kr, hrepair⟩ := hrepair he hhe
  obtain ⟨Cm, hCm, km, hmoment⟩ := h_siteLambda_sum_moment_le F hU P hP μ hμ
    h₀ hh₀ hh₀' B₀ hB 2 (by decide) (he / 8) (by positivity)
  obtain ⟨Cl, hCl, kl, hlong⟩ := hlong ζ hζ hζ'
  obtain ⟨ku, hlex⟩ := h_ae_existsUnique_isLexOptimal F hU P hP μ hμ
  obtain ⟨_, _, _, _, kt, htilt⟩ := h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨gl, hgl, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨c, C, hc, hC, ks, hunits⟩ := h_marks_units F hU P hP μ hμ ζ hζ hζ'
  obtain ⟨U, hUpos, hUupper⟩ := profileCost_scaleR_one_upper μ
  obtain ⟨kn, hnUpper⟩ := late_respLayers_upper hζ
  obtain ⟨kw, hwidth⟩ := good_large_layer_width μ hgl
    (fun t ht L hL => (hgrowth t (ht.trans (by norm_num)) L L hL le_rfl).2.2)
  obtain ⟨ka, hasym⟩ := good_mark_eventual_scales (U := U) (A₀ := A₀) (Br := Br) (B₀ := B₀)
    hh₀ hhₑ hh₀' hC hc hgl hcf
  let c₅ := min (he / 4) (cf / 2)
  let K := Ce + Cr + 2 * Cl
  refine ⟨σ, c₅, K + Cm + 9 * Cf, hσ, lt_min (by positivity) (by positivity), by positivity,
    max 2 (max kf (max ke (max kr (max km (max kl (max ku (max kt (max ks (max kn (max kw
      ka)))))))))), ?_⟩
  clear h_long_tight h_siteLambda_sum_moment_le h_siteLambda_pos_mem_encounterSet
    h_optionWalk_repair h_marks_units h_encounter_many_fail_le_of_useful
    h_ae_existsUnique_isLexOptimal h_respTilt_slope_scales_of_useful h_scaleR_growth
  intro k hk t ht x hx pr hq hm₁ hm₂ hgroups hstarts hsep hprices hzero
  simp only [max_le_iff] at hk
  obtain ⟨hk₂, hkf, hke, hkr, hkm, hkl, hku, hkt, hks, hkn, hkw, hka⟩ := hk
  let L : ℕ := k ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  let N : ℝ := ((pr.m * L : ℕ) : ℝ)
  let d := respShift μ k t
  let QL := scaleR μ ((k : ℝ) ^ 19) t
  let bL := lagWindow μ t B₀ (k ^ 20) L
  let mr (o : Site) (ω : RSample) := siteLambda μ t L d (k ^ 20) pr bL ω o
  let S := siteSet h₀ (k ^ 20) L d pr.m
  let T := radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)
  obtain ⟨hk₁, hL, hn, hn₀, hht⟩ := good_mark_size_scales hk₂ ht
  have hm : 1 ≤ pr.m := (repair_one_le_respLayers hk₁ ζ).trans hm₁
  have hNUpper : N ≤ 3 * n ^ (1 + ζ) := good_layers_upper hm₂.le (hnUpper k hkn)
  obtain ⟨tq, htq, _, _, hTq, _, _⟩ := htilt k hkt t ht x hx
  obtain ⟨hQL, _, hQNlo, hQNhi, _⟩ := hunits k hks t ht pr.m hm₁ hm₂ x hx tq htq
  have hQNlo' := good_scaleW_lower μ (by positivity : 0 ≤ c * n ^ (ζ / 10)) hQNlo
  have ⟨haSlack, haTime, haStart, haClose, haCost, ⟨hlog, haMargin⟩, hUlarge⟩ := hasym k hka
  have hWl := hwidth k hkw t ht
  have hLa := good_mark_lag_nonneg μ t B₀ hn
  have hslt := good_short_long_slack hn
    (FPPLattice.Provider.scaleR_spec μ hn₀ t).1 hQL hQNlo haSlack
  have hstart' (J : Cls) (a : ℤ) (ha : a ∈ pr.grp J) : |(a : ℝ)| ≤ scaleW μ N tq :=
    (hstarts J a ha).trans (good_start_comparison μ hn₀ haStart hQNlo')
  have hmp := measurePreserving_primaryField F hP
  have hlexae := hlex k hku t ht x hx pr hq hm hgroups
  obtain ⟨Gu, hGu, htu, hgu⟩ := repair_measurableWitness_of_ae hlexae
  obtain ⟨Ge, hGe, hte, hge⟩ :=
    henc k hke t ht x hx pr hq hm₁ hm₂ hgroups hstarts hsep hprices hzero
  obtain ⟨Gr, hGr, htr, hgr⟩ :=
    hrepair k hkr t ht x hx pr hq hm₁ hm₂ hgroups hstarts hsep hprices hzero
  obtain ⟨hI, hIm⟩ := hmoment k hkm t ht x hx pr hq hm₁ hm₂ hgroups hstarts hsep hprices hzero
  have hlongProb (J : Cls) : P (goodStripBad μ k pr.m tq (1 / 1000) he (goodClassPrice pr J)) ≤
      ENNReal.ofReal (Cl * n ^ (-he)) :=
    hlong k hkl t ht x hx tq hTq htq pr.m hm₁ hm₂ (goodClassPrice pr J)
      (good_class_price_ne_bot pr J) (good_class_price_zero pr J (hzero J))
      (good_class_price_finite pr J)
      (fun a ha => good_class_price_bounds pr J (hprices J) (hstart' J) a ha)
  have hstrip (J : Cls) := repair_measurableWitness P
    (E := (goodStripBad μ k pr.m tq (1 / 1000) he (goodClassPrice pr J))ᶜ)
    (by simpa only [compl_compl, goodStripBad] using hlongProb J)
  obtain ⟨Ga, hGa, hta, hga⟩ := hstrip .A
  obtain ⟨Gb, hGb, htb, hgb⟩ := hstrip .B
  let E := (((Ge ∩ Gr) ∩ (primaryField ⁻¹' Ga ∩ primaryField ⁻¹' Gb)) ∩ Gu)
  obtain ⟨hE, htE⟩ := good_common_event hmp hn hCe hCr hCl hGe hGr hGa hGb hGu hte htr hta htb htu
  let R := 2 * n ^ (1 - h₀ / 8 + h₀ / 32)
  let A := Real.log n ^ A₀
  let encounter (ω : Config 1) :=
    encounterSet μ t (k ^ 20) L 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr) A R ω
  let loc (o : ℤ × ℤ) := cutSite L o.1 (o.2 * (d : ℤ))
  let fails (o : ℤ × ℤ) (ω : Config 1) :=
    ω₀ * (T.card : ℝ) < ((T.filter fun j =>
      ¬ RadiusPasses μ t L 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
        σ D₀ τ T₀ (2 ^ j) (loc o) ω).card : ℝ)
  let B (ω : Config 1) := (encounter ω).filter (fun o => fails o ω)
  let idx (o : Site) : ℤ × ℤ := (o.1, o.2)
  let bad (ω : RSample) := S.filter (fun o => idx o ∈ B (primaryField ω))
  have hsEncounter (o : Site) (ho : o ∈ S) (ω : RSample) (hω : ω ∈ E) (hoPos : 0 < mr o ω) :
      idx o ∈ encounter (primaryField ω) :=
    good_encounter_at_site μ t pr ω o hn₀ haMargin ho (fun hi hy hu hv => by
      have hx := hge ω hω.1.1.1 o hi hy (by simpa only [R, n, Nat.cast_pow] using hu)
        (by simpa only [R, n, Nat.cast_pow] using hv) hoPos
      simpa only [encounter, idx, A, R, n, Nat.cast_pow] using hx)
  obtain ⟨hbadMem, hbadCount, hbadIntegral⟩ := good_failed_encounters_pullback hmp S μ t k L pr A R
    fails (fun o => good_measurableSet_many_failed μ t L pr.m pr T σ D₀ τ ω₀ T₀ (loc o))
  have hLen := good_mark_length_bound hn hζ' hNUpper
  have hmany' := hmany k hkf t hht 0 pr.m (by exact_mod_cast hm)
    (by simpa only [N, L, n, sub_zero, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      Int.cast_pow] using hLen)
    (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
    (late_ae_classValue_finite F P hmp μ t L pr hlexae)
  have hiBad : ∫⁻ ω, ((bad ω).card : ℝ≥0∞) ∂sampleLaw F ≤ ENNReal.ofReal (Cf * n ^ (-cf)) :=
    hbadIntegral.trans (by
      simpa only [B, encounter, fails, loc, T, A, R, d, respShift, L, Nat.cast_pow] using hmany')
  obtain ⟨G, hG, hGgood, hmass⟩ := good_mass_witness (sampleLaw F) S mr
    (fun o => (measurable_siteX μ t L d (k ^ 20) pr bL o).2.add (measurable_siteY μ t L d pr o))
    (fun o ω => late_siteLambda_nonneg μ t L d (k ^ 20) pr bL hLa ω o)
    E hE bad hbadMem hbadCount (9 * Real.log n ^ (2 * B₀)) (n ^ (he / 2)) (by positivity)
    (fun ω hω o _ _ => (late_siteLambda_le_of_unique μ t L d (k ^ 20) pr bL hLa ω (hgu ω hω.2 .A).1
      o).trans
      (good_layer_mass_constant μ t B₀ hB.le (by linarith only [hlog]) hWl)) hI
  refine ⟨G, hG, ?_, ?_⟩
  · intro o ho ω hω
    obtain ⟨hω, hoBad, hoPos⟩ := hGgood o ω hω
    have hoe := hsEncounter o ho ω hω hoPos
    have hPass := good_enough_passes T (fun j =>
      RadiusPasses μ t L 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
        σ D₀ τ T₀ (2 ^ j) (siteVertex L d o) (primaryField ω)) ω₀ (fun h =>
          hoBad (Finset.mem_filter.mpr ⟨ho, Finset.mem_filter.mpr ⟨hoe, h⟩⟩))
    refine ⟨by simpa only [encounter, idx, A, R, Nat.cast_pow] using hoe, hPass, ?_⟩
    obtain ⟨hi, hlo, hhi, _⟩ := good_site_bounds ho
    have hiEnc := (Finset.mem_filter.mp hoe).2.2.2.2
    exact good_close_pointwise μ k pr t tq h₀ B₀ he Br A R U ω o hk₁ (htq.trans hq.symm)
      (hUupper t hht) (fun l r hl hr => (hgrowth t hht l r hl hr).2.1) hUlarge hlog ho
      (by simpa only [idx, L, respShift, Nat.cast_pow] using hiEnc)
      (fun J => (hgu ω hω.2 J).1) (hga hω.1.2.1) (hgb hω.1.2.2)
      (haTime N ((o.1 : ℝ) * L) hNUpper
        (by simpa only [n, L, Nat.cast_pow] using hlo) (by simpa only [N, L, Nat.cast_mul] using
          hhi))
      hslt (good_close_radius_bound μ k h₀ he gl C A t tq N (Real.rpow_nonneg (Real.log_nonneg hn)
        _) hL hn hh₀ hgl
        (fun l r hl hr => ⟨(hgrowth t hht l r hl hr).1, (hgrowth t hht l r hl hr).2.1⟩)
          hQNhi haClose)
      (hgr ω hω.1.1.2 o.1 hi)
  · exact hmass.trans (good_mass_finish hn hhe hcf (by positivity) hCm hCf htE hIm hiBad
      (by simpa only [one_mul] using haCost))

end

end FPPCurvature
