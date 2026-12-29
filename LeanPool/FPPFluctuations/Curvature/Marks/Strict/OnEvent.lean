/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Sample
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith

/-! Applying the strict-label argument to a sample in all of the witness events. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem strict_coe_option_of_le {μ : PtNorm 1} {t M B : ℝ} {L d c : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {κ : OptionKind} (W : OptionWalk L d pr.m c κ)
    (h : optionValue μ t L d pr J ω aux W ≤ ((M + B : ℝ) : EReal)) :
    ∃ v : ℝ, optionValue μ t L d pr J ω aux W = (v : EReal) ∧ v ≤ M + B := by
  have ht := ne_top_of_le_ne_top (EReal.coe_ne_top _) h
  have he := EReal.coe_toReal ht (strict_optionValue_ne_bot W)
  exact ⟨_, he.symm, EReal.coe_le_coe_iff.mp (he ▸ h)⟩

private theorem strict_log_absorb {l A c : ℝ} {m : ℕ} (hl : 2 ≤ l)
    (hc : c ≤ (2 : ℝ) ^ m) : c * l ^ A ≤ l ^ (A + (m : ℝ)) := by
  have hl' : 0 < l := (by norm_num : (0 : ℝ) < 2).trans_le hl
  have hh : c ≤ l ^ m := hc.trans (pow_le_pow_left₀ (by norm_num) hl _)
  rw [Real.rpow_add hl', Real.rpow_natCast]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hl'.le A)

private theorem strict_labels_on_events_part1 (μ : PtNorm (1 : ℕ)) (k : ℕ) (t : ℝ)
    (pr : LayerProblem) (ω : RSample) (Bm Bv Bs Br Bc Bk h₀ : ℝ) (_hBv : (0 : ℝ) < Bv)
    (_hBr : (0 : ℝ) < Br) (hk₂ : (2 : ℕ) ≤ k) (hℓ : (2 : ℝ) ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)))
    (_hQ₁ : (1 : ℝ) ≤ scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t)
    (_hgeom : Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Br * scaleW μ ((↑k : ℝ) ^ (19 : ℕ)) t ≤ (↑k : ℝ) ^
        (19 : ℕ))
    (hspacing : ∀ y ∈ pr.grp Cls.A, ∀ y' ∈ pr.grp Cls.B, ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(h₀ / (20000 :
        ℝ))) * scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t ≤ (↑y' : ℝ) - (↑y : ℝ))
    (hmin : ∀ i < pr.m, ∀ (J : Cls) (κ : OptionKind), OptionKind.IsExtAdmissible (k ^ (20 : ℕ)) κ
        → ∃ (v : ℝ) (M : ℝ), ⨅ (y : ℤ), ⨅ (w : ℤ), optionMin μ t (k ^ (19 : ℕ)) (respShift μ k t)
        pr J (primaryField ω) (auxField ω) i κ y w = (↑v : EReal) ∧ levelMin μ t (k ^ (19 : ℕ)) pr
        J (primaryField ω) = (↑M : EReal) ∧ |v - M| ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bm * scaleR
        μ ((↑k : ℝ) ^ (19 : ℕ)) t)
    (hshift : ∀ i < pr.m, ∀ (w : ℤ), |(↑w : ℝ)| ≤ (2 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ) → ∃ (a
        : ℝ) (c : ℝ), continuation μ t (k ^ (19 : ℕ)) pr (primaryField ω) (i + (1 : ℕ)) w = (↑a :
        EReal) ∧ continuation μ t (k ^ (19 : ℕ)) pr (primaryField ω) (i + (1 : ℕ)) (w +
        (↑(respShift μ k t) : ℤ)) = (↑c : EReal) ∧ |a - c| ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bs *
        scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t)
    (hrepair : ∀ i < pr.m, ∀ (J : Cls) (κ : OptionKind), OptionKind.IsExtAdmissible (k ^ (20 : ℕ))
        κ → ∀ (W : OptionWalk (k ^ (19 : ℕ)) (respShift μ k t) pr.m i κ) (v M : ℝ), optionValue μ
        t (k ^ (19 : ℕ)) (respShift μ k t) pr J (primaryField ω) (auxField ω) W = (↑v : EReal) →
        levelMin μ t (k ^ (19 : ℕ)) pr J (primaryField ω) = (↑M : EReal) → v ≤ M + Real.log ((↑k :
        ℝ) ^ (20 : ℕ)) ^ (max Bv Bs + (2 : ℝ)) * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t → (∀ z ∈
        W.pre.support, |(↑(z.2 (0 : Fin (1 : ℕ))) : ℝ)| ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ)) ∧ (∀ z
        ∈ W.mid.support, |(↑(z.2 (0 : Fin (1 : ℕ))) : ℝ)| ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ)) ∧ (∀
        z ∈ W.post.support, |(↑(z.2 (0 : Fin (1 : ℕ))) : ℝ)| ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ)) ∧
        (∀ z ∈ W.mid.support, |lineOffset t (0 : ℝ) (z - cutSite (k ^ (19 : ℕ)) (↑i : ℤ) (W.y₁ -
        boolShift (respShift μ k t) κ.dispCut))| ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Br * scaleW μ
        ((↑k : ℝ) ^ (19 : ℕ)) t) ∧ ∃ (ρ : (latticeGraph (1 : ℕ)).Walk (cutSite (k ^ (19 : ℕ)) (↑i
        : ℤ) W.y₁) (cutSite (k ^ (19 : ℕ)) ((↑i : ℤ) + (1 : ℤ)) (W.y₂ - boolShift (respShift μ k
        t) κ.dispNext))), IsLayeredWalk (k ^ (19 : ℕ)) (↑i : ℤ) ((↑i : ℤ) + (1 : ℤ)) ρ ∧ arrival μ
        t (k ^ (19 : ℕ)) pr J (primaryField ω) (0 : ℕ) W.y₀ + (↑(kernelCost μ t (primaryField ω)
        W.pre + kernelCost μ t (primaryField ω) ρ + kernelCost μ t (primaryField ω) W.post - (pr.q
        - deriv (slopeCost μ) t) * (↑W.y₃ : ℝ)) : EReal) ≤ (↑(M + Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^
        Br * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t) : EReal))
    (hcontrol : ∀ i < pr.m, ∀ (J : Cls) (κ : OptionKind), OptionKind.IsExtAdmissible (k ^ (20 :
        ℕ)) κ → ∀ (W : OptionWalk (k ^ (19 : ℕ)) (respShift μ k t) pr.m i κ) (v M : ℝ),
        optionValue μ t (k ^ (19 : ℕ)) (respShift μ k t) pr J (primaryField ω) (auxField ω) W =
        (↑v : EReal) → levelMin μ t (k ^ (19 : ℕ)) pr J (primaryField ω) = (↑M : EReal) → v ≤ M +
        Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Br * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t → (∀ z ∈
        W.pre.support, |(↑(z.2 (0 : Fin (1 : ℕ))) : ℝ)| ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ)) ∧ (∀ z
        ∈ W.mid.support, |(↑(z.2 (0 : Fin (1 : ℕ))) : ℝ)| ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ)) ∧ (∀
        z ∈ W.post.support, |(↑(z.2 (0 : Fin (1 : ℕ))) : ℝ)| ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ)) ∧
        (∀ z ∈ W.mid.support, |lineOffset t (0 : ℝ) (z - cutSite (k ^ (19 : ℕ)) (↑i : ℤ) (W.y₁ -
        boolShift (respShift μ k t) κ.dispCut))| ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bc * scaleW μ
        ((↑k : ℝ) ^ (19 : ℕ)) t) ∧ ∃ (ρ : (latticeGraph (1 : ℕ)).Walk (cutSite (k ^ (19 : ℕ)) (↑i
        : ℤ) W.y₁) (cutSite (k ^ (19 : ℕ)) ((↑i : ℤ) + (1 : ℤ)) (W.y₂ - boolShift (respShift μ k
        t) κ.dispNext))), IsLayeredWalk (k ^ (19 : ℕ)) (↑i : ℤ) ((↑i : ℤ) + (1 : ℤ)) ρ ∧ arrival μ
        t (k ^ (19 : ℕ)) pr J (primaryField ω) (0 : ℕ) W.y₀ + (↑(kernelCost μ t (primaryField ω)
        W.pre + kernelCost μ t (primaryField ω) ρ + kernelCost μ t (primaryField ω) W.post - (pr.q
        - deriv (slopeCost μ) t) * (↑W.y₃ : ℝ)) : EReal) ≤ (↑(M + Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^
        Bc * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t) : EReal))
    (hkernel : ∀ i < pr.m, ∀ (y w : ℤ), |(↑y : ℝ)| ≤ (3 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ) →
        |(↑w : ℝ) - (↑y : ℝ) - t * (↑k : ℝ) ^ (19 : ℕ)| ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ (max Br
        Bc + (3 : ℝ)) * scaleW μ ((↑k : ℝ) ^ (19 : ℕ)) t → (↑(-(Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^
        Bk * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t)) : EReal) ≤ layerKernel μ t (k ^ (19 : ℕ)) (↑i : ℤ)
        (primaryField ω) y w ∧ layerKernel μ t (k ^ (19 : ℕ)) (↑i : ℤ) (primaryField ω) y w ≤
        (↑(Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bk * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t) : EReal))
    (hA : ∀ (J : Cls) (c : ℕ), (1 : ℕ) ≤ c → c ≤ pr.m → ∀ (y : ℤ), arrival μ t (k ^ (19 : ℕ)) pr J
        (primaryField ω) c y ≠ ⊥ ∧ arrival μ t (k ^ (19 : ℕ)) pr J (primaryField ω) c y ≠ ⊤)
    (hH : ∀ c ≤ pr.m, ∀ (w : ℤ), continuation μ t (k ^ (19 : ℕ)) pr (primaryField ω) c w ≠ ⊥ ∧
        continuation μ t (k ^ (19 : ℕ)) pr (primaryField ω) c w ≠ ⊤)
    (hlevel : ∀ (J : Cls), ∀ c ≤ pr.m, levelMin μ t (k ^ (19 : ℕ)) pr J (primaryField ω) = ⨅ (y :
        ℤ), arrival μ t (k ^ (19 : ℕ)) pr J (primaryField ω) c y + continuation μ t (k ^ (19 : ℕ))
        pr (primaryField ω) c y)
    (hM : ∀ (J : Cls), ∃ (M : ℝ), levelMin μ t (k ^ (19 : ℕ)) pr J (primaryField ω) = (↑M :
        EReal)) :
    let B₀ : ℝ := max Bv Bs
    let B : ℝ := B₀ + (2 : ℝ)
    let A₀ : ℝ := max Br Bc
    let _A : ℝ := A₀ + (3 : ℝ)
    let Bf : ℝ := max Bv (max Bm (max Br Bk))
    ∀ (_hBf : (0 : ℝ) < Bf) (_hA₀ : (0 : ℝ) < A₀) (_hB₀ : (0 : ℝ) < B₀) (_hk₁ : (1 : ℝ) ≤ (↑k : ℝ)),
    let L : ℕ := k ^ (19 : ℕ)
    let n : ℕ := k ^ (20 : ℕ)
    let Q : ℝ := scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t
    let W : ℝ := scaleW μ ((↑k : ℝ) ^ (19 : ℕ)) t
    let ℓ : ℝ := Real.log ((↑k : ℝ) ^ (20 : ℕ))
    ∀ (_hℓ₀ : (0 : ℝ) ≤ ℓ) (_hℓ₁ : (1 : ℝ) ≤ ℓ) (_hL : (2 : ℕ) ≤ L)
      (_hLR : (1 : ℝ) ≤ (↑k : ℝ) ^ (19 : ℕ)) (_hQ : (0 : ℝ) < Q) (_hW : (1 : ℝ) ≤ W)
      (_hn : (1 : ℕ) ≤ n) (_hnR : (2 : ℝ) ≤ (↑n : ℝ)) (_hR : (0 : ℝ) ≤ ℓ ^ Br * W)
      (_hE : (0 : ℝ) ≤ ℓ ^ Bs * Q)
      (_hscale : (2 : ℝ) * (ℓ ^ Br * W) + (1 : ℝ) ≤ (↑n : ℝ) ^ (2 : ℕ)) (i : ℕ) (_hi : i < pr.m)
      (b : ℝ)
      (_hstrict : ∀ (y : ℤ), arrival μ t (k ^ (19 : ℕ)) pr Cls.A (primaryField ω) i y ≠ arrival μ
          t (k ^ (19 : ℕ)) pr Cls.B (primaryField ω) i y + (↑b : EReal))
      (_hstrict' : ∀ (y : ℤ), arrival μ t (k ^ (19 : ℕ)) pr Cls.A (primaryField ω) (i + (1 : ℕ)) y
          ≠ arrival μ t (k ^ (19 : ℕ)) pr Cls.B (primaryField ω) (i + (1 : ℕ)) y + (↑b : EReal))
      (_hstar : dStar μ t (k ^ (19 : ℕ)) (respShift μ k t) (k ^ (20 : ℕ)) pr ω i b ≠ (0 : ℝ))
      (vp : ℝ) (vm : ℝ) (V : ℝ)
      (_hvp : vPlus μ t (k ^ (19 : ℕ)) (respShift μ k t) pr ω i b = (↑vp : EReal))
      (_hvm : vMinus μ t (k ^ (19 : ℕ)) (respShift μ k t) (k ^ (20 : ℕ)) pr ω i b = (↑vm : EReal))
      (_hV : lagMin μ t (k ^ (19 : ℕ)) pr (primaryField ω) b = (↑V : EReal))
      (_hvpb : |vp - V| ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bv * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t)
      (_hvmb : |vm - V| ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bv * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t)
      (_hdiff : vp ≠ vm),
    let u : ℝ := V + ℓ ^ Bv * Q + Q
    ∀ (_hpu : vp < u) (_hmu : vm < u) (_hlB : u + ℓ ^ Bs * Q ≤ V + ℓ ^ B * Q),
    (1 : ℕ) ≤ i ∧ ∃ (z : ℤ), cutoff μ t (k ^ (19 : ℕ)) pr (primaryField ω) i b = (↑(↑z : ℝ) :
        EReal) ∧ |(↑z : ℝ)| ≤ (2 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ) ∧ |b - levelGap μ t (k ^
        (19 : ℕ)) pr (primaryField ω)| ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ (max Bv (max Bm (max Br
        Bk)) + (4 : ℝ)) * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t ∧ arrival μ t (k ^ (19 : ℕ)) pr Cls.A
        (primaryField ω) i z + continuation μ t (k ^ (19 : ℕ)) pr (primaryField ω) i z ≤ levelMin
        μ t (k ^ (19 : ℕ)) pr Cls.A (primaryField ω) + (↑(Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ (max Bv
        (max Bm (max Br Bk)) + (4 : ℝ)) * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t) : EReal) ∧ arrival μ t
        (k ^ (19 : ℕ)) pr Cls.B (primaryField ω) i (z + (1 : ℤ)) + continuation μ t (k ^ (19 : ℕ))
        pr (primaryField ω) i (z + (1 : ℤ)) ≤ levelMin μ t (k ^ (19 : ℕ)) pr Cls.B (primaryField
        ω) + (↑(Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ (max Bv (max Bm (max Br Bk)) + (4 : ℝ)) * scaleR
        μ ((↑k : ℝ) ^ (19 : ℕ)) t) : EReal) ∧ ∀ (a a' : ℤ) (πA : (latticeGraph (1 : ℕ)).Walk
        (cutSite (k ^ (19 : ℕ)) (0 : ℤ) a) (cutSite (k ^ (19 : ℕ)) (↑i : ℤ) z)) (πB :
        (latticeGraph (1 : ℕ)).Walk (cutSite (k ^ (19 : ℕ)) (0 : ℤ) a') (cutSite (k ^ (19 : ℕ))
        (↑i : ℤ) (z + (1 : ℤ)))), IsLayeredWalk (k ^ (19 : ℕ)) (0 : ℤ) (↑i : ℤ) πA → IsLayeredWalk
        (k ^ (19 : ℕ)) (0 : ℤ) (↑i : ℤ) πB → arrival μ t (k ^ (19 : ℕ)) pr Cls.A (primaryField ω)
        (0 : ℕ) a + (↑(kernelCost μ t (primaryField ω) πA) : EReal) = arrival μ t (k ^ (19 : ℕ))
        pr Cls.A (primaryField ω) i z → arrival μ t (k ^ (19 : ℕ)) pr Cls.B (primaryField ω) (0 :
        ℕ) a' + (↑(kernelCost μ t (primaryField ω) πB) : EReal) = arrival μ t (k ^ (19 : ℕ)) pr
        Cls.B (primaryField ω) i (z + (1 : ℤ)) → ∀ e ∈ πA.edges, e ∉ πB.edges := by
  intro B₀ B A₀ A Bf hBf hA₀ hB₀ hk₁ L n Q W ℓ hℓ₀ hℓ₁ hL hLR hQ hW hn hnR hR hE hscale i hi b
    hstrict hstrict' hstar vp vm V hvp hvm hV hvpb hvmb hdiff u hpu hmu hlB
  have hfin : u - V + ℓ ^ Bm * Q + ℓ ^ Br * Q + 4 * (ℓ ^ Bk * Q) ≤ ℓ ^ (Bf + 4) * Q := by
    have hv := Real.rpow_le_rpow_of_exponent_le hℓ₁ (le_max_left Bv (max Bm (max Br Bk)))
    have hm := Real.rpow_le_rpow_of_exponent_le hℓ₁ ((le_max_left Bm (max Br Bk)).trans
      (le_max_right Bv _))
    have hr := Real.rpow_le_rpow_of_exponent_le hℓ₁ ((le_max_left Br Bk).trans
      ((le_max_right Bm _).trans (le_max_right Bv _)))
    have hk' := Real.rpow_le_rpow_of_exponent_le hℓ₁ ((le_max_right Br Bk).trans
      ((le_max_right Bm _).trans (le_max_right Bv _)))
    have h₁ := Real.one_le_rpow hℓ₁ hBf.le
    have hh := strict_log_absorb (A := Bf) (m := 4) hℓ (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 4)
    change 8 * ℓ ^ Bf ≤ ℓ ^ (Bf + 4) at hh
    have hp := mul_le_mul_of_nonneg_right ((show ℓ ^ Bv + 1 + ℓ ^ Bm + ℓ ^ Br + 4 * ℓ ^ Bk ≤
      8 * ℓ ^ Bf by linarith only [hv, hm, hr, hk', h₁]).trans hh) hQ.le
    dsimp [u]
    rw [add_mul, add_mul, add_mul, add_mul, mul_assoc 4, one_mul] at hp
    linarith only [hp]
  have hrad : ℓ ^ Bc * W + (2 * (ℓ ^ Br * W) + 2) ≤ ℓ ^ A * W := by
    have hb := Real.rpow_le_rpow_of_exponent_le hℓ₁ (le_max_left Br Bc)
    have hc := Real.rpow_le_rpow_of_exponent_le hℓ₁ (le_max_right Br Bc)
    have hl := Real.one_le_rpow hℓ₁ hA₀.le
    have hh := strict_log_absorb (A := A₀) (m := 3) hℓ (by norm_num : (5 : ℝ) ≤ (2 : ℝ) ^ 3)
    change 5 * ℓ ^ A₀ ≤ ℓ ^ A at hh
    have hp := mul_le_mul_of_nonneg_right ((show ℓ ^ Bc + 2 * ℓ ^ Br + 2 ≤
      5 * ℓ ^ A₀ by linarith only [hb, hc, hl]).trans hh) (zero_le_one.trans hW)
    rw [add_mul, add_mul, mul_assoc 2] at hp
    linarith only [hp, hW]
  have hsp : ∀ y ∈ pr.grp .A, ∀ w ∈ pr.grp .B, y < w := by
    intro y hy w hw
    have hh := hspacing y hy w hw
    have hp : 0 < ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t :=
      mul_pos (by positivity) (scaleW_pos μ (by positivity) t)
    have hp' : (0 : ℝ) < (w : ℝ) - y := hp.trans_le hh
    exact_mod_cast sub_pos.mp hp'
  rw [show 2 * ((k : ℝ) ^ 20) ^ 2 = 2 * (n : ℝ) ^ 2 by simp only [n, Nat.cast_pow]]
  refine strict_labels_on_sample (n := n) (R := ℓ ^ Br * W) (R₂ := ℓ ^ Bc * W)
    (E := ℓ ^ Bs * Q) (B := ℓ ^ B * Q) (E₀ := ℓ ^ Bm * Q) (E₁ := ℓ ^ Br * Q)
    (E₂ := ℓ ^ Bk * Q) (Efin := ℓ ^ (Bf + 4) * Q) hi hL hn hR hE hscale hsp hstrict hstrict'
    hvp hvm hdiff hpu hmu hV hlB hfin hA hH hlevel (hmin i hi) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨h, h', he, he', ha⟩ := hshift i hi w (by
      simpa only [n, Nat.cast_pow] using
        hw.trans (le_mul_of_one_le_left (sq_nonneg (n : ℝ)) (by norm_num)))
    rw [he, he', ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [(abs_le.mp ha).1]
  · intro J κ hk O hO
    obtain ⟨M, hM⟩ := hM J
    rw [hM, ← EReal.coe_add] at hO
    obtain ⟨v, hval, hle⟩ := strict_coe_option_of_le O hO
    obtain ⟨hpre, hmid, _, hm, p, hp, hcost⟩ := hrepair i hi J κ hk O v M hval hM hle
    refine ⟨?_, ?_, hm, p, hp, ?_⟩
    · simpa only [n, Nat.cast_pow, cutSite, vtx] using hpre _ O.pre.end_mem_support
    · simpa only [n, Nat.cast_pow, cutSite, vtx] using hmid _ O.mid.end_mem_support
    · rw [hM, ← EReal.coe_add]
      exact hcost
  · intro c hc J O hO
    obtain ⟨M, hM⟩ := hM J
    rw [hM, ← EReal.coe_add] at hO
    obtain ⟨v, hv, hle⟩ := strict_coe_option_of_le O hO
    obtain ⟨hpre, _, _, hmotion, _⟩ := hcontrol c hc J _ (Or.inl ⟨rfl, rfl⟩) O v M hv hM hle
    refine ⟨?_, ?_⟩
    · simpa only [n, Nat.cast_pow, cutSite, vtx] using hpre _ O.pre.end_mem_support
    · have h := hmotion _ O.mid.end_mem_support
      simp only [boolShift, Bool.false_eq_true, ite_false, sub_zero] at h
      rw [repair_lineOffset_crossing] at h
      simpa only [L, Nat.cast_pow] using h
  · intro c hc y w hy hnear
    exact hkernel c hc y w (by simpa only [n, Nat.cast_pow] using hy)
      (by simpa only [L, Nat.cast_pow] using hnear.trans hrad)

/-- The good-set estimates imply the prescribed strict-label conclusion at every strict lag. -/
theorem strict_labels_on_events (μ : PtNorm 1) (k : ℕ) (t : ℝ) (pr : LayerProblem) (ω : RSample)
    (Bm Bv Bs Br Bc Bk h₀ : ℝ)
    (hBv : 0 < Bv) (hBr : 0 < Br) (hk₂ : 2 ≤ k)
    (hℓ : 2 ≤ Real.log ((k : ℝ) ^ 20))
    (hQ₁ : 1 ≤ scaleR μ ((k : ℝ) ^ 19) t)
    (hgeom : Real.log ((k : ℝ) ^ 20) ^ Br * scaleW μ ((k : ℝ) ^ 19) t ≤ (k : ℝ) ^ 19)
    (hspacing : ∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
      ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y)
    (hmin : ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
          ∃ v M : ℝ,
            (⨅ (y : ℤ) (w : ℤ), optionMin μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω)
              (auxField ω) i κ y w) =
              (v : EReal) ∧
            levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) ∧
            |v - M| ≤ Real.log ((k : ℝ) ^ 20) ^ Bm * scaleR μ ((k : ℝ) ^ 19) t)
    (hvals : ∀ i : ℕ, i < pr.m → ∀ b : ℝ, ∃ vp vm v : ℝ,
          vPlus μ t (k ^ 19) (respShift μ k t) pr ω i b = (vp : EReal) ∧
          vMinus μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω i b = (vm : EReal) ∧
          lagMin μ t (k ^ 19) pr (primaryField ω) b = (v : EReal) ∧
          |vp - v| ≤ Real.log ((k : ℝ) ^ 20) ^ Bv * scaleR μ ((k : ℝ) ^ 19) t ∧ |vm - v| ≤
            Real.log ((k : ℝ) ^ 20) ^ Bv * scaleR μ ((k : ℝ) ^ 19) t)
    (hshift : ∀ i : ℕ, i < pr.m → ∀ w : ℤ, |(w : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 → ∃ a c : ℝ,
          continuation μ t (k ^ 19) pr (primaryField ω) (i + 1) w = (a : EReal) ∧
          continuation μ t (k ^ 19) pr (primaryField ω) (i + 1) (w + ((respShift μ k t) : ℤ)) =
            (c : EReal) ∧
          |a - c| ≤ Real.log ((k : ℝ) ^ 20) ^ Bs * scaleR μ ((k : ℝ) ^ 19) t)
    (hrepair : ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
        ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m i κ, ∀ v M : ℝ,
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W =
            (v : EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) →
          v ≤ M + Real.log ((k : ℝ) ^ 20) ^ (max Bv Bs + 2) * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ - boolShift (respShift μ k t)
              κ.dispCut))| ≤ Real.log ((k : ℝ) ^ 20) ^ Br * scaleW μ ((k : ℝ) ^ 19) t) ∧
          ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) i W.y₁)
              (cutSite (k ^ 19) (i + 1) (W.y₂ - boolShift (respShift μ k t) κ.dispNext)),
            IsLayeredWalk (k ^ 19) i (i + 1) ρ ∧
            arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ +
                ((kernelCost μ t (primaryField ω) W.pre + kernelCost μ t (primaryField ω) ρ +
                  kernelCost μ t (primaryField ω) W.post -
                  (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
              ((M + Real.log ((k : ℝ) ^ 20) ^ Br * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal))
    (hcontrol : ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
        ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m i κ, ∀ v M : ℝ,
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W =
            (v : EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) →
          v ≤ M + Real.log ((k : ℝ) ^ 20) ^ Br * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ - boolShift (respShift μ k t)
              κ.dispCut))| ≤ Real.log ((k : ℝ) ^ 20) ^ Bc * scaleW μ ((k : ℝ) ^ 19) t) ∧
          ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) i W.y₁)
              (cutSite (k ^ 19) (i + 1) (W.y₂ - boolShift (respShift μ k t) κ.dispNext)),
            IsLayeredWalk (k ^ 19) i (i + 1) ρ ∧
            arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ +
                ((kernelCost μ t (primaryField ω) W.pre + kernelCost μ t (primaryField ω) ρ +
                  kernelCost μ t (primaryField ω) W.post -
                  (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
              ((M + Real.log ((k : ℝ) ^ 20) ^ Bc * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal))
    (hkernel : ∀ i : ℕ, i < pr.m → ∀ y w : ℤ, |(y : ℝ)| ≤ 3 * ((k : ℝ) ^ 20) ^ 2 →
      |(w : ℝ) - y - t * (k : ℝ) ^ 19| ≤
        Real.log ((k : ℝ) ^ 20) ^ (max Br Bc + 3) * scaleW μ ((k : ℝ) ^ 19) t →
      ((-(Real.log ((k : ℝ) ^ 20) ^ Bk * scaleR μ ((k : ℝ) ^ 19) t) : ℝ) : EReal) ≤
        layerKernel μ t (k ^ 19) i (primaryField ω) y w ∧
      layerKernel μ t (k ^ 19) i (primaryField ω) y w ≤
        ((Real.log ((k : ℝ) ^ 20) ^ Bk * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal))
    (hA : ∀ (J : Cls) (c : ℕ), 1 ≤ c → c ≤ pr.m → ∀ y : ℤ,
      arrival μ t (k ^ 19) pr J (primaryField ω) c y ≠ ⊥ ∧
        arrival μ t (k ^ 19) pr J (primaryField ω) c y ≠ ⊤)
    (hH : ∀ c : ℕ, c ≤ pr.m → ∀ w : ℤ, continuation μ t (k ^ 19) pr (primaryField ω) c w ≠ ⊥ ∧
      continuation μ t (k ^ 19) pr (primaryField ω) c w ≠ ⊤)
    (hlevel : ∀ (J : Cls) (c : ℕ), c ≤ pr.m → levelMin μ t (k ^ 19) pr J (primaryField ω) =
      ⨅ y : ℤ, arrival μ t (k ^ 19) pr J (primaryField ω) c y +
        continuation μ t (k ^ 19) pr (primaryField ω) c y)
    (hM : ∀ J : Cls, ∃ M : ℝ, levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal)) :
  ∀ i : ℕ, i < pr.m → ∀ b : ℝ,
    (∀ y : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) i y ≠
      arrival μ t (k ^ 19) pr .B (primaryField ω) i y + (b : EReal)) →
    (∀ y : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) (i + 1) y ≠
      arrival μ t (k ^ 19) pr .B (primaryField ω) (i + 1) y + (b : EReal)) →
    dStar μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω i b ≠ 0 →
    1 ≤ i ∧ ∃ z : ℤ, cutoff μ t (k ^ 19) pr (primaryField ω) i b = ((z : ℝ) : EReal) ∧
      |(z : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 ∧
      |b - levelGap μ t (k ^ 19) pr (primaryField ω)| ≤ Real.log ((k : ℝ) ^ 20) ^ (max Bv (max Bm
        (max Br Bk)) + 4) * scaleR μ ((k : ℝ) ^ 19) t ∧
      arrival μ t (k ^ 19) pr .A (primaryField ω) i z + continuation μ t (k ^ 19) pr (primaryField
        ω) i z ≤
        levelMin μ t (k ^ 19) pr .A (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ (max Bv (max Bm
          (max Br Bk)) + 4) * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧
      arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) +
          continuation μ t (k ^ 19) pr (primaryField ω) i (z + 1) ≤
        levelMin μ t (k ^ 19) pr .B (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ (max Bv (max Bm
          (max Br Bk)) + 4) * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧
      ∀ (a a' : ℤ) (πA : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19) i z))
        (πB : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) i (z + 1))),
        IsLayeredWalk (k ^ 19) 0 i πA → IsLayeredWalk (k ^ 19) 0 i πB →
        arrival μ t (k ^ 19) pr .A (primaryField ω) 0 a +
            ((kernelCost μ t (primaryField ω) πA : ℝ) : EReal) =
          arrival μ t (k ^ 19) pr .A (primaryField ω) i z →
        arrival μ t (k ^ 19) pr .B (primaryField ω) 0 a' +
            ((kernelCost μ t (primaryField ω) πB : ℝ) : EReal) =
          arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) →
        ∀ e ∈ πA.edges, e ∉ πB.edges := by
  let B₀ := max Bv Bs
  let B := B₀ + 2
  let A₀ := max Br Bc
  let A := A₀ + 3
  let Bf := max Bv (max Bm (max Br Bk))
  have hBf : 0 < Bf := hBv.trans_le (le_max_left _ _)
  have hA₀ : 0 < A₀ := hBr.trans_le (le_max_left _ _)
  have hB₀ : 0 < B₀ := hBv.trans_le (le_max_left _ _)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  let L : ℕ := k ^ 19
  let n : ℕ := k ^ 20
  let d := respShift μ k t
  let Q := scaleR μ ((k : ℝ) ^ 19) t
  let W := scaleW μ ((k : ℝ) ^ 19) t
  let ℓ := Real.log ((k : ℝ) ^ 20)
  have hℓ₀ : 0 ≤ ℓ := (by norm_num : (0 : ℝ) ≤ 2).trans hℓ
  have hℓ₁ : 1 ≤ ℓ := (by norm_num : (1 : ℝ) ≤ 2).trans hℓ
  have hL : 2 ≤ L := hk₂.trans (Nat.le_self_pow (by decide) k)
  have hLR : (1 : ℝ) ≤ (k : ℝ) ^ 19 := one_le_pow₀ hk₁
  have hQ : 0 < Q := zero_lt_one.trans_le hQ₁
  have hW : 1 ≤ W := one_le_pow₀ hQ₁
  have hn : 1 ≤ n := one_le_pow₀ (show 1 ≤ k by omega)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hk₂.trans (Nat.le_self_pow (by decide : 20 ≠ 0) k)
  have hR : 0 ≤ ℓ ^ Br * W := mul_nonneg (Real.rpow_nonneg hℓ₀ _) (zero_le_one.trans hW)
  have hE : 0 ≤ ℓ ^ Bs * Q := mul_nonneg (Real.rpow_nonneg hℓ₀ _) hQ.le
  have hscale : 2 * (ℓ ^ Br * W) + 1 ≤ (n : ℝ) ^ 2 := by
    have hg := hgeom
    have hLn : (k : ℝ) ^ 19 ≤ (n : ℝ) - 1 := by
      have hk₂R : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
      have h := mul_le_mul_of_nonneg_right hk₂R (zero_le_one.trans hLR)
      rw [← pow_succ'] at h
      change 2 * (k : ℝ) ^ 19 ≤ (k : ℝ) ^ 20 at h
      simp only [n, Nat.cast_pow]
      linarith only [h, hLR]
    have hn' := mul_le_mul_of_nonneg_right hnR (by positivity : 0 ≤ (n : ℝ))
    nlinarith only [hg, hLn, hn']
  intro i hi b hstrict hstrict' hstar
  obtain ⟨vp, vm, V, hvp, hvm, hV, hvpb, hvmb⟩ := hvals i hi b
  have hdiff : vp ≠ vm := by
    intro he
    exact hstar (by rw [dStar, hvp, hvm, EReal.toReal_coe, EReal.toReal_coe, he, sub_self])
  let u := V + ℓ ^ Bv * Q + Q
  have hpu : vp < u := by dsimp [u]; linarith only [(abs_le.mp hvpb).2, hQ]
  have hmu : vm < u := by dsimp [u]; linarith only [(abs_le.mp hvmb).2, hQ]
  have hlB : u + ℓ ^ Bs * Q ≤ V + ℓ ^ B * Q := by
    have h₁ := Real.rpow_le_rpow_of_exponent_le hℓ₁ (le_max_left Bv Bs)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hℓ₁ (le_max_right Bv Bs)
    have h₃ := Real.one_le_rpow hℓ₁ hB₀.le
    have hh := strict_log_absorb (A := B₀) (m := 2) hℓ (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2)
    have hpow : ℓ ^ Bv + 1 + ℓ ^ Bs ≤ ℓ ^ B :=
      (show ℓ ^ Bv + 1 + ℓ ^ Bs ≤ 3 * ℓ ^ B₀ by linarith only [h₁, h₂, h₃]).trans hh
    have hp := mul_le_mul_of_nonneg_right hpow hQ.le
    dsimp [u]
    rw [add_mul, add_mul, one_mul] at hp
    linarith only [hp]
  exact strict_labels_on_events_part1 μ k t pr ω Bm Bv Bs Br Bc Bk h₀ hBv hBr hk₂ hℓ hQ₁ hgeom
    hspacing hmin hshift hrepair hcontrol hkernel hA hH hlevel hM hBf hA₀ hB₀ hk₁ hℓ₀ hℓ₁ hL hLR
    hQ hW hn hnR hR hE hscale i hi b hstrict hstrict' hstar vp vm V hvp hvm hV hvpb hvmb hdiff hpu
    hmu hlB

end FPPCurvature
