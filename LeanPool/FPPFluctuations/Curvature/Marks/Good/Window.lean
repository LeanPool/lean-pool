/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Marks.Good.Scales
public import LeanPool.FPPFluctuations.Curvature.Marks.Good.Walks
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Identity.Center.WholeVisits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Walks
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Window confinement for ordinary and optional walks at retained marks (pl:4402–4413). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem good_window_index_card {n L d m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n)
    (h a b : ℝ) :
    (((siteSet h n L d m ×ˢ radiiExps n L a b).card : ℕ) : ℝ) ≤ 12 * (n : ℝ) ^ (5 : ℝ) := by
  classical
  have hs : (siteSet h n L d m).card ≤ m * (2 * n ^ 3 + 1) := by
    unfold siteSet
    refine Finset.card_filter_le _ _ |>.trans_eq ?_
    rw [Finset.card_product, Finset.card_range, Int.card_Icc]
    congr 1
    have he : (n : ℤ) ^ 3 + 1 - -(n : ℤ) ^ 3 = ((2 * n ^ 3 + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, Int.toNat_natCast]
  have hr : (radiiExps n L a b).card ≤ n + 1 := by
    unfold radiiExps
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  rw [Finset.card_product, Real.rpow_ofNat]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
  have hsR : ((siteSet h n L d m).card : ℝ) ≤ (m : ℝ) * (2 * n ^ 3 + 1) := by exact_mod_cast hs
  have hrR : ((radiiExps n L a b).card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hr
  rw [Nat.cast_mul]
  calc
    _ ≤ ((2 * (n : ℝ)) * (2 * n ^ 3 + 1)) * (n + 1) :=
      mul_le_mul (hsR.trans (mul_le_mul_of_nonneg_right hmR (by positivity))) hrR
        (by positivity) (by positivity)
    _ ≤ (2 * (n : ℝ) * (3 * n ^ 3)) * (2 * n) := by
      have hh := one_le_pow₀ hnR (n := 3)
      gcongr <;> linarith only [hh, hnR]
    _ = _ := by ring

private noncomputable def goodWindowFailure (μ : PtNorm 1) (k m : ℕ)
    (t x c₁ uStar ε Cε lam Z C : ℝ) (j : ℕ) (i₀ y₀ : ℤ) : Set (Config 1) :=
  {ω | shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
    uStar ε Cε lam i₀
            ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z ∧
          ¬ ∀ (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
            w)),
            |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 → IsLayeredWalk ((k ^ 19)) 0 m π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
              w')),
              IsLayeredWalk ((k ^ 19)) 0 m π' →
                (walkCost ω π : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w - y) ≤
                  (walkCost ω π' : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w' -
                    y) +
                    2 * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t) →
            ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
            let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
            let o := cutSite ((k ^ 19)) i₀ y₀
            |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ 1 →
            ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
              let OnSide := fun m' : ℕ => m' ≤ π.length ∧ 0 ≤ σ * ((m' : ℤ) - m₀) ∧
                (σ * ((π.getVert m').1 - (π.getVert m₀).1) : ℝ) ≤ 2 * r
              (∀ m', OnSide m' → |scaledY μ t o r (π.getVert m')| ≤ C) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → m' ≤ m'' →
                |segmentReduced μ t ω π m' m''| ≤ C * scaleR μ r t) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert m'') - scaledU o r (π.getVert m')| ≤ v →
                  |scaledY μ t o r (π.getVert m'') - scaledY μ t o r (π.getVert m')| ≤
                    C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))}

private theorem good_window_pointwise (μ : PtNorm 1) (k : ℕ) (pr : LayerProblem)
    (t x h₀ B₀ Brep CZ c₁ uStar ε Cε lam Z : ℝ) (ω : RSample) (o : Site) (j : ℕ)
    (hq : pr.q = respTilt μ k t x) (hCZ : 0 < CZ)
    (hh₀ : 0 < h₀) (hL : 1 ≤ k ^ 19) (hn : 1 ≤ (k : ℝ) ^ 20)
    (hi : o.1 < pr.m) (hy : |(o.2 * (respShift μ k t : ℝ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2)
    (hd : (respShift μ k t : ℝ) ≤ ((k : ℝ) ^ 20) ^ 3 / 2)
    (hlog : 2 ≤ Real.log ((k : ℝ) ^ 20))
    (hsmall₂ : 4 * lagWindow μ t B₀ (k ^ 20) (k ^ 19) ≤ 2 * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t)
    (hrep₂ : Real.log ((k : ℝ) ^ 20) ^ Brep * scaleR μ ((k : ℝ) ^ 19) t ≤
      2 * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t)
    (hj : j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4))
    (hp : primaryField ω ∉ goodWindowFailure μ k pr.m t x c₁ uStar ε Cε lam Z CZ j o.1
      (o.2 * (respShift μ k t : ℤ)))
    (hshell : shellZ μ t ((((o.2 * ((respShift μ k t) : ℤ)) : ℤ) : ℝ) - t * ((o.1 : ℤ) * (k ^ 19)))
      (k ^ 19)
        (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam (o.1 : ℤ)
        ((2 : ℝ) ^ j * (k ^ 19)) (primaryField ω) ≤ ENNReal.ofReal Z)
    (hclose :
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) o.2) →
          ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m o.1 κ,
            IsShortOption μ t (k ^ 19) (respShift μ k t) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) J
              (primaryField ω) (auxField ω) W →
            ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4),
              |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
              |((W.y₁ - boolShift (respShift μ k t) κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) :
                ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t))
    (hgr :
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
              κ.dispCut))| ≤ Real.log ((k : ℝ) ^ 20) ^ Brep * scaleW μ ((k : ℝ) ^ 19) t) ∧
          ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) o.1 W.y₁)
              (cutSite (k ^ 19) (o.1 + 1) (W.y₂ - boolShift (respShift μ k t) κ.dispNext)),
            IsLayeredWalk (k ^ 19) o.1 (o.1 + 1) ρ ∧
            arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ +
                ((kernelCost μ t (primaryField ω) W.pre + kernelCost μ t (primaryField ω) ρ +
                  kernelCost μ t (primaryField ω) W.post -
                  (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
              ((M + Real.log ((k : ℝ) ^ 20) ^ Brep * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal)) :
        ∀ h : ℝ, 0 < h → h ≤ 1 / 16 →
        (∀ (J : Cls) (W : FullWalk (k ^ 19) pr.m) (v M : ℝ),
          fullValue μ t (k ^ 19) pr J (primaryField ω) W = (v : EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) → v ≤ M + 4 * (lagWindow μ t B₀
            (k ^ 20) (k ^ 19)) →
          ∀ z ∈ W.walk.support,
            |scaledU (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤ h →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤
              ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * (k ^ 19)))
                ^ (1 / 20 : ℝ)) ∧
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) o.2) →
          ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m o.1 κ,
          IsShortOption μ t (k ^ 19) (respShift μ k t) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) J
            (primaryField ω) (auxField ω) W →
          (∀ z ∈ W.pre.support ++ W.post.support,
            |scaledU (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤ h →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤
              ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * (k ^ 19)))
                ^ (1 / 20 : ℝ)) ∧
          ∀ z ∈ W.mid.support,
            |scaledU (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤ h →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤
              ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * (k ^ 19)))
                ^ (1 / 20 : ℝ) +
                Real.log ((k : ℝ) ^ 20) ^ Brep * scaleW μ ((k : ℝ) ^ 19) t / scaleW μ ((2 : ℝ) ^ j
                  * (k ^ 19)) t) := by
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  let n : ℝ := (k : ℝ) ^ 20
  let r : ℝ := (2 : ℝ) ^ j * (k : ℝ) ^ 19
  let H := n ^ (-(h₀ / 2))
  let bL := lagWindow μ t B₀ (k ^ 20) L
  let Q := scaleR μ r t
  let A := Real.log n ^ Brep
  have hr : 0 < r := by
    have hLr : (0 : ℝ) < (k : ℝ) ^ 19 := by exact_mod_cast (show 0 < k ^ 19 by omega)
    dsimp only [r]
    positivity
  have hH : H ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hlogSlack : 4 * bL ≤ Real.log n ^ (B₀ + 2) * scaleR μ L t := by
    have hl : 0 < Real.log n := by linarith only [hlog]
    simp only [bL, lagWindow, Nat.cast_pow]
    change 4 * (Real.log n ^ B₀ * scaleR μ L t) ≤ _
    rw [Real.rpow_add hl, Real.rpow_ofNat]
    have hsq : 4 ≤ (Real.log n) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hlog hl.le, hlog]
    calc
      _ = (Real.log n ^ B₀ * scaleR μ L t) * 4 := mul_comm _ _
      _ ≤ (Real.log n ^ B₀ * scaleR μ L t) * (Real.log n) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (Real.rpow_nonneg hl.le _)
          (Real.sSup_nonneg fun _ h => h.1.le))
      _ = _ := by ring
  have hpoint := not_and.mp hp
  have hpoint' := not_not.mp (hpoint hshell)
  intro h hh hh'
  have hcwalk (J : Cls) (V : FullWalk L pr.m) (M : ℝ)
      (hM : levelMin μ t L pr J (primaryField ω) = (M : EReal)) (hy₀ : |(V.y₀ : ℝ)| ≤ n ^ 3)
      (hV : fullValue μ t L pr J (primaryField ω) V ≤ levelMin μ t L pr J (primaryField ω) + ((2 *
        Q : ℝ) : EReal))
      (hnear : |((walkCutHeight L o.1 V.walk - o.2 * (d : ℤ) : ℤ) : ℝ)| ≤ H * scaleW μ r t) :
      ∀ z ∈ V.walk.support, |scaledU (siteVertex L d o) r z| ≤ h →
        |scaledY μ t (siteVertex L d o) r z| ≤ H + CZ * (2 * h + (k : ℝ) ^ 19 / r) ^ (1 / 20 : ℝ)
          := by
    have hstart : V.y₀ ∈ pr.grp J := good_full_start (M := M + 2 * Q) (by
      simpa only [hM, EReal.coe_add] using hV)
    have hpriced (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite L 0 V.y₀) (cutSite L pr.m w'))
        (hπ' : IsLayeredWalk L 0 pr.m π') :
        (walkCost (primaryField ω) V.walk : ℝ) - pr.q * (V.y₁ - V.y₀) ≤
          (walkCost (primaryField ω) π' : ℝ) - pr.q * (w' - V.y₀) + 2 * Q :=
      good_same_start_slack μ t pr J (primaryField ω) V ⟨V.y₀, w', π', hπ'⟩ rfl hstart _ hV
    have hv := compact_walkCutHeight_mem_support hL (by omega : (0 : ℤ) ≤ o.1)
      (by omega : (o.1 : ℤ) ≤ pr.m) V.walk V.layered
    obtain ⟨m₀, heq, hm₀⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hscaled := good_scaled_cut (L := L) (o := o) hr _ hnear
    have hcol : (V.walk.getVert m₀).1 = (siteVertex L d o).1 := by
      rw [heq]
      rfl
    apply good_window_of_modulus (L := (k : ℝ) ^ 19) hr (hh'.trans (by norm_num)) V.walk hcol (heq
      ▸ hscaled.2)
    intro σ hσ m hm hord hside hUside
    have hs0 : scaledU (siteVertex L d o) r (V.walk.getVert m₀) = 0 := heq ▸ hscaled.1
    have hcol' : (V.walk.getVert m₀).1 = (o.1 : ℤ) * (k ^ 19) := by
      simpa only [siteVertex, cutSite, vtx, L, Nat.cast_pow] using hcol
    have hvisit : |scaledY μ t (siteVertex L d o) r (V.walk.getVert m₀)| ≤ 1 :=
      (heq ▸ hscaled.2).trans hH
    have hvU : |scaledU (cutSite (k ^ 19) o.1 (o.2 * (d : ℤ))) ((2 : ℝ) ^ j * (k : ℝ) ^ 19)
        (V.walk.getVert m₀)| ≤ 1 := by
      change |scaledU (siteVertex L d o) r (V.walk.getVert m₀)| ≤ 1
      rw [hs0, abs_zero]
      exact zero_le_one
    have hmod := hpoint' V.y₀ V.y₁ V.walk hy₀ V.layered
      (by simpa only [hq, respTilt, Q, r] using hpriced)
      m₀ o.1 hm₀ hcol' hvU hvisit σ hσ
    apply hmod.2.2 m₀ m ⟨hm₀, by simp, by simp⟩ ⟨hm, hord, hside⟩ (2 * h)
      (by linarith only [hh'])
    change |scaledU (siteVertex L d o) r (V.walk.getVert m) -
      scaledU (siteVertex L d o) r (V.walk.getVert m₀)| ≤ 2 * h
    rw [hs0, sub_zero]
    exact hUside.trans (by linarith only [hh])
  have hrepair_at (J : Cls) (κ : OptionKind) (hκ : κ.IsAdmissible (siteCell d o.2))
      (W : OptionWalk L d pr.m o.1 κ) (v M : ℝ)
      (hv : optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (v : EReal))
      (hM : levelMin μ t L pr J (primaryField ω) = (M : EReal)) (hb : v ≤ M + 4 * bL) :=
    hgr J κ (good_admissible_extended (n := k ^ 20)
        (by simpa only [Nat.cast_pow] using hd) (by simpa only [Nat.cast_pow] using hy) hκ) W v M
          hv hM
      (hb.trans (add_le_add le_rfl (by simpa only [L, Nat.cast_pow] using hlogSlack)))
  have hstartBound (κ : OptionKind) (W : OptionWalk L d pr.m o.1 κ)
      (hp : ∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ n ^ 2) :
      |(W.y₀ : ℝ)| ≤ n ^ 3 := by
    have hu := hp _ (Walk.start_mem_support W.pre)
    change |(W.y₀ : ℝ)| ≤ n ^ 2 at hu
    exact hu.trans (pow_le_pow_right₀ hn (by decide : 2 ≤ 3))
  constructor
  · intro J V v M hv hM hval
    obtain ⟨W, hwy, hw, hwval⟩ := good_fullWalk_as_option (d := d) (aux := auxField ω) hL hi V
    have hκ : repairOrdinaryKind.IsAdmissible (siteCell d o.2) := Or.inl ⟨rfl, rfl⟩
    have hs : IsShortOption μ t L d pr bL J (primaryField ω) (auxField ω) W :=
      ⟨v, M, hwval.trans hv, hM, hval⟩
    have hy' := (hclose J _ hκ W hs j hj).1
    rw [hw] at hy'
    have hStart := hstartBound _ W (hrepair_at J _ hκ W v M (hwval.trans hv) hM hval).1
    have hStart' : |(V.y₀ : ℝ)| ≤ n ^ 3 := hwy ▸ hStart
    refine hcwalk J V M hM hStart' ?_ (by simpa only [r, Nat.cast_pow] using hy')
    rw [hv, hM, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hval.trans (add_le_add le_rfl (by simpa only [Q, r, Nat.cast_pow] using hsmall₂))
  · intro J κ hκ W hs
    obtain ⟨v, M, hv, hM, hb⟩ := hs
    obtain ⟨hp, _, _, hmotion, ρ, hρ, hρv⟩ := hrepair_at J κ hκ W v M hv hM hb
    obtain ⟨V, hstart, hcut, hsupport, hV⟩ := good_replacement_walk (J := J) hL hi W ρ hρ
    have hStart : |(V.y₀ : ℝ)| ≤ n ^ 3 := hstart ▸ hstartBound κ W hp
    obtain ⟨hnear, hnear'⟩ := hclose J κ hκ W ⟨v, M, hv, hM, hb⟩ j hj
    have hc := hcwalk J V M hM hStart (by
      rw [hV, hM, ← EReal.coe_add]
      exact hρv.trans (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl (by simpa only [Q, r,
        Nat.cast_pow] using hrep₂)))) (by rw [hcut]; simpa only [r, Nat.cast_pow] using hnear)
    constructor
    · intro z hz
      simpa only [r, Nat.cast_pow] using hc z (hsupport z hz)
    · intro z hz _hzu
      have hy := (good_scaled_cut (L := L) (d := d) (o := o) (μ := μ) (t := t) (H := H)
        hr _ (by simpa only [r, Nat.cast_pow] using hnear')).2
      have hz' := good_window_mid (L := (k : ℝ) ^ 19) (M := A) hr hy (hmotion z hz)
      have hnonneg : 0 ≤ CZ * (2 * h + (k : ℝ) ^ 19 / r) ^ (1 / 20 : ℝ) :=
          mul_nonneg hCZ.le (Real.rpow_nonneg (by positivity) _)
      have hmid : |scaledY μ t (siteVertex L d o) r z| ≤
          H + CZ * (2 * h + (k : ℝ) ^ 19 / r) ^ (1 / 20 : ℝ) +
            A * scaleW μ ((k : ℝ) ^ 19) t / scaleW μ r t := by
        exact hz'.trans (add_le_add_left (le_add_of_nonneg_right hnonneg) _)
      change |scaledY μ t (siteVertex L d o) r z| ≤
        H + CZ * (2 * h + (k : ℝ) ^ 19 / r) ^ (1 / 20 : ℝ) +
          A * scaleW μ ((k : ℝ) ^ 19) t / scaleW μ r t
      exact hmid


/-- The center and modulus estimates used for the window bounds. -/
abbrev MarksWindowCenterInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ CD : ℝ, 0 < CD ∧
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂, ∀ i₀ y₀ : ℤ,
      3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ ≤ (i₀ * (k ^ 19) : ℝ) →
      (i₀ * (k ^ 19) : ℝ) ≤ m * (k ^ 19) - 3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ υ →
      |(y₀ : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 →
      P {ω | shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
        ℝ))) c₁ uStar ε Cε lam i₀
            ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z ∧
          ¬ ∀ (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
            w)),
            |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 → IsLayeredWalk ((k ^ 19)) 0 m π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((k ^ 19)) 0 y) (cutSite ((k ^ 19)) m
              w')),
              IsLayeredWalk ((k ^ 19)) 0 m π' →
                (walkCost ω π : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w - y) ≤
                  (walkCost ω π' : ℝ) - (deriv (slopeCost μ) t + x / scaleR μ (k ^ 20) t) * (w' -
                    y) +
                    B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t) →
            ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
            let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
            let o := cutSite ((k ^ 19)) i₀ y₀
            |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
            ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
              let OnSide := fun m' : ℕ => m' ≤ π.length ∧ 0 ≤ σ * ((m' : ℤ) - m₀) ∧
                (σ * ((π.getVert m').1 - (π.getVert m₀).1) : ℝ) ≤ B * r
              (∀ m', OnSide m' → |scaledY μ t o r (π.getVert m')| ≤ C) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → m' ≤ m'' →
                |segmentReduced μ t ω π m' m''| ≤ C * scaleR μ r t) ∧
              (∀ m' m'', OnSide m' → OnSide m'' → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert m'') - scaledU o r (π.getVert m')| ≤ v →
                  |scaledY μ t o r (π.getVert m'') - scaledY μ t o r (π.getVert m')| ≤
                    C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))} ≤
        ENNReal.ofReal (CD * ((k : ℝ) ^ 20) ^ (-D))

/-- The short-walk repair estimates used for the window bounds. -/
abbrev MarksWindowRepairInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
              ((M + Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal)

/-- The response growth estimates used for the window bounds. -/
abbrev MarksWindowGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The simultaneous window bounds for full and short walks. -/
abbrev MarksWindowBounds (F : Measure ℝ≥0) (μ : PtNorm 1) :
    Prop :=
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
    ∃ B' : ℝ, 0 < B' ∧ ∀ A₀ : ℝ, 1 ≤ A₀ → ∀ Z : ℝ, 0 ≤ Z → ∃ CZ : ℝ, 0 < CZ ∧ ∀ η : ℝ, 0 < η →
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
        ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
        ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
          (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
          (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 8 + h₀ / 32)) (primaryField ω) →
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) o.2) →
          ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m o.1 κ,
            IsShortOption μ t (k ^ 19) (respShift μ k t) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) J
              (primaryField ω) (auxField ω) W →
            ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4),
              |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
              |((W.y₁ - boolShift (respShift μ k t) κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) :
                ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t) →
        ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4),
        shellZ μ t ((((o.2 * ((respShift μ k t) : ℤ)) : ℤ) : ℝ) - t * ((o.1 : ℤ) * (k ^ 19))) (k ^
          19)
            (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam (o.1 : ℤ)
            ((2 : ℝ) ^ j * (k ^ 19)) (primaryField ω) ≤ ENNReal.ofReal Z →
        4 * (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ≤ η * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t ∧
        3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ (h₀ / 32) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) ∧
        3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ (h₀ / 32) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) :
          ℝ) ∧
        ∀ h : ℝ, 0 < h → h ≤ 1 / 16 →
        (∀ (J : Cls) (W : FullWalk (k ^ 19) pr.m) (v M : ℝ),
          fullValue μ t (k ^ 19) pr J (primaryField ω) W = (v : EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) → v ≤ M + 4 * (lagWindow μ t B₀
            (k ^ 20) (k ^ 19)) →
          ∀ z ∈ W.walk.support,
            |scaledU (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤ h →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤
              ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * (k ^ 19)))
                ^ (1 / 20 : ℝ)) ∧
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) o.2) →
          ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m o.1 κ,
          IsShortOption μ t (k ^ 19) (respShift μ k t) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) J
            (primaryField ω) (auxField ω) W →
          (∀ z ∈ W.pre.support ++ W.post.support,
            |scaledU (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤ h →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤
              ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * (k ^ 19)))
                ^ (1 / 20 : ℝ)) ∧
          ∀ z ∈ W.mid.support,
            |scaledU (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤ h →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤
              ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * (k ^ 19)))
                ^ (1 / 20 : ℝ) +
                Real.log ((k : ℝ) ^ 20) ^ B' * scaleW μ ((k : ℝ) ^ 19) t / scaleW μ ((2 : ℝ) ^ j *
                  (k ^ 19)) t)

/-- The window bounds, conditional on the published center, repair and scale estimates. -/
theorem marks_window_of_inputs
    (h_center_holdsWOP_uniform : MarksWindowCenterInput)
    (h_optionWalk_repair : MarksWindowRepairInput)
    (h_scaleR_growth : MarksWindowGrowthInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    MarksWindowBounds F μ := by
  classical
  unfold MarksWindowBounds
  intro c₁ uStar hc₁ huStar huStar'
  obtain ⟨ε₀, hε₀, hcenter⟩ :=
    h_center_holdsWOP_uniform F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lam₀, hlam₀, hcenter⟩ := hcenter ε hε hε' Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam'
  refine ⟨1 / 10000, by norm_num, le_rfl, ?_⟩
  intro h₀ hh₀ hh₀'
  refine ⟨1, ?_⟩
  intro B₀ hB₀
  obtain ⟨Brep, hBrep, hrepair⟩ := h_optionWalk_repair F hU P hP μ hμ h₀ hh₀ hh₀'
    (B₀ + 2) (by linarith)
  refine ⟨Brep, hBrep, ?_⟩
  intro _A₀ _hA₀ Z hZ
  have hζ : 0 < h₀ / 100 := by positivity
  have hζ' : h₀ / 100 < 1 / 100 := by linarith
  obtain ⟨CZ, hCZ, hcenter⟩ := hcenter lam hlam hlam' (h₀ / 100) hζ hζ'
    (h₀ / 8) (h₀ / 4) (h₀ / 32) (by positivity) (by linarith) (by linarith)
    (by positivity) (by linarith) 2 Z 1 le_rfl hZ one_pos
  refine ⟨CZ, hCZ, ?_⟩
  intro η hη D hD
  obtain ⟨Cr, hCr, kr, hrepair⟩ := hrepair D hD
  obtain ⟨Cc, hCc, kc, hcenter⟩ := hcenter (D + 5) (by positivity)
  obtain ⟨km, hmargin⟩ := good_window_margins hh₀
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  have hgr t ht l r hl hr := (hgrowth t ht l r hl hr).1
  obtain ⟨kl, hlag⟩ := good_lag_and_repair_le_radius μ hg hgr hh₀' B₀
    (lt_min hη (by norm_num : (0 : ℝ) < 2))
  obtain ⟨ks, hslack⟩ := good_lag_and_repair_le_radius μ hg hgr hh₀' Brep
    (by norm_num : (0 : ℝ) < 2)
  obtain ⟨K, hK, hR₁⟩ := profileCost_scaleR_one_upper μ
  obtain ⟨kb, hb⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)).and (eventually_ge_atTop (2 * K ^ 2)))
  refine ⟨12 * Cc + Cr, by positivity, max 2 (max kr (max kc (max km (max kl (max ks kb))))), ?_⟩
  intro k hk t ht x hx pr hq hm₁ hm₂ hgroups hstarts hsep hprices hzero
  let n : ℝ := (k : ℝ) ^ 20
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  let S := siteSet h₀ (k ^ 20) L d pr.m
  let T := radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)
  have hk₁ : 1 ≤ k := by omega
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLn : (L : ℝ) ≤ n := by
    simpa only [L, n, Nat.cast_pow] using
      pow_le_pow_right₀ (show (1 : ℝ) ≤ k by exact_mod_cast hk₁) (by decide : 19 ≤ 20)
  obtain ⟨hlog, hlarge⟩ := hb k (by omega)
  have hd : (d : ℝ) ≤ n ^ 3 / 2 := by
    have hRs := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hLr) t).1
    have hscale : scaleR μ L t ≤ Real.sqrt L * K := by
      have h := (hgrowth t ht 1 L le_rfl hLr).2.1
      rw [div_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hR₁ t (ht.trans (by norm_num))) (Real.sqrt_nonneg
        _))
    refine (repair_respShift_le μ k t).trans ?_
    rw [← Nat.cast_pow]
    exact
      ((repair_scaleW_upper_linear (by positivity) hRs.le hscale).trans (by
        calc
          K ^ 2 * (L : ℝ) ≤ K ^ 2 * n := by gcongr
          _ ≤ n * n / 2 := by nlinarith only [mul_le_mul_of_nonneg_right hlarge hn₀.le]
          _ ≤ n ^ 3 / 2 := by nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg n)]))
  have hm : pr.m ≤ 2 * k ^ 20 :=
    hm₂.le.trans (Nat.mul_le_mul_left 2 (repair_respLayers_le hk₁ hζ'.le))
  let E : Site × ℕ → Set (Config 1) := fun p =>
    (goodWindowFailure μ k pr.m t x c₁ uStar ε Cε lam Z CZ p.2 p.1.1 (p.1.2 * (d : ℤ)))ᶜ
  have hmarg (o : Site) (ho : o ∈ S) (j : ℕ) (hj : j ∈ T) := hmargin k (by omega) ho j hj
  have hprob : ∀ p ∈ S ×ˢ T, P (E p)ᶜ ≤ ENNReal.ofReal (Cc * n ^ (-(D + 5))) := by
    rintro ⟨o, j⟩ hp
    obtain ⟨ho, hj⟩ := Finset.mem_product.mp hp
    obtain ⟨hi, _, _, hy⟩ := good_site_bounds ho
    obtain ⟨hl, hr⟩ := hmarg o ho j hj
    rw [show (E (o, j))ᶜ = goodWindowFailure μ k pr.m t x c₁ uStar ε Cε lam Z CZ j o.1
      (o.2 * (d : ℤ)) by simp only [E, compl_compl]]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hi.le] at hl hr
    apply hcenter k (by omega) t ht x hx pr.m hm₁ hm₂ j hj o.1 (o.2 * (d : ℤ))
    · simpa only [Int.cast_natCast, Nat.cast_pow] using hl
    · simp only [Int.cast_natCast]
      rw [sub_mul] at hr
      linarith only [hr]
    · push_cast
      have hy' : |(o.2 * (d : ℝ) : ℝ)| ≤ n ^ 3 / 2 := by
        simpa only [Nat.cast_pow] using hy
      exact hy'.trans (by linarith only [pow_nonneg hn₀.le 3])
  have hcard : ((S ×ˢ T).card : ℝ) ≤ 12 * n ^ (5 : ℝ) := by
    simpa only [S, T, n, Nat.cast_pow] using good_window_index_card (one_le_pow₀ (n := 20) hk₁)
      hm h₀ (h₀ / 8) (h₀ / 4) (L := L) (d := d)
  obtain ⟨Gc, hGc, htc, hgc⟩ := repair_measurableWitness_biInter_finset (D := D) hn₀ hCc.le hcard
    hprob
  obtain ⟨Gr, hGr, htr, hgr⟩ := hrepair k (by omega) t ht x hx pr hq hm₁ hm₂ hgroups hstarts hsep
    hprices hzero
  have hmp := measurePreserving_primaryField F hP
  have hpre : MeasurableSet (primaryField ⁻¹' Gc) := hmp.measurable hGc
  have htp : sampleLaw F (primaryField ⁻¹' Gc)ᶜ ≤ ENNReal.ofReal (12 * Cc * n ^ (-D)) := by
    rw [← preimage_compl, hmp.measure_preimage hGc.compl.nullMeasurableSet]
    exact htc
  obtain ⟨hG, htail⟩ := repair_measurableWitness_inter (by positivity : 0 ≤ 12 * Cc * n ^ (-D))
    (by positivity : 0 ≤ Cr * n ^ (-D)) hpre hGr htp htr
  refine ⟨(primaryField ⁻¹' Gc) ∩ Gr, hG, ?_, ?_⟩
  · rw [add_mul]
    exact htail
  intro ω hω o ho _henc hclose j hj hshell
  obtain ⟨hi, _, _, hy⟩ := good_site_bounds ho
  have hsmall := hlag k (by omega) t ht j hj
  have hQ : 0 ≤ scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t :=
    Real.sSup_nonneg fun _ h => h.1.le
  have hsmall₂ := hsmall.trans (mul_le_mul_of_nonneg_right (min_le_right η 2) hQ)
  have hrep := hslack k (by omega) t ht j hj
  have hrep₂ : Real.log n ^ Brep * scaleR μ ((k : ℝ) ^ 19) t ≤
      2 * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t := by
    simp only [lagWindow, Nat.cast_pow] at hrep
    have hR : 0 ≤ scaleR μ ((k : ℝ) ^ 19) t := Real.sSup_nonneg fun _ h => h.1.le
    have hA : 0 ≤ Real.log n ^ Brep := Real.rpow_nonneg (Real.log_nonneg hn) _
    linarith only [hrep, mul_nonneg hA hR]
  refine ⟨hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left η 2) hQ),
    (hmarg o ho j hj).1, (hmarg o ho j hj).2, ?_⟩
  apply good_window_pointwise μ k pr t x h₀ B₀ Brep CZ c₁ uStar ε Cε lam Z ω o j hq hCZ hh₀
    hL hn hi (by simpa only [Nat.cast_pow] using hy) hd hlog hsmall₂ hrep₂ hj
    (hgc (primaryField ω) hω.1 (o, j) (Finset.mem_product.mpr ⟨ho, hj⟩)) hshell hclose
  exact hgr ω hω.2 o.1 hi

end FPPCurvature
