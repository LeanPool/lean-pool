/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Stability.Net.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Cover
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Stability.Control.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Net.Bands
import LeanPool.FPPFluctuations.Curvature.Stability.Net.Covers
import LeanPool.FPPFluctuations.Curvature.Stability.Net.Pairs
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.CoverAPI
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith

/-! Measurable control and exceptional pair events for the visit net of pl:2885–2919. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem visitNet_measurable_reducedCost (μ : PtNorm 1) (t : ℝ) {x z : Vertex 1}
    (π : (latticeGraph 1).Walk x z) :
    Measurable (fun ω : Config 1 => reducedCost μ t (deriv (slopeCost μ) t) ω π) :=
  (Infra.FPP.measurable_walkCost_real π).sub_const _

private theorem visitNet_measurable_control (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n M : ℕ) (H C : ℝ) :
    MeasurableSet (visitControlEvent μ t h a n M H C) := by
  unfold visitControlEvent
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun (x : Vertex 1) => MeasurableSet.iInter fun (y : Vertex 1) =>
    MeasurableSet.iInter fun (π : (latticeGraph 1).Walk x y) =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  let A := {ω : Config 1 | reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t}
  have hA : MeasurableSet A := measurableSet_le (visitNet_measurable_reducedCost μ t π)
    measurable_const
  have himp (Q : Config 1 → Prop) (hQ : MeasurableSet {ω | Q ω}) :
      MeasurableSet {ω | ω ∈ A → Q ω} := by
    rw [show {ω | ω ∈ A → Q ω} = Aᶜ ∪ {ω | Q ω} by
      ext ω
      exact imp_iff_not_or]
    exact hA.compl.union hQ
  apply himp
  rw [ofPred_and, ofPred_and]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ (MeasurableSet.const _))
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun (u : Vertex 1) => MeasurableSet.iInter fun (v : Vertex 1) =>
    MeasurableSet.iInter fun (_ : (latticeGraph 1).Walk x u) =>
    MeasurableSet.iInter fun (q : (latticeGraph 1).Walk u v) =>
    MeasurableSet.iInter fun (_ : (latticeGraph 1).Walk v y) =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (visitNet_measurable_reducedCost μ t q) measurable_const

private def visitNetNear (μ : PtNorm 1) (t : ℝ) (a : ℤ) (n : ℕ) (lam : ℝ)
    (ω : Config 1) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) : Prop :=
  IsStripWalk a (a + n) π ∧ ∀ q : (latticeGraph 1).Walk x y, IsStripWalk a (a + n) q →
    (walkCost ω π : ℝ) ≤ walkCost ω q + lam * scaleR μ n t

private theorem visitNet_measurable_near (μ : PtNorm 1) (t : ℝ) (a : ℤ) (n : ℕ) (lam : ℝ)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) :
    MeasurableSet {ω | visitNetNear μ t a n lam ω π} := by
  simp only [visitNetNear, ofPred_and, ofPred_forall]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter
    fun (q : (latticeGraph 1).Walk x y) => MeasurableSet.iInter fun _ => ?_)
  exact measurableSet_le (Infra.FPP.measurable_walkCost_real π)
    ((Infra.FPP.measurable_walkCost_real q).add_const _)

private noncomputable def visitNetBadPair (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (lam H C : ℝ)
    (x y : Vertex 1) : Set (Config 1) :=
  {ω | ∃ (p q : (latticeGraph 1).Walk x y) (i j : ℤ),
    visitNetNear μ t a n lam ω p ∧ visitNetNear μ t a n lam ω q ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ H * scaleR μ n t ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ H * scaleR μ n t ∧
    vtx (a + (n / 2 : ℕ)) i ∈ p.support ∧ vtx (a + (n / 2 : ℕ)) j ∈ q.support ∧
    scaleW μ n t / H < |((i - j : ℤ) : ℝ)|} ∩
    visitControlEvent μ t h a n ⌈H ^ (40 : ℕ)⌉₊ H C

private theorem visitNet_measurable_badPair (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ)
    (lam H C : ℝ) (x y : Vertex 1) : MeasurableSet (visitNetBadPair μ t h a n lam H C x y) := by
  unfold visitNetBadPair
  apply MeasurableSet.inter _ (visitNet_measurable_control ..)
  simp only [ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => (visitNet_measurable_near μ t a n lam p).inter
      ((visitNet_measurable_near μ t a n lam q).inter
        ((measurableSet_le (visitNet_measurable_reducedCost μ t p) measurable_const).inter
          ((measurableSet_le (visitNet_measurable_reducedCost μ t q) measurable_const).inter
            ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (MeasurableSet.const
              _))))))

private def visitNetCompactBad (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (D v : ℝ) :
    Set (Config 1) := {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + n ∧
      |lineOffset t h x| ≤ D * scaleW μ n t ∧ |lineOffset t h y| ≤ D * scaleW μ n t ∧
      v * scaleR μ n t <
      |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
      |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|}

private theorem visitNet_measurable_compactBad (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (D v : ℝ) :
    MeasurableSet (visitNetCompactBad μ t h a n D v) := by
  simp only [visitNetCompactBad, ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (measurableSet_lt measurable_const ?_))))
  have h₁ := ((measurable_stripTime x.1 y.1 x y).ennreal_toReal.sub_const
    (tangentLine μ t (deriv (slopeCost μ) t) (y - x))).norm
  have h₂ := ((Infra.FPP.measurable_passageTime x y).coe_nnreal_real.sub_const
    (tangentLine μ t (deriv (slopeCost μ) t) (y - x))).norm
  convert h₁.add h₂ using 1

private noncomputable def visitNetWindow (t h : ℝ) (b c : ℤ) (W : ℝ) : Finset (Vertex 1) :=
  (Finset.Icc b c).biUnion fun i =>
    (Finset.Icc ⌈h + t * i - W⌉ ⌊h + t * i + W⌋).image (vtx i)

private theorem visitNet_mem_window {t h W : ℝ} {b c : ℤ} {x : Vertex 1} :
    x ∈ visitNetWindow t h b c W ↔ b ≤ x.1 ∧ x.1 ≤ c ∧ |lineOffset t h x| ≤ W := by
  classical
  constructor
  · intro hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hb := Finset.mem_Icc.mp hi
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hj
    exact ⟨hb.1, hb.2, abs_le.mpr ⟨by
      change -W ≤ (j : ℝ) - h - t * i
      linarith only [Int.ceil_le.mp hl], by
      change (j : ℝ) - h - t * i ≤ W
      linarith only [Int.le_floor.mp hr]⟩⟩
  · rintro ⟨hl, hu, hw⟩
    obtain ⟨hlo, hhi⟩ := abs_le.mp hw
    refine Finset.mem_biUnion.mpr ⟨x.1, Finset.mem_Icc.mpr ⟨hl, hu⟩, Finset.mem_image.mpr
      ⟨x.2 0, Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, ?_⟩⟩
    · unfold lineOffset at hlo
      linarith only [hlo]
    · unfold lineOffset at hhi
      linarith only [hhi]
    · rcases x with ⟨i, f⟩
      change (i, fun _ : Fin 1 => f 0) = (i, f)
      congr 1
      funext j
      rw [Subsingleton.elim j 0]

private theorem visitNet_cost_le_stripTime_add (μ : PtNorm 1) (t : ℝ) (a : ℤ) (n : ℕ) (lam : ℝ)
    {ω : Config 1} {x y : Vertex 1} {p : (latticeGraph 1).Walk x y}
    (hp : visitNetNear μ t a n lam ω p) :
    (walkCost ω p : ℝ) ≤ (stripTime a (a + n) ω x y).toReal + lam * scaleR μ n t := by
  let q := lam * scaleR μ n t
  have hfin := ((stripTime_le_walkCost a (a + n) ω p hp.1).trans_lt ENNReal.coe_lt_top).ne
  have hinf : ENNReal.ofReal ((walkCost ω p : ℝ) - q) ≤ stripTime a (a + n) ω x y := by
    apply le_iInf₂
    intro p' hp'
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr (hp.2 p' hp'))
  have hre := ENNReal.toReal_mono hfin hinf
  rw [ENNReal.toReal_ofReal'] at hre
  exact sub_le_iff_le_add.mp ((le_max_left _ _).trans hre)

private theorem visitNet_walk_control {μ : PtNorm 1} {t h : ℝ} {a : ℤ} {n M : ℕ}
    {D lam v H C : ℝ} {ω : Config 1} {x y : Vertex 1} {p : (latticeGraph 1).Walk x y}
    (hx : x.1 = a) (hy : y.1 = a + n) (hD : D ≤ H) (hH : v + lam ≤ H) (hQ : 0 ≤ scaleR μ n t)
    (hxw : |lineOffset t h x| ≤ D * scaleW μ n t) (hyw : |lineOffset t h y| ≤ D * scaleW μ n t)
    (hp : visitNetNear μ t a n lam ω p) (hcompact : ω ∉ visitNetCompactBad μ t h a n D v)
    (hctrl : ω ∈ visitControlEvent μ t h a n M H C) :
    (∀ z ∈ p.support, |lineOffset t h z| ≤ (C * H) * scaleW μ n t) ∧
      (∀ (u w : Vertex 1) (π₁ : (latticeGraph 1).Walk x u) (π₂ : (latticeGraph 1).Walk u w)
        (π₃ : (latticeGraph 1).Walk w y), p = π₁.append (π₂.append π₃) →
        reducedCost μ t (deriv (slopeCost μ) t) ω π₂ ≤ (C * H) * scaleR μ n t) := by
  have hW : 0 ≤ scaleW μ n t := sq_nonneg _
  have hnc : (a : ℤ) ≤ a + n := by omega
  have hcol₁ : a ≤ x.1 ∧ x.1 ≤ a + n := ⟨hx.ge, hx ▸ hnc⟩
  have hcol₂ : a ≤ y.1 ∧ y.1 ≤ a + n := ⟨hy ▸ hnc, hy.le⟩
  have hcb : ¬ v * scaleR μ n t <
      |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
      |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| :=
    fun hl => hcompact ⟨x, y, hx, hy, hxw, hyw, hl⟩
  have hs : (stripTime a (a + n) ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
      v * scaleR μ n t := by
    rw [hx, hy] at hcb
    exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_of_not_gt hcb))
  have hred : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ H * scaleR μ n t := by
    unfold reducedCost
    have hcost := visitNet_cost_le_stripTime_add μ t a n lam hp
    have hbound := mul_le_mul_of_nonneg_right hH hQ
    linarith only [hs, hcost, hbound]
  obtain ⟨hpos, hseg, _⟩ := hctrl x y p hcol₁.1 hcol₁.2 hcol₂.1 hcol₂.2
    (hxw.trans (mul_le_mul_of_nonneg_right hD hW)) (hyw.trans (mul_le_mul_of_nonneg_right hD hW))
      hred
  refine ⟨fun z hz => ?_, fun u w π₁ π₂ π₃ he => ?_⟩
  · exact hpos z hz (visitNet_columns_of_mem_support hp.1 hcol₁ hz).1
      (visitNet_columns_of_mem_support hp.1 hcol₁ hz).2
  · have hsupp (z : Vertex 1) (hz : z ∈ π₂.support) : z ∈ p.support := by
      rw [he, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
      exact Or.inr (Or.inl hz)
    have hu := visitNet_columns_of_mem_support hp.1 hcol₁ (hsupp u π₂.start_mem_support)
    have hw := visitNet_columns_of_mem_support hp.1 hcol₁ (hsupp w π₂.end_mem_support)
    exact hseg u w π₁ π₂ π₃ he hu.1 hu.2 hw.1 hw.2

private theorem visitNet_strip_near_between {μ : PtNorm 1} {t : ℝ} {a : ℤ} {n : ℕ} {lam : ℝ}
    {ω : Config 1} {x u v y : Vertex 1} {π : (latticeGraph 1).Walk x y}
    {p : (latticeGraph 1).Walk x u} {q : (latticeGraph 1).Walk u v} {r : (latticeGraph 1).Walk v y}
    (hπ : visitNetNear μ t a n lam ω π) (he : π = p.append (q.append r)) :
    visitNetNear μ t a n lam ω q := by
  obtain ⟨hstrip, hmin⟩ := hπ
  rw [he, visitNet_isStripWalk_append_iff, visitNet_isStripWalk_append_iff] at hstrip
  rw [he] at hmin
  exact ⟨hstrip.2.1, visitNet_subwalk_le hstrip.1 hstrip.2.2 hmin⟩

private theorem visitNet_piece_charges_pair {μ : PtNorm 1} {t h : ℝ} {a : ℤ} {n : ℕ}
    {D lam v H C H' T : ℝ} {ω : Config 1} {i b c : ℤ} {s k : ℕ}
    (hs : 0 < s) (hk : 0 < k) (hab : a ≤ b) (hbm : b + (s : ℤ) ≤ a + (n / 2 : ℕ))
    (hmc : a + (n / 2 : ℕ) ≤ c) (hcn : c + (k : ℤ) ≤ a + n)
    (hD : D ≤ H) (hH : v + lam ≤ H) (hQ : 0 ≤ scaleR μ n t) (hB : C * H ≤ H')
    (hcost₁ : C * H * scaleR μ n t ≤ T * scaleR μ s t)
    (hcost₂ : C * H * scaleR μ n t ≤ T * scaleR μ k t)
    (hwidth₁ : 2 * (C * H * scaleW μ n t) ≤ T * scaleW μ s t)
    (hwidth₂ : 2 * (C * H * scaleW μ n t) ≤ T * scaleW μ k t)
    (hcompact : ω ∉ visitNetCompactBad μ t h a n D v)
    (hctrl : ω ∈ visitControlEvent μ t h a n 2 H C)
    (hy : i ∈ visitSet μ t h a n D lam ω) :
    let L := tangentLine μ t (deriv (slopeCost μ) t)
    let B := C * H * scaleW μ n t
    let V := visitNetWindow t h b (b + s) B
    let W := visitNetWindow t h c (c + k) B
    ∃ U ∈ crossingSupports L ω b s (coverHeightInterval (h + t * b - B) (T * scaleW μ s t)) V
        (T * scaleR μ s t),
      ∃ U' ∈ crossingSupports L ω c k (coverHeightInterval (h + t * c - B) (T * scaleW μ k t)) W
          (T * scaleR μ k t),
        ∀ x ∈ U, ∀ y ∈ U', ∃ p : (latticeGraph 1).Walk x y,
          visitNetNear μ t a n lam ω p ∧ vtx (a + (n / 2 : ℕ)) i ∈ p.support ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ H' * scaleR μ n t := by
  classical
  let m := vtx (a + (n / 2 : ℕ)) i
  let B := C * H * scaleW μ n t
  obtain ⟨x₀, y₀, π, hstrip, hx, hy', hxw, hyw, hmin, hm⟩ := hy
  have hπ : visitNetNear μ t a n lam ω π := ⟨hstrip, hmin⟩
  obtain ⟨hpos, hseg⟩ := visitNet_walk_control hx hy' hD hH hQ hxw hyw hπ hcompact hctrl
  obtain ⟨u, w, v₁, z, p, q, r, p', q', r', hπeq, hu, hw, hv₁, hz, hq, hq'⟩ :=
    visitNet_crossings_around_visit π hm hs hk (hx ▸ hab) hbm hmc (hy' ▸ hcn)
  have hsupp₁ (x : Vertex 1) (hx : x ∈ q.support) : x ∈ π.support := by
    rw [hπeq, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
    exact Or.inr (Or.inl hx)
  have hsupp₂ (x : Vertex 1) (hx : x ∈ q'.support) : x ∈ π.support := by
    rw [hπeq, Walk.mem_support_append_iff, Walk.mem_support_append_iff,
      Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  have hqcost := hseg u w p q (r.append (p'.append (q'.append r'))) hπeq
  have hq'cost := hseg v₁ z (p.append (q.append (r.append p'))) q' r' (by
    simpa only [Walk.append_assoc] using hπeq)
  obtain ⟨q₁, hpath₁, hstrip₁, hsub₁, hle₁⟩ := visitNet_bypass_crossing μ t
    (deriv (slopeCost μ) t) ω q hs hu hw hq
  obtain ⟨q₂, hpath₂, hstrip₂, hsub₂, hle₂⟩ := visitNet_bypass_crossing μ t
    (deriv (slopeCost μ) t) ω q' hk hv₁ hz hq'
  have bincluded {d e : ℤ} {k : ℕ} {x y : Vertex 1} (s₁ : (latticeGraph 1).Walk x y)
      (hd : x.1 = d) (he : e = d + k) (hs₁ : IsStripWalk d e s₁)
      (hsub : ∀ z ∈ s₁.support, z ∈ π.support)
      (hk' : 2 * B ≤ T * scaleW μ k t) :
      s₁.support.toFinset ⊆ visitNetWindow t h d e B ∧
        x.2 0 ∈ coverHeightInterval (h + t * d - B) (T * scaleW μ k t) := by
    have hcols : d ≤ x.1 ∧ x.1 ≤ e := by rw [hd, he]; exact ⟨le_rfl, by omega⟩
    refine ⟨fun z hz' => ?_, ?_⟩
    · have hzs := List.mem_toFinset.mp hz'
      obtain ⟨hlo, hhi⟩ := visitNet_columns_of_mem_support hs₁ hcols hzs
      exact visitNet_mem_window.mpr ⟨hlo, hhi, hpos z (hsub z hzs)⟩
    · have hdx := abs_le.mp (hpos x (hsub x s₁.start_mem_support))
      rw [lineOffset, hd] at hdx
      exact ⟨by linarith only [hdx.1], by linarith only [hdx.2, hk']⟩
  obtain ⟨hV₁, hI₁⟩ := bincluded q₁ hu rfl hstrip₁ (fun x hx => hsupp₁ x (hsub₁ x hx)) hwidth₁
  obtain ⟨hV₂, hI₂⟩ := bincluded q₂ hv₁ rfl hstrip₂ (fun x hx => hsupp₂ x (hsub₂ x hx)) hwidth₂
  refine ⟨q₁.support.toFinset,
    ⟨u, w, q₁, hpath₁, hstrip₁, hu, hI₁, hw, hV₁, (hle₁.trans hqcost).trans hcost₁, rfl⟩,
    q₂.support.toFinset,
    ⟨v₁, z, q₂, hpath₂, hstrip₂, hv₁, hI₂, hz, hV₂, (hle₂.trans hq'cost).trans hcost₂, rfl⟩,
    fun x hx y hy => ?_⟩
  obtain ⟨qL, qR, hqeq⟩ := Walk.mem_support_iff_exists_append.mp (hsub₁ x (List.mem_toFinset.mp hx))
  obtain ⟨qL', qR', hq'eq⟩ := Walk.mem_support_iff_exists_append.mp (hsub₂ y (List.mem_toFinset.mp
    hy))
  let σ := qR.append (r.append (p'.append qL'))
  have he : π = (p.append qL).append (σ.append (qR'.append r')) := by
    simpa only [σ, hqeq, hq'eq, Walk.append_assoc] using hπeq
  refine ⟨σ, visitNet_strip_near_between hπ he, ?_, ?_⟩
  · simp only [σ, Walk.mem_support_append_iff]
    exact Or.inr (Or.inl r.end_mem_support)
  · exact (hseg x y (p.append qL) σ (qR'.append r') he).trans
      (mul_le_mul_of_nonneg_right hB hQ)

private theorem visitNet_sum_pair_weight (U V : Finset (Vertex 1)) (A B : Vertex 1 → ℝ) :
    ∑ xy ∈ U ×ˢ V, A xy.1 * B xy.2 = (∑ x ∈ U, A x) * ∑ y ∈ V, B y := by
  classical
  rw [Finset.sum_product, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

open scoped Classical in
private theorem visitNet_indicator_mass {α : Type*} (T : Finset α) (B : α → Set (Config 1))
    (ω : Config 1) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ T, ENNReal.ofReal (w i) * (B i).indicator (1 : Config 1 → ℝ≥0∞) ω =
      ENNReal.ofReal (∑ i ∈ T.filter (fun i => ω ∈ B i), w i) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw _), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : ω ∈ B i
  · simp only [h, indicator_of_mem, Pi.one_apply, mul_one, ite_true]
  · rw [indicator_of_notMem h, mul_zero, ite_eq_right h]

private theorem visitNet_exceptional_mass_of_no_net (Y : Finset ℤ) {R : ℝ} (hR : 0 ≤ R) (K : ℕ)
    (T : Finset (Vertex 1 × Vertex 1)) (bad : (Vertex 1 × Vertex 1) → Set (Config 1))
    (ω : Config 1) (w : Vertex 1 × Vertex 1 → ℝ) (hw : ∀ xy, 0 ≤ w xy) (hK : ∑ xy ∈ T, w xy ≤ K)
    (visits : ℤ → (Vertex 1 × Vertex 1) → Prop)
    (hpieces : ∀ i ∈ Y, ∃ U : Finset (Vertex 1 × Vertex 1), U ⊆ T ∧ 1 ≤ ∑ xy ∈ U, w xy ∧
      ∀ xy ∈ U, visits i xy)
    (hdis : ∀ (pieces : ℤ → Finset (Vertex 1 × Vertex 1)),
      (∀ i ∈ Y, (pieces i ⊆ T ∧ 1 ≤ ∑ xy ∈ pieces i, w xy ∧
        ∀ xy ∈ pieces i, visits i xy)) →
      ∀ i ∈ Y, ∀ j ∈ Y, R < |((i - j : ℤ) : ℝ)| → ∀ xy ∈ pieces i,
        xy ∈ pieces j → ω ∈ bad xy)
    (hnet : ¬ ∃ cs : Finset ℤ, cs.card ≤ 2 * K ∧
      ∀ y ∈ Y, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ R) :
    1 ≤ 2 * ∑ xy ∈ T, ENNReal.ofReal (w xy) * (bad xy).indicator (1 : Config 1 → ℝ≥0∞) ω := by
  classical
  rw [visitNet_indicator_mass _ _ _ _ hw, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hsmall
  have hmass : ∑ xy ∈ T.filter (fun xy => ω ∈ bad xy), w xy ≤ 1 / 2 := by linarith only [hsmall]
  have hchoice (i : ℤ) : ∃ U : Finset (Vertex 1 × Vertex 1), i ∈ Y →
      U ⊆ T ∧ 1 ≤ ∑ xy ∈ U, w xy ∧ ∀ xy ∈ U, visits i xy := by
    by_cases h : i ∈ Y
    · obtain ⟨U, hU⟩ := hpieces i h
      exact ⟨U, fun _ => hU⟩
    · exact ⟨∅, fun hi => (h hi).elim⟩
  choose U hU using hchoice
  apply hnet
  apply visitNet_exists_intervals_of_card_le Y hR (2 * K)
  intro S hS hsep
  have hS' := visitNet_card_le_of_charged_pairs S T (T.filter fun xy => ω ∈ bad xy) U w hw
    (fun i hi => (hU i (hS hi)).1) (fun i hi => (hU i (hS hi)).2.1) hmass
    (fun i hi j hj hij xy hxi hxj => Finset.mem_filter.mpr ⟨(hU i (hS hi)).1 hxi,
      hdis U hU i (hS hi) j (hS hj) (hsep hi hj hij) xy hxi hxj⟩)
  exact_mod_cast hS'.trans (mul_le_mul_of_nonneg_left hK (by positivity))

private theorem visitNet_residual_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (D lam v H C H' T r : ℝ) (K : ℕ)
    (b c : ℤ) (s k : ℕ) (hs : 0 < s) (hk : 0 < k)
    (hab : a ≤ b) (hbm : b + (s : ℤ) ≤ a + (n / 2 : ℕ)) (hmc : a + (n / 2 : ℕ) ≤ c)
    (hcn : c + (k : ℤ) ≤ a + n)
    (hD : D ≤ H) (hH : v + lam ≤ H) (hQ : 0 ≤ scaleR μ n t) (hB : C * H ≤ H')
    (hR : 0 ≤ r * scaleW μ n t) (hsepR : scaleW μ n t / H' ≤ r * scaleW μ n t)
    (hcost₁ : C * H * scaleR μ n t ≤ T * scaleR μ s t)
    (hcost₂ : C * H * scaleR μ n t ≤ T * scaleR μ k t)
    (hwidth₁ : 2 * (C * H * scaleW μ n t) ≤ T * scaleW μ s t)
    (hwidth₂ : 2 * (C * H * scaleW μ n t) ≤ T * scaleW μ k t)
    (hout₁ : Disjoint (stripEdgeSet b (b + s)) (midHalfEdges a n))
    (hout₂ : Disjoint (stripEdgeSet c (c + k)) (midHalfEdges a n))
    (p : ℝ≥0∞) :
    let L := tangentLine μ t (deriv (slopeCost μ) t)
    let B := C * H * scaleW μ n t
    let V := visitNetWindow t h b (b + s) B
    let W := visitNetWindow t h c (c + k) B
    let I₁ := coverHeightInterval (h + t * b - B) (T * scaleW μ s t)
    let I₂ := coverHeightInterval (h + t * c - B) (T * scaleW μ k t)
    let M₁ := crossingCoverMassSup L b s I₁ (T * scaleR μ s t)
    let M₂ := crossingCoverMassSup L c k I₂ (T * scaleR μ k t)
    (∀ᵐ ω ∂P, ∀ xy ∈ V ×ˢ W, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n)
      (visitNetBadPair μ t h a n lam H' C xy.1 xy.2) ω ≤ p) →
    let G := {ω | ∃ cs : Finset ℤ, cs.card ≤ 2 * (K + 1)^2 ∧
      ∀ y ∈ visitSet μ t h a n D lam ω, ∃ d ∈ cs, d ≤ y ∧ ((y - d : ℤ) : ℝ) ≤ r * scaleW μ n t}
    P (Gᶜ ∩ (visitNetCompactBad μ t h a n D v)ᶜ ∩ visitControlEvent μ t h a n 2 H C ∩
        visitControlEvent μ t h a n ⌈H' ^ (40 : ℕ)⌉₊ H' C ∩
        {ω | M₁ ω ≤ (K : ℝ≥0∞)} ∩ {ω | M₂ ω ≤ (K : ℝ≥0∞)}) ≤
      2 * ((↑((K + 1)^2 : ℕ) : ℝ≥0∞) * p) := by
  classical
  dsimp only
  intro hpair
  let L := tangentLine μ t (deriv (slopeCost μ) t)
  let B := C * H * scaleW μ n t
  let V := visitNetWindow t h b (b + s) B
  let W := visitNetWindow t h c (c + k) B
  let I₁ := coverHeightInterval (h + t * b - B) (T * scaleW μ s t)
  let I₂ := coverHeightInterval (h + t * c - B) (T * scaleW μ k t)
  let M₁ := crossingCoverMassSup L b s I₁ (T * scaleR μ s t)
  let M₂ := crossingCoverMassSup L c k I₂ (T * scaleR μ k t)
  let S := midHalfEdges a n
  let bad (xy : Vertex 1 × Vertex 1) := visitNetBadPair μ t h a n lam H' C xy.1 xy.2
  let G := {ω | ∃ cs : Finset ℤ, cs.card ≤ 2 * (K + 1)^2 ∧
    ∀ y ∈ visitSet μ t h a n D lam ω, ∃ d ∈ cs, d ≤ y ∧ ((y - d : ℤ) : ℝ) ≤ r * scaleW μ n t}
  let E := Gᶜ ∩ (visitNetCompactBad μ t h a n D v)ᶜ ∩ visitControlEvent μ t h a n 2 H C ∩
      visitControlEvent μ t h a n ⌈H' ^ (40 : ℕ)⌉₊ H' C ∩
      {ω | M₁ ω ≤ (K : ℝ≥0∞)} ∩ {ω | M₂ ω ≤ (K : ℝ≥0∞)}
  have hE : MeasurableSet E := (((((measurableSet_visitSet_net ..).compl.inter
    (visitNet_measurable_compactBad ..).compl).inter (visitNet_measurable_control ..)).inter
    (visitNet_measurable_control ..)).inter
    (measurableSet_le (measurable_crossingCoverMassSup ..) measurable_const)).inter
    (measurableSet_le (measurable_crossingCoverMassSup ..) measurable_const)
  change P E ≤ _
  have heq := Infra.FPP.IsIIDWeights.eq_infinitePi hP
  rw [heq] at hpair ⊢
  refine visitNet_measure_le_of_refill_mass F S (V ×ˢ W) bad
    (fun xy _ => visitNet_measurable_badPair μ t h a n lam H' C xy.1 xy.2) E hE _ _ hpair ?_
  intro ω
  have hlocal {b : ℤ} {s : ℕ} (h : Disjoint (stripEdgeSet b (b + s)) S) (I : Set ℤ)
      (F₀ : ℝ) (ξ : Config 1) :
      crossingCoverMassSup L b s I F₀ (refill S ω ξ) = crossingCoverMassSup L b s I F₀ ω := by
    unfold crossingCoverMassSup
    congr 1
    funext V
    rw [visitNet_crossingSupports_congr L b s I V F₀
      (fun e he => refill_apply_of_notMem ω ξ (Set.disjoint_left.mp h he))]
  by_cases hm : M₁ ω ≤ (K : ℝ≥0∞) ∧ M₂ ω ≤ (K : ℝ≥0∞)
  swap
  · refine ⟨fun _ => 0, by simp, fun ξ hξ => ?_⟩
    obtain ⟨⟨_, h₁⟩, h₂⟩ := hξ
    apply (hm ⟨?_, ?_⟩).elim
    · change M₁ (refill S ω ξ) ≤ (K : ℝ≥0∞) at h₁
      rwa [show M₁ (refill S ω ξ) = M₁ ω from hlocal hout₁ I₁ _ ξ] at h₁
    · change M₂ (refill S ω ξ) ≤ (K : ℝ≥0∞) at h₂
      rwa [show M₂ (refill S ω ξ) = M₂ ω from hlocal hout₂ I₂ _ ξ] at h₂
  obtain ⟨A₁, hA₁, hmass₁⟩ := visitNet_exists_cover_of_massSup_le L ω b s I₁ V _
    (Nat.cast_nonneg K) (by simpa only [ENNReal.ofReal_natCast] using hm.1)
  obtain ⟨A₂, hA₂, hmass₂⟩ := visitNet_exists_cover_of_massSup_le L ω c k I₂ W _
    (Nat.cast_nonneg K) (by simpa only [ENNReal.ofReal_natCast] using hm.2)
  let w (xy : Vertex 1 × Vertex 1) := A₁ xy.1 * A₂ xy.2
  have hw (xy : Vertex 1 × Vertex 1) : 0 ≤ w xy := mul_nonneg (hA₁.1 _) (hA₂.1 _)
  have hK : ∑ xy ∈ V ×ˢ W, w xy ≤ (((K + 1)^2 : ℕ) : ℝ) := by
    rw [show ∑ xy ∈ V ×ˢ W, w xy = _ from visitNet_sum_pair_weight V W A₁ A₂]
    have hb := mul_le_mul hmass₁.le hmass₂.le (Finset.sum_nonneg fun y _ => hA₂.1 y) (by positivity)
    push_cast
    exact hb.trans_eq (by ring)
  refine ⟨fun xy => ENNReal.ofReal (w xy), ?_, fun ξ hξ => ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw _), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hK
  let ω' := refill S ω ξ
  obtain ⟨⟨⟨⟨⟨hnot, hcompact⟩, hctrl⟩, hctrl'⟩, _⟩, _⟩ := hξ
  have hA₁' : IsFracVertexCover V (crossingSupports L ω' b s I₁ V (T * scaleR μ s t)) A₁ := by
    rw [visitNet_crossingSupports_congr L b s I₁ V _
      (fun e he => refill_apply_of_notMem ω ξ (Set.disjoint_left.mp hout₁ he))]
    exact hA₁
  have hA₂' : IsFracVertexCover W (crossingSupports L ω' c k I₂ W (T * scaleR μ k t)) A₂ := by
    rw [visitNet_crossingSupports_congr L c k I₂ W _
      (fun e he => refill_apply_of_notMem ω ξ (Set.disjoint_left.mp hout₂ he))]
    exact hA₂
  let m : ℤ := a + (n / 2 : ℕ)
  let J := (Finset.Icc ⌈h + t * m - B⌉ ⌊h + t * m + B⌋).filter
    (fun i => i ∈ visitSet μ t h a n D lam ω')
  have hJ (i : ℤ) : i ∈ J ↔ i ∈ visitSet μ t h a n D lam ω' := by
    refine ⟨fun hi => (Finset.mem_filter.mp hi).2, fun hi => ?_⟩
    obtain ⟨x, y, π, hs, hx, hy, hxw, hyw, hm, hmid⟩ := hi
    obtain ⟨hpos, _⟩ := visitNet_walk_control hx hy hD hH hQ hxw hyw ⟨hs, hm⟩ hcompact hctrl
    have hb := abs_le.mp (hpos _ hmid)
    change -B ≤ (i : ℝ) - h - t * m ∧ (i : ℝ) - h - t * m ≤ B at hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith only [hb.1]),
      Int.le_floor.mpr (by linarith only [hb.2])⟩, ⟨x, y, π, hs, hx, hy, hxw, hyw, hm, hmid⟩⟩
  let visits (i : ℤ) (xy : Vertex 1 × Vertex 1) := ∃ π : (latticeGraph 1).Walk xy.1 xy.2,
    visitNetNear μ t a n lam ω' π ∧ vtx m i ∈ π.support ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω' π ≤ H' * scaleR μ n t
  apply visitNet_exceptional_mass_of_no_net J hR ((K + 1)^2) (V ×ˢ W) bad ω' w hw hK visits
  · intro i hi
    obtain ⟨U, hU, U', hU', hp⟩ := visitNet_piece_charges_pair hs hk hab hbm hmc hcn hD hH hQ
      hB hcost₁ hcost₂ hwidth₁ hwidth₂ hcompact hctrl ((hJ i).mp hi)
    refine ⟨U ×ˢ U', Finset.product_subset_product (crossingSupports_subset _ _ _ _ _ _ _ U hU).2
      (crossingSupports_subset _ _ _ _ _ _ _ U' hU').2, ?_, fun xy hxy => ?_⟩
    · have hcharge := mul_le_mul (hA₁'.2.2 U hU) (hA₂'.2.2 U' hU') (by norm_num)
        (Finset.sum_nonneg fun x _ => hA₁.1 x)
      simpa only [w, visitNet_sum_pair_weight, one_mul] using hcharge
    · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      exact hp xy.1 hx xy.2 hy
  · intro pieces hg i hi j hj hij xy hx hy
    obtain ⟨p, hp, him, hpc⟩ := (hg i hi).2.2 xy hx
    obtain ⟨q, hq, hjm, hqc⟩ := (hg j hj).2.2 xy hy
    exact ⟨⟨p, q, i, j, hp, hq, hpc, hqc, him, hjm, hsepR.trans_lt hij⟩, hctrl'⟩
  · rintro ⟨cs, hcs, hcov⟩
    exact hnot ⟨cs, hcs, fun y hy => hcov y ((hJ y).mpr hy)⟩

private theorem visitNet_pair_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (hU : UsefulLaw F)
    (μ : PtNorm 1) (t H C lam : ℝ) (n : ℕ)
    (hsep : ∀ (a : ℤ) (h : ℝ) (Ed : Set (Edge 1)), midHalfEdges a n ⊆ Ed →
    ∀ (f : Vertex 1 → Vertex 1 → Config 1 → ℝ) (ok : Vertex 1 → Vertex 1 → Config 1 → Prop),
    (∀ x y, Measurable (f x y)) → (∀ x y, MeasurableSet {ω | ok x y ω}) →
    (∀ x y (ω ω' : Config 1), (∀ e ∉ midHalfEdges a n, ω e = ω' e) →
      f x y ω = f x y ω' ∧ (ok x y ω ↔ ok x y ω')) →
    let adm : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop :=
      fun ω x y π => (a : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ a + n / 4 ∧ (a : ℝ) + 3 * n / 4 ≤ y.1 ∧
        y.1 ≤ a + n ∧ ok x y ω ∧ ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ Ed
    let val : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → ℝ :=
      fun ω x y π => f x y ω + reducedCost μ t (deriv (slopeCost μ) t) ω π
    (∀ᵐ ω ∂P, ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), adm ω x y π ∧
      ∀ (x' y' : Vertex 1) (π' : (latticeGraph 1).Walk x' y'), adm ω x' y' π' →
        val ω x y π ≤ val ω x' y' π') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n)
      ({ω | ∃ (x y x' y' z z' : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (π' : (latticeGraph 1).Walk x' y'),
        adm ω x y π ∧ adm ω x' y' π' ∧
        (∀ (x'' y'' : Vertex 1) (π'' : (latticeGraph 1).Walk x'' y''), adm ω x'' y'' π'' →
          val ω x y π ≤ val ω x'' y'' π'' + lam * scaleR μ n t ∧
          val ω x' y' π' ≤ val ω x'' y'' π'' + lam * scaleR μ n t) ∧
        |lineOffset t h x| ≤ H * scaleW μ n t ∧ |lineOffset t h y| ≤ H * scaleW μ n t ∧
        |lineOffset t h x'| ≤ H * scaleW μ n t ∧ |lineOffset t h y'| ≤ H * scaleW μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π' ≤ H * scaleR μ n t ∧
        z ∈ π.support ∧ z' ∈ π'.support ∧ z.1 = z'.1 ∧
        (1 / 3 : ℝ) * n ≤ ((z.1 - a : ℤ) : ℝ) ∧ ((z.1 - a : ℤ) : ℝ) ≤ (2 / 3 : ℝ) * n ∧
        scaleW μ n t / H < |((z.2 0 - z'.2 0 : ℤ) : ℝ)|} ∩
        visitControlEvent μ t h a n ⌈H ^ (40 : ℕ)⌉₊ H C) ω ≤
      ENNReal.ofReal (H ^ (-(1 : ℝ))))
    (a : ℤ) (h : ℝ) (hn : 6 ≤ n) (x y : Vertex 1)
    (hx : (a : ℝ) ≤ x.1) (hx' : (x.1 : ℝ) ≤ a + n / 4)
    (hy : (a : ℝ) + 3 * n / 4 ≤ y.1) (hy' : (y.1 : ℝ) ≤ a + n)
    (hxw : |lineOffset t h x| ≤ H * scaleW μ n t) (hyw : |lineOffset t h y| ≤ H * scaleW μ n t) :
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n)
      (visitNetBadPair μ t h a n lam H C x y) ω ≤ ENNReal.ofReal (H ^ (-(1 : ℝ))) := by
  have hmid : midHalfEdges a n ⊆ stripEdgeSet a (a + n) := by
    apply stripEdgeSet_mono
    · omega
    · omega
  have hxl : a ≤ x.1 := by exact_mod_cast hx
  have hyr : y.1 ≤ a + n := by exact_mod_cast hy'
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hxR : x.1 ≤ a + n := by exact_mod_cast (show (x.1 : ℝ) ≤ a + n by linarith only [hx', hnr])
  have hyL : a ≤ y.1 := by exact_mod_cast (show (a : ℝ) ≤ y.1 by linarith only [hy, hnr])
  have hs := hsep a h (stripEdgeSet a (a + n)) hmid (fun _ _ _ => 0)
    (fun x' y' _ => x' = x ∧ y' = y) (fun _ _ => measurable_const)
    (fun _ _ => MeasurableSet.const _) (fun _ _ _ _ _ => ⟨rfl, Iff.rfl⟩)
  dsimp only at hs
  have hgeo := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hU.assumptionW.2 P hP
  have hsep' := hs (by
    filter_upwards [hgeo] with ω hg
    obtain ⟨p, hp, _, he⟩ := hg a (a + n) (by omega) x y ⟨hxl, hxR⟩ ⟨hyL, hyr⟩
    refine ⟨x, y, p, ⟨hx, hx', hy, hyr, ⟨rfl, rfl⟩, hp⟩, ?_⟩
    rintro u v q ⟨_, _, _, _, ⟨rfl, rfl⟩, hq⟩
    have hb := stripTime_le_walkCost a (a + n) ω q hq
    rw [← he] at hb
    simp only [zero_add, reducedCost]
    exact sub_le_sub_right (NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hb)) _)
  filter_upwards [hsep'] with ω hω
  refine (condOutside_mono (fun _ : Edge 1 => F) _ ?_ ω).trans hω
  intro ω' hw
  obtain ⟨⟨p, q, i, j, hp, hq, hpc, hqc, hi, hj, hd⟩, hctrl⟩ := hw
  have hfloor₁ : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hb : n ≤ 3 * (n / 2) := by omega
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by exact_mod_cast (show n ≤ (n / 2) * 3 by
      omega))
  have hfloor₂ : ((n / 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    have hb : 3 * (n / 2) ≤ 2 * n := by omega
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by exact_mod_cast (show (n / 2) * 3 ≤
      2 * n by omega))
  have hcol : (((vtx (a + (n / 2 : ℕ)) i).1 - a : ℤ) : ℝ) = ((n / 2 : ℕ) : ℝ) := by
    simp only [vtx, add_sub_cancel_left, Int.cast_natCast]
  refine ⟨⟨x, y, x, y, vtx (a + (n / 2 : ℕ)) i, vtx (a + (n / 2 : ℕ)) j, p, q,
    ⟨hx, hx', hy, hyr, ⟨rfl, rfl⟩, hp.1⟩, ⟨hx, hx', hy, hyr, ⟨rfl, rfl⟩, hq.1⟩,
    ?_, hxw, hyw, hxw, hyw, hpc, hqc, hi, hj, rfl, ?_, ?_, hd⟩, hctrl⟩
  · rintro u v q' ⟨_, _, _, _, ⟨rfl, rfl⟩, hq'⟩
    simp only [zero_add, reducedCost]
    constructor
    · have h := hp.2 q' hq'
      linarith only [h]
    · have h := hq.2 q' hq'
      linarith only [h]
  · rw [hcol]
    linarith only [hfloor₁]
  · rw [hcol]
    linarith only [hfloor₂]

private theorem visitNet_disjoint_strips {a b c d : ℤ} (h : b < c) :
    Disjoint (stripEdgeSet a b) (stripEdgeSet c d) := by
  refine Set.disjoint_left.mpr fun {e} hab hcd => ?_
  obtain ⟨x, hx⟩ : ∃ x, x ∈ (e : Sym2 (Vertex 1)) :=
    Sym2.inductionOn (motive := fun z => ∃ x, x ∈ z) e.val fun x y => ⟨x, Sym2.mem_mk_left x y⟩
  exact (not_le_of_gt h) ((hcd.1 x hx).1.trans (hab.1 x hx).2)

private theorem visitNet_exp_tail {c C θ ζ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hζ : 0 < ζ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H : ℝ, B ≤ H → C * Real.exp (-(c * H ^ θ)) ≤ ζ := by
  have ht : Tendsto (fun H : ℝ => C * Real.exp (-(c * H ^ θ))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_rpow_atTop hθ))).const_mul C
  rw [mul_zero] at ht
  obtain ⟨B, hB⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hζ))
  exact ⟨max 1 B, le_max_left .., fun H hH => (hB H ((le_max_right ..).trans hH)).le⟩

private theorem visitNet_cost_width_bounds (μ : PtNorm 1) (t : ℝ) {n s : ℕ} (hs : 0 < s)
    (hsn : s ≤ n) (hns : n ≤ 16 * s) {B T : ℝ} (hB : 0 ≤ B) (hT : 32 * B ≤ T) :
    B * scaleR μ n t ≤ T * scaleR μ s t ∧
      2 * (B * scaleW μ n t) ≤ T * scaleW μ s t := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hQs : 0 ≤ scaleR μ s t := Real.sSup_nonneg fun _ h => h.1.le
  have hQn : 0 ≤ scaleR μ n t := Real.sSup_nonneg fun _ h => h.1.le
  have hratio : (n : ℝ) / s ≤ 16 := (div_le_iff₀ hsR).mpr (by exact_mod_cast hns)
  have hsqrt : Real.sqrt ((n : ℝ) / s) ≤ 4 := by
    have hb := Real.sqrt_le_sqrt hratio
    rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)] at hb
    exact hb
  have hQ := (scaleR_le_sqrt_mul μ hsR (by exact_mod_cast hsn) t).trans
    (mul_le_mul_of_nonneg_right hsqrt hQs)
  have hW : scaleW μ n t ≤ 16 * scaleW μ s t := by
    have h := pow_le_pow_left₀ hQn hQ 2
    rw [scaleW, scaleW]
    nlinarith only [h]
  constructor
  · have hb := mul_le_mul_of_nonneg_right (show B * 4 ≤ T by linarith only [hT, hB]) hQs
    exact (mul_le_mul_of_nonneg_left hQ hB).trans (by simpa only [mul_assoc] using hb)
  · have hb := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2 * B by positivity)
    have ht := mul_le_mul_of_nonneg_right hT (sq_nonneg (scaleR μ s t))
    change 32 * B * scaleW μ s t ≤ T * scaleW μ s t at ht
    linarith only [hb, ht]

private theorem visitNet_markov (P : Measure (Config 1)) (M : Config 1 → ℝ≥0∞) (hM : Measurable M)
    {B ζ : ℝ} {K : ℕ} (hK : 0 < K) (hb : B ≤ K * ζ)
    (hmean : ∫⁻ ω, M ω ∂P ≤ ENNReal.ofReal B) :
    P {ω | ¬ M ω ≤ (K : ℝ≥0∞)} ≤ ENNReal.ofReal ζ := by
  apply (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)).mp
  calc
    _ ≤ (K : ℝ≥0∞) * P {ω | (K : ℝ≥0∞) ≤ M ω} :=
      mul_le_mul_right (measure_mono (fun ω hω => (lt_of_not_ge hω).le)) _
    _ ≤ ∫⁻ ω, M ω ∂P := mul_meas_ge_le_lintegral hM _
    _ ≤ _ := hmean.trans (by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
      exact ENNReal.ofReal_le_ofReal hb)

private theorem visitNet_lower_bound (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {G : Set (Config 1)} (hG : MeasurableSet G) {δ : ℝ} (hd : 0 ≤ δ)
    (hbad : P Gᶜ ≤ ENNReal.ofReal δ) : ENNReal.ofReal (1 - δ) ≤ P G := by
  rw [ENNReal.ofReal_sub 1 hd, ENNReal.ofReal_one]
  apply tsub_le_iff_right.mpr
  exact ((measure_add_measure_compl hG).trans measure_univ).ge.trans (add_le_add le_rfl hbad)

/-- The statement assumed as `h_profile_compact_of_useful` in `visitSet_net_of_useful_of_inputs`.
-/
private abbrev ProfileCompactOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))

/-- The statement assumed as `h_crossing_coverMass_moment_of_useful` in
`visitSet_net_of_useful_of_inputs`. -/
private abbrev CrossingCoverMassMomentOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (d : ℝ) (_hd : 1 ≤ d),
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ a : ℤ, ∀ h H : ℝ, 1 ≤ H →
      Measurable (fun ω => ⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V
        (crossingSupports (tangentLine μ t (deriv (slopeCost μ) t)) ω a s
          {y : ℤ | h ≤ y ∧ (y : ℝ) ≤ h + H * scaleW μ s t} V (H * scaleR μ s t)))) ∧
      ∫⁻ ω, (⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V
        (crossingSupports (tangentLine μ t (deriv (slopeCost μ) t)) ω a s
          {y : ℤ | h ≤ y ∧ (y : ℝ) ≤ h + H * scaleW μ s t} V (H * scaleR μ s t)))) ^ d ∂P ≤
          ENNReal.ofReal (C * (1 + H) ^ (3 * d))

/-- The statement assumed as `h_separate_of_useful` in `visitSet_net_of_useful_of_inputs`. -/
private abbrev SeparateOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (j₁ j₂ : ℝ) (_hj₁ : 1 / 4 < j₁) (_hj : j₁ < j₂)
    (_hj₂ : j₂ < 3 / 4) (d₁ : ℝ) (_hd₁ : 0 < d₁) (C : ℝ) (_hC : 0 < C),
    ∃ L : ℕ, ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ H : ℝ, H₀ ≤ H →
    ∀ n : ℕ, H ^ L ≤ (n : ℝ) → ∀ lam : ℝ, 0 ≤ lam → lam ≤ H ^ (-(L : ℝ)) →
    ∀ (a : ℤ) (h : ℝ) (Ed : Set (Edge 1)), midHalfEdges a n ⊆ Ed →
    ∀ (f : Vertex 1 → Vertex 1 → Config 1 → ℝ) (ok : Vertex 1 → Vertex 1 → Config 1 → Prop),
    (∀ x y, Measurable (f x y)) → (∀ x y, MeasurableSet {ω | ok x y ω}) →
    (∀ x y (ω ω' : Config 1), (∀ e ∉ midHalfEdges a n, ω e = ω' e) →
      f x y ω = f x y ω' ∧ (ok x y ω ↔ ok x y ω')) →
    let adm : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop :=
      fun ω x y π => (a : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ a + n / 4 ∧ (a : ℝ) + 3 * n / 4 ≤ y.1 ∧
        y.1 ≤ a + n ∧ ok x y ω ∧ ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ Ed
    let val : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → ℝ :=
      fun ω x y π => f x y ω + reducedCost μ t (deriv (slopeCost μ) t) ω π
    (∀ᵐ ω ∂P, ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), adm ω x y π ∧
      ∀ (x' y' : Vertex 1) (π' : (latticeGraph 1).Walk x' y'), adm ω x' y' π' →
        val ω x y π ≤ val ω x' y' π') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n)
      ({ω | ∃ (x y x' y' z z' : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (π' : (latticeGraph 1).Walk x' y'),
        adm ω x y π ∧ adm ω x' y' π' ∧
        (∀ (x'' y'' : Vertex 1) (π'' : (latticeGraph 1).Walk x'' y''), adm ω x'' y'' π'' →
          val ω x y π ≤ val ω x'' y'' π'' + lam * scaleR μ n t ∧
          val ω x' y' π' ≤ val ω x'' y'' π'' + lam * scaleR μ n t) ∧
        |lineOffset t h x| ≤ H * scaleW μ n t ∧ |lineOffset t h y| ≤ H * scaleW μ n t ∧
        |lineOffset t h x'| ≤ H * scaleW μ n t ∧ |lineOffset t h y'| ≤ H * scaleW μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π' ≤ H * scaleR μ n t ∧
        z ∈ π.support ∧ z' ∈ π'.support ∧ z.1 = z'.1 ∧
        j₁ * n ≤ ((z.1 - a : ℤ) : ℝ) ∧ ((z.1 - a : ℤ) : ℝ) ≤ j₂ * n ∧
        scaleW μ n t / H < |((z.2 0 - z'.2 0 : ℤ) : ℝ)|} ∩
        visitControlEvent μ t h a n ⌈H ^ (40 : ℕ)⌉₊ H C) ω ≤
      ENNReal.ofReal (H ^ (-d₁))

/-- The proof of `visitSet_net_of_useful_of_inputs`, stated with names for its long hypotheses. -/
private theorem visitSet_net_of_useful_of_inputs_core
    (h_profile_compact_of_useful : ProfileCompactOfUsefulInput)
    (h_crossing_coverMass_moment_of_useful : CrossingCoverMassMomentOfUsefulInput)
    (h_separate_of_useful : SeparateOfUsefulInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (D : ℝ) (_hD : 1 ≤ D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ r : ℝ, 0 < r → ∃ n₀ : ℕ, ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (a : ℤ) (h : ℝ),
      ENNReal.ofReal (1 - δ) ≤ P {ω | ∃ cs : Finset ℤ, cs.card ≤ K₀ ∧
        ∀ y ∈ visitSet μ t h a n D lam ω, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ r * scaleW μ n t} :=
        by
  let ζ := δ / 6
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  obtain ⟨c₀, C₀, θ, hc₀, _, hθ, hcompact⟩ := h_profile_compact_of_useful F hU P hP μ hμ D
  obtain ⟨v, hv, htail₀⟩ := visitNet_exp_tail (C := C₀) hc₀ hθ hζ
  obtain ⟨C, c, hC, hc, hctrl⟩ := visitControl_of_useful F hU P hP μ hμ
  obtain ⟨J, hJ, htail⟩ := visitNet_exp_tail (C := C) hc (θ := 1) zero_lt_one hζ
  let H := max J (max D (v + 1))
  have hJH : J ≤ H := le_max_left ..
  have hHv : v + 1 ≤ H := (le_max_right ..).trans (le_max_right ..)
  have hHD : D ≤ H := (le_max_left ..).trans (le_max_right ..)
  have hH₁ : 1 ≤ H := hJ.trans hJH
  let T := max 1 (32 * (C * H))
  have hT : 1 ≤ T := le_max_left ..
  have hTC : 32 * (C * H) ≤ T := le_max_right ..
  obtain ⟨Cm, _, hmoment⟩ := h_crossing_coverMass_moment_of_useful F hU P hP μ hμ 1 le_rfl
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (Cm * (1 + T) ^ (3 : ℝ) / ζ)
  let K := k₀ + 1
  have hK : 0 < K := Nat.succ_pos _
  have hKb : Cm * (1 + T) ^ (3 : ℝ) ≤ (K : ℝ) * ζ := by
    classical
    have h := (div_le_iff₀ hζ).mp hk₀
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k₀)) hζ.le)
  obtain ⟨L, Hs, hHs, hsep⟩ := h_separate_of_useful F hU P hP μ hμ (1 / 3) (2 / 3)
    (by norm_num) (by norm_num) (by norm_num) 1 zero_lt_one C hC
  refine ⟨2 * (K + 1)^2, fun r hr => ?_⟩
  let H' := max (max Hs J) (max (max 2 (C * H)) (max (1 / r) (2 * ((K : ℝ) + 1)^2 / ζ)))
  have hHs' : Hs ≤ H' := (le_max_left ..).trans (le_max_left ..)
  have hJ' : J ≤ H' := (le_max_right ..).trans (le_max_left ..)
  have hH'₂ : 2 ≤ H' := (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hH'B : C * H ≤ H' := (le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hH'r : 1 / r ≤ H' := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hH'ζ : 2 * ((K : ℝ) + 1)^2 / ζ ≤ H' :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hH' : 0 < H' := lt_of_lt_of_le (by norm_num) hH'₂
  let N := max 100 (max ⌈H' ^ L⌉₊ ⌈H' ^ (40 : ℕ)⌉₊)
  let lam₀ := min 1 (H' ^ (-(L : ℝ)))
  refine ⟨N, lam₀, lt_min zero_lt_one (Real.rpow_pos_of_pos hH' _), fun t ht n hn lam hlam hl a h =>
  ?_⟩
  have hn₁₀₀ : 100 ≤ n := (le_max_left ..).trans hn
  have hLn : H' ^ L ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_left ..).trans ((le_max_right ..).trans hn)))
  have hMn : ⌈H' ^ (40 : ℕ)⌉₊ ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  have hM₂ : 2 ≤ ⌈H' ^ (40 : ℕ)⌉₊ := by
    have hb : (2 : ℝ) ≤ H' ^ (40 : ℕ) := hH'₂.trans (le_self_pow₀ (by linarith only [hH'₂]) (by
    decide))
    exact_mod_cast hb.trans (Nat.le_ceil _)
  have hl₁ : lam ≤ 1 := hl.trans (min_le_left ..)
  have hl₂ : lam ≤ H' ^ (-(L : ℝ)) := hl.trans (min_le_right ..)
  have hQ : 0 ≤ scaleR μ n t := Real.sSup_nonneg fun _ h => h.1.le
  have hW : 0 ≤ scaleW μ n t := sq_nonneg _
  let b : ℤ := a + ((n + 4) / 8 : ℕ)
  let s : ℕ := (n + 2) / 5 - (n + 4) / 8
  let d : ℤ := a + ((4 * n + 2) / 5 : ℕ)
  let k : ℕ := (7 * n + 4) / 8 - (4 * n + 2) / 5
  have hs : 0 < s := by dsimp [s]; omega
  have hk : 0 < k := by dsimp [k]; omega
  have hs₁ : n ≤ 16 * s := by dsimp [s]; omega
  have hk₁ : n ≤ 16 * k := by dsimp [k]; omega
  have hs₂ : s ≤ n := by dsimp [s]; omega
  have hk₂ : k ≤ n := by dsimp [k]; omega
  have hab : a ≤ b := by dsimp [b]; omega
  have hbm : b + (s : ℤ) ≤ a + (n / 2 : ℕ) := by dsimp [b, s]; omega
  have hmd : a + (n / 2 : ℕ) ≤ d := by dsimp [d]; omega
  have hdn : d + (k : ℤ) ≤ a + n := by dsimp [d, k]; omega
  have hleft : b + (s : ℤ) < a + ((n + 3) / 4 : ℕ) := by dsimp [b, s]; omega
  have hright : a + (3 * n / 4 : ℕ) < d := by dsimp [d]; omega
  have hout₁ : Disjoint (stripEdgeSet b (b + s)) (midHalfEdges a n) :=
    visitNet_disjoint_strips hleft
  have hout₂ : Disjoint (stripEdgeSet d (d + k)) (midHalfEdges a n) :=
    (visitNet_disjoint_strips hright).symm
  obtain ⟨hc₁, hw₁⟩ := visitNet_cost_width_bounds μ t hs hs₂ hs₁ (mul_nonneg hC.le
  (zero_le_one.trans hH₁)) hTC
  obtain ⟨hc₂, hw₂⟩ := visitNet_cost_width_bounds μ t hk hk₂ hk₁ (mul_nonneg hC.le
  (zero_le_one.trans hH₁)) hTC
  let B := C * H * scaleW μ n t
  let V := visitNetWindow t h b (b + s) B
  let W := visitNetWindow t h d (d + k) B
  have hprobs : ∀ᵐ ω ∂P, ∀ xy ∈ V ×ˢ W, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n)
      (visitNetBadPair μ t h a n lam H' C xy.1 xy.2) ω ≤ ENNReal.ofReal (H' ^ (-(1 : ℝ))) := by
    rw [ae_all_iff]
    intro xy
    by_cases hxy : xy ∈ V ×ˢ W
    swap
    · exact ae_of_all _ fun _ hh => (hxy hh).elim
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hx₁, hx₂, hx₃⟩ := visitNet_mem_window.mp hx
    obtain ⟨hy₁, hy₂, hy₃⟩ := visitNet_mem_window.mp hy
    have hxr : (xy.1.1 : ℝ) ≤ (a : ℝ) + n / 4 := by
      have hx' : 4 * (xy.1.1 - a) ≤ n := by dsimp [b, s] at hx₂; omega
      have hh : 4 * ((xy.1.1 : ℝ) - a) ≤ n := by exact_mod_cast hx'
      linarith only [hh]
    have hyl : (a : ℝ) + 3 * n / 4 ≤ xy.2.1 := by
      have hy' : 3 * (n : ℤ) ≤ 4 * (xy.2.1 - a) := by dsimp [d] at hy₁; omega
      have hh : 3 * (n : ℝ) ≤ 4 * ((xy.2.1 : ℝ) - a) := by exact_mod_cast hy'
      linarith only [hh]
    filter_upwards [visitNet_pair_bound F P hP hU μ t H' C lam n (hsep t ht H' hHs' n hLn lam hlam
    hl₂)
      a h (by omega) xy.1 xy.2 (by exact_mod_cast hab.trans hx₁) hxr hyl
      (by exact_mod_cast hy₂.trans hdn) (hx₃.trans (mul_le_mul_of_nonneg_right hH'B hW))
      (hy₃.trans (mul_le_mul_of_nonneg_right hH'B hW))] with ω hh _
    exact hh
  have hrad : scaleW μ n t / H' ≤ r * scaleW μ n t := by
    rw [div_le_iff₀ hH']
    have hrH := (div_le_iff₀ hr).mp hH'r
    nlinarith only [mul_le_mul_of_nonneg_right hrH hW]
  have hres := visitNet_residual_bound F P hP μ t h a n D lam v H C H' T r K b d s k hs hk hab hbm
    hmd hdn hHD ((add_le_add le_rfl hl₁).trans hHv) hQ hH'B (mul_nonneg hr.le hW) hrad
    hc₁ hc₂ hw₁ hw₂ hout₁ hout₂ _ hprobs
  let G := {ω | ∃ cs : Finset ℤ, cs.card ≤ 2 * (K + 1)^2 ∧
    ∀ y ∈ visitSet μ t h a n D lam ω, ∃ d ∈ cs, d ≤ y ∧ ((y - d : ℤ) : ℝ) ≤ r * scaleW μ n t}
  let B₀ := visitNetCompactBad μ t h a n D v
  let B₁ := (visitControlEvent μ t h a n 2 H C)ᶜ
  let B₂ := (visitControlEvent μ t h a n ⌈H' ^ (40 : ℕ)⌉₊ H' C)ᶜ
  let ℓ := tangentLine μ t (deriv (slopeCost μ) t)
  let M₁ := crossingCoverMassSup ℓ b s (coverHeightInterval (h + t * b - B) (T * scaleW μ s t))
    (T * scaleR μ s t)
  let M₂ := crossingCoverMassSup ℓ d k (coverHeightInterval (h + t * d - B) (T * scaleW μ k t))
    (T * scaleR μ k t)
  let B₃ := {ω | ¬ M₁ ω ≤ (K : ℝ≥0∞)}
  let B₄ := {ω | ¬ M₂ ω ≤ (K : ℝ≥0∞)}
  let E := Gᶜ ∩ B₀ᶜ ∩ B₁ᶜ ∩ B₂ᶜ ∩ B₃ᶜ ∩ B₄ᶜ
  have hp₀ : P B₀ ≤ ENNReal.ofReal ζ := (hcompact t ht n (by omega) a h v hv).trans
    (ENNReal.ofReal_le_ofReal (htail₀ v le_rfl))
  have hp₁ : P B₁ ≤ ENNReal.ofReal ζ := (hctrl t ht a h n 2 le_rfl (by omega) H hH₁).trans
    (ENNReal.ofReal_le_ofReal (by simpa only [Real.rpow_one] using htail H hJH))
  have hp₂ : P B₂ ≤ ENNReal.ofReal ζ := (hctrl t ht a h n _ hM₂ hMn H' (hHs.trans hHs')).trans
    (ENNReal.ofReal_le_ofReal (by simpa only [Real.rpow_one] using htail H' hJ'))
  have hp₃ : P B₃ ≤ ENNReal.ofReal ζ := by
    obtain ⟨hm, hmean⟩ := hmoment t ht s hs b (h + t * b - B) T hT
    apply visitNet_markov P M₁ hm hK hKb
    change (∫⁻ ω, (M₁ ω) ^ (1 : ℝ) ∂P) ≤ _ at hmean
    simpa only [ENNReal.rpow_one, mul_one] using hmean
  have hp₄ : P B₄ ≤ ENNReal.ofReal ζ := by
    obtain ⟨hm, hmean⟩ := hmoment t ht k hk d (h + t * d - B) T hT
    apply visitNet_markov P M₂ hm hK hKb
    change (∫⁻ ω, (M₂ ω) ^ (1 : ℝ) ∂P) ≤ _ at hmean
    simpa only [ENNReal.rpow_one, mul_one] using hmean
  have hE : P E ≤ ENNReal.ofReal ζ := by
    have hres' : P E ≤ 2 * ((↑((K + 1)^2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (H' ^ (-(1 : ℝ)))) := by
      simpa only [E, B₀, B₁, B₂, B₃, B₄, G, M₁, M₂, ℓ, compl_compl, compl_ofPred, not_not] using
      hres
    refine hres'.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hH'.le, Real.rpow_one]
    push_cast
    have hb := (div_le_iff₀ hζ).mp hH'ζ
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact (div_le_iff₀ hH').mpr (by linarith only [hb])
  apply visitNet_lower_bound P (measurableSet_visitSet_net ..) hδ.le
  have hsub : Gᶜ ⊆ E ∪ B₀ ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ := by
    intro ω hω
    by_contra hb
    simp only [mem_union, not_or] at hb
    exact hb.1.1.1.1.1 ⟨⟨⟨⟨⟨hω, hb.1.1.1.1.2⟩, hb.1.1.1.2⟩, hb.1.1.2⟩, hb.1.2⟩, hb.2⟩
  calc
    P Gᶜ ≤ P (E ∪ B₀ ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄) := measure_mono hsub
    _ ≤ ENNReal.ofReal ζ + ENNReal.ofReal ζ + ENNReal.ofReal ζ + ENNReal.ofReal ζ +
        ENNReal.ofReal ζ + ENNReal.ofReal ζ :=
      (measure_union_le ..).trans (add_le_add ((measure_union_le ..).trans (add_le_add
        ((measure_union_le ..).trans (add_le_add ((measure_union_le ..).trans (add_le_add
          ((measure_union_le ..).trans (add_le_add hE hp₀)) hp₁)) hp₂)) hp₃)) hp₄)
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add hζ.le hζ.le,
        ← ENNReal.ofReal_add (by positivity) hζ.le, ← ENNReal.ofReal_add (by positivity) hζ.le,
        ← ENNReal.ofReal_add (by positivity) hζ.le, ← ENNReal.ofReal_add (by positivity) hζ.le]
      congr 1
      dsimp [ζ]
      ring

/-- The one-strip net of pl:2885–2919, conditional on the published profile, cover-moment
and separation estimates. -/
theorem visitSet_net_of_useful_of_inputs
    (h_profile_compact_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_crossing_coverMass_moment_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (d : ℝ) (_hd : 1 ≤ d),
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ a : ℤ, ∀ h H : ℝ, 1 ≤ H →
      Measurable (fun ω => ⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V
        (crossingSupports (tangentLine μ t (deriv (slopeCost μ) t)) ω a s
          {y : ℤ | h ≤ y ∧ (y : ℝ) ≤ h + H * scaleW μ s t} V (H * scaleR μ s t)))) ∧
      ∫⁻ ω, (⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V
        (crossingSupports (tangentLine μ t (deriv (slopeCost μ) t)) ω a s
          {y : ℤ | h ≤ y ∧ (y : ℝ) ≤ h + H * scaleW μ s t} V (H * scaleR μ s t)))) ^ d ∂P ≤
          ENNReal.ofReal (C * (1 + H) ^ (3 * d)))
    (h_separate_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (j₁ j₂ : ℝ) (_hj₁ : 1 / 4 < j₁) (_hj : j₁ < j₂)
    (_hj₂ : j₂ < 3 / 4) (d₁ : ℝ) (_hd₁ : 0 < d₁) (C : ℝ) (_hC : 0 < C),
    ∃ L : ℕ, ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ H : ℝ, H₀ ≤ H →
    ∀ n : ℕ, H ^ L ≤ (n : ℝ) → ∀ lam : ℝ, 0 ≤ lam → lam ≤ H ^ (-(L : ℝ)) →
    ∀ (a : ℤ) (h : ℝ) (Ed : Set (Edge 1)), midHalfEdges a n ⊆ Ed →
    ∀ (f : Vertex 1 → Vertex 1 → Config 1 → ℝ) (ok : Vertex 1 → Vertex 1 → Config 1 → Prop),
    (∀ x y, Measurable (f x y)) → (∀ x y, MeasurableSet {ω | ok x y ω}) →
    (∀ x y (ω ω' : Config 1), (∀ e ∉ midHalfEdges a n, ω e = ω' e) →
      f x y ω = f x y ω' ∧ (ok x y ω ↔ ok x y ω')) →
    let adm : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop :=
      fun ω x y π => (a : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ a + n / 4 ∧ (a : ℝ) + 3 * n / 4 ≤ y.1 ∧
        y.1 ≤ a + n ∧ ok x y ω ∧ ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ Ed
    let val : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → ℝ :=
      fun ω x y π => f x y ω + reducedCost μ t (deriv (slopeCost μ) t) ω π
    (∀ᵐ ω ∂P, ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), adm ω x y π ∧
      ∀ (x' y' : Vertex 1) (π' : (latticeGraph 1).Walk x' y'), adm ω x' y' π' →
        val ω x y π ≤ val ω x' y' π') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n)
      ({ω | ∃ (x y x' y' z z' : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (π' : (latticeGraph 1).Walk x' y'),
        adm ω x y π ∧ adm ω x' y' π' ∧
        (∀ (x'' y'' : Vertex 1) (π'' : (latticeGraph 1).Walk x'' y''), adm ω x'' y'' π'' →
          val ω x y π ≤ val ω x'' y'' π'' + lam * scaleR μ n t ∧
          val ω x' y' π' ≤ val ω x'' y'' π'' + lam * scaleR μ n t) ∧
        |lineOffset t h x| ≤ H * scaleW μ n t ∧ |lineOffset t h y| ≤ H * scaleW μ n t ∧
        |lineOffset t h x'| ≤ H * scaleW μ n t ∧ |lineOffset t h y'| ≤ H * scaleW μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π' ≤ H * scaleR μ n t ∧
        z ∈ π.support ∧ z' ∈ π'.support ∧ z.1 = z'.1 ∧
        j₁ * n ≤ ((z.1 - a : ℤ) : ℝ) ∧ ((z.1 - a : ℤ) : ℝ) ≤ j₂ * n ∧
        scaleW μ n t / H < |((z.2 0 - z'.2 0 : ℤ) : ℝ)|} ∩
        visitControlEvent μ t h a n ⌈H ^ (40 : ℕ)⌉₊ H C) ω ≤
      ENNReal.ofReal (H ^ (-d₁)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (D : ℝ) (_hD : 1 ≤ D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ r : ℝ, 0 < r → ∃ n₀ : ℕ, ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (a : ℤ) (h : ℝ),
      ENNReal.ofReal (1 - δ) ≤ P {ω | ∃ cs : Finset ℤ, cs.card ≤ K₀ ∧
        ∀ y ∈ visitSet μ t h a n D lam ω, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ r * scaleW μ n t} :=
  visitSet_net_of_useful_of_inputs_core h_profile_compact_of_useful
    h_crossing_coverMass_moment_of_useful h_separate_of_useful F hU P hP μ hμ D _hD δ hδ

end FPPCurvature
