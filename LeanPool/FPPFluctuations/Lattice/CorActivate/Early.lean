/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorActivate.Defs
import LeanPool.FPPFluctuations.Lattice.CorActivate.Walk
import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Bounds
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A refill beyond a cutoff leaves distances and arrival labels below the
cutoff determined by the unchanged first-entry prefixes. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem corActivate_min_time_le_of_exterior {k N : ℤ} {B : Set (Vertex 1)}
    {ω ξ : Config 1}
    (hout : ∀ e ∈ corStripEdges k 0 N \ corInternalEdges B, ω e = ξ e)
    {t : ℝ} {u : Vertex 1} (hu : corInStrip k 0 N u)
    (hfirst : ∀ z ∈ B, corInStrip k 0 N z → (t : EReal) ≤ (corTime k 0 N ω u z : EReal))
    (v : Vertex 1) :
    min (t : EReal) (corTime k 0 N ω u v : EReal) ≤ (corTime k 0 N ξ u v : EReal) := by
  let b := min (t : EReal) (corTime k 0 N ω u v : EReal)
  change b ≤ _
  by_cases hb0 : b ≤ 0
  · exact hb0.trans (EReal.coe_ennreal_nonneg _)
  have hbt : b ≤ (t : EReal) := min_le_left _ _
  have hfin : b ≠ ⊤ := (hbt.trans_lt (EReal.coe_lt_top _)).ne
  have hbot : b ≠ ⊥ := ((EReal.bot_lt_coe 0).trans (lt_of_not_ge hb0)).ne'
  rw [← EReal.coe_toReal hfin hbot]
  apply corCoarse_le_timeIn_of_forall_walkCost
  intro γ hγ
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal hfin hbot, ← EReal.coe_nnreal_eq_coe_real]
  by_cases hvis : ∃ z ∈ γ.support, z ∈ B
  · obtain ⟨z, hz, α, β, heq, hα⟩ := corActivate_exists_first_visit B γ hvis
    have hαs := ((corActivate_walkIn_append_iff α β).mp (heq ▸ hγ :
      corWalkIn (corStripEdges k 0 N) (α.append β))).1
    have hzs := corActivate_support_of_walkIn (A := corStripEdges k 0 N)
      (B := {z | corInStrip k 0 N z}) (fun _ hz => hz.1) hαs hu α.end_mem_support
    have H := corActivate_cost_congr hout (corActivate_walkIn_avoid hαs hα)
    refine hbt.trans ((hfirst z hz hzs).trans ?_)
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    refine (corTimeIn_le_walkCost ω hαs).trans ?_
    rw [H, ← heq, walkCost_append, ENNReal.coe_add]
    exact le_self_add
  · have H := corActivate_cost_congr hout (corActivate_walkIn_avoid hγ
      (fun d hd hz => hvis ⟨d.fst, γ.dart_fst_mem_support_of_mem_darts hd, hz⟩))
    rw [← H]
    exact (show b ≤ _ from min_le_right _ _).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hγ))

theorem corActivate_cap_time_eq {k N : ℤ} {B : Set (Vertex 1)} {ω ξ : Config 1}
    (hout : ∀ e ∈ corStripEdges k 0 N \ corInternalEdges B, ω e = ξ e)
    {t : ℝ} {u : Vertex 1} (hu : corInStrip k 0 N u)
    (hfirst : ∀ z ∈ B, corInStrip k 0 N z → (t : EReal) ≤ (corTime k 0 N ω u z : EReal))
    (v : Vertex 1) :
    min (t : EReal) (corTime k 0 N ξ u v : EReal) =
      min (t : EReal) (corTime k 0 N ω u v : EReal) := by
  have hnew z hz hzs : (t : EReal) ≤ (corTime k 0 N ξ u z : EReal) :=
    (le_min le_rfl (hfirst z hz hzs)).trans
      (corActivate_min_time_le_of_exterior hout hu hfirst z)
  exact le_antisymm (le_min (min_le_left _ _)
    (corActivate_min_time_le_of_exterior (fun e he => (hout e he).symm) hu hnew v))
    (le_min (min_le_left _ _) (corActivate_min_time_le_of_exterior hout hu hfirst v))

theorem corActivate_cap_arrival_eq {k N : ℤ} {B : Set (Vertex 1)} {ω ξ : Config 1}
    (hout : ∀ e ∈ corStripEdges k 0 N \ corInternalEdges B, ω e = ξ e)
    (hN : 0 ≤ N) {I : Finset ℤ} (G : ℤ → ℝ) (c t : ℝ)
    (hfirst : ∀ z ∈ B, corInStrip k 0 N z → (t : EReal) ≤ corArrival k N (↑I) G c ω z)
    (v : Vertex 1) :
    min (t : EReal) (corArrival k N (↑I) G c ξ v) =
      min (t : EReal) (corArrival k N (↑I) G c ω v) := by
  have H (y : EReal) (a : ℝ) : min (t : EReal) ((a : EReal) + y) =
      (a : EReal) + min ((t - a : ℝ) : EReal) y := by
    rw [Monotone.map_min (f := fun z : EReal => (a : EReal) + z)
      (fun _ _ h => add_le_add_right h _), ← EReal.coe_add, add_sub_cancel]
  by_cases hi : I.Nonempty
  · have : Nonempty (↑I : Set ℤ) := by
      obtain ⟨i, hi⟩ := hi
      exact ⟨⟨i, hi⟩⟩
    change ((t : EReal) ⊓ _) = ((t : EReal) ⊓ _)
    unfold corArrival
    rw [inf_iInf, inf_iInf]
    congr 1
    funext i
    change min (t : EReal) ((_ : EReal) + _) = min (t : EReal) ((_ : EReal) + _)
    rw [H, H]
    congr 1
    apply corActivate_cap_time_eq hout (cor_contact_inStrip_left hN _)
    intro z hz hzs
    have h := (hfirst z hz hzs).trans (corArrival_le_offer k N ω G c i.prop z)
    rw [add_comm] at h
    rw [EReal.coe_sub, EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))]
    exact h
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
    simp [he, corArrival]


private theorem corActivate_eq_of_cap {α β t : EReal} (he : min t β = min t α)
    (h : α < t) : β = α := by
  rw [min_eq_right h.le] at he
  have hβ : β < t := by
    by_contra! hge
    rw [min_eq_left hge] at he
    exact h.ne he.symm
  rwa [min_eq_right hβ.le] at he

theorem corActivate_preserve_witnesses {k N : ℤ} {B : Set (Vertex 1)} {ω ξ : Config 1}
    (hout : ∀ e ∈ corStripEdges k 0 N \ corInternalEdges B, ω e = ξ e)
    (hN : 0 ≤ N) {S T : Finset ℤ} {G H : ℤ → ℝ} {c h d : ℝ} (hh : 0 < h)
    {p : Vertex 1} (hp : corInStrip k 0 N p)
    (hd : corArrivalMin k N (↑S) (↑T) G H c ω p = (d : EReal))
    (hfirst : ∀ z ∈ B, corInStrip k 0 N z →
      ((d + 2 * h : ℝ) : EReal) ≤ corArrivalMin k N (↑S) (↑T) G H c ω z) :
    corArrivalMin k N (↑S) (↑T) G H c ξ p = (d : EReal) ∧
      ∀ a y, corHasWitness k N S T G H h c ω p y a →
        corHasWitness k N S T G H h c ξ p y a := by
  let t : ℝ := d + 2 * h
  have hS y := corActivate_cap_arrival_eq hout hN G 0 t
    (fun z hz hzs => (hfirst z hz hzs).trans (min_le_left _ _)) y
  have hT y := corActivate_cap_arrival_eq hout hN H c t
    (fun z hz hzs => (hfirst z hz hzs).trans (min_le_right _ _)) y
  have hm y : min (t : EReal) (corArrivalMin k N (↑S) (↑T) G H c ξ y) =
      min (t : EReal) (corArrivalMin k N (↑S) (↑T) G H c ω y) := by
    have H (a b : EReal) : min (min (t : EReal) a) (min (t : EReal) b) =
        min (t : EReal) (min a b) := by
      exact le_antisymm (le_min ((min_le_left _ _).trans (min_le_left _ _))
        (le_min ((min_le_left _ _).trans (min_le_right _ _))
          ((min_le_right _ _).trans (min_le_right _ _))))
        (le_min (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
          (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))))
    simpa only [corArrivalMin, H] using congrArg₂ min (hS y) (hT y)
  have htfirst (z : Vertex 1) (hz : z ∈ B) (hzs : corInStrip k 0 N z) : ((2 * h : ℝ) : EReal) ≤
    (corTime k 0 N ω p z : EReal) := by
    have H := (hfirst z hz hzs).trans (corArrivalMin_le_add k N S T G H c ω p z)
    rw [hd, EReal.coe_add, add_comm (d : EReal)] at H
    exact (EReal.addLECancellable_coe d).add_le_add_iff_right.mp (by simpa only [add_comm (d :
      EReal)] using H)
  have htime := corActivate_cap_time_eq hout hp htfirst
  have hdp : corArrivalMin k N (↑S) (↑T) G H c ω p < (t : EReal) := by
    rw [hd]
    exact EReal.coe_lt_coe_iff.mpr (by dsimp only [t]; linarith only [hh])
  refine ⟨(corActivate_eq_of_cap (hm p) hdp).trans hd, ?_⟩
  intro a y hy
  have hc : (corTime k 0 N ω p y : EReal) < ((2 * h : ℝ) : EReal) :=
    hy.2.1.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith only [hh]))
  have hd' := corActivate_eq_of_cap (htime y) hc
  have hmin := (corArrivalMin_le_add k N S T G H c ω p y).trans
    (add_le_add_right hy.2.1 _)
  rw [hd, ← EReal.coe_add] at hmin
  have hcap : corArrivalMin k N (↑S) (↑T) G H c ω y < (t : EReal) :=
    hmin.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp only [t]; linarith only [hh]))
  have hstrict {a b a' b' : EReal} (ha : min (t : EReal) a' = min (t : EReal) a)
      (hb : min (t : EReal) b' = min (t : EReal) b) (hab : a < b)
      (hat : a < (t : EReal)) : a' < b' := by
    rw [corActivate_eq_of_cap ha hat]
    exact (lt_min hat hab).trans_le (hb.symm ▸ min_le_right _ _)
  refine ⟨hy.1, hd' ▸ hy.2.1, ?_⟩
  cases a
  · have h := hy.2.2
    simp only [Bool.false_eq_true, ite_false] at h ⊢
    rw [corArrivalMin, min_eq_right h.le] at hcap
    exact hstrict (hT y) (hS y) h hcap
  · have h := hy.2.2
    simp only [ite_true] at h ⊢
    rw [corArrivalMin, min_eq_left h.le] at hcap
    exact hstrict (hS y) (hT y) h hcap

end FPPLattice
