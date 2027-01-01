/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.KahnTreeA4

/-!
# Disjoint arcs do not separate the plane

* `arcsSep : KahnTree.ArcsSep`, proved without hypotheses: the union of finitely many disjoint
  arcs does not separate the plane. From Janiszewski's theorem and since one arc does not
  (`Sides.full_iUnion`, `Sides.arc_full`).
* `outerArc : AlignM.OuterArc` ([Jas26a], proof of Lemma 4.4), from `KahnTree.outerArc`.

No hypotheses.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.PlaneArcs
open MLC.Prim (Arc)

/-! ## 1. Bounded components of the complement of a compact set -/

lemma simply_univC : IsSimplyConnected (univ : Set ℂ) := by
  have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  unfold IsSimplyConnected; infer_instance

/-- A map of the plane without zeros is not `z - p` outside a bounded set. -/
lemma no_ext {g : ℂ → ℂ} (hg : Continuous g) (h0 : ∀ z, g z ≠ 0) {p : ℂ} {R : ℝ}
    (hR : 0 < R) (h : ∀ z, ‖z - p‖ = R → g z = z - p) : False :=
  by
  obtain ⟨L, h1, h2⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp simply_univC isOpen_univ hg.continuousOn
      (by rintro ⟨z, -, hz⟩; exact h0 z hz)
  exact
    TauCeti.not_hasContinuousLogOn_sub_sphere hR.le p
      (TauCeti.hasContinuousLogOn_iff.2
        ⟨L, h1.mono (subset_univ _), fun z hz =>
          (h2 (mem_univ z)).trans (h z (mem_sphere_iff_norm.1 hz))⟩)

/-- the complement of a compact set without bounded components is connected -/
lemma conn_of_unbounded {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ p ∉ K, ¬Bornology.IsBounded (connectedComponentIn Kᶜ p)) : IsPreconnected Kᶜ :=
  Sides.full_iff hK fun p hp => by_contra fun hn => h p hn (TauCeti.mem_filledHull_iff.1 hp)

/-! ## 2. Arcs -/

lemma arc_compact {x z : ℂ} {A : Set ℂ} (h : Arc x z A) : IsCompact A := by
  obtain ⟨γ, a, b, -, hc, -, -, -, rfl⟩ := h; exact isCompact_Icc.image_of_continuousOn hc

/-- **`KahnTree.ArcsSep` holds**: finitely many disjoint arcs do not separate the plane. -/
theorem arcsSep : KahnTree.ArcsSep :=
  by
  intro 𝒜 hf hA hd
  have : Finite 𝒜 := hf
  rw [sUnion_eq_iUnion]
  refine
    Sides.full_iUnion (fun A => ?_) (fun A => ?_) fun A B h =>
      hd A.property B.property fun e => h (Subtype.ext e)
  all_goals obtain ⟨x, z, h1⟩ := hA A A.property
  · exact arc_compact h1
  · obtain ⟨γ, a, b, hab, hc, hi, -, -, e⟩ := h1; rw [← e]; exact Sides.arc_full hab hc hi

/-- **`AlignM.OuterArc` holds.** -/
theorem outerArc : AlignM.OuterArc := KahnTree.outerArc arcsSep

end MLC.PlaneArcs
