/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Cover
import LeanPool.FPPFluctuations.Curvature.Profile.Flow.Extract
import LeanPool.FPPFluctuations.Curvature.Profile.Flow.PackMatrix
import LeanPool.FPPFluctuations.Curvature.Profile.Flow.StripWalk
import Mathlib.Tactic.Linarith

/-!
Integral vertex-disjoint strip crossings from a fractional packing.

The unit vertex capacities become row and column capacities of an assignment matrix.
Each of the `k` auxiliary vertices marks the end of one crossing and the start of another.
Charging the additive correction at these two links keeps the cost of each internal lattice
step nonnegative, so discarding unused permutation cycles can only decrease the cost.
-/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem flow_endpoint_cost (ℓ : Vertex 1 → ℝ)
    (hℓ : ∀ z z' : Vertex 1, ℓ (z + z') = ℓ z + ℓ z') (x y : Vertex 1) (C : ℝ) :
    ℓ x + C + -ℓ y = C - ℓ (y - x) := by
  have he : ℓ (y - x) + ℓ x = ℓ y := by rw [← hℓ, sub_add_cancel]
  linarith

private theorem flow_normalize_weights (V : Finset (Vertex 1))
    (fam : Finset (Finset (Vertex 1))) (w : Finset (Vertex 1) → ℝ) (hw : ∀ U, 0 ≤ w U)
    (hcap : ∀ v ∈ V, ∑ U ∈ fam.filter (fun U => v ∈ U), w U ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) (hkw : (k : ℝ) ≤ ∑ U ∈ fam, w U) :
    ∃ r : fam → ℝ, (∀ U, 0 ≤ r U) ∧ (∑ U, r U) = 1 ∧
      ∀ v ∈ V, (k : ℝ) * (∑ U : fam, if v ∈ U.val then r U else 0) ≤ 1 := by
  classical
  let W := ∑ U ∈ fam, w U
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hW : 0 < W := hkpos.trans_le hkw
  refine ⟨fun U => w U.val / W, fun U => div_nonneg (hw _) hW.le, ?_, ?_⟩
  · rw [← Finset.sum_div, Finset.sum_coe_sort, div_self hW.ne']
  · intro v hv
    have hload : ∑ U ∈ fam, (if v ∈ U then w U else 0) ≤ 1 := by
      rw [← Finset.sum_filter]
      exact hcap v hv
    have hdiv (U : fam) : (if v ∈ U.val then w U.val / W else 0) =
        (if v ∈ U.val then w U.val else 0) / W := by
      by_cases h : v ∈ U.val <;> simp [h]
    calc
      _ = ((k : ℝ) * ∑ U ∈ fam, if v ∈ U then w U else 0) / W := by
        simp only [hdiv, ← Finset.sum_div]
        rw [Finset.sum_coe_sort fam (fun U => if v ∈ U then w U else 0), mul_div_assoc]
      _ ≤ 1 := (div_le_one hW).mpr
        ((mul_le_mul_of_nonneg_left hload hkpos.le).trans (by simpa using hkw))

private theorem flow_project_crossings (ℓ : Vertex 1 → ℝ)
    (hℓ : ∀ z z' : Vertex 1, ℓ (z + z') = ℓ z + ℓ z') (ω : Config 1)
    (a : ℤ) (s : ℕ) (I : Set ℤ) (V : Finset (Vertex 1)) (k : ℕ) (H : ℝ)
    (u v : Fin k → V)
    (P : ∀ i, ((latticeGraph 1).induce (V : Set (Vertex 1))).Walk (u i) (v i))
    (hP : ∀ i, (P i).IsPath ∧ ((u i).val.1 = a ∧ (u i).val.2 0 ∈ I) ∧
      (v i).val.1 = a + s ∧ ∀ d ∈ (P i).darts, flowStripAdj a (a + s) d.fst d.snd)
    (hdis : Pairwise (fun i j => ∀ z ∈ (P i).support, z ∉ (P j).support))
    (hPcost : (∑ i, (ℓ (u i).val +
      ((P i).darts.map (fun d => flowStepCost ω d.fst.val d.snd.val)).sum +
      -ℓ (v i).val)) ≤ k * H) :
    ∃ (x y : Fin k → Vertex 1) (π : ∀ i, (latticeGraph 1).Walk (x i) (y i)),
      (∀ i, (π i).IsPath ∧ IsStripWalk a (a + s) (π i) ∧ (x i).1 = a ∧ (x i).2 0 ∈ I ∧
        (y i).1 = a + s ∧ (π i).support.toFinset ⊆ V) ∧
      Pairwise (fun i j => Disjoint (π i).support.toFinset (π j).support.toFinset) ∧
      ∑ i, ((walkCost ω (π i) : ℝ) - ℓ (y i - x i)) ≤ k * H := by
  classical
  let π (i : Fin k) := (P i).map (flowLatticeInclusion V)
  refine ⟨fun i => (u i).val, fun i => (v i).val, π, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hp', ⟨ha, hI⟩, hb, hR⟩ := hP i
    refine ⟨hp'.map Subtype.val_injective, (flow_map_strip_iff (P i) a (a + s)).mpr hR,
      ha, hI, hb, ?_⟩
    intro z hz
    have hm : z ∈ (π i).support := List.mem_toFinset.mp hz
    dsimp only [π] at hm
    rw [Walk.support_map] at hm
    obtain ⟨z', _, he⟩ := List.mem_map.mp hm
    change z'.val = z at he
    exact he ▸ z'.property
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    have hzi' : z ∈ (π i).support := List.mem_toFinset.mp hzi
    dsimp only [π] at hzi'
    rw [Walk.support_map] at hzi'
    obtain ⟨z', hz', hzz'⟩ := List.mem_map.mp hzi'
    change z'.val = z at hzz'
    have hzj' : z'.val ∈ (π j).support := hzz'.symm ▸ List.mem_toFinset.mp hzj
    exact hdis hij z' hz' ((flow_support_map_iff (P j) z').mp hzj')
  · refine le_trans ?_ hPcost
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [flow_step_sum_eq, flow_endpoint_cost ℓ hℓ]
    rfl

private def flowStripAllowed (a : ℤ) (s : ℕ) (I : Set ℤ)
    (V : Finset (Vertex 1)) (k : ℕ) : V ⊕ Fin k → V ⊕ Fin k → Prop :=
  flowLinkAllowed ((latticeGraph 1).induce (V : Set (Vertex 1))) (flowStripAdj a (a + s))
    (fun v => v.val.1 = a ∧ v.val.2 0 ∈ I) (fun v => v.val.1 = a + s)

private noncomputable def flowStripAssignmentCost (ℓ : Vertex 1 → ℝ) (ω : Config 1)
    (V : Finset (Vertex 1)) (k : ℕ) : V ⊕ Fin k → V ⊕ Fin k → ℝ :=
  flowLinkCost (fun x y : V => flowStepCost ω x.val y.val) (fun v => ℓ v.val)
    (fun v => -ℓ v.val)

private theorem flow_perm_induced {γ : Type*} [Fintype γ] (ℓ : Vertex 1 → ℝ)
    (hℓ : ∀ z z' : Vertex 1, ℓ (z + z') = ℓ z + ℓ z') (ω : Config 1)
    (a : ℤ) (s : ℕ) (I : Set ℤ) (V : Finset (Vertex 1)) (k : ℕ) (H : ℝ)
    (xV yV : γ → V)
    (q : ∀ U, ((latticeGraph 1).induce (V : Set (Vertex 1))).Walk (xV U) (yV U))
    (hq : ∀ U, (q U).IsPath)
    (hx : ∀ U, (xV U).val.1 = a ∧ (xV U).val.2 0 ∈ I)
    (hy : ∀ U, (yV U).val.1 = a + s)
    (hs : ∀ U, IsStripWalk a (a + s) ((q U).map (flowLatticeInclusion V)))
    (hcost : ∀ U, (walkCost ω ((q U).map (flowLatticeInclusion V)) : ℝ) -
      ℓ ((yV U).val - (xV U).val) ≤ H)
    (r : γ → ℝ) (hr : ∀ U, 0 ≤ r U) (hsum : ∑ U, r U = 1)
    (hqCap : ∀ v, (k : ℝ) * (∑ U, (if v ∈ (q U).support then r U else 0)) ≤ 1) :
    ∃ σ : Equiv.Perm (V ⊕ Fin k), (∀ v, flowStripAllowed a s I V k v (σ v)) ∧
      ∑ v, flowStripAssignmentCost ℓ ω V k v (σ v) ≤ k * H := by
  classical
  let G := (latticeGraph 1).induce (V : Set (Vertex 1))
  have hdiag (v : V ⊕ Fin k) : flowStripAssignmentCost ℓ ω V k v v = 0 := by
    cases v with
    | inl v => exact flowStepCost_self ω v.val
    | inr _ => rfl
  have hcheap (i : Fin k) (U : γ) :
      flowStripAssignmentCost ℓ ω V k (Sum.inr i) (Sum.inl (xV U)) +
        ((q U).darts.map (fun d => flowStripAssignmentCost ℓ ω V k (Sum.inl d.fst) (Sum.inl
          d.snd))).sum +
        flowStripAssignmentCost ℓ ω V k (Sum.inl (yV U)) (Sum.inr i) ≤ H := by
    change ℓ (xV U).val + (((q U).darts.map
      (fun d => flowStepCost ω d.fst.val d.snd.val)).sum) + -ℓ (yV U).val ≤ H
    rw [flow_step_sum_eq, flow_endpoint_cost ℓ hℓ]
    exact hcost U
  have hstep (U : γ) (d : G.Dart) (hd : d ∈ (q U).darts) :
      flowStripAllowed a s I V k (Sum.inl d.fst : V ⊕ Fin k) (Sum.inl d.snd) := by
    exact Or.inr ⟨d.adj, (flow_map_strip_iff (q U) a (a + s)).mp (hs U) d hd⟩
  refine flow_exists_perm_of_walk_packing G k H xV yV q hq r hr hsum
    ?_ (flowStripAllowed a s I V k) (flowStripAssignmentCost ℓ ω V k) hdiag (fun _ => Or.inl rfl)
    (fun _ U => hx U) (fun _ U => hy U) hstep hcheap
  intro v
  refine le_trans (le_of_eq (congrArg ((k : ℝ) * ·) (Finset.sum_congr rfl ?_))) (hqCap v)
  intro U _
  by_cases hu : v ∈ (q U).support <;> simp only [hu, ite_true, ite_false]

private theorem flow_crossings_of_perm (ℓ : Vertex 1 → ℝ)
    (hℓ : ∀ z z' : Vertex 1, ℓ (z + z') = ℓ z + ℓ z') (ω : Config 1)
    (a : ℤ) (s : ℕ) (I : Set ℤ) (V : Finset (Vertex 1)) (k : ℕ) (H : ℝ)
    (σ : Equiv.Perm (V ⊕ Fin k)) (hσ : ∀ v, flowStripAllowed a s I V k v (σ v))
    (hσCost : ∑ v, flowStripAssignmentCost ℓ ω V k v (σ v) ≤ k * H) :
    ∃ (x y : Fin k → Vertex 1) (π : ∀ i, (latticeGraph 1).Walk (x i) (y i)),
      (∀ i, (π i).IsPath ∧ IsStripWalk a (a + s) (π i) ∧ (x i).1 = a ∧ (x i).2 0 ∈ I ∧
        (y i).1 = a + s ∧ (π i).support.toFinset ⊆ V) ∧
      Pairwise (fun i j => Disjoint (π i).support.toFinset (π j).support.toFinset) ∧
      ∑ i, ((walkCost ω (π i) : ℝ) - ℓ (y i - x i)) ≤ k * H := by
  classical
  let G := (latticeGraph 1).induce (V : Set (Vertex 1))
  let R : V → V → Prop := flowStripAdj a (a + s)
  let start (v : V) := v.val.1 = a ∧ v.val.2 0 ∈ I
  let finish (v : V) := v.val.1 = a + s
  let cost (u v : V) := flowStepCost ω u.val v.val
  let enter (v : V) := ℓ v.val
  let leave (v : V) := -ℓ v.val
  obtain ⟨u, v, P, hP, hdis, hPcost⟩ :=
    flow_extract_walks G R start finish cost enter leave
      (fun x y => flowStepCost_nonneg ω x.val y.val) σ hσ
  exact flow_project_crossings ℓ hℓ ω a s I V k H u v P hP hdis (hPcost.trans hσCost)

/-- Integrality: a fractional packing of weight `k` of crossings of reduced cost `≤ H` yields `k`
vertex-disjoint crossings of total reduced cost `≤ k H` (k:dual, second paragraph). -/
theorem exists_disjoint_crossings_of_fractional_packing (ℓ : Vertex 1 → ℝ)
    (hℓ : ∀ z z' : Vertex 1, ℓ (z + z') = ℓ z + ℓ z') (ω : Config 1) (a : ℤ) (s : ℕ) (_hs : 1 ≤ s)
    (I : Set ℤ) (V : Finset (Vertex 1)) (H : ℝ) (fam : Finset (Finset (Vertex 1)))
    (hfam : (fam : Set (Finset (Vertex 1))) ⊆ crossingSupports ℓ ω a s I V H)
    (w : Finset (Vertex 1) → ℝ) (hw : ∀ U, 0 ≤ w U)
    (hcap : ∀ x ∈ V, ∑ U ∈ fam.filter (fun U => x ∈ U), w U ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) (hkw : (k : ℝ) ≤ ∑ U ∈ fam, w U) :
    ∃ (x y : Fin k → Vertex 1) (π : ∀ i, (latticeGraph 1).Walk (x i) (y i)),
      (∀ i, (π i).IsPath ∧ IsStripWalk a (a + s) (π i) ∧ (x i).1 = a ∧ (x i).2 0 ∈ I ∧
        (y i).1 = a + s ∧ (π i).support.toFinset ⊆ V) ∧
      Pairwise (fun i j => Disjoint (π i).support.toFinset (π j).support.toFinset) ∧
      ∑ i, ((walkCost ω (π i) : ℝ) - ℓ (y i - x i)) ≤ k * H := by
  classical
  obtain ⟨r, hr, hsum, hrCap⟩ := flow_normalize_weights V fam w hw hcap k hk hkw
  have hpaths (U : fam) : U.val ∈ crossingSupports ℓ ω a s I V H := hfam U.property
  choose x y p hp hs hx hi hy hsub hcost hsupport using hpaths
  let G := (latticeGraph 1).induce (V : Set (Vertex 1))
  have hmem (U : fam) (v : Vertex 1) (hv : v ∈ (p U).support) : v ∈ V :=
    hsub U (List.mem_toFinset.mpr hv)
  let xV (U : fam) : V := ⟨x U, hmem U _ (p U).start_mem_support⟩
  let yV (U : fam) : V := ⟨y U, hmem U _ (p U).end_mem_support⟩
  let q (U : fam) : G.Walk (xV U) (yV U) := (p U).induce _ (hmem U)
  have hmap (U : fam) : (q U).map (flowLatticeInclusion V) = p U := Walk.map_induce _ _
  have hq (U : fam) : (q U).IsPath :=
    (Walk.isPath_map_iff_of_injective Subtype.val_injective).mp (hmap U ▸ hp U)
  have hqCap (v : V) :
      (k : ℝ) * (∑ U : fam, if v ∈ (q U).support then r U else 0) ≤ 1 := by
    refine le_trans (le_of_eq (congrArg ((k : ℝ) * ·) (Finset.sum_congr rfl ?_)))
      (hrCap v.val v.property)
    intro U _
    have he := flow_support_map_iff (q U) v
    rw [hmap] at he
    have hm : v ∈ (q U).support ↔ v.val ∈ U.val :=
      he.symm.trans (by simp [hsupport U])
    simp only [hm]
  obtain ⟨σ, hσ, hσCost⟩ := flow_perm_induced ℓ hℓ ω a s I V k H xV yV q hq
    (fun U => ⟨hx U, hi U⟩) hy (fun U => hmap U ▸ hs U) (fun U => hmap U ▸ hcost U)
    r hr hsum hqCap
  exact flow_crossings_of_perm ℓ hℓ ω a s I V k H σ hσ hσCost

end FPPCurvature
