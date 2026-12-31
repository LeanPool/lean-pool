/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Sharp.Blocked
public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Explore.Phi
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Russo

/-!
# Pivotal edges for the oriented arm event

Ported from FPPVariance@95ee324: CurvatureVariance/Infra/Percolation/Differential.lean

The boundary of the blocked set supplies pivotal edges whenever the origin
reaches their tails inside the set. Counting these edges gives the finite-volume
inequality of Duminil-Copin and Tassion (arXiv:1502.03051, Lemma 2.1).
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal
open CurvatureVariance CurvatureVariance.Infra.Percolation

namespace FPPCurvature.Oriented

/-- The edges of the cone of `0` below level `n`, as a finset of lattice edges. -/
@[expose] noncomputable def coneEdgeFinset (n : ℕ) : Finset (Edge 1) :=
  (finite_coneEdges 0 n).toFinset

theorem coe_coneEdgeFinset (n : ℕ) :
    (coneEdgeFinset n : Set (Edge 1)) = {e : Edge 1 | e.val ∈ coneEdges 0 n} :=
  Set.Finite.coe_toFinset _

theorem dependsOn_orientedArm_coneEdgeFinset (n : ℕ) :
    DependsOn (· ∈ orientedArm 0 n) (coneEdgeFinset n : Set (Edge 1)) := by
  rw [coe_coneEdgeFinset]
  exact dependsOn_orientedArm 0 n

private theorem oriented_le_update_true (ω : Edge 1 → Bool) (e : Edge 1) :
    ω ≤ Function.update ω e true := by
  intro f
  by_cases hf : f = e
  · subst f
    simp
  · rw [Function.update_of_ne hf]

/-- Every oriented exit edge whose tail is reached from zero inside the blocked set is
closed and pivotal. -/
theorem mem_pivotalEvent_of_orientedBlockedSet {ω : Edge 1 → Bool} {n : ℕ}
    {S : Finset (Vertex 1)} (h0 : (0 : Vertex 1) ∈ S) (hS : orientedBlockedSet ω n = S)
    {x y : Vertex 1} (hx : x ∈ S) (hxy : IsOrientedStep x y) (hy : y ∉ S)
    (hconn : OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) 0 x) :
    ω ∈ pivotalEvent (orientedArm 0 n) ⟨s(x, y), isOrientedStep_adj hxy⟩ ∧
      ω ⟨s(x, y), isOrientedStep_adj hxy⟩ = false := by
  let e : Edge 1 := ⟨s(x, y), isOrientedStep_adj hxy⟩
  let ω₁ := Function.update ω e true
  have hxB : x ∈ orientedBlockedSet ω n := hS ▸ hx
  have hyB : y ∉ orientedBlockedSet ω n := hS ▸ hy
  obtain ⟨z, hz, q, hq, hqo⟩ := reaches_level_of_orientedBlockedSet_exit hxB hxy hyB
  have he : ω e = false := by
    by_contra h
    have ho : ω e = true := Bool.eq_true_of_not_eq_false h
    exact (mem_orientedBlockedSet.1 hxB).2 ⟨z, hz,
      (OrientedConnected.of_step hxy (Set.mem_univ _) ho).trans ⟨q, hq, hqo⟩⟩
  have hA : ω ∉ orientedArm 0 n := notMem_orientedArm_of_mem_orientedBlockedSet (hS ▸ h0)
  have hle : ω ≤ ω₁ := oriented_le_update_true ω e
  have hconn₁ : OrientedConnected ω₁ Set.univ 0 x := by
    obtain ⟨r, hr, hro⟩ := hconn
    exact ⟨r, hr, (hro.mono_edges (Set.subset_univ _)).mono_config hle⟩
  have hstep : OrientedConnected ω₁ Set.univ x y :=
    OrientedConnected.of_step hxy (Set.mem_univ _) (Function.update_self e true ω)
  have hopen : ω₁ ∈ orientedArm 0 n :=
    ⟨z, by simpa only [show level (0 : Vertex 1) = 0 from rfl, zero_add] using hz,
      hconn₁.trans (hstep.trans ⟨q, hq, hqo.mono_config hle⟩)⟩
  refine ⟨⟨hopen, ?_⟩, he⟩
  change Function.update ω e false ∉ orientedArm 0 n
  rwa [Function.update_eq_self_iff.2 he.symm]

private theorem oriented_compl_arm_eq_iUnion {n : ℕ} (hn : 1 ≤ n) :
    (orientedArm 0 n)ᶜ = ⋃ S ∈ (orientedCone 0 n).powerset.filter (0 ∈ ·),
      {ω | orientedBlockedSet ω n = S} := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter,
    Finset.mem_powerset, exists_prop]
  constructor
  · intro hω
    exact ⟨orientedBlockedSet ω n,
      ⟨orientedBlockedSet_subset ω n, (zero_mem_orientedBlockedSet_iff hn).2 hω⟩, rfl⟩
  · rintro ⟨S, ⟨-, h0⟩, hS⟩
    exact notMem_orientedArm_of_mem_orientedBlockedSet (hS ▸ h0)

private theorem measure_compl_orientedArm_eq_sum {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    percolation (latticeGraph 1) p (orientedArm 0 n)ᶜ =
      ∑ S ∈ (orientedCone 0 n).powerset.filter (0 ∈ ·),
        percolation (latticeGraph 1) p {ω | orientedBlockedSet ω n = S} := by
  rw [oriented_compl_arm_eq_iUnion hn, measure_biUnion_finset]
  · intro S _ T _ hST
    exact Set.disjoint_left.2 fun ω hS hT => hST (hS.symm.trans hT)
  · exact fun S _ => measurableSet_orientedBlockedSet_eq n S

/-- Distinct oriented boundary pairs give distinct unordered edges in the cone. -/
private theorem sum_oriented_boundary_le_sum_coneEdges {n : ℕ} {S : Finset (Vertex 1)}
    (hSB : S ⊆ orientedCone 0 n) (F : Edge 1 → ℝ≥0∞) (f : Vertex 1 → ℝ≥0∞)
    (hf : ∀ x ∈ S, ∀ y, (h : IsOrientedStep x y) → y ∉ S →
      f x ≤ F ⟨s(x, y), isOrientedStep_adj h⟩) :
    ∑ x ∈ S, ∑ _y ∈ (orientedSucc x).filter (· ∉ S), f x ≤
      ∑ e ∈ coneEdgeFinset n, F e := by
  classical
  let T := S.sigma fun x => (orientedSucc x).filter (· ∉ S)
  let F' : Sym2 (Vertex 1) → ℝ≥0∞ := fun z =>
    if h : z ∈ (latticeGraph 1).edgeSet then F ⟨z, h⟩ else 0
  let g : (Σ _ : Vertex 1, Vertex 1) → Sym2 (Vertex 1) := fun t => s(t.1, t.2)
  have hT : ∀ t ∈ T, IsOrientedStep t.1 t.2 ∧ t.1 ∈ S ∧ t.2 ∉ S := by
    intro t ht
    simp only [T, Finset.mem_sigma, Finset.mem_filter, mem_orientedSucc] at ht
    exact ⟨ht.2.1, ht.1, ht.2.2⟩
  calc ∑ x ∈ S, ∑ _y ∈ (orientedSucc x).filter (· ∉ S), f x
      = ∑ t ∈ T, f t.1 := (Finset.sum_sigma S _ (fun t => f t.1)).symm
    _ ≤ ∑ t ∈ T, F' (g t) := by
        refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨hstep, hx, hy⟩ := hT t ht
        simp only [F', g, dite_eq_left
          (show s(t.1, t.2) ∈ (latticeGraph 1).edgeSet from isOrientedStep_adj hstep)]
        exact hf t.1 hx t.2 hstep hy
    _ = ∑ z ∈ T.image g, F' z := by
        refine (Finset.sum_image fun t ht t' ht' htt => ?_).symm
        rcases Sym2.eq_iff.1 htt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sigma.ext h1 (heq_of_eq h2)
        · have hl := level_of_isOrientedStep (hT t ht).1
          have hl' := level_of_isOrientedStep (hT t' ht').1
          rw [← h1, ← h2] at hl'
          omega
    _ ≤ ∑ z ∈ (coneEdgeFinset n).map (Function.Embedding.subtype _), F' z := by
        refine Finset.sum_le_sum_of_subset fun z hz => ?_
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨hstep, hx, -⟩ := hT t ht
        refine Finset.mem_map.2 ⟨⟨s(t.1, t.2), isOrientedStep_adj hstep⟩, ?_, rfl⟩
        rw [← Finset.mem_coe, coe_coneEdgeFinset]
        exact ⟨t.1, Sym2.mem_mk_left _ _, hSB hx⟩
    _ = ∑ e ∈ coneEdgeFinset n, F e := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun e _ => dite_eq_left e.property

theorem le_mul_sum_pivotal_orientedArm {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {c : ℝ}
    (hc : ∀ S : Finset (Vertex 1), (0 : Vertex 1) ∈ S → S ⊆ orientedCone 0 n → c ≤ orientedPhi p 0
    S) :
    c * (1 - (percolation (latticeGraph 1) p (orientedArm 0 n)).toReal) ≤
      p * (1 - p) * ∑ e ∈ coneEdgeFinset n,
        (percolation (latticeGraph 1) p (pivotalEvent (orientedArm 0 n) e)).toReal := by
  classical
  set A := orientedArm 0 n
  set P := percolation (latticeGraph 1) p
  set 𝓕 := (orientedCone 0 n).powerset.filter (0 ∈ ·)
  have hAm : MeasurableSet A := measurableSet_orientedArm 0 n
  have hSB : ∀ S ∈ 𝓕, S ⊆ orientedCone 0 n := by
    intro S hS
    simp only [𝓕, Finset.mem_filter, Finset.mem_powerset] at hS
    exact hS.1
  -- the counting inequality, in `ℝ≥0∞`
  have hcount : ∑ S ∈ 𝓕, ∑ x ∈ S, ∑ _y ∈ (orientedSucc x).filter (· ∉ S),
      P {ω | orientedBlockedSet ω n = S} * P {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex
      1))) 0 x} ≤
      ENNReal.ofReal (1 - p) * ∑ e ∈ coneEdgeFinset n, P (pivotalEvent A e) := by
    calc ∑ S ∈ 𝓕, ∑ x ∈ S, ∑ _y ∈ (orientedSucc x).filter (· ∉ S),
          P {ω | orientedBlockedSet ω n = S} *
            P {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) 0 x}
        ≤ ∑ S ∈ 𝓕, ∑ e ∈ coneEdgeFinset n,
            P (pivotalEvent A e ∩ {ω | ω e = false} ∩ {ω | orientedBlockedSet ω n = S}) := by
          refine Finset.sum_le_sum fun S hS => sum_oriented_boundary_le_sum_coneEdges (hSB S hS) _ _
            ?_
          intro x hx y h hy
          have hoS : (0 : Vertex 1) ∈ S := (Finset.mem_filter.1 hS).2
          rw [← measure_inter_eq_mul_of_dependsOn (measurableSet_orientedBlockedSet_eq n S)
            (measurableSet_orientedConnected_in _ 0 x) (dependsOn_orientedBlockedSet_eq n S)
            (dependsOn_orientedConnected _ 0 x) ?_ p]
          · refine measure_mono fun ω ⟨hS', hox⟩ => ?_
            obtain ⟨hpiv, hclosed⟩ := mem_pivotalEvent_of_orientedBlockedSet hoS hS' hx h hy hox
            exact ⟨⟨hpiv, hclosed⟩, hS'⟩
          · rw [Set.disjoint_left]
            exact fun e he he' => he.2 he'
      _ = ∑ e ∈ coneEdgeFinset n, ∑ S ∈ 𝓕,
            P (pivotalEvent A e ∩ {ω | ω e = false} ∩ {ω | orientedBlockedSet ω n = S}) :=
            Finset.sum_comm
      _ ≤ ∑ e ∈ coneEdgeFinset n, P (pivotalEvent A e ∩ {ω | ω e = false}) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [← measure_biUnion_finset]
          · exact measure_mono (Set.iUnion₂_subset fun S _ => Set.inter_subset_left)
          · intro S _ T _ hST
            exact Set.disjoint_left.2 fun ω hS hT => hST (hS.2.symm.trans hT.2)
          · intro S _
            exact (((measurableSet_updateEvent hAm e true).diff
              (measurableSet_updateEvent hAm e false)).inter
              ((measurableSet_singleton false).preimage (measurable_pi_apply e))).inter
              (measurableSet_orientedBlockedSet_eq n S)
      _ = ENNReal.ofReal (1 - p) * ∑ e ∈ coneEdgeFinset n, P (pivotalEvent A e) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          exact bernoulliProduct_pivotalEvent_inter_false hAm e p
  -- to real numbers
  have hcount' : ∑ S ∈ 𝓕, (P {ω | orientedBlockedSet ω n = S}).toReal *
      (∑ x ∈ S, ∑ _y ∈ (orientedSucc x).filter (· ∉ S),
        (P {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) 0 x}).toReal) ≤
      (1 - p) * ∑ e ∈ coneEdgeFinset n, (P (pivotalEvent A e)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.2 fun e _ => measure_ne_top _ _)) hcount
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [p.property.2]),
      ENNReal.toReal_sum fun e _ => measure_ne_top _ _] at h
    refine le_of_eq_of_le ?_ h
    rw [ENNReal.toReal_sum fun S _ => ENNReal.sum_ne_top.2 fun x _ =>
      ENNReal.sum_ne_top.2 fun y _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ENNReal.toReal_sum fun x _ => ENNReal.sum_ne_top.2 fun y _ =>
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.toReal_mul]
  -- the complement of the arm event
  have hcompl : 1 - (P A).toReal = ∑ S ∈ 𝓕, (P {ω | orientedBlockedSet ω n = S}).toReal := by
    rw [← ENNReal.toReal_sum fun S _ => measure_ne_top _ _, ← measure_compl_orientedArm_eq_sum hn,
      prob_compl_eq_one_sub hAm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
  rw [hcompl, Finset.mul_sum]
  calc ∑ S ∈ 𝓕, c * (P {ω | orientedBlockedSet ω n = S}).toReal
      ≤ ∑ S ∈ 𝓕, (P {ω | orientedBlockedSet ω n = S}).toReal * orientedPhi p 0 S := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (hc S (Finset.mem_filter.1 hS).2 (hSB S hS)) ENNReal.toReal_nonneg
    _ = p * ∑ S ∈ 𝓕, (P {ω | orientedBlockedSet ω n = S}).toReal *
          (∑ x ∈ S, ∑ _y ∈ (orientedSucc x).filter (· ∉ S),
            (P {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) 0 x}).toReal) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [orientedPhi]; ring
    _ ≤ p * ((1 - p) * ∑ e ∈ coneEdgeFinset n, (P (pivotalEvent A e)).toReal) :=
        mul_le_mul_of_nonneg_left hcount' p.property.1
    _ = p * (1 - p) * ∑ e ∈ coneEdgeFinset n, (P (pivotalEvent A e)).toReal := by ring

end FPPCurvature.Oriented
