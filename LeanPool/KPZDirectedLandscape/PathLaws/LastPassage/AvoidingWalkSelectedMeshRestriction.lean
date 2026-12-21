/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditionedPathLaw

/-! # Selected mesh restrictions of avoiding walks -/

@[expose] public section

noncomputable section

namespace PathLaws.DL

open RandomWalk MeasureTheory ProbabilityTheory

/-- At the selected physical mesh vertices, the avoidance carrier is the
endpoint carrier intersected with the reversed interpolant event. This is the
selected-mesh form of `avoidingWalkCarrier_eq_endpoint_inter_path_preimage`
(Corwin–Hammond Lemma 2.7 and §6). -/
theorem avoidingWalkCarrier_eq_endpoint_inter_selected_mesh_preimage
    (T : ℝ) (hT : 0 < T) (n m : ℕ) (S : Set (Fin (m + 2))) (wall : ℝ → ℝ)
    (l r : Fin (n + 1) → ℤ) (p : Fin (m + 2) → ℤ)
    (hp : ∀ i t, (l i + (t.val : ℤ)) % 2 = p t % 2) :
    PathLaws.AvoidingWalk.avoidingWalkCarrier S
        (fun t => PathLaws.AvoidingWalk.barrierSite T m t.val wall) l r p =
      {e : Fin (n + 1) → Fin (m + 1) → Bool |
        (∀ i, e i ∈ walkBridgeCarrier (m + 1) (r i - l i)) ∧
        (∀ (t : Fin (m + 2)), t ∈ S →
          (∀ i : Fin (n + 1), PathLaws.AvoidingWalk.barrierInterpolant T hT m wall
            (walkMeshTime T hT (m + 1) (by omega) t.val (by omega)) <
            walkInterpolant T hT (m + 1) (by omega)
              (Real.sqrt (T / (m + 1)) * (l i.rev : ℝ)) (e i.rev)
              (walkMeshTime T hT (m + 1) (by omega) t.val (by omega))) ∧
          StrictMono (fun i : Fin (n + 1) =>
            walkInterpolant T hT (m + 1) (by omega)
              (Real.sqrt (T / (m + 1)) * (l i.rev : ℝ)) (e i.rev)
              (walkMeshTime T hT (m + 1) (by omega) t.val (by omega))))} := by
  ext e
  -- Prefix parity is determined by the starting site and mesh index.
  have hpar (i : Fin (n + 1)) (t : Fin (m + 2)) :
      (l i + walkPosition (e i) t.val) % 2 = p t % 2 := by
    have h := walkPosition_mod_two (m + 1) (e i) t.val (by omega)
    have h' := hp i t
    omega
  simp only [PathLaws.AvoidingWalk.avoidingWalkCarrier, Set.mem_ofPred_eq]
  constructor
  -- Convert the selected integer wall and adjacent-row tests to path values.
  · rintro ⟨hend, _, hrow, hwall⟩
    refine ⟨hend, ?_⟩
    intro t ht
    constructor
    · intro i
      exact (barrierInterpolant_mesh_integer_order_iff T hT m wall (l i.rev)
        (e i.rev) t.val (by omega)).mpr (hwall i.rev t ht)
    · apply (adjacent_order_iff_reversed_strictMono n (fun i =>
        walkInterpolant T hT (m + 1) (by omega)
          (Real.sqrt (T / (m + 1)) * (l i : ℝ)) (e i)
          (walkMeshTime T hT (m + 1) (by omega) t.val (by omega)))).mp
      intro i
      exact (walkInterpolant_mesh_integer_order_iff T hT m (l i.succ) (l i.castSucc)
        (e i.succ) (e i.castSucc) t.val (by omega)).mpr
          (hrow i.castSucc i.succ t rfl ht)
  -- Recover the integer tests from the reversed path event at each selected vertex.
  · rintro ⟨hend, hmesh⟩
    refine ⟨hend, hpar, ?_, ?_⟩
    · intro i j t hij ht
      let q : Fin n := ⟨i.val, by omega⟩
      have hqi : q.castSucc = i := Fin.ext rfl
      have hqj : q.succ = j := Fin.ext (by simp [q]; omega)
      rw [← hqi, ← hqj]
      apply (walkInterpolant_mesh_integer_order_iff T hT m (l q.succ) (l q.castSucc)
        (e q.succ) (e q.castSucc) t.val (by omega)).mp
      exact (adjacent_order_iff_reversed_strictMono n (fun i =>
        walkInterpolant T hT (m + 1) (by omega)
          (Real.sqrt (T / (m + 1)) * (l i : ℝ)) (e i)
          (walkMeshTime T hT (m + 1) (by omega) t.val (by omega)))).mpr
            (hmesh t ht).2 q
    · intro i t ht
      have h := (hmesh t ht).1 i.rev
      simp only [Fin.rev_rev] at h
      exact (barrierInterpolant_mesh_integer_order_iff T hT m wall (l i) (e i)
        t.val (by omega)).mp h

/-- The reversed selected-mesh avoiding law is the normalized restriction of
independent endpoint-filtered interpolants, by
`avoidingWalkCarrier_eq_endpoint_inter_selected_mesh_preimage` and
`map_cond_preimage` (Corwin–Hammond Lemma 2.7 and §6). -/
theorem avoidingWalkInterpolantLaw_reversed_selected_mesh_cond
    (T : ℝ) (hT : 0 < T) (n m : ℕ) (S : Set (Fin (m + 2))) (wall : ℝ → ℝ)
    (l r : Fin (n + 1) → ℤ) (p : Fin (m + 2) → ℤ)
    (hp : ∀ i t, (l i + (t.val : ℤ)) % 2 = p t % 2) :
    let μ := Measure.pi fun i : Fin (n + 1) => uniformOn
      (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool))
    let F := fun (e : Fin (n + 1) → Fin (m + 1) → Bool) (i : Fin (n + 1)) =>
      walkInterpolant T hT (m + 1) (by omega)
        (Real.sqrt (T / (m + 1)) * (l i.rev : ℝ)) (e i.rev)
    let A := {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) |
      ∀ (t : Fin (m + 2)), t ∈ S →
        (∀ i, PathLaws.AvoidingWalk.barrierInterpolant T hT m wall
          (walkMeshTime T hT (m + 1) (by omega) t.val (by omega)) <
          X i (walkMeshTime T hT (m + 1) (by omega) t.val (by omega))) ∧
        StrictMono (fun i => X i (walkMeshTime T hT (m + 1) (by omega) t.val (by omega)))}
    Measure.map (fun X i => X i.rev)
      (PathLaws.AvoidingWalk.avoidingWalkInterpolantLaw T hT S
        (fun t => PathLaws.AvoidingWalk.barrierSite T m t.val wall) l r p) =
      cond (Measure.map F μ) A := by
  dsimp only
  let B : Set (Fin (n + 1) → Fin (m + 1) → Bool) :=
    {e | ∀ i, e i ∈ walkBridgeCarrier (m + 1) (r i - l i)}
  let E := PathLaws.AvoidingWalk.avoidingWalkCarrier S
    (fun t => PathLaws.AvoidingWalk.barrierSite T m t.val wall) l r p
  let F := fun (e : Fin (n + 1) → Fin (m + 1) → Bool) (i : Fin (n + 1)) =>
    walkInterpolant T hT (m + 1) (by omega)
      (Real.sqrt (T / (m + 1)) * (l i.rev : ℝ)) (e i.rev)
  let A := {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) |
    ∀ (t : Fin (m + 2)), t ∈ S →
      (∀ i, PathLaws.AvoidingWalk.barrierInterpolant T hT m wall
        (walkMeshTime T hT (m + 1) (by omega) t.val (by omega)) <
        X i (walkMeshTime T hT (m + 1) (by omega) t.val (by omega))) ∧
      StrictMono (fun i => X i (walkMeshTime T hT (m + 1) (by omega) t.val (by omega)))}
  -- Finite intersections of strict evaluation inequalities are measurable.
  have hA : MeasurableSet A := by
    have heval (t : Fin (m + 2)) (i : Fin (n + 1)) :
        Measurable (fun X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) =>
          X i (walkMeshTime T hT (m + 1) (by omega) t.val (by omega))) := by
      exact ((continuous_eval_const _).comp (continuous_apply i)).measurable
    change MeasurableSet {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) | ∀ t : Fin (m + 2), t ∈ S →
      (∀ i, PathLaws.AvoidingWalk.barrierInterpolant T hT m wall
        (walkMeshTime T hT (m + 1) (by omega) t.val (by omega)) <
        X i (walkMeshTime T hT (m + 1) (by omega) t.val (by omega))) ∧
      StrictMono (fun i => X i (walkMeshTime T hT (m + 1) (by omega) t.val (by omega)))}
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro t
    by_cases ht : t ∈ S
    · simp only [ht, Set.ofPred_and, Set.ofPred_forall, StrictMono]
      apply MeasurableSet.iInter
      intro _
      apply MeasurableSet.inter
      · exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (heval t i)
      · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          MeasurableSet.iInter fun _ => measurableSet_lt (heval t i) (heval t j)
    · simp [ht]
  have hF : Measurable F := measurable_of_countable _
  have hE : E = B ∩ F ⁻¹' A :=
    avoidingWalkCarrier_eq_endpoint_inter_selected_mesh_preimage T hT n m S wall l r p hp
  -- The product is supported on the endpoint carrier, including zero-mass cases.
  have hcond : cond (Measure.pi fun i : Fin (n + 1) => uniformOn
      (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool))) E =
      cond (Measure.pi fun i : Fin (n + 1) => uniformOn
      (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool))) (F ⁻¹' A) := by
    rw [← uniformOn_pi]
    have hB : (Set.univ.pi fun i : Fin (n + 1) => (walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin
      (m + 1) → Bool))) = B := by
      ext e; simp [B, Set.mem_pi]
    rw [hB, uniformOn]
    change cond (cond Measure.count B) E = cond (cond Measure.count B) (F ⁻¹' A)
    rw [cond_cond_eq_cond_inter' (Set.toFinite B).measurableSet (Set.toFinite E).measurableSet
      (by exact ((Measure.count_apply_lt_top' (Set.toFinite B).measurableSet).mpr (Set.toFinite
        B)).ne),
      cond_cond_eq_cond_inter' (Set.toFinite B).measurableSet (hA.preimage hF)
      (by exact ((Measure.count_apply_lt_top' (Set.toFinite B).measurableSet).mpr (Set.toFinite
        B)).ne)]
    rw [hE, ← Set.inter_assoc, Set.inter_self]
  -- Transport the conditional word law through interpolation and reversal.
  rw [PathLaws.AvoidingWalk.avoidingWalkInterpolantLaw,
    Measure.map_map (Measurable.of_eval fun i => measurable_pi_apply i.rev) (measurable_of_countable
      _)]
  change Measure.map F (cond _ E) = _
  rw [hcond, map_cond_preimage _ F hF A hA]

end PathLaws.DL

end
