/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkStripNormalizedLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkSelectedMeshRestriction
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditionedWeakLimit

/-! # Selected-mesh conditioned interpolant limits -/

@[expose] public section

noncomputable section

namespace PathLaws.DL

open RandomWalk MeasureTheory ProbabilityTheory Filter BrownianBridgeGibbs
open scoped Topology NNReal

/-- Selected-mesh interpolants converge by `tendsto_strip_selected_mesh_cond` and
`avoidingWalkInterpolantLaw_reversed_selected_mesh_cond` (Lean’s derivation of the omitted §6
invariance-principle step for
Corwin–Hammond Lemma 2.7; applications: Lemmas 5.9 and 5.13). -/
theorem avoidingWalkInterpolantLaw_selected_mesh_conditioned_weak_limit
    (T : ℝ) (hT : 0 < T) (n : ℕ) (a c : ℝ) (ha : 0 ≤ a) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (wall : ℝ → ℝ) (hw : ContinuousOn wall (Set.Icc 0 T))
    (l r : ℕ → Fin (n + 1) → ℤ) (p : ∀ k, Fin (m k + 2) → ℤ)
    (hp : ∀ k i t, (l k i + (t.val : ℤ)) % 2 = p k t % 2)
    (hf : ∀ k i, (walkBridgeCarrier (m k + 1) (r k i - l k i)).Nonempty)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxl : ∀ i, Tendsto (fun k => Real.sqrt (T / (m k + 1)) * (l k i.rev : ℝ))
      atTop (𝓝 (x i)))
    (hyr : ∀ i, Tendsto (fun k => Real.sqrt (T / (m k + 1)) * (r k i.rev : ℝ))
      atTop (𝓝 (y i)))
    (hxb : ∀ i, wall 0 < x i) (hyb : ∀ i, wall T < y i) :
    let b := bridgeTimeChange hT
      (⟨fun t : Set.Icc (0 : ℝ) T => wall t.val, hw.domRestrict⟩ :
        C(Set.Icc (0 : ℝ) T, ℝ))
    let A := {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u ∈ stripGapSet a c, (∀ i, b u < X i u) ∧ StrictMono (fun i => X i u)}
    let P := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨T, hT⟩, (x i, y i))
    (∀ᶠ k in atTop, (PathLaws.AvoidingWalk.avoidingWalkCarrier (stripMeshSet a c (m k))
      (fun t => PathLaws.AvoidingWalk.barrierSite T (m k) t.val wall) (l k) (r k) (p k)).Nonempty) ∧
    ∃ N : ℕ, ∃ (K : ℕ → ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)))
      (Klim : ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      (∀ k, (K k : Measure _) = Measure.map (fun X (i : Fin (n + 1)) => bridgeTimeChange hT (X
        i.rev))
        (PathLaws.AvoidingWalk.avoidingWalkInterpolantLaw T hT (stripMeshSet a c (m (k + N)))
          (fun t => PathLaws.AvoidingWalk.barrierSite T (m (k + N)) t.val wall)
          (l (k + N)) (r (k + N)) (p (k + N)))) ∧
      (Klim : Measure _) = cond P A ∧ Tendsto K atTop (𝓝 Klim) := by
  intro b A P
  let bs := fun k => bridgeTimeChange hT
    (PathLaws.AvoidingWalk.barrierInterpolant T hT (m k) wall)
  let U := fun X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) =>
    fun i => bridgeTimeChange hT (X i)
  let E := fun k => {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) |
    ∀ j ∈ stripMeshSet a c (m k),
      (∀ i, PathLaws.AvoidingWalk.barrierInterpolant T hT (m k) wall
        (walkMeshTime T hT (m k + 1) (by omega) j.val (by omega)) <
        X i (walkMeshTime T hT (m k + 1) (by omega) j.val (by omega))) ∧
      StrictMono (fun i => X i (walkMeshTime T hT (m k + 1) (by omega) j.val (by omega)))}
  let D := fun k => {X : Fin (n + 1) → StripCurve |
    ∀ j ∈ stripMeshSet a c (m k),
      (∀ i, bs k (stripMeshPoint (m k) j) < X i (stripMeshPoint (m k) j)) ∧
      StrictMono (fun i => X i (stripMeshPoint (m k) j))}
  let z := fun (i : Fin (n + 1)) k => r k i.rev - l k i.rev
  let s := fun (i : Fin (n + 1)) k => Real.sqrt (T / (m k + 1)) * (l k i.rev : ℝ)
  -- Each row is uniform on its endpoint carrier, whose nonemptiness gives mass one.
  let Q := fun k => ProbabilityMeasure.pi fun i =>
    ProbabilityMeasure.map (⟨walkBridgeInterpolantLaw T hT (m k + 1) (by omega) (s i k) (z i k),
      walkBridgeInterpolantLaw_isProbabilityMeasure T hT (m k + 1) (by omega)
        (s i k) (z i k) (hf k i.rev)⟩ : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))
      (bridgeTimeChange hT)
  let B := ProbabilityMeasure.pi fun i =>
    ProbabilityMeasure.map (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) (bridgeTimeChange hT)
  -- The displacement limit is the difference of the terminal and initial limits.
  have hz : ∀ i, Tendsto (fun k => (z i k : ℝ) * Real.sqrt (T / ((m k + 1 : ℕ) : ℝ)))
      atTop (𝓝 (y i - x i)) := by
    intro i
    convert (hyr i).sub (hxl i) using 1
    funext k
    simp only [z, Int.cast_sub, Nat.cast_add, Nat.cast_one]
    ring
  -- Apply the independent-row limit with the original duration and both endpoints.
  have hQ : Tendsto Q atTop (𝓝 B) := by
    simpa only [add_sub_cancel] using
      tendsto_independent_walkBridgeInterpolantLaw_unit (n + 1) T hT (fun k => m k + 1)
        (fun _ => Nat.succ_pos _) z s x (fun i => y i - x i) (fun i k => hf k i.rev)
        (tendsto_atTop_mono (fun k => Nat.le_succ (m k)) hm) hxl hz
  -- Compact-open convergence of the sampled walls is preserved by the time map.
  have hb : Tendsto bs atTop (𝓝 b) := by
    apply (continuous_bridgeTimeChange hT).continuousAt.tendsto.comp
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hm.eventually (PathLaws.AvoidingWalk.barrierInterpolant_uniform T hT wall hw
        (ε / 2) (by positivity))))
    refine ⟨N, fun k hk => lt_of_le_of_lt
      ((ContinuousMap.dist_le (show 0 ≤ ε / 2 by positivity)).2 ?_) (by linarith)⟩
    intro t
    rw [Real.dist_eq]
    exact (hN k hk t).le
  -- The physical and normalized strict events have the same preimage, including endpoints.
  have hU : Measurable U := Measurable.of_eval fun i =>
    (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply i)
  have hE (k : ℕ) : U ⁻¹' D k = E k := by
    -- The selected unit vertex maps to the corresponding physical mesh vertex.
    have ht (j : Fin (m k + 2)) : bridgeUnitTime hT (stripMeshPoint (m k) j) =
        walkMeshTime T hT (m k + 1) (by omega) j.val (by omega) := by
      apply Subtype.ext
      change 0 + (T - 0) * (stripMeshPoint (m k) j : ℝ) = _
      rw [strip_mesh_point_eq_normalized_walkMeshTime T hT]
      field_simp; ring
    ext X
    simp only [Set.mem_preimage, D, E, Set.mem_ofPred_eq, U, bs, bridgeTimeChange,
      ContinuousMap.comp_apply, ht]
  let μ :=
 fun k => Measure.pi fun i : Fin (n + 1) => uniformOn
    (walkBridgeCarrier (m k + 1) (r k i - l k i) : Set (Fin (m k + 1) → Bool))
  let F := fun k (e : Fin (n + 1) → Fin (m k + 1) → Bool) i =>
    walkInterpolant T hT (m k + 1) (by omega) (s i k) (e i.rev)
  -- Reindex the endpoint word product and then interpolate and transport each coordinate.
  have hmap (k : ℕ) : (Q k : Measure _) = (Measure.map (F k) (μ k)).map U := by
    let rev := MeasurableEquiv.piCongrLeft
      (fun _ : Fin (n + 1) => Fin (m k + 1) → Bool) Fin.revPerm
    let G := fun (e : Fin (n + 1) → Fin (m k + 1) → Bool) i =>
      walkInterpolant T hT (m k + 1) (by omega) (s i k) (e i)
    have hr : (μ k).map rev = Measure.pi (fun i : Fin (n + 1) =>
        uniformOn (walkBridgeCarrier (m k + 1) (z i k) : Set (Fin (m k + 1) → Bool))) := by
      have h := Measure.pi_map_piCongrLeft Fin.revPerm (fun i : Fin (n + 1) =>
        uniformOn (walkBridgeCarrier (m k + 1) (z i k) : Set (Fin (m k + 1) → Bool)))
      simpa [μ, rev, z, Fin.revPerm] using h
    have hF : F k = G ∘ rev := by
      funext e i
      change _ = walkInterpolant T hT (m k + 1) (by omega) (s i k) (rev e i)
      dsimp only [rev]
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      rfl
    rw [hF, ← Measure.map_map (measurable_of_countable G) rev.measurable,
      hr, Measure.pi_map_pi (fun i => (measurable_of_countable (fun e => G (fun _ => e)
        i)).aemeasurable),
      Measure.pi_map_pi (fun _ => (continuous_bridgeTimeChange hT).measurable.aemeasurable)]
    rfl
  -- Identify the Brownian product with both its kernel and affine-window representations.
  have hB : (B : Measure _) = P := by
    change Measure.pi _ = _
    congr 1
    funext i
    simpa using map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT (x i) (y i)
  let L : ℝ≥0 := ⟨T, hT.le⟩
  have hL : 0 < L := by exact_mod_cast hT
  have hBP :
      let H : 0 + (L : ℝ) * 0 < 0 + (L : ℝ) * 1 := by
        simp only [mul_zero, mul_one, zero_add]
        exact hT
      (B : Measure _) =
        (Measure.pi fun i => (brownianBridgeLaw H (x i) (y i) standardWienerPathLaw :
          Measure C(Set.Icc (0 + (L : ℝ) * 0) (0 + (L : ℝ) * 1), ℝ))).map
          (fun (X : Fin (n + 1) → C(Set.Icc (0 + (L : ℝ) * 0) (0 + (L : ℝ) * 1), ℝ)) i =>
            (X i).comp (affineIntervalTime L 0)) := by
    exact hB.trans (rescaledMelon_affineBridgeProduct_eq_unit ⟨L, hL⟩ 0 x y).symm
  -- The affine time change takes the unit endpoints to the physical endpoints.
  have hx₁ : ∀ i, b ⟨0, by norm_num⟩ < x i := by
    intro i
    change wall (0 + (T - 0) * 0) < x i
    simpa using hxb i
  have hy₁ : ∀ i, b ⟨1, by norm_num⟩ < y i := by
    intro i
    change wall (0 + (T - 0) * 1) < y i
    simpa using hyb i
  -- The full-window carrier is contained in every selected-mesh carrier.
  have hfull := (avoidingWalkInterpolantLaw_conditioned_weak_limit T hT n m hm wall hw
    l r p hp hf x y hx hy hxl hyr hxb hyb).1
  have hlim := tendsto_strip_selected_mesh_cond n a c ha L hL 0 x y hx hy m hm b bs hb
    hx₁ hy₁ Q B hQ hBP
  obtain ⟨N, K, Klim, hK, hKlim, ht⟩ := hlim
  refine ⟨?_, N, K, Klim, ?_, ?_, ht⟩
  · filter_upwards [hfull] with k ⟨e, he⟩
    refine ⟨e, he.1, he.2.1, ?_, ?_⟩
    · intro i j t hij _
      exact he.2.2.1 i j t hij (Set.mem_univ t)
    · intro i t _
      exact he.2.2.2 i t (Set.mem_univ t)
  · intro k
    -- Transfer the selected restriction through reversal and the unit-time map.
    have he := avoidingWalkInterpolantLaw_reversed_selected_mesh_cond T hT n (m (k + N))
      (stripMeshSet a c (m (k + N))) wall (l (k + N)) (r (k + N)) (p (k + N)) (hp (k + N))
    have hR : Measurable (fun X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) =>
        fun (i : Fin (n + 1)) => X i.rev) := Measurable.of_eval fun i => measurable_pi_apply i.rev
    have hD : MeasurableSet (D (k + N)) := by
      have heq : D (k + N) = {p | 0 < stripMeshRowMinimum n a c ha (m (k + N)) (bs (k + N)) p} := by
        ext p
        exact (stripMeshRowMinimum_pos_iff n a c ha _ _ p).symm
      rw [heq]
      exact measurableSet_lt measurable_const (continuous_stripMeshRowMinimum n a c ha _
        _).measurable
    change (K k : Measure _) = Measure.map
      (U ∘ fun (X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)) i => X i.rev) _
    rw [← Measure.map_map hU hR, he]
    change (K k : Measure _) = (cond (Measure.map (F (k + N)) (μ (k + N))) (E (k + N))).map U
    rw [← hE, map_cond_preimage _ U hU _ hD, ← hmap]
    exact hK k
  · -- Identify the limiting normalized product law.
    rw [← hB]
    exact hKlim

end PathLaws.DL
