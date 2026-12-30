/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditionedPathLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeLowerWallPositivity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BridgeWeakLimitAvoidance

/-! # Conditioned walk bridge weak convergence -/

@[expose] public section

noncomputable section

namespace PathLaws.DL

open RandomWalk MeasureTheory ProbabilityTheory Filter BrownianBridgeGibbs
open scoped Topology NNReal

private theorem bridgeUnitTime_surjective {T : ℝ} (hT : 0 < T) :
    Function.Surjective (bridgeUnitTime hT) := by
  -- Divide physical time by the duration to recover its unit parameter.
  intro t
  refine ⟨⟨t.val / T, div_nonneg t.property.1 hT.le, (div_le_one hT).2 t.property.2⟩, ?_⟩
  apply Subtype.ext
  change 0 + (T - 0) * (t.val / T) = t.val
  field_simp
  ring

private theorem bridgeUnitTime_eq_affine (L : ℝ≥0) (a : ℝ)
    (h : a + (L : ℝ) * 0 < a + (L : ℝ) * 1) :
    bridgeUnitTime h = affineIntervalTime L a := by
  -- Both parametrizations evaluate to the same physical time.
  ext u
  simp only [bridgeUnitTime, affineIntervalTime, ContinuousMap.coe_mk]
  ring

/-- Feasible endpoint-filtered rows with diffusive endpoint limits give eventual
nonemptiness and weak convergence of the actual lower-wall avoiding interpolants.
Uses `avoidingWalkInterpolantLaw_reversed_cond`,
`normalized_ordered_bridge_above_wall_pos` and `tendsto_bridge_avoiding_restriction`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem avoidingWalkInterpolantLaw_conditioned_weak_limit
    (T : ℝ) (hT : 0 < T) (n : ℕ) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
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
      (∀ i u, b u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)}
    let P := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨T, hT⟩, (x i, y i))
    (∀ᶠ k in atTop, (PathLaws.AvoidingWalk.avoidingWalkCarrier Set.univ
      (fun t => PathLaws.AvoidingWalk.barrierSite T (m k) t.val wall) (l k) (r k) (p k)).Nonempty) ∧
    ∃ N : ℕ, ∃ (K : ℕ → ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)))
      (Klim : ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      (∀ k, (K k : Measure _) = Measure.map (fun X (i : Fin (n + 1)) => bridgeTimeChange hT (X
        i.rev))
        (PathLaws.AvoidingWalk.avoidingWalkInterpolantLaw T hT Set.univ
          (fun t => PathLaws.AvoidingWalk.barrierSite T (m (k + N)) t.val wall)
          (l (k + N)) (r (k + N)) (p (k + N)))) ∧
      (Klim : Measure _) = cond P A ∧ Tendsto K atTop (𝓝 Klim) := by
  intro b A P
  let bs := fun k => bridgeTimeChange hT
    (PathLaws.AvoidingWalk.barrierInterpolant T hT (m k) wall)
  let U := fun X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) =>
    fun i => bridgeTimeChange hT (X i)
  let E := fun k => {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) |
    (∀ i u, PathLaws.AvoidingWalk.barrierInterpolant T hT (m k) wall u < X i u) ∧
      ∀ u, StrictMono (fun i => X i u)}
  let D := fun w : C(Set.Icc (0 : ℝ) 1, ℝ) =>
    {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, w u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)}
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
  have hE (k : ℕ) : U ⁻¹' D (bs k) = E k := by
    ext X
    constructor
    · intro h
      change (∀ i u, bs k u < U X i u) ∧ ∀ u, StrictMono (fun i => U X i u) at h
      refine ⟨fun i t => ?_, fun t => ?_⟩
      · obtain ⟨u, rfl⟩ := bridgeUnitTime_surjective hT t
        exact h.1 i u
      · obtain ⟨u, rfl⟩ := bridgeUnitTime_surjective hT t
        exact h.2 u
    · intro h
      exact ⟨fun i u => h.1 i (bridgeUnitTime hT u), fun u => h.2 (bridgeUnitTime hT u)⟩
  let μ := fun k => Measure.pi fun i : Fin (n + 1) => uniformOn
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
  have hphysical {a c : ℝ} (hac : a < c) :
      (Measure.pi fun i => (brownianBridgeLaw hac (x i) (y i) standardWienerPathLaw :
        Measure C(Set.Icc a c, ℝ))).map
        (fun X i => bridgeTimeChange hac (X i)) =
      Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
        (⟨c - a, sub_pos.mpr hac⟩, (x i, y i)) := by
    rw [Measure.pi_map_pi (fun _ => (continuous_bridgeTimeChange hac).measurable.aemeasurable)]
    congr 1
    funext i
    exact map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hac (x i) (y i)
  have hBP :
      let H : 0 + (L : ℝ) * 0 < 0 + (L : ℝ) * 1 := by
        simp only [mul_zero, mul_one, zero_add]
        exact hT
      (B : Measure _) =
        (Measure.pi fun i => (brownianBridgeLaw H (x i) (y i) standardWienerPathLaw :
          Measure C(Set.Icc (0 + (L : ℝ) * 0) (0 + (L : ℝ) * 1), ℝ))).map
          (fun (X : Fin (n + 1) → C(Set.Icc (0 + (L : ℝ) * 0) (0 + (L : ℝ) * 1), ℝ)) i =>
            (X i).comp (affineIntervalTime L 0)) := by
    intro H
    rw [← bridgeUnitTime_eq_affine L 0 H]
    change (B : Measure _) = Measure.map (fun X i => bridgeTimeChange H (X i))
      (Measure.pi fun i => (brownianBridgeLaw H (x i) (y i) standardWienerPathLaw : Measure _))
    rw [hphysical H, hB]
    simp only [mul_zero, zero_add, mul_one, sub_zero]
    rfl
  -- The affine time change takes the unit endpoints to the physical endpoints.
  have hx₁ : ∀ i, b ⟨0, by norm_num⟩ < x i := by
    intro i
    change wall (0 + (T - 0) * 0) < x i
    simpa using hxb i
  have hy₁ : ∀ i, b ⟨1, by norm_num⟩ < y i := by
    intro i
    change wall (0 + (T - 0) * 1) < y i
    simpa using hyb i
  -- Positive limiting acceptance and the boundary-null restriction theorem
  -- give eventual discrete acceptance and convergence after dropping a finite prefix.
  have hpos : 0 < (B : Measure _) (D b) := by
    rw [hB]
    exact normalized_ordered_bridge_above_wall_pos (Nat.succ_pos n) L hT x y hx hy b
      (hx₁ _) (hy₁ _)
  -- The provider's bounded-continuous-test theorem controls acceptance via the
  -- constant test one, and its final clause gives weak convergence of the normalized tails.
  have hlim := (tendsto_bridge_avoiding_restriction L hL 0 x y hx hy b bs hb hx₁ hy₁
    Q B hQ hBP 1).2.2.2 hpos
  have heventually_positive := hlim.2.2.1
  have hnormalized_tail := hlim.2.2.2
  refine ⟨?_, ?_⟩
  · -- Transfer positivity to the physical-time event to obtain an avoiding word.
    filter_upwards [heventually_positive] with k hk
    apply avoidingWalkCarrier_nonempty_of_path_acceptance T hT n (m k) wall (l k) (r k) (p k) (hp k)
    have h := hk.1
    change 0 < (Q k : Measure _) (D (bs k)) at h
    rwa [hmap, Measure.map_apply hU (measurableSet_normalizedBridge_avoiding _), hE] at h
  · obtain ⟨N, K, Klim, hK, hKlim, ht⟩ := hnormalized_tail.2
    refine ⟨N, K, Klim, fun k => ?_, ?_, ht⟩
    · -- The finite normalization is the mass of the same event in either clock.
      have he := avoidingWalkInterpolantLaw_reversed_cond T hT n (m (k + N)) wall
        (l (k + N)) (r (k + N)) (p (k + N)) (hp (k + N))
      have hR : Measurable (fun X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ) =>
          fun (i : Fin (n + 1)) => X i.rev) := Measurable.of_eval fun i => measurable_pi_apply i.rev
      change (K k : Measure _) = Measure.map
        (U ∘ fun (X : Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)) i => X i.rev) _
      rw [← Measure.map_map hU hR, he]
      change (K k : Measure _) = (cond (Measure.map (F (k + N)) (μ (k + N))) (E (k + N))).map U
      rw [← hE, map_cond_preimage _ U hU _ (measurableSet_normalizedBridge_avoiding _), ← hmap]
      exact hK k
    · -- The limiting normalization divides the Brownian restriction by its acceptance mass.
      rw [← hB]
      exact hKlim

open PathLaws.AvoidingWalk in
/-- The rounded walks of Corwin–Hammond §6, Lemmas 2.6–2.7, eventually have
nonempty full-mesh avoidance carriers and converge after row reversal and
unit-time transport. Uses `eventually_endpoint_cone`, `endpoint_displacement_parity`,
`tendsto_endpointSite` and `avoidingWalkInterpolantLaw_conditioned_weak_limit`. -/
theorem rounded_avoidingWalkInterpolantLaw_conditioned_weak_limit
    (T : ℝ) (hT : 0 < T) (n : ℕ)
    (wall : ℝ → ℝ) (hw : ContinuousOn wall (Set.Icc 0 T))
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxb : ∀ i, wall 0 < x i) (hyb : ∀ i, wall T < y i) :
    let l := fun m (i : Fin (n + 1)) => endpointSite T m 0 (x i.rev)
    let r := fun m (i : Fin (n + 1)) => endpointSite T m (m + 1) (y i.rev)
    let p := fun (m : ℕ) (t : Fin (m + 2)) => (t.val : ℤ)
    let b := bridgeTimeChange hT
      (⟨fun t : Set.Icc (0 : ℝ) T => wall t.val, hw.domRestrict⟩ :
        C(Set.Icc (0 : ℝ) T, ℝ))
    let A := {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, b u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)}
    let P := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨T, hT⟩, (x i, y i))
    (∀ᶠ m in atTop, (avoidingWalkCarrier Set.univ
      (fun t => barrierSite T m t.val wall) (l m) (r m) (p m)).Nonempty) ∧
    ∃ N : ℕ, ∃ (K : ℕ → ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)))
      (Klim : ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      (∀ k, (K k : Measure _) = Measure.map
        (fun X (i : Fin (n + 1)) => bridgeTimeChange hT (X i.rev))
        (avoidingWalkInterpolantLaw T hT Set.univ
          (fun t => barrierSite T (k + N) t.val wall)
          (l (k + N)) (r (k + N)) (p (k + N)))) ∧
      (Klim : Measure _) = cond P A ∧ Tendsto K atTop (𝓝 Klim) := by
  intro l r p b A P
  -- The rounded displacements enter the walk cone simultaneously in every row.
  have hc : ∀ᶠ m in atTop, ∀ i, |r m i - l m i| ≤ (m + 1 : ℤ) :=
    eventually_all.2 fun i => eventually_endpoint_cone T hT (x i.rev) (y i.rev)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hc
  let m := fun k : ℕ => k + M
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat M
  have hf (k : ℕ) (i : Fin (n + 1)) :
      (walkBridgeCarrier (m k + 1) (r (m k) i - l (m k) i)).Nonempty := by
    -- The terminal parity and the reach bound give positive endpoint mass.
    have he := endpoint_displacement_parity T (m k) (x i.rev) (y i.rev)
    have he' : Even (((m k + 1 : ℕ) : ℤ) + (r (m k) i - l (m k) i)) := by
      obtain ⟨j, hj⟩ := he
      refine ⟨j + (m k + 1 : ℤ), ?_⟩
      dsimp only [l, r]
      push_cast
      omega
    have hz := walkProbability_pos (by
      simpa only [Nat.cast_add, Nat.cast_one] using hM (m k) (Nat.le_add_left _ _) i) he'
    rw [walkProbability] at hz
    apply Finset.card_pos.mp
    change 0 < (Finset.univ.filter
      (fun e : Fin (m k + 1) → Bool => walkPosition e (m k + 1) = r (m k) i - l (m k) i)).card
    by_contra hn
    rw [Nat.eq_zero_of_not_pos hn] at hz
    simp at hz
  -- Initial sites are even. Adding the mesh index gives exactly the parity tag.
  have hp (k : ℕ) (i : Fin (n + 1)) (t : Fin (m k + 2)) :
      (l (m k) i + (t.val : ℤ)) % 2 = p (m k) t % 2 :=
    endpointSite_initial_mesh_parity T (m k) (n + 1) (fun i => x i.rev) i t
  -- Both rounded endpoints converge in the original spatial scale.
  have hl (i : Fin (n + 1)) :
      Tendsto (fun k => Real.sqrt (T / (m k + 1)) * (l (m k) i.rev : ℝ)) atTop (𝓝 (x i)) := by
    convert (tendsto_endpointSite T hT (fun _ => 0) (x i)).comp hm using 1
    funext k
    simp only [l, Fin.rev_rev, Function.comp_apply, mul_comm]
  have hr (i : Fin (n + 1)) :
      Tendsto (fun k => Real.sqrt (T / (m k + 1)) * (r (m k) i.rev : ℝ)) atTop (𝓝 (y i)) := by
    convert (tendsto_endpointSite T hT (fun j => j + 1) (y i)).comp hm using 1
    funext k
    simp only [r, Fin.rev_rev, Function.comp_apply, mul_comm]
  obtain ⟨hne, N, K, Klim, hK, hlim, ht⟩ :=
    avoidingWalkInterpolantLaw_conditioned_weak_limit T hT n m hm wall hw
      (fun k => l (m k)) (fun k => r (m k)) (fun k => p (m k)) hp hf x y hx hy hl hr hxb hyb
  -- Put the discarded finite prefixes back into the original mesh indexing.
  refine ⟨?_, N + M, K, Klim, fun k => ?_, hlim, ht⟩
  · obtain ⟨J, hJ⟩ := eventually_atTop.mp hne
    apply eventually_atTop.mpr
    refine ⟨J + M, fun k hk => ?_⟩
    have he : m (k - M) = k := by dsimp [m]; omega
    have hs : J ≤ k - M := by omega
    let C := fun j : ℕ => (avoidingWalkCarrier Set.univ
      (fun t => barrierSite T j t.val wall) (l j) (r j) (p j)).Nonempty
    change C k
    rw [← he]
    exact hJ (k - M) hs
  · let law := fun j : ℕ => Measure.map
      (fun X (i : Fin (n + 1)) => bridgeTimeChange hT (X i.rev))
      (avoidingWalkInterpolantLaw T hT Set.univ
        (fun t => barrierSite T j t.val wall) (l j) (r j) (p j))
    change (K k : Measure _) = law (k + (N + M))
    rw [← Nat.add_assoc]
    exact hK k

end PathLaws.DL

end
