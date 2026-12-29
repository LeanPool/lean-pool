/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeStripGaps
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkSelectedMeshRestriction

/-! # Mesh approximation on endpoint strips -/

@[expose] public section

open Filter

namespace PathLaws.DL

/-- On either endpoint strip, a point is approached by vertices in the same
strip. The left vertices use floors and the right vertices use reflected floors
(ceilings). This is the normalized mesh in Corwin–Hammond, Lemma 2.7. -/
theorem strip_mesh_point_approximation (a b u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hu : u ≤ a ∨ b ≤ u) :
    ∃ j : ℕ → ℕ, (∀ m, j m ≤ m + 1 ∧
      (((j m : ℝ) / (m + 1 : ℝ)) ≤ a ∨ b ≤ ((j m : ℝ) / (m + 1 : ℝ)))) ∧
      Tendsto (fun m => (j m : ℝ) / (m + 1 : ℝ)) atTop (nhds u) := by
  have hn : Tendsto (fun m : ℕ => (m + 1 : ℝ)) atTop atTop := by
    exact tendsto_atTop_mono (fun m => by exact le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  have floor_bound (x : ℝ) (hx : x ≤ 1) (m : ℕ) :
      ⌊x * (m + 1 : ℝ)⌋₊ ≤ m + 1 := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith
  rcases hu with hleft | hright
  · -- Round down so that every approximant remains in the left strip.
    refine ⟨fun m => ⌊u * (m + 1 : ℝ)⌋₊, ?_, ?_⟩
    · intro m
      refine ⟨floor_bound u hu1 m, Or.inl ?_⟩
      have hd : (0 : ℝ) < m + 1 := by positivity
      have hf := Nat.floor_le (mul_nonneg hu0 (le_of_lt hd))
      apply le_trans _ hleft
      exact (div_le_iff₀ hd).2 (by simpa only [mul_comm] using hf)
    · exact (tendsto_nat_floor_mul_div_atTop hu0).comp hn
  · -- Reflecting the floor rounds upward and stays in the right strip.
    have hb (m : ℕ) := floor_bound (1 - u) (by linarith) m
    have he (m : ℕ) :
        (((m + 1) - ⌊(1 - u) * (m + 1 : ℝ)⌋₊ : ℕ) : ℝ) / (m + 1 : ℝ) =
        1 - (⌊(1 - u) * (m + 1 : ℝ)⌋₊ : ℝ) / (m + 1 : ℝ) := by
      rw [Nat.cast_sub (hb m)]
      push_cast
      have hd : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    refine ⟨fun m => (m + 1) - ⌊(1 - u) * (m + 1 : ℝ)⌋₊, ?_, ?_⟩
    · intro m
      refine ⟨Nat.sub_le _ _, Or.inr ?_⟩
      rw [he]
      have hd : (0 : ℝ) < m + 1 := by positivity
      have hf := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hu1) (le_of_lt hd))
      have hdiv : (⌊(1 - u) * (m + 1 : ℝ)⌋₊ : ℝ) / (m + 1 : ℝ) ≤ 1 - u :=
        (div_le_iff₀ hd).2 (by simpa only [mul_comm] using hf)
      linarith
    · have hf := (tendsto_nat_floor_mul_div_atTop (sub_nonneg.mpr hu1)).comp hn
      have ht : Tendsto (fun m : ℕ => 1 - (⌊(1 - u) * (m + 1 : ℝ)⌋₊ : ℝ) /
          (m + 1 : ℝ)) atTop (nhds u) := by
        simpa only [sub_sub_cancel, Function.comp_apply, Nat.cast_add, Nat.cast_one] using
          ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hf)
      exact ht.congr' (Filter.Eventually.of_forall fun m => (he m).symm)

/-- The normalized vertex at index `j` for `m + 1` mesh intervals. -/
noncomputable def stripMeshPoint (m : ℕ) (j : Fin (m + 2)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(j.val : ℝ) / (m + 1 : ℝ), by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      exact_mod_cast (show j.val ≤ m + 1 by omega)⟩

/-- The selected normalized mesh sign test agrees eventually with strict
positivity on the closed strips, under the positive-or-negative gap dichotomy
of `ae_normalizedBridge_strip_gaps_dichotomy` (Corwin–Hammond Lemma 2.7). -/
theorem strip_mesh_sign_eventually (a b : ℝ) (ha : 0 ≤ a)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (gs : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
    (hg : Tendsto gs atTop (nhds g))
    (hgap : (∀ u : Set.Icc (0 : ℝ) 1, ((u : ℝ) ≤ a ∨ b ≤ (u : ℝ)) → 0 < g u) ∨
      ∃ u : Set.Icc (0 : ℝ) 1, ((u : ℝ) ≤ a ∨ b ≤ (u : ℝ)) ∧ g u < 0) :
    ∀ᶠ m in atTop,
      (∀ j : Fin (m + 2), ((stripMeshPoint m j : ℝ) ≤ a ∨
        b ≤ (stripMeshPoint m j : ℝ)) → 0 < gs m (stripMeshPoint m j)) ↔
      (∀ u : Set.Icc (0 : ℝ) 1, ((u : ℝ) ≤ a ∨ b ≤ (u : ℝ)) → 0 < g u) := by
  classical
  let K : Set (Set.Icc (0 : ℝ) 1) := {u | (u : ℝ) ≤ a ∨ b ≤ (u : ℝ)}
  have hK : IsCompact K := by
    apply IsClosed.isCompact
    exact (isClosed_le continuous_subtypeVal continuous_const).union
      (isClosed_le continuous_const continuous_subtypeVal)
  rcases hgap with hpos | ⟨u, hu, hneg⟩
  · -- Compactness gives a uniform margin on the strips.
    obtain ⟨v, hv, hmin⟩ := hK.exists_isMinOn
      ⟨⟨0, by norm_num⟩, Or.inl ha⟩ g.continuous.continuousOn
    have hvpos : 0 < g v := hpos v hv
    have he : ∀ᶠ m in atTop, dist (gs m) g < g v :=
      hg.eventually (Metric.ball_mem_nhds g hvpos)
    filter_upwards [he] with m hm
    constructor
    · intro _; exact hpos
    · intro _ j hj
      have hd := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (stripMeshPoint m j) :
        dist (gs m (stripMeshPoint m j)) (g (stripMeshPoint m j)) ≤ dist (gs m) g) hm
      rw [Real.dist_eq] at hd
      have hb := abs_lt.mp hd
      have hl : g v ≤ g (stripMeshPoint m j) := hmin hj
      linarith
  · -- A selected vertex converges to the negative witness.
    obtain ⟨j, hj, hjlim⟩ := strip_mesh_point_approximation a b u u.property.1 u.property.2 hu
    let q (m : ℕ) : Fin (m + 2) := ⟨j m, by have := (hj m).1; omega⟩
    have hq : Tendsto (fun m => stripMeshPoint m (q m)) atTop (nhds u) := by
      apply tendsto_subtype_rng.mpr
      exact hjlim
    have hval : Tendsto (fun m => g (stripMeshPoint m (q m))) atTop (nhds (g u)) :=
      g.continuous.tendsto u |>.comp hq
    have hneg' : ∀ᶠ m in atTop, g (stripMeshPoint m (q m)) < g u / 2 :=
      hval.eventually (Iio_mem_nhds (by linarith))
    have he : ∀ᶠ m in atTop, dist (gs m) g < -g u / 2 :=
      hg.eventually (Metric.ball_mem_nhds g (by linarith))
    filter_upwards [hneg', he] with m hm hd
    have hn : gs m (stripMeshPoint m (q m)) < 0 := by
      have hd' := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (stripMeshPoint m (q m)) :
        dist (gs m (stripMeshPoint m (q m))) (g (stripMeshPoint m (q m))) ≤ dist (gs m) g) hd
      rw [Real.dist_eq] at hd'
      have := abs_lt.mp hd'
      linarith
    constructor
    · intro ht
      exact (not_lt_of_ge (le_of_lt (ht (q m) (hj m).2))) hn |>.elim
    · intro ht
      exact (not_lt_of_ge (le_of_lt (ht u hu))) hneg |>.elim

/-- The selected mesh minima of uniformly convergent gaps converge to the
minimum of the limit on the closed strips, using the compact extremum theorem
and `strip_mesh_point_approximation` (Corwin–Hammond Lemma 2.7). -/
theorem strip_mesh_minima_tendsto (a b : ℝ) (ha : 0 ≤ a)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (gs : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
    (hg : Tendsto gs atTop (nhds g)) :
    ∃ v : Set.Icc (0 : ℝ) 1, ((v : ℝ) ≤ a ∨ b ≤ (v : ℝ)) ∧
      (∀ u : Set.Icc (0 : ℝ) 1, ((u : ℝ) ≤ a ∨ b ≤ (u : ℝ)) → g v ≤ g u) ∧
      ∃ j : (m : ℕ) → Fin (m + 2),
        (∀ m, ((stripMeshPoint m (j m) : ℝ) ≤ a ∨ b ≤ (stripMeshPoint m (j m) : ℝ)) ∧
          ∀ k : Fin (m + 2), ((stripMeshPoint m k : ℝ) ≤ a ∨ b ≤ (stripMeshPoint m k : ℝ)) →
            gs m (stripMeshPoint m (j m)) ≤ gs m (stripMeshPoint m k)) ∧
        Tendsto (fun m => gs m (stripMeshPoint m (j m))) atTop (nhds (g v)) := by
  classical
  let K : Set (Set.Icc (0 : ℝ) 1) := {u | (u : ℝ) ≤ a ∨ b ≤ (u : ℝ)}
  have hK : IsCompact K := by
    apply IsClosed.isCompact
    exact (isClosed_le continuous_subtypeVal continuous_const).union
      (isClosed_le continuous_const continuous_subtypeVal)
  -- Choose a minimum of the continuous gap on the compact strips.
  obtain ⟨v, hv, hvmin⟩ := hK.exists_isMinOn
    ⟨⟨0, by norm_num⟩, Or.inl ha⟩ g.continuous.continuousOn
  refine ⟨v, hv, hvmin, ?_⟩
  -- Each finite selected mesh contains its initial vertex and has a minimizer.
  have hex (m : ℕ) : ∃ j : Fin (m + 2),
      ((stripMeshPoint m j : ℝ) ≤ a ∨ b ≤ (stripMeshPoint m j : ℝ)) ∧
      ∀ k : Fin (m + 2), ((stripMeshPoint m k : ℝ) ≤ a ∨ b ≤ (stripMeshPoint m k : ℝ)) →
        gs m (stripMeshPoint m j) ≤ gs m (stripMeshPoint m k) := by
    let S : Set (Fin (m + 2)) := {j | (stripMeshPoint m j : ℝ) ≤ a ∨ b ≤ (stripMeshPoint m j : ℝ)}
    have hne : S.Nonempty := ⟨⟨0, by omega⟩, Or.inl (by simpa [stripMeshPoint] using ha)⟩
    exact Set.exists_min_image S (fun j => gs m (stripMeshPoint m j)) (Set.toFinite S) hne
  choose j hj using hex
  refine ⟨j, hj, ?_⟩
  -- Approximate the continuum minimizer from inside its strip.
  obtain ⟨k, hk, hklim⟩ := strip_mesh_point_approximation a b v v.property.1 v.property.2 hv
  let q (m : ℕ) : Fin (m + 2) := ⟨k m, by have := (hk m).1; omega⟩
  have hq : Tendsto (fun m => stripMeshPoint m (q m)) atTop (nhds v) := by
    apply tendsto_subtype_rng.mpr
    exact hklim
  have hval : Tendsto (fun m => g (stripMeshPoint m (q m))) atTop (nhds (g v)) :=
    g.continuous.tendsto v |>.comp hq
  have hd : Tendsto (fun m => dist (gs m) g) atTop (nhds 0) := by
    simpa using hg.dist (tendsto_const_nhds : Tendsto (fun _ : ℕ => g) atTop (nhds g))
  have hlo : Tendsto (fun m => g v - dist (gs m) g) atTop (nhds (g v)) := by
    simpa using tendsto_const_nhds.sub hd
  have hhi : Tendsto (fun m => g (stripMeshPoint m (q m)) + dist (gs m) g)
      atTop (nhds (g v)) := by
    simpa using hval.add hd
  -- The uniform distance bounds the sampled minimum from both sides.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards with m
    have hdist := ContinuousMap.dist_apply_le_dist (f := gs m) (g := g) (stripMeshPoint m (j m))
    rw [Real.dist_eq, abs_le] at hdist
    have hbound : g v ≤ g (stripMeshPoint m (j m)) := hvmin (hj m).1
    linarith [hdist.1]
  · filter_upwards with m
    have hdist := ContinuousMap.dist_apply_le_dist (f := gs m) (g := g) (stripMeshPoint m (q m))
    rw [Real.dist_eq, abs_le] at hdist
    have hbound := (hj m).2 (q m) (hk m).2
    linarith [hdist.2]

/-- Dividing the physical `walkMeshTime` by the duration gives the normalized
vertex used in `strip_mesh_sign_eventually` (Corwin–Hammond Lemma 2.7). -/
theorem strip_mesh_point_eq_normalized_walkMeshTime (T : ℝ) (hT : 0 < T)
    (m : ℕ) (j : Fin (m + 2)) :
    (stripMeshPoint m j : ℝ) =
      (RandomWalk.walkMeshTime T hT (m + 1) (by omega) j.val (by omega) : ℝ) / T := by
  -- Cancel the positive physical duration in the mesh formula.
  simp only [stripMeshPoint, RandomWalk.walkMeshTime, Nat.cast_add, Nat.cast_one]
  field_simp

/-- Uniform convergence of both paths and interpolated walls gives convergence
of their selected gap minima, by `strip_mesh_minima_tendsto` and continuity of
subtraction (Corwin–Hammond Lemma 2.7). -/
theorem strip_mesh_wall_minima_tendsto (a b : ℝ) (ha : 0 ≤ a)
    (p w : C(Set.Icc (0 : ℝ) 1, ℝ)) (ps ws : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
    (hp : Tendsto ps atTop (nhds p)) (hw : Tendsto ws atTop (nhds w)) :
    ∃ v : Set.Icc (0 : ℝ) 1, ((v : ℝ) ≤ a ∨ b ≤ (v : ℝ)) ∧
      (∀ u : Set.Icc (0 : ℝ) 1, ((u : ℝ) ≤ a ∨ b ≤ (u : ℝ)) →
        p v - w v ≤ p u - w u) ∧
      ∃ j : (m : ℕ) → Fin (m + 2),
        (∀ m, ((stripMeshPoint m (j m) : ℝ) ≤ a ∨ b ≤ (stripMeshPoint m (j m) : ℝ)) ∧
          ∀ k : Fin (m + 2), ((stripMeshPoint m k : ℝ) ≤ a ∨ b ≤ (stripMeshPoint m k : ℝ)) →
            ps m (stripMeshPoint m (j m)) - ws m (stripMeshPoint m (j m)) ≤
            ps m (stripMeshPoint m k) - ws m (stripMeshPoint m k)) ∧
        Tendsto (fun m => ps m (stripMeshPoint m (j m)) - ws m (stripMeshPoint m (j m)))
          atTop (nhds (p v - w v)) := by
  -- Subtract first, then apply the gap minimum theorem.
  simpa only [sub_apply] using
    strip_mesh_minima_tendsto a b ha (p - w) (fun m => ps m - ws m) (hp.sub hw)

end PathLaws.DL
