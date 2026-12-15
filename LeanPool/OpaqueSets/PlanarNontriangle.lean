/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarContactDirections
public import LeanPool.OpaqueSets.EquilateralInfimum

/-! Positive Crofton excess for every planar nontriangle of diameter at
most four, uniformly over all finite straight barriers for the fixed body. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets MeasureTheory Set
open scoped ENNReal BigOperators

/-- Four separated disks with reciprocal directions give an explicit
whole-list excess. The local mass bound accepts any refinement at their
boundaries, with its perimeter and shadows conserved. -/
theorem four_contact_angular_finite_bound {K : Set (Space 2)} (x : Fin 4 → Space 2)
    (φ : Fin 4 → Fin 4 → ℝ) (hsym : ∀ i j, φ i j = φ j i)
    (hdir : ∀ i j, i < j → x j = x i + dist (x i) (x j) • dirVec (φ i j))
    {r σ δ η e₀ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδπ : 2 * δ ≤ Real.pi) (hη : 0 < η)
    (hδσ : 2 * δ ≤ σ)
    (hσsep : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 2 * σ ≤ |Real.sin (φ i j - φ i k)|)
    (hgeo : ∀ i j, i < j → 2 * r < dist (x i) (x j) ∧ dist (x i) (x j) ≤ 4 ∧
      δ * η ≤ dist (x i) (x j) * Real.sin δ - 2 * r)
    (hext : ∀ i (F D E : List Seg), AlmostOpaque K F 0 → totalLen D + totalLen E = totalLen F →
      (∀ θ, unionProj D θ ∪ unionProj E θ = unionProj F θ) →
      (∀ s ∈ E, ∀ q ∈ s.toSet, r ≤ dist q (x i)) →
      2 * η < totalLen D ∨
        (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 + e₀ ≤ totalLen F) :
    ∀ F : List Seg, AlmostOpaque K F 0 →
      (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2+
        min e₀ (((δ * η) ^ 2 / (4 + 2 * r)) / 2) ≤ totalLen F := by
  classical
  let W := (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2
  let g := ((δ * η) ^ 2 / (4 + 2 * r)) / 2
  intro F hop
  obtain ⟨G, hl, hproj, hside⟩ := common_disk_refinement F (List.ofFn x) hr.le
  have hopG : AlmostOpaque K G 0 := fun θ => by rw [hproj]; exact hop θ
  let P (i : Fin 4) (s : Seg) : Bool := decide (s.toSet ⊆ Metric.closedBall (x i) r)
  let D (i : Fin 4) := G.filter (P i)
  change W + min e₀ g ≤ totalLen F
  rw [← hl]
  by_cases hdone : W + e₀ ≤ totalLen G
  · exact (add_le_add_right (min_le_left _ _) W).trans hdone
  have hmass (i : Fin 4) : 2 * η < totalLen (D i) := by
    let E := G.filter fun s => !(P i s)
    have H := segment_filter_partition G (P i)
    have houtside : ∀ s ∈ E, ∀ q ∈ s.toSet, r ≤ dist q (x i) := by
      intro s hs
      obtain ⟨hsG, hsP⟩ := List.mem_filter.mp hs
      have hnP : ¬ s.toSet ⊆ Metric.closedBall (x i) r := by simpa [P] using hsP
      exact (hside (x i) (List.mem_ofFn.mpr ⟨i, rfl⟩) s hsG).resolve_left hnP
    rcases hext i G (D i) E hopG H.1 H.2 houtside with h | h
    · exact h
    · exact (hdone h).elim
  obtain ⟨i, j, hij, hA, hB⟩ := four_contact_tilted_pair (η := η) (σ := σ) D φ hmass hσsep
  rw [hsym j i] at hB
  let Q (i' : Fin 4) (s : Seg) : Bool := decide (σ ≤ |Real.sin (s.angle - φ i j)|) && P i' s
  have hQ (i' : Fin 4) : tiltedPieces (D i') (φ i j) σ = G.filter (Q i') := by
    simp [tiltedPieces, D, Q, List.filter_filter]
  rw [hQ] at hA hB
  have hinside {k : Fin 4} {s : Seg} (h : Q k s = true) : s.toSet ⊆ Metric.closedBall (x k) r := by
    have hh : σ ≤ |Real.sin (s.angle - φ i j)| ∧ s.toSet ⊆ Metric.closedBall (x k) r := by
      simpa [Q, P] using h
    exact hh.2
  have hdis (s : Seg) (_hs : s ∈ G) (hsi : Q i s = true) : Q j s = false := by
    cases heq : Q j s with
    | false => rfl
    | true =>
      have hm : s.a ∈ s.toSet := left_mem_segment ℝ _ _
      have hI := Metric.mem_closedBall.mp (hinside hsi hm)
      have hJ := Metric.mem_closedBall.mp (hinside heq hm)
      have hh := dist_triangle (x i) s.a (x j)
      rw [dist_comm (x i) s.a] at hh
      exfalso
      linarith [(hgeo i j hij).1]
  obtain ⟨R, hcost, hcover⟩ := split_two_predicates G (Q i) (Q j) hdis
  let d := dist (x i) (x j)
  have hd : 0 < d := by linarith [(hgeo i j hij).1]
  have hd4 : d ≤ 4 := (hgeo i j hij).2.1
  have htilt (k : Fin 4) (s : Seg) (hs : s ∈ G.filter (Q k)) :
      2 * δ * s.len ≤ s.projLen (φ i j + Real.pi / 2) := by
    have hh : σ ≤ |Real.sin (s.angle - φ i j)| := by
      have h : σ ≤ |Real.sin (s.angle - φ i j)| ∧ s.toSet ⊆ Metric.closedBall (x k) r := by
        simpa [Q, P] using (List.mem_filter.mp hs).2
      exact h.1
    rw [s.projLen_eq, show φ i j + Real.pi / 2 - s.angle = Real.pi / 2 - (s.angle - φ i j) by
      ring, Real.cos_pi_div_two_sub]
    exact (mul_le_mul_of_nonneg_right (hδσ.trans hh) s.len_nonneg).trans_eq (mul_comm _ _)
  have hsave := oriented_facing_list_gap (G.filter (Q i)) (G.filter (Q j)) R (x i) (φ i j)
    hr.le hd hδ hδπ hη
    (fun θ => by rw [hcover]; exact hopG θ)
    (fun s hs => hinside (List.mem_filter.mp hs).2)
    (fun s hs => by rw [← hdir i j hij]; exact hinside (List.mem_filter.mp hs).2)
    (htilt i) (htilt j) hA.le hB.le (hgeo i j hij).2.2
  rw [hcost] at hsave
  have hconst : g ≤ ((δ * η) ^ 2 / (d + 2 * r)) / 2 := by
    dsimp [g]
    gcongr
  exact (add_le_add_right ((min_le_right _ _).trans hconst) W).trans hsave

/-- A compact planar nontriangle has strictly positive Crofton excess.
The constant may depend on the body but is independent of the barrier. -/
theorem nontriangle_angular_finite_gap {K : Set (Space 2)} (hK : IsCompact K)
    (hc : Convex ℝ K) (hn : K.Nonempty) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 4)
    (hnot : ∀ a b c : Space 2, K ≠ convexHull ℝ {a, b, c}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : List Seg, AlmostOpaque K F 0 →
      (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 + ε ≤ totalLen F := by
  classical
  obtain ⟨x, hi, hx, hnc⟩ := four_extreme_of_nontriangle hK hc hn hnot
  obtain ⟨φ, hsym, hdir, hangle⟩ := four_contact_directions x hnc
  let sep (a : Fin 4 × Fin 4) := if a.1 ≠ a.2 then dist (x a.1) (x a.2) else 1
  have hsep (a) : 0 < sep a := by
    unfold sep
    split_ifs with h
    · exact dist_pos.mpr (hi.ne h)
    · norm_num
  obtain ⟨v, hv, hv'⟩ := positive_finite_lower sep hsep
  have hdist {i j : Fin 4} (h : i ≠ j) : v ≤ dist (x i) (x j) := by simpa [sep, h] using hv' (i, j)
  let ang (a : Fin 4 × Fin 4 × Fin 4) := if a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2
    then |Real.sin (φ a.1 a.2.1 - φ a.1 a.2.2)| else 1
  have hang (a) : 0 < ang a := by
    unfold ang
    split_ifs with h
    · exact hangle _ _ _ h.1 h.2.1 h.2.2
    · norm_num
  obtain ⟨w, hw, hw'⟩ := positive_finite_lower ang hang
  let σ := w / 2
  let δ := min (σ / 2) (1 / 4 : ℝ)
  have hσ : 0 < σ := half_pos hw
  have hδ : 0 < δ := lt_min (half_pos hσ) (by norm_num)
  have hδσ : 2 * δ ≤ σ := by linarith [show δ ≤ σ / 2 from min_le_left _ _]
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_gt_three])
  let r := min (v / 8) (v * Real.sin δ / 8)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr₁ : r ≤ v / 8 := min_le_left _ _
  have hr₂ : r ≤ v * Real.sin δ / 8 := min_le_right _ _
  have hnon (i : Fin 4) : (K \ Metric.ball (x i) (r / 2)).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨x j, extremePoints_subset (hx j),?_⟩
    intro h
    linarith [Metric.mem_ball.mp h, hdist hj]
  choose b e hb he hext using fun i => extreme_partition_mass_or_gap hK hc hdiam (hx i) hr (hnon i)
  obtain ⟨b₀, hb₀, hb'⟩ := positive_finite_lower b hb
  obtain ⟨e₀, he₀, he'⟩ := positive_finite_lower e he
  let η := min (b₀ / 4) (v * Real.sin δ / (4 * δ))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηb : 4 * η ≤ b₀ := by linarith [show η ≤ b₀ / 4 from min_le_left _ _]
  have hηv : 4 * δ * η ≤ v * Real.sin δ := by
    have hη' : η ≤ v * Real.sin δ / (4 * δ) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 4 * δ by positivity)).mp hη'
    linarith only [h]
  let g := ((δ * η) ^ 2 / (4 + 2 * r)) / 2
  have hg : 0 < g := by dsimp [g]; positivity
  let W := (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2
  refine ⟨min e₀ g, lt_min he₀ hg,?_⟩
  have hσsep (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      2 * σ ≤ |Real.sin (φ i j - φ i k)| := by
    have h := hw' (i, j, k)
    simp [ang, hij, hik, hjk] at h
    dsimp [σ]
    linarith
  apply four_contact_angular_finite_bound x φ hsym hdir hr hδ (by linarith [Real.pi_gt_three]) hη
    hδσ hσsep
  · intro i j hij
    have hd := hdist hij.ne
    refine ⟨by linarith, hdiam _ (extremePoints_subset (hx i)) _ (extremePoints_subset (hx j)),?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hd hsin.le]
  · intro i F D E hop hlen hcov hout
    rcases hext i F D E hop hlen hcov hout with h | h
    · exact Or.inl (by linarith [hb' i])
    · exact Or.inr ((add_le_add_right (he' i) W).trans h)

/-- An inequality on total lengths of finite opaque lists gives an
unrestricted Hausdorff barrier-infimum bound for every compact target. -/
theorem planar_list_lower_to_barrierInf {K : Set (Space 2)} (hK : IsCompact K) {u : ℝ}
    (hfinite : ∀ L : List Seg, AlmostOpaque K L 0 → u ≤ totalLen L) :
    ENNReal.ofReal u ≤ barrierInf K := by
  classical
  rw [← rectangleInf_eq_barrierInf (m := 0) hK]
  apply le_sInf
  rintro z ⟨ι, I, F, hop, hf, rfl⟩
  choose f w hi hF using hf
  choose a b hsub hlen using fun i => planar_rectangle_segment (f i) (hi i) (w i)
  let e := (Fintype.equivFin ι).symm
  let L := List.ofFn (fun k => (⟨a (e k), b (e k)⟩ : Seg))
  have hblock : BlocksLines K (⋃ s ∈ L, s.toSet) := by
    intro y hy v hv
    obtain ⟨t, ht⟩ := hop y hy v hv
    obtain ⟨i, hpoint⟩ := mem_iUnion.mp ht
    refine ⟨t, mem_iUnion₂.mpr ⟨⟨a i, b i⟩,?_, hsub i ((hF i) ▸ hpoint)⟩⟩
    exact List.mem_ofFn.mpr ⟨e.symm i, by simp⟩
  have hsum : totalLen L = ∑ i, dist (a i) (b i) := by
    simpa [L, totalLen, List.map_ofFn, List.sum_ofFn, Seg.len] using e.sum_comp (fun i => dist (a i)
      (b i))
  have h := ENNReal.ofReal_le_ofReal (hfinite L hblock.listAlmostOpaque)
  rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)] at h
  have he (i) : edist (a i) (b i) = hmeasure 1 (F i) :=
    (hmeasure_segment _ _).symm.trans ((hlen i).trans (congrArg (hmeasure 1) (hF i).symm))
  simpa only [← edist_dist, he] using h

/-- Fixed-body strictness for the unrestricted Hausdorff barrier infimum
above half the angular perimeter. Compactness is used in the exact finite
rectangle reduction, so this covers arbitrary countably rectifiable sets. -/
theorem nontriangle_angular_barrier_gap {K : Set (Space 2)} (hK : IsCompact K)
    (hc : Convex ℝ K) (hn : K.Nonempty) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 4)
    (hnot : ∀ a b c : Space 2, K ≠ convexHull ℝ {a, b, c}) :
    ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal
      ((∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 + ε) ≤ barrierInf K := by
  classical
  obtain ⟨ε, hε, hfinite⟩ := nontriangle_angular_finite_gap hK hc hn hdiam hnot
  refine ⟨ε, hε,?_⟩
  exact planar_list_lower_to_barrierInf hK hfinite

end OpaqueSets
