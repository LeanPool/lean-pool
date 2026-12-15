/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.RectifiableCubes
public import LeanPool.OpaqueSets.PrismCost
public import LeanPool.OpaqueSets.FiniteLineCover

/-! Open prisms in an orthonormal frame and their exact-cost coverings
of small-slope graph pieces. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Topology

/-- The frame maps ambient vectors to the coordinates of a centered prism. -/
structure LocatedPrism (k : ℕ) where
  /-- Center of the placed prism. -/
  center : Space (k + 1)
  /-- Linear isometry carrying ambient coordinates to prism coordinates. -/
  frame : Space (k + 1) ≃ₗᵢ[ℝ] Space (k + 1)
  /-- Half the horizontal side length. -/
  radius : ℝ
  /-- Half the vertical side length. -/
  height : ℝ
  /-- The horizontal radius is positive. -/
  radius_pos : 0 < radius
  /-- The vertical half-length is positive. -/
  height_pos : 0 < height

namespace LocatedPrism

variable {k : ℕ} (P : LocatedPrism k)

/-- Transport model prism coordinates to ambient space. -/
noncomputable def place (x : Space (k + 1)) := P.center + P.frame.symm x

theorem isometry_place : Isometry P.place := by
  apply Isometry.of_dist_eq
  intro x y
  simp [place]

/-- The interior of the located prism. -/
noncomputable def region := P.place '' flatPrismInterior P.radius P.height

/-- An indexed face of the located prism. -/
noncomputable def face (j : Option (Fin k × Bool)) := P.place '' prismFace P.radius P.height j

/-- The sum of the Hausdorff measures of the indexed prism faces. -/
noncomputable def cost := ∑ j, hmeasure k (P.face j)

theorem mem_region {x : Space (k + 1)} :
    x ∈ P.region ↔ P.frame (x - P.center) ∈ flatPrismInterior P.radius P.height := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [place] using hy
  · exact fun h => ⟨_, h, by simp [place]⟩

theorem open_region : IsOpen P.region := by
  have he : P.region = (fun x => P.frame (x - P.center)) ⁻¹' flatPrismInterior P.radius P.height :=
    Set.ext fun _ => P.mem_region
  rw [he]
  exact (isOpen_flatPrismInterior _ _).preimage
    (P.frame.continuous.comp (continuous_id.sub continuous_const))

theorem blocks : BlocksLines P.region (⋃ j, P.face j) := by
  have h := (prismFaces_block (k := k) (r := P.radius) (h := P.height)).affineImage
    P.frame.symm.toLinearEquiv P.center
  change BlocksLines P.region (P.place '' ⋃ j, prismFace P.radius P.height j) at h
  simpa only [face, image_iUnion] using h

theorem face_chart (j : Option (Fin k × Bool)) :
    ∃ (f : Space k → Space (k + 1)) (w : Fin k → ℝ), Isometry f ∧ P.face j = f ''
      coordinateRectangle w := by
  obtain ⟨f, w, hf, hface⟩ := prismFace_chart P.radius P.height j
  exact ⟨P.place ∘ f, w, P.isometry_place.comp hf, by rw [face, hface, Set.image_comp]⟩

theorem cost_eq : P.cost =
    ENNReal.ofReal ((2 * P.radius) ^ k + 2 * (k : ℝ) * (2 * P.radius) ^ (k - 1) * (2 * P.height)) :=
      by
  unfold cost face
  simp_rw [P.isometry_place.euclideanHausdorffMeasure_image]
  exact prismFaces_cost P.radius_pos P.height_pos

/-- When the height-to-base-radius ratio is fixed, the overhead is linear
in that ratio; the formula applies also to one-dimensional faces. -/
theorem cost_ratio {m : ℕ} (P : LocatedPrism (m + 1)) {H : ℝ} (hH : 0 ≤ H)
    (hh : P.height = H * P.radius) : P.cost =
      ENNReal.ofReal (1 + 2 * ((m + 1 : ℕ) : ℝ) * H) *
        ENNReal.ofReal ((2 * P.radius) ^ (m + 1)) := by
  rw [P.cost_eq, ← ENNReal.ofReal_mul (by positivity), hh, Nat.add_sub_cancel]
  congr 1
  ring

end LocatedPrism

private noncomputable def frameFor {k : ℕ} (V : Submodule ℝ (Space (k + 1)))
    (b : OrthonormalBasis (Fin k) ℝ V) (N : Vᗮ ≃ₗᵢ[ℝ] ℝ) :
    Space (k + 1) ≃ₗᵢ[ℝ] Space (k + 1) :=
  V.orthogonalDecomposition.trans ((LinearIsometryEquiv.withLpProdCongr 2 b.repr N).trans
    (sheetCoordinates k))

private theorem frameFor_apply {k : ℕ} (V : Submodule ℝ (Space (k + 1)))
    (b : OrthonormalBasis (Fin k) ℝ V) (N : Vᗮ ≃ₗᵢ[ℝ] ℝ) (x : Space (k + 1)) :
    frameFor V b N x = joinHeight (b.repr (V.orthogonalProjectionOnto x))
      (N (Vᗮ.orthogonalProjectionOnto x)) := by
  change sheetCoordinates k ((LinearIsometryEquiv.withLpProdCongr 2 b.repr N)
      (V.orthogonalDecomposition x)) = _
  rw [Submodule.orthogonalDecomposition_apply]; rfl

/-- The Euclidean norm of a horizontal displacement is bounded by this
constant times its coordinate sup norm. -/
noncomputable def cubeDistortion (k : ℕ) : ℝ≥0 :=
  (Fintype.card (Fin k) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal

private theorem graph_prism_family {m : ℕ} {V : Submodule ℝ (Space (m + 2))}
    {C : Set (Space (m + 2))} {s : ℝ≥0} (hs : 0 < s) (h : SmallSlopeOn V s C)
    (hdim : C.Nonempty → Module.finrank ℝ V = m + 1) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ (ι : Type) (P : ι → LocatedPrism (m + 1)), (C ⊆ ⋃ i, (P i).region) ∧
      (∑' i, (P i).cost) ≤ ENNReal.ofReal (1 + 2 * ((m + 1 : ℕ) : ℝ) * s * (cubeDistortion
        (m + 1) + 1)) *
        (volume (V.orthogonalProjectionOnto '' C) + ε) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Empty, Empty.elim, by simp, by simp⟩
  let k := m + 1
  have hV := hdim hne
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  have hNdim : Module.finrank ℝ Vᗮ = 1 := by
    have hv := V.finrank_add_finrank_orthogonal
    rw [hV, finrank_euclideanSpace_fin] at hv
    omega
  let N : Vᗮ ≃ₗᵢ[ℝ] ℝ :=
    ((stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr hNdim)).repr.trans
      (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  let E : V ≃ᵐ (Fin k → ℝ) :=
    b.repr.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm
  let coord (x : Space (m + 2)) := E (V.orthogonalProjectionOnto x)
  let D := coord '' C
  have hmp : MeasurePreserving E volume volume :=
    (PiLp.volume_preserving_ofLp (Fin k)).comp b.measurePreserving_repr
  have hvol : volume D = volume (V.orthogonalProjectionOnto '' C) := by
    rw [← hmp.measure_preimage_equiv D]
    congr 1
    change E ⁻¹' ((E ∘ V.orthogonalProjectionOnto) '' C) = _
    rw [Set.image_comp, E.injective.preimage_image]
  obtain ⟨T, r, _, hsub, hr, hcov, hcost⟩ := open_cube_cover D he
  choose c hc hcoord using fun t : T => hsub t.property
  let H : ℝ := (s : ℝ) * (cubeDistortion k + 1)
  have hH : 0 < H := mul_pos hs (by positivity)
  let P (t : T) : LocatedPrism k :=
    ⟨c t, frameFor V b N, r t, H * r t, hr t, mul_pos hH (hr t)⟩
  refine ⟨T, P,?_,?_⟩
  · intro x hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp (hcov ⟨x, hx, rfl⟩)
    have hb : dist (coord x) (coord (c t)) < r t := by rw [hcoord t]; exact ht
    have hdist : dist (b.repr (V.orthogonalProjectionOnto x))
        (b.repr (V.orthogonalProjectionOnto (c t))) ≤ cubeDistortion k * dist (coord x) (coord
          (c t)) :=
      (PiLp.lipschitzWith_toLp 2 (fun _ : Fin k => ℝ)).dist_le_mul _ _
    have hh : ‖V.starProjection (x - c t)‖ ≤ (cubeDistortion k : ℝ) * r t := by
      rw [b.repr.isometry.dist_eq, dist_eq_norm, ← map_sub] at hdist
      exact hdist.trans (mul_le_mul_of_nonneg_left hb.le (cubeDistortion k).coe_nonneg)
    have hz := (h x hx (c t) (hc t)).trans (mul_le_mul_of_nonneg_left hh s.coe_nonneg)
    refine mem_iUnion.mpr ⟨t, (P t).mem_region.mpr ?_⟩
    change frameFor V b N (x - c t) ∈ flatPrismInterior (r t) (H * r t)
    rw [frameFor_apply]
    constructor
    · intro j
      have hj := (dist_pi_lt_iff (hr t)).mp hb j
      simp only [joinHeight_first, map_sub, PiLp.sub_apply]
      change |coord x j - coord (c t) j| < r t
      rwa [Real.dist_eq] at hj
    · rw [joinHeight_last, ← Real.norm_eq_abs, N.norm_map]
      change ‖Vᗮ.starProjection (x - c t)‖ < H * r t
      apply hz.trans_lt
      dsimp [H]
      nlinarith only [mul_pos (show (0 : ℝ) < s from hs) (hr t)]
  · have hP t : (P t).cost =
        ENNReal.ofReal (1 + 2 * ((m + 1 : ℕ) : ℝ) * s * (cubeDistortion k + 1)) *
        ENNReal.ofReal ((2 * r t) ^ k) := by
      rw [(P t).cost_ratio hH.le rfl]
      change ENNReal.ofReal (1 + 2 * (k : ℝ) * H) * ENNReal.ofReal ((2 * r t) ^ k) = _
      rw [show 1 + 2 * (k : ℝ) * H = 1 + 2 * (k : ℝ) * s * (cubeDistortion k + 1) by
        dsimp [H]
        ring]
    simp_rw [hP]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hvol ▸ hcost) bot_le

private noncomputable def graphFactor (k : ℕ) (s : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + 2 * (k : ℝ) * s * (cubeDistortion k + 1))

private noncomputable def nullFactor (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + 2 * (k : ℝ)) * ENNReal.ofReal ((2 : ℝ) ^ k)

private theorem null_prism_family {m : ℕ} (S : Set (Space (m + 2))) (hn : hmeasure (m + 1) S = 0)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ P : ℕ → LocatedPrism (m + 1), (S ⊆ ⋃ i, (P i).region) ∧
      (∑' i, (P i).cost) ≤ nullFactor (m + 1) * ε := by
  obtain ⟨c, r, hr, hcov, hcost⟩ := null_open_ball_cover S hn he
  let P (i) : LocatedPrism (m + 1) := ⟨c i, LinearIsometryEquiv.refl ℝ _, r i, r i, hr i, hr i⟩
  refine ⟨P,?_,?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    have hd : ‖x - c i‖ < r i := by simpa only [mem_ball, dist_eq_norm] using hi
    have hcoord (j : Fin (m + 2)) : |(x - c i) j| < r i := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - c i) j).trans_lt hd
    exact mem_iUnion.mpr ⟨i, (P i).mem_region.mpr ⟨fun j => hcoord j.castSucc, hcoord _⟩⟩
  · have hP i : (P i).cost = nullFactor (m + 1) * ENNReal.ofReal ((r i) ^ (m + 1)) := by
      rw [(P i).cost_ratio (H := 1) zero_le_one (by simp [P])]
      simp only [P, nullFactor, mul_one, mul_pow, ENNReal.ofReal_mul (pow_nonneg zero_le_two
        _), mul_assoc]
    simp_rw [hP]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hcost bot_le

private theorem rectifiable_prism_family {m : ℕ} {B : Set (Space (m + 2))}
    (hB : Rectifiable (m + 1) B) (s : ℝ≥0) (hs : 0 < s) :
    ∃ (ι : Type) (P : ι → LocatedPrism (m + 1)), (B ⊆ ⋃ i, (P i).region) ∧
      (∑' i, (P i).cost) ≤ graphFactor (m + 1) s * (hmeasure (m + 1) B + s) + nullFactor
        (m + 1) * s := by
  classical
  obtain ⟨C, V, hC, _, hn, hbase⟩ := hB.disjoint_smallSlope_cover s hs
  obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_pos.mpr hs).ne' ℕ
  choose ι P hcov hcost using fun i => graph_prism_family hs (hC i).2.2.1
    (hC i).2.2.2.1 (hδ i).ne'
  let J := Sigma ι
  let G (j : J) := P j.1 j.2
  have hgcost : (∑' j : J, (G j).cost) ≤ graphFactor (m + 1) s * (hmeasure (m + 1) B + s) := by
    calc
      _ = ∑' i, ∑' j, (P i j).cost := tsum_sigma _
      _ ≤ ∑' i, graphFactor (m + 1) s * (volume ((V i).orthogonalProjectionOnto '' C i) + δ i) :=
        tsum_le_tsum hcost
      _ = graphFactor (m + 1) s * ((∑' i, volume ((V i).orthogonalProjectionOnto '' C i))+
          ∑' i, δ i) := by rw [ENNReal.tsum_mul_left, tsum_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hbase hδsum.le) bot_le
  obtain ⟨Q, hQ, hQcost⟩ := null_prism_family _ hn (ENNReal.coe_pos.mpr hs).ne'
  let I : Bool → Type | true => J | false => ℕ
  let R : (b : Bool) → I b → LocatedPrism (m + 1) | true => G | false => Q
  refine ⟨Sigma I, fun i => R i.1 i.2,?_,?_⟩
  · intro x hx
    by_cases hc : x ∈ ⋃ i, C i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hc
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov i hi)
      exact mem_iUnion.mpr ⟨⟨true, ⟨i, j⟩⟩, hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hQ ⟨hx, hc⟩)
      exact mem_iUnion.mpr ⟨⟨false, j⟩, hj⟩
  · rw [tsum_sigma', tsum_fintype, Fintype.sum_bool]
    exact add_le_add hgcost hQcost

/-- Every compact target blocked by a rectifiable barrier of finite area
has a finite rectangular-face barrier with summed face area below any
strict upper bound on the original area. Incidence is retained for every
affine line, including lines hitting only the original null remainder. -/
theorem finite_rectangular_barrier_below {m : ℕ} {K B : Set (Space (m + 2))}
    (hK : IsCompact K) (hB : Rectifiable (m + 1) B) (hblock : BlocksLines K B)
    {b : ℝ≥0∞} (hb : hmeasure (m + 1) B < b) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Set (Space (m + 2))), BlocksLines K (⋃ i, F i) ∧
      (∀ i, ∃ (f : Space (m + 1) → Space (m + 2)) (w : Fin (m + 1) → ℝ),
        Isometry f ∧ F i = f '' coordinateRectangle w) ∧ (∑ i, hmeasure (m + 1) (F i)) < b := by
  classical
  let k := m + 1
  let M := hmeasure k B
  have hzero : Tendsto (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) :=
    (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
  have hfac : Tendsto (graphFactor k) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (graphFactor k) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hvalue : graphFactor k 0 = 1 := by simp [graphFactor]
    have ht : Tendsto (graphFactor k) (𝓝[>] (0 : ℝ≥0)) (𝓝 (graphFactor k 0)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [hvalue] at ht
  have hM : Tendsto (fun s : ℝ≥0 => M + (s : ℝ≥0∞)) (𝓝[>] 0) (𝓝 M) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := M)).add hzero
  have hnull : nullFactor k ≠ ∞ := by unfold nullFactor; finiteness
  have hlim : Tendsto (fun s : ℝ≥0 => graphFactor k s * (M + s) + nullFactor k * s)
      (𝓝[>] 0) (𝓝 M) := by
    simpa only [one_mul, mul_zero, add_zero] using
      (ENNReal.Tendsto.mul hfac (Or.inl one_ne_zero) hM (Or.inr ENNReal.one_ne_top)).add
        (ENNReal.Tendsto.const_mul hzero (Or.inr hnull))
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hsum⟩ := (hpos.and (hlim.eventually_lt_const hb)).exists
  obtain ⟨I, P, hcov, hcost⟩ := rectifiable_prism_family hB s hs
  obtain ⟨S, hS⟩ := finite_local_barriers hK hblock (fun i => (P i).region)
    (fun i => ⋃ j, (P i).face j) (fun i => (P i).open_region) hcov (fun i => (P i).blocks)
  let F (q : S × Option (Fin k × Bool)) := (P q.1.val).face q.2
  refine ⟨_, inferInstance, F,?_, fun q => (P q.1.val).face_chart q.2,?_⟩
  · have heq : (⋃ i ∈ S, ⋃ j, (P i).face j) = ⋃ q, F q := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨(⟨i, hi⟩, j), hj⟩
      · intro hx
        obtain ⟨q, hq⟩ := mem_iUnion.mp hx
        exact mem_iUnion₂.mpr ⟨q.1, q.1.property, mem_iUnion.mpr ⟨q.2, hq⟩⟩
    rwa [← heq]
  · calc
      _ = ∑ i : S, (P i).cost := Fintype.sum_prod_type _
      _ = ∑ i ∈ S, (P i).cost := Finset.sum_coe_sort S (fun i => (P i).cost)
      _ ≤ ∑' i, (P i).cost := sum_le_tsum S
      _ < _ := hcost.trans_lt hsum

end OpaqueSets
