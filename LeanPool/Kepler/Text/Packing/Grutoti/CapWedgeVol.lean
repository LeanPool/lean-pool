/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: BisectorRegion, RegionCover, CapWedgeVol
module

public import LeanPool.Kepler.Text.Packing.CellCluster.PeriodicModel
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellCovering
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellRigidity
public import LeanPool.Kepler.Text.Packing.MarchalCells.SmallestAngle
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim

/-! ### Section: `BisectorRegion` -/

@[expose] public section

section
namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## The edge-cell family and mechanical chain links -/

/-- HOL `conic_cap`. -/
noncomputable def grutotiConicCap (v0 v1 : V3) (r a : ℝ) : Set V3 :=
  Metric.closedBall v0 r ∩ rconeGt v0 v1 a

/-- marchal3.hl `RCONE_GT_SUBSET`. -/
theorem grutoti_rconeGt_subset (u0 u1 : V3) (a b : ℝ) (h : a ≤ b) :
    rconeGt u0 u1 b ⊆ rconeGt u0 u1 a := fun _ hx =>
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) hx

/-- HL GRUTOTI.hl:7227 `s = {X | mcell_set V X ∧ edgeX V X e}`. -/
def grutotiEdgeCells (V : Set V3) (e : Set V3) : Set (Set V3) :=
  {X | X ∈ mcellSet V ∧ e ∈ edgeX V X}

/-- HL GRUTOTI.hl:62-64: the edge is a `barV V 1` simplex. -/
theorem grutoti_barV (V : Set V3) (u0 u1 : V3) (hs : saturated V)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) : barV V 1 [u0, u1] :=
  HL_LE_SQRT2_IMP_BARV_1 V u0 u1 hs hp hu0 hu1 hne hhl

theorem grutoti_cap_subset_closedBall (u0 u1 : V3) (r d : ℝ) :
    grutotiConicCap u0 u1 r d ⊆ Metric.closedBall u0 r := Set.inter_subset_left

theorem grutoti_cap_rcone_mono (u0 u1 : V3) (r c d : ℝ) (h : c ≤ d) :
    grutotiConicCap u0 u1 r d ⊆ rconeGt u0 u1 c :=
  Set.inter_subset_right.trans (grutoti_rconeGt_subset u0 u1 c d h)

theorem grutoti_setSum_mul_div (T : Set (Set V3)) (c : ℝ) (f : Set V3 → ℝ)
    (hT : T.Finite) :
    setSum T (fun X => c * f X / (2 * Real.pi)) = c * setSum T f / (2 * Real.pi) := by
  rw [setSum, dite_eq_left hT, setSum, dite_eq_left hT, ← Finset.sum_div, ← Finset.mul_sum]

theorem grutoti_concl_arith (w S volD : ℝ) (hvol : 0 < volD)
    (hsum : w = volD) (hpivot : w = volD * S / (2 * Real.pi)) :
    S = 2 * Real.pi := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h : volD * S = volD * (2 * Real.pi) := by
    have := (div_eq_iff hpi).mp (hpivot.symm.trans hsum)
    linarith
  exact mul_left_cancel₀ hvol.ne' h

/-! ## Measure, affine-span, and cell-parameter helpers -/

theorem p23_setSum_congr {α : Type*} {s : Set α} {f g : α → ℝ}
    (hs : s.Finite) (h : ∀ x ∈ s, f x = g x) : setSum s f = setSum s g := by
  rw [setSum, dite_eq_left hs, setSum, dite_eq_left hs]
  exact Finset.sum_congr rfl fun x hx => h x (hs.mem_toFinset.mp hx)

theorem p23_dihX_of_nullSet (V : Set V3) (X : Set V3) (p : V3 × V3)
    (h : nullSet X) : dihX V X p = 0 := ite_eq_left h

theorem p23_measure_setSum_biUnion {ι : Type*} {s : Set ι} {f : ι → Set V3}
    (hs : s.Finite) (hmeas : ∀ i ∈ s, MeasurableSet (f i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → volume (f i ∩ f j) = 0)
    (hne : ∀ i ∈ s, volume (f i) ≠ ⊤) :
    setSum s (fun i => volume.real (f i)) = volume.real (⋃₀ (f '' s)) := by
  classical
  have hbU : (⋃ a ∈ s, f a) = ⋃ a ∈ hs.toFinset, f a := by ext; simp
  have hd : Set.Pairwise (↑hs.toFinset) (Function.onFun (AEDisjoint volume) f) :=
    fun i hi j hj hij => hpair i (hs.mem_toFinset.mp hi) j (hs.mem_toFinset.mp hj) hij
  have hm : ∀ b ∈ hs.toFinset, NullMeasurableSet (f b) volume :=
    fun b hb => (hmeas b (hs.mem_toFinset.mp hb)).nullMeasurableSet
  rw [setSum, dite_eq_left hs, Set.sUnion_image, hbU]
  show ∑ w ∈ hs.toFinset, (volume (f w)).toReal = (volume (⋃ a ∈ hs.toFinset, f a)).toReal
  rw [MeasureTheory.measure_biUnion_finset₀ hd hm,
    ENNReal.toReal_sum fun i hi => hne i (hs.mem_toFinset.mp hi)]

theorem p23_mem_affineSpan_triple (v0 v1 w z : V3) (c₂ c₃ : ℝ)
    (hz : z = v0 + c₂ • (v1 - v0) + c₃ • (w - v0)) :
    z ∈ (affineSpan ℝ ({v0, v1, w} : Set V3)) := by
  have h0 : v0 ∈ affineSpan ℝ ({v0, v1, w} : Set V3) := mem_affineSpan ℝ (by simp)
  have h1 : v1 ∈ affineSpan ℝ ({v0, v1, w} : Set V3) := mem_affineSpan ℝ (by simp)
  have h2 : w ∈ affineSpan ℝ ({v0, v1, w} : Set V3) := mem_affineSpan ℝ (by simp)
  have dsum : c₂ • (v1 - v0) + c₃ • (w - v0) ∈ (affineSpan ℝ ({v0, v1, w} : Set V3)).direction :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction h1 h0))
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction h2 h0))
  have hv := AffineSubspace.vadd_mem_of_mem_direction dsum h0
  rwa [vadd_eq_add, add_comm, ← add_assoc, ← hz] at hv

theorem p23_coplanar_affineSpan_triple (u v w : V3) :
    Coplanar ℝ ((affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) := by
  show Module.rank ℝ ↥((affineSpan ℝ ({u, v, w} : Set V3)).direction) ≤ 2
  rw [direction_affineSpan]
  exact _root_.coplanar_triple (k := ℝ) u v w

theorem p23_coplanar_affineSpan_null {T S : Set V3} (hS : Coplanar ℝ S)
    (hT : T ⊆ (affineSpan ℝ S : Set V3)) : volume T = 0 := by
  have hfin2 : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 :=
    (coplanar_iff_finrank_le_two (k := ℝ)).mp hS
  have hvs : (vectorSpan ℝ S : Submodule ℝ V3) ≠ ⊤ := fun htop => by
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin2
    omega
  exact measure_mono_null hT (Measure.addHaar_affineSubspace volume _ fun hE =>
    hvs (AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 hE))

theorem p23_trunc_init_len (k : ℕ) (zl : List V3) (h : k + 1 ≤ zl.length) :
    initialSublist (truncateSimplex k zl) zl ∧ (truncateSimplex k zl).length = k + 1 := by
  have heps := @Classical.epsilon_spec _
    (fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
    ⟨zl.take (k + 1), List.length_take_of_le (by omega),
      ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
  exact ⟨heps.2, heps.1⟩

theorem p23_edge_cell_k_ge_two (V : Set V3) (X : Set V3) (u0 u1 : V3)
    (hm : X ∈ mcellSet V) (hu0 : u0 ∈ VX V X) (hu1 : u1 ∈ VX V X) (hne : u0 ≠ u1) :
    2 ≤ (cellParams V X).1 := by
  obtain ⟨i, ul, hX, hbar⟩ := hm
  have hX4 : X = mcell (min i 4) V ul := by
    rcases Nat.lt_or_ge i 4 with hlt | hle
    · rw [hX, min_eq_left hlt.le]
    · rw [hX, min_eq_right hle, (MCELL_EXPLICIT i V ul).2.2.2.2 hle,
        (MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl]
  have hwit : (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
      X = mcell (cellParams V X).1 V (cellParams V X).2 :=
    Classical.epsilon_spec
      (p := fun q : ℕ × List V3 => q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2)
      ⟨(min i 4, ul), by omega, hbar, hX4⟩
  unfold VX at hu0 hu1
  by_cases hnull : nullSet X
  · simp [hnull] at hu0
  · simp only [hnull, ↓reduceIte] at hu0 hu1
    by_cases hk0 : (cellParams V X).1 = 0
    · simp [hk0] at hu0
    · simp only [hk0, ↓reduceIte] at hu0 hu1
      have h4 : (cellParams V X).2.length = 4 := hwit.2.1.1
      have hlen : (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).length
          = (cellParams V X).1 := by
        have := (p23_trunc_init_len ((cellParams V X).1 - 1) (cellParams V X).2 (by omega)).2
        omega
      rcases h : truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2 with _ | ⟨a, _ | ⟨b,
        t2⟩⟩
      · simp [h] at hu0
      · simp only [h, Finset.mem_coe, List.mem_toFinset, List.mem_singleton] at hu0 hu1
        exact absurd (hu0.trans hu1.symm) hne
      · rw [h] at hlen; simp at hlen; omega

/-! ## Voronoi cover of the edge interface -/

theorem grutoti_vor_cover (V : Set V3) (u0 u1 : V3) (hp : Packing V)
    (hs : saturated V) (hbar : barV V 1 [u0, u1]) :
    voronoiList V [u0, u1] =
      ⋃₀ {convexHull ℝ {omegaListN V vl 1, omegaListN V vl 2, omegaListN V vl 3} |
          vl ∈ {vl : List V3 | barV V 3 vl ∧ truncateSimplex 1 vl = [u0, u1]}} := by
  have h3mem : voronoiList V [u0, u1] =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 1 (3 - 1)} ∪ voronoiList V vl) |
        vl ∈ {vl : List V3 | barV V 3 vl ∧ truncateSimplex 1 vl = [u0, u1]}} := by
    have h := GLTVHUM_lemma1 V [u0, u1] 1 hp hs (by norm_num) hbar
    have hmem : (3 : ℕ) ∈ _ := h ▸ (by simp : (3 : ℕ) ∈ (Finset.Icc 1 3 : Set ℕ))
    exact hmem.2
  have key : ∀ vl : List V3, barV V 3 vl →
      convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 1 (3 - 1)} ∪ voronoiList V vl) =
        convexHull ℝ {omegaListN V vl 1, omegaListN V vl 2, omegaListN V vl 3} := by
    intro vl hb
    obtain ⟨a, hsingle, -, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V vl hp hs hb
    have homeg : omegaListN V vl 3 = a := by
      change closestPoint (voronoiList V (truncateSimplex 3 vl)) (omegaListN V vl 2) = a
      rw [TRUNCATE_SIMPLEX_REFL 3 vl hb.1, hsingle]
      exact CLOSEST_POINT_SING a (omegaListN V vl 2)
    congr 1; rw [hsingle, homeg]
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_Icc,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨i, ⟨hi1, hi2⟩, rfl⟩ | rfl)
      · have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl <;> simp
      · simp
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨1, by omega, rfl⟩
      · exact Or.inl ⟨2, by omega, rfl⟩
      · exact Or.inr rfl
  rw [h3mem]
  ext X; simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨_, ⟨vl, ⟨hb, htr⟩, rfl⟩, hX⟩
  · exact ⟨_, ⟨vl, ⟨hb, htr⟩, rfl⟩, key vl hb ▸ hX⟩
  · exact ⟨_, ⟨vl, ⟨hb, htr⟩, rfl⟩, (key vl hb).symm ▸ hX⟩

/-! ## B1–B4: Bisector hyperplane, midpoint bridge, critical radius, and cone -/

/-- The bisector hyperplane `(x - u0) · (u1 - u0) = d²/2`. -/
def p23Bis (u0 u1 : V3) : Set V3 :=
  {x | inner ℝ (x - u0) (u1 - u0) = dist u0 u1 ^ 2 / 2}

private theorem p23_dist_eq_bis (u0 u1 x : V3) :
    dist x u0 = dist x u1 ↔ x ∈ p23Bis u0 u1 := by
  have e0 : dist x u0 ^ 2 = ‖x - u0‖ ^ 2 := by rw [dist_eq_norm]
  have e1 : dist x u1 ^ 2 = ‖x - u0‖ ^ 2 - 2 * inner ℝ (x - u0) (u1 - u0) + ‖u1 - u0‖ ^ 2 := by
    rw [dist_eq_norm, show x - u1 = (x - u0) - (u1 - u0) by abel, norm_sub_sq_real]
  have hd : ‖u1 - u0‖ = dist u0 u1 := by rw [dist_comm, dist_eq_norm]
  rw [hd] at e1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, e0, e1]
  change _ ↔ inner ℝ (x - u0) (u1 - u0) = dist u0 u1 ^ 2 / 2
  constructor <;> intro h <;> linarith

private theorem p23_bis_closed (u0 u1 : V3) : IsClosed (p23Bis u0 u1) :=
  isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

theorem p23_voronoiList_pair (V : Set V3) (u0 u1 : V3) :
    voronoiList V [u0, u1] = voronoiClosed V u0 ∩ voronoiClosed V u1 := by
  change ⋂₀ {voronoiClosed V v | v ∈ (([u0, u1] : List V3).toFinset : Set V3)} = _
  ext x; simp; grind

theorem p23_voronoiList_sub_bis (V : Set V3) (u0 u1 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    voronoiList V [u0, u1] ⊆ p23Bis u0 u1 := fun x hx => by
  rw [p23_voronoiList_pair] at hx
  exact (p23_dist_eq_bis u0 u1 x).mp (le_antisymm (hx.1 u1 hu1) (hx.2 u0 hu0))

private theorem p23_midpoint_dists (u0 u1 : V3) :
    dist (u0 + (1 / 2 : ℝ) • (u1 - u0)) u0 = dist u0 u1 / 2 ∧
    dist (u0 + (1 / 2 : ℝ) • (u1 - u0)) u1 = dist u0 u1 / 2 := by
  have h1 : u0 + (1 / 2 : ℝ) • (u1 - u0) - u0 = (1 / 2 : ℝ) • (u1 - u0) := by module
  have h2 : u0 + (1 / 2 : ℝ) • (u1 - u0) - u1 = (1 / 2 : ℝ) • (u0 - u1) := by module
  simp only [dist_eq_norm, h1, h2, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), norm_sub_rev u1 u0]
  constructor <;> ring

private theorem p23_bisector_unbounded (u0 u1 : V3) (hne : u0 ≠ u1) :
    ¬ Bornology.IsBounded (p23Bis u0 u1) := by
  intro hb
  obtain ⟨K, hK⟩ := Metric.isBounded_iff.mp hb
  have hnz : (u1 - u0 : V3) ≠ 0 := sub_ne_zero.mpr hne.symm
  set N : Submodule ℝ V3 := Submodule.span ℝ {u1 - u0}
  have hrk : 0 < Module.finrank ℝ ↥Nᗮ := by
    have hdim := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (E := V3) N
    rw [finrank_span_singleton hnz, finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨w, hw0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := ↥Nᗮ)).mp hrk
  have hwne : (w : V3) ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hwpos : 0 < ‖(w : V3)‖ := norm_pos_iff.mpr hwne
  have hwdot : inner ℝ (w : V3) (u1 - u0) = 0 :=
    (Submodule.mem_orthogonal' N (w : V3)).mp w.2 (u1 - u0) (Submodule.mem_span_singleton_self _)
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0)
  have hpm : p ∈ p23Bis u0 u1 :=
    (p23_dist_eq_bis u0 u1 p).mp ((p23_midpoint_dists u0 u1).1.trans (p23_midpoint_dists u0
      u1).2.symm)
  set t : ℝ := (|K| + 1) / ‖(w : V3)‖
  have htpos : 0 < t := div_pos (by linarith [abs_nonneg K]) hwpos
  have hy : p + t • (w : V3) ∈ p23Bis u0 u1 := by
    show inner ℝ (p + t • (w : V3) - u0) (u1 - u0) = _
    rw [show p + t • (w : V3) - u0 = (p - u0) + t • (w : V3) by abel,
      inner_add_left, real_inner_smul_left, hpm, hwdot, mul_zero, add_zero]
  have hdist : dist p (p + t • (w : V3)) = |K| + 1 := by
    rw [dist_eq_norm, show p - (p + t • (w : V3)) = -(t • (w : V3)) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, div_mul_cancel₀ _ hwpos.ne']
  linarith [hK hpm hy, le_abs_self K]

private theorem p23_midpoint_dist_gt (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (_hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) :
    ∀ w ∈ V, w ≠ u0 → w ≠ u1 →
      dist u0 u1 / 2 < dist (u0 + (1 / 2 : ℝ) • (u1 - u0)) w := by
  intro w hw hw0 hw1
  set d := dist u0 u1
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0)
  have hd8 : d ^ 2 < 8 := by
    rw [HL_2] at hhl
    nlinarith [dist_nonneg (x := u0) (y := u1), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have apol : 4 * dist p w ^ 2 = 2 * (dist w u0 ^ 2 + dist w u1 ^ 2) - d ^ 2 := by
    have h1 : (2 : ℝ) • (p - w) = (u0 - w) + (u1 - w) := by simp only [p]; module
    have h2 : u0 - u1 = (u0 - w) - (u1 - w) := by abel
    have hpar := parallelogram_law_with_norm ℝ (u0 - w) (u1 - w)
    rw [← h1, ← h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hpar
    simp only [dist_eq_norm, d, norm_sub_rev w u0, norm_sub_rev w u1]
    nlinarith [hpar]
  have hge0 : 2 ≤ dist w u0 := hp.dist_ge_two hw hu0 hw0
  have hge1 : 2 ≤ dist w u1 := hp.dist_ge_two hw hu1 hw1
  nlinarith [dist_nonneg (x := p) (y := w), dist_nonneg (x := u0) (y := u1)]

theorem p23_midpoint_mem_voronoiList (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) :
    u0 + (1 / 2 : ℝ) • (u1 - u0) ∈ voronoiList V [u0, u1] := by
  obtain ⟨hpu0, hpu1⟩ := p23_midpoint_dists u0 u1
  have key := p23_midpoint_dist_gt V u0 u1 hp hu0 hu1 hne hhl
  rw [p23_voronoiList_pair]
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · by_cases hw0 : w = u0; · subst hw0; exact le_rfl
    by_cases hw1 : w = u1; · subst hw1; rw [hpu0, hpu1]
    rw [hpu0]; exact (key w hw hw0 hw1).le
  · by_cases hw0 : w = u0; · subst hw0; rw [hpu1, hpu0]
    by_cases hw1 : w = u1; · subst hw1; exact le_rfl
    rw [hpu1]; exact (key w hw hw0 hw1).le

theorem p23_bis_pythagoras (u0 u1 z : V3) (hz : z ∈ p23Bis u0 u1) :
    dist u0 z ^ 2 = ‖z - (u0 + (1 / 2 : ℝ) • (u1 - u0))‖ ^ 2 + (dist u0 u1 / 2) ^ 2 := by
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0)
  have hpn : p - u0 = (1 / 2 : ℝ) • (u1 - u0) := by simp only [p]; module
  have hd : ‖u1 - u0‖ = dist u0 u1 := by rw [dist_comm, dist_eq_norm]
  have h3 : ‖p - u0‖ = dist u0 u1 / 2 := by
    rw [hpn, norm_smul, Real.norm_of_nonneg (by norm_num), hd]; ring
  have h4 : inner ℝ (z - p) (p - u0) = 0 := by
    rw [hpn, real_inner_smul_right, show z - p = (z - u0) - (p - u0) by abel,
      inner_sub_left, hz, hpn, real_inner_smul_left, real_inner_self_eq_norm_sq, hd]
    ring
  rw [dist_comm, dist_eq_norm, show z - u0 = (z - p) + (p - u0) by abel,
    norm_add_sq_real, h4, h3]
  ring

theorem p23_finite_inter_ball (V : Set V3) (hp : Packing V) (v : V3) (r : ℝ) :
    (V ∩ Metric.ball v r).Finite := by
  have hp' : Packing ((fun x : V3 => x - v) '' V) := by
    rintro _ ⟨u, huV, rfl⟩ _ ⟨w, hwV, rfl⟩ hlt
    exact congrArg (· - v) (hp u huV w hwV (by simpa [dist_eq_norm] using hlt))
  refine ((Packing.finite_inter_ball hp' r).image (v + ·)).subset ?_
  rintro x ⟨hxV, hxb⟩
  exact ⟨x - v, ⟨Set.mem_image_of_mem _ hxV, by simpa [Metric.mem_ball, dist_eq_norm] using hxb⟩,
    by abel⟩

private theorem p23_region_exists_delta (V : Set V3) (u0 u1 : V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) :
    ∃ δ : ℝ, dist u0 u1 / 2 < δ ∧ ∀ y ∈ p23Bis u0 u1, dist u0 y < δ →
      y ∈ voronoiList V [u0, u1] := by
  set d := dist u0 u1
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0)
  have hdpos : 0 < d := dist_pos.mpr hne
  have hdp8 : d / 2 < 2 := by
    rw [HL_2] at hhl
    have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  obtain ⟨hu0p, hu1p⟩ := p23_midpoint_dists u0 u1
  have hgt := p23_midpoint_dist_gt V u0 u1 hp hu0 hu1 hne hhl
  set A : Set V3 := (V ∩ Metric.ball p 8) \ {u0, u1}
  have hAfin : A.Finite := (p23_finite_inter_ball V hp p 8).sdiff
  have hAne : A.Nonempty := by
    set y0 : V3 := p + (4 / (d / 2)) • (u0 - p)
    have hy0 : dist p y0 = 4 := by
      have hn : ‖u0 - p‖ = d / 2 := by rw [← dist_eq_norm, dist_comm, hu0p]
      rw [dist_eq_norm, show p - y0 = -((4 / (d / 2)) • (u0 - p)) by simp only [y0]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hn]
      field_simp
    obtain ⟨z', hz'V, hz'd⟩ := hs y0
    have hz'8 : dist z' p < 8 := by rw [dist_comm]; linarith [dist_triangle p y0 z']
    have hz'0 : z' ≠ u0 := fun h => by
      subst h; linarith [dist_triangle p z' y0, dist_comm z' y0]
    have hz'1 : z' ≠ u1 := fun h => by
      subst h; linarith [dist_triangle p z' y0, dist_comm z' y0]
    exact ⟨z', ⟨hz'V, hz'8⟩, by simp [hz'0, hz'1]⟩
  obtain ⟨a', ha'A, hamin⟩ := Set.exists_min_image A (dist p) hAfin hAne
  have ha'ball : dist p a' < 8 := by rw [dist_comm]; exact ha'A.1.2
  have hapos : d / 2 < dist p a' :=
    hgt a' ha'A.1.1 (fun h => ha'A.2 (by simp [h])) (fun h => ha'A.2 (by simp [h]))
  set d0 := (dist p a' - d / 2) / 4 with hd0_def
  have hd00 : 0 < d0 := by rw [hd0_def]; linarith
  have hS' : ∀ x ∈ p23Bis u0 u1, dist p x < d0 → x ∈ voronoiList V [u0, u1] := by
    intro x hxb hxd
    have hdist : dist x u0 = dist x u1 := (p23_dist_eq_bis u0 u1 x).mpr hxb
    have hnear : ∀ w ∈ V, w ≠ u0 → w ≠ u1 → dist x u0 ≤ dist x w := fun w hw hw0 hw1 => by
      have hwge : dist p a' ≤ dist p w := by
        by_cases hwb : w ∈ Metric.ball p 8
        · exact hamin w ⟨⟨hw, hwb⟩, by simp [hw0, hw1]⟩
        · have : 8 ≤ dist p w := by
            rw [Metric.mem_ball, dist_comm, not_lt] at hwb; exact hwb
          linarith
      linarith [dist_triangle p x w, dist_triangle x p u0, dist_comm x p, hd0_def]
    rw [p23_voronoiList_pair]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · by_cases hw0 : w = u0; · subst hw0; exact le_rfl
      by_cases hw1 : w = u1; · subst hw1; rw [hdist]
      exact hnear w hw hw0 hw1
    · rw [← hdist]
      by_cases hw0 : w = u0; · subst hw0; exact le_rfl
      by_cases hw1 : w = u1; · subst hw1; rw [hdist]
      exact hnear w hw hw0 hw1
  set S2 := p23Bis u0 u1 ∩ (Metric.ball p d0)ᶜ
  have hS2cl : IsClosed S2 := (p23_bis_closed u0 u1).inter Metric.isOpen_ball.isClosed_compl
  have hS2ne : S2.Nonempty := by
    by_contra hcon
    refine p23_bisector_unbounded u0 u1 hne
      ((Metric.isBounded_ball (x := p) (r := d0)).subset fun x hx => ?_)
    by_contra hx2; exact hcon ⟨x, hx, hx2⟩
  obtain ⟨z, ⟨hzbis, hzball⟩, hdz⟩ := hS2cl.exists_infDist_eq_dist hS2ne u0
  have hzp : z ≠ p := fun h => by
    subst h; exact hzball (Metric.mem_ball_self hd00)
  have hd2 : (d / 2) ^ 2 < dist u0 z ^ 2 := by
    rw [p23_bis_pythagoras u0 u1 z hzbis]
    have : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
    nlinarith
  refine ⟨dist u0 z, by nlinarith [dist_nonneg (x := u0) (y := z)], fun y hyb hlt => ?_⟩
  have hyin : y ∈ Metric.ball p d0 := by
    by_contra hyball
    have hle := Metric.infDist_le_dist_of_mem (s := S2) (x := u0) ⟨hyb, hyball⟩
    linarith
  exact hS' y hyb (by rw [dist_comm]; exact hyin)

theorem p23_region_exists_c (V : Set V3) (u0 u1 : V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      rconeGt u0 u1 c ⊆ Set.ofPred (affGeAlt {u0} (voronoiList V [u0, u1])) ∧
      rconeGt u0 u1 c ⊆ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2) := by
  obtain ⟨δ, hδcrit, hcrit⟩ := p23_region_exists_delta V u0 u1 hs hp hu0 hu1 hne hhl
  have hdpos : 0 < dist u0 u1 := dist_pos.mpr hne
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) hδcrit
  set b := dist u0 u1 / 2 / δ
  have hb0 : 0 < b := div_pos (by linarith) hδ0
  have hb1 : b < 1 := (div_lt_one hδ0).mpr hδcrit
  have hbincl : ∀ x ∈ rconeGt u0 u1 b, affGeAlt {u0} (voronoiList V [u0, u1]) x := by
    intro x hx
    rw [rconeGt, Set.mem_ofPred_eq, dist_comm u1 u0, ← inner_eq_dot] at hx
    have hx' : dist x u0 * (dist u0 u1 * b) < inner ℝ (x - u0) (u1 - u0) := by
      have : (WithLp.toLp 2 (u1.ofLp - u0.ofLp) : V3) = u1 - u0 := rfl
      rw [this] at hx; linarith
    have hxn : x ≠ u0 := fun h => by subst h; simp at hx'
    have ht0 : 0 < dist x u0 := dist_pos.mpr hxn
    set ww : V3 := (dist x u0)⁻¹ • (x - u0)
    have hwn : ‖ww‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), ← dist_eq_norm,
        inv_mul_cancel₀ ht0.ne']
    have hwx : x - u0 = dist x u0 • ww := by
      rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    have hwdot : dist u0 u1 * b < inner ℝ ww (u1 - u0) := by
      have : dist x u0 * (dist u0 u1 * b) < dist x u0 * inner ℝ ww (u1 - u0) := by
        rw [← real_inner_smul_left, ← hwx]; exact hx'
      exact lt_of_mul_lt_mul_left this ht0.le
    have hqpos : 0 < inner ℝ ww (u1 - u0) := lt_trans (mul_pos hdpos hb0) hwdot
    set s : ℝ := (dist u0 u1 ^ 2 / 2) / inner ℝ ww (u1 - u0)
    have hs0 : 0 < s := div_pos (by positivity) hqpos
    set y : V3 := u0 + s • ww
    have hywu : y - u0 = s • ww := by simp only [y]; abel
    have hybis : y ∈ p23Bis u0 u1 := by
      show inner ℝ (y - u0) (u1 - u0) = _
      rw [hywu, real_inner_smul_left]; exact div_mul_cancel₀ _ hqpos.ne'
    have hdy : dist u0 y = s := by
      rw [dist_comm, dist_eq_norm, hywu, norm_smul, Real.norm_of_nonneg hs0.le, hwn, mul_one]
    have hyne : y ≠ u0 := fun h => hs0.ne' (by rw [← hdy, h, dist_self])
    have hsδ : s < δ := by
      rw [div_lt_iff₀ hqpos]
      have : dist u0 u1 ^ 2 / 2 = dist u0 u1 * b * δ := by
        simp only [b]; field_simp
      rw [this]; linarith [mul_lt_mul_of_pos_right hwdot hδ0]
    have hyS : y ∈ voronoiList V [u0, u1] := hcrit y hybis (hdy ▸ hsδ)
    set hh : ℝ := dist x u0 / s
    have hh0 : 0 < hh := div_pos ht0 hs0
    have hxeq : x = (1 - hh) • u0 + hh • y := by
      have : x - u0 = hh • (y - u0) := by
        rw [hywu, smul_smul, div_mul_cancel₀ _ hs0.ne', hwx]
      rw [show x = u0 + (x - u0) by abel, this]; module
    have hfin : (({u0} ∪ {y} : Set V3)).Finite := by simp
    have htofin : hfin.toFinset = ({u0, y} : Finset V3) := by ext; simp [or_comm]
    have hnotmem : u0 ∉ ({y} : Finset V3) := by simp [hyne.symm]
    refine ⟨fun v => if v = u0 then 1 - hh else if v = y then hh else 0, {y},
      Set.finite_singleton y, by simpa using hyS, ?_, ?_, ?_⟩
    · rw [linCombo, dite_eq_left hfin, htofin, Finset.sum_insert hnotmem, Finset.sum_singleton]
      simpa [hyne] using hxeq
    · intro z hz; subst hz; simp [hyne, hh0.le]
    · rw [setSum, dite_eq_left hfin, htofin, Finset.sum_insert hnotmem, Finset.sum_singleton]
      simp [hyne]
  have hhl1 : hl [u0, u1] / Real.sqrt 2 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr hhl
  refine ⟨max b (hl [u0, u1] / Real.sqrt 2), lt_max_of_lt_left hb0, max_lt hb1 hhl1,
    fun x hx => hbincl x (RCONE_GT_SUBSET u0 u1 b _ (le_max_left _ _) hx),
    fun x hx => RCONE_GT_SUBSET u0 u1 (hl [u0, u1] / Real.sqrt 2) _ (le_max_right _ _) hx⟩

end Kepler.Text
end

/-! ### Section: `RegionCover` -/
section
namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ### B5 kit: the truncation family is finite -/

/-- the `barV V 3` lists truncating to `[u0, u1]` (HL `Ss`) -/
def p23Fam (V : Set V3) (u0 u1 : V3) : Set (List V3) :=
  {vl | barV V 3 vl ∧ truncateSimplex 1 vl = [u0, u1]}

private theorem p23_fam_eq {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hb : barV V 3 vl) (htr : truncateSimplex 1 vl = [u0, u1]) :
    ∃ v2 v3 : V3, vl = [u0, u1, v2, v3] := by
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hb
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2] at htr
  simp only [List.cons.injEq, and_true] at htr
  exact ⟨v2, v3, by rw [htr.1, htr.2]⟩

private theorem p23_barV3ImpFinite1 {V : Set V3} {ul : List V3} {u v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (huv : {u, v} ⊆ (ul.toFinset : Set V3)) : dist u v < 4 := by
  obtain ⟨a, ha1, -, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V ul hp hs hb
  have hamem : a ∈ voronoiList V ul := ha1.symm ▸ rfl
  have key : ∀ s ∈ (ul.toFinset : Set V3), dist a s < 2 := fun s hsmem => by
    obtain ⟨y, hyV, hyd⟩ := hs a
    have has : a ∈ voronoiClosed V s := Set.mem_sInter.mp hamem _ ⟨s, hsmem, rfl⟩
    exact lt_of_le_of_lt (has y hyV) hyd
  calc dist u v ≤ dist u a + dist a v := dist_triangle u a v
    _ < 4 := by rw [dist_comm u a]; linarith [key u (huv (by simp)), key v (huv (by simp))]

private theorem p23_barV3ImpFinite2 {V : Set V3} {ul : List V3} {v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hv : v ∈ (ul.toFinset : Set V3)) :
    (ul.toFinset : Set V3) ⊆ Metric.ball v 4 := fun s hsmem =>
  p23_barV3ImpFinite1 hp hs hb fun x hx => by
    rcases (by simpa using hx : x = s ∨ x = v) with rfl | rfl <;> assumption

/-- HL B5 (GRUTOTI.hl:1334-1402): the truncation family is finite. -/
theorem p23_family_finite (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hs : saturated V) : (p23Fam V u0 u1).Finite := by
  have hf := p23_finite_inter_ball V hp u0 4
  have himg := (hf.prod (hf.prod (hf.prod hf))).image
    (fun p : V3 × (V3 × (V3 × V3)) => [p.1, p.2.1, p.2.2.1, p.2.2.2])
  refine himg.subset fun vl ⟨hb, htr⟩ => ?_
  obtain ⟨v2, v3, rfl⟩ := p23_fam_eq hb htr
  have hsub := p23_barV3ImpFinite2 hp hs hb (v := u0) (by simp)
  have hVsub := BARV_SUBSET V 3 _ hb
  have hmem : ∀ i ∈ ([u0, u1, v2, v3].toFinset : Set V3), i ∈ V ∩ Metric.ball u0 4 :=
    fun i hi => ⟨hVsub hi, hsub hi⟩
  exact ⟨(u0, (u1, (v2, v3))), ⟨hmem u0 (by simp), hmem u1 (by simp),
    hmem v2 (by simp), hmem v3 (by simp)⟩, rfl⟩

/-- the head of a family list is `u0` -/
theorem p23_hdV_eq_u0 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : hdV vl = u0 := by
  obtain ⟨_, _, rfl⟩ := p23_fam_eq hvl.1 hvl.2; rfl

/-- the second entry of a family list is `u1` -/
theorem p23_hdTail_eq_u1 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : hdV vl.tail = u1 := by
  obtain ⟨_, _, rfl⟩ := p23_fam_eq hvl.1 hvl.2; rfl

/-- the `mcell` dispatch folds into the `≤ 4` range -/
theorem p23_mcell_reduce (i : ℕ) (V : Set V3) (ul : List V3) :
    mcell i V ul = mcell (min i 4) V ul := by
  rcases Nat.lt_or_ge i 4 with hlt | hle
  · rw [min_eq_left hlt.le]
  · rw [min_eq_right hle, (MCELL_EXPLICIT i V ul).2.2.2.2 hle,
      (MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl]

/-! ### B5 kit: the interface is convex and the `affGeAlt` witness is a segment point -/

private theorem p23_voronoiClosed_convex (V : Set V3) (w : V3) :
    Convex ℝ (voronoiClosed V w) := by
  intro x hx y hy a b ha0 hb0 hab z hz
  have key : ∀ p : V3, dist p w ≤ dist p z ↔ 2 * inner ℝ p (z - w) ≤ ‖z‖ ^ 2 - ‖w‖ ^ 2 := fun p =>
    by
    rw [← pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero, dist_eq_norm, dist_eq_norm,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm w p, real_inner_comm z p]
    constructor <;> intro h <;> linarith
  rw [key, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hx' := (key x).mp (hx z hz); have hy' := (key y).mp (hy z hz)
  have h1 := mul_le_mul_of_nonneg_left hx' ha0
  have h2 := mul_le_mul_of_nonneg_left hy' hb0
  have hD : a * (‖z‖ ^ 2 - ‖w‖ ^ 2) + b * (‖z‖ ^ 2 - ‖w‖ ^ 2) = ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
    rw [← add_mul, hab, one_mul]
  linarith

private theorem p23_convex_interface (V : Set V3) (u0 u1 : V3) :
    Convex ℝ (voronoiList V [u0, u1]) :=
  p23_voronoiList_pair V u0 u1 ▸
    (p23_voronoiClosed_convex V u0).inter (p23_voronoiClosed_convex V u1)

private theorem p23_bis_lower {V : Set V3} (u0 u1 : V3) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) {w : V3}
    (hw : w ∈ voronoiList V [u0, u1]) : dist u0 u1 / 2 ≤ dist u0 w := by
  have hpyth := p23_bis_pythagoras u0 u1 w (p23_voronoiList_sub_bis V u0 u1 hu0 hu1 hw)
  exact (pow_le_pow_iff_left₀ (by positivity) dist_nonneg two_ne_zero).mp (by rw [hpyth]; nlinarith)

private theorem p23_seg_of_affGeAlt (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hneS : (voronoiList V [u0, u1]).Nonempty) (x : V3)
    (hxW : affGeAlt {u0} (voronoiList V [u0, u1]) x) (hball : dist x u0 < 1) :
    ∃ w : V3, w ∈ voronoiList V [u0, u1] ∧ x ∈ convexHull ℝ ({u0, w} : Set V3) := by
  obtain ⟨f, q, qfin, qsub, hxeq, hqnn, hsum⟩ := hxW
  have hTfin : (({u0} ∪ q : Set V3)).Finite := Set.Finite.insert u0 qfin
  set Q := hTfin.toFinset
  have hu0Q : u0 ∈ Q := hTfin.mem_toFinset.mpr (Set.mem_union_left q (Set.mem_singleton u0))
  have hxsum : x = ∑ v ∈ Q, f v • v := by simp only [hxeq, linCombo, hTfin, ↓reduceDIte, Q]
  have hsum1 : ∑ v ∈ Q, f v = 1 := by simpa only [setSum, hTfin, ↓reduceDIte, Q] using hsum
  have hsumsplit : f u0 + ∑ v ∈ Q.erase u0, f v = 1 :=
    (Finset.add_sum_erase Q f hu0Q).trans hsum1
  have hxsplit : x = f u0 • u0 + ∑ v ∈ Q.erase u0, f v • v :=
    hxsum.trans (Finset.add_sum_erase Q (fun v => f v • v) hu0Q).symm
  have hqmem : ∀ v ∈ Q.erase u0, v ∈ q := fun v hv => by
    rcases hTfin.mem_toFinset.mp (Finset.mem_of_mem_erase hv) with h | h
    · exact absurd h (Finset.ne_of_mem_erase hv)
    · exact h
  set t := ∑ v ∈ Q.erase u0, f v
  have htnonneg : 0 ≤ t := Finset.sum_nonneg fun v hv => hqnn v (hqmem v hv)
  have hconv_w : ∀ htpos : 0 < t,
      (∑ v ∈ Q.erase u0, (f v / t) • v) ∈ voronoiList V [u0, u1] ∧
      t • (∑ v ∈ Q.erase u0, (f v / t) • v) = ∑ v ∈ Q.erase u0, f v • v := fun htpos =>
    ⟨Convex.sum_mem (p23_convex_interface V u0 u1)
       (fun v hv => div_nonneg (hqnn v (hqmem v hv)) htpos.le)
       (by rw [← Finset.sum_div, div_self htpos.ne'])
       (fun v hv => qsub (hqmem v hv)),
     (by rw [Finset.smul_sum]
         exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, mul_div_cancel₀ _ htpos.ne'])⟩
  have hf0pos : 0 ≤ f u0 := by
    by_contra hf0; push Not at hf0
    have htpos : 0 < t := by linarith
    obtain ⟨hyS, hyexp⟩ := hconv_w htpos
    set y := ∑ v ∈ Q.erase u0, (f v / t) • v
    have hxx : x - u0 = t • (y - u0) := by
      rw [hxsplit, ← hyexp, show f u0 = 1 - t by linarith]; module
    have hnorm : dist x u0 = t * dist u0 y := by
      rw [dist_eq_norm, hxx, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
        dist_eq_norm, norm_sub_rev]
    have hlow := p23_bis_lower u0 u1 hu0 hu1 hyS
    have hd2 := Packing.dist_ge_two hp hu0 hu1 hne
    nlinarith
  rcases eq_or_lt_of_le htnonneg with ht0 | htpos
  · have hzero : ∀ v ∈ Q.erase u0, f v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v hv => hqnn v (hqmem v hv)).mp ht0.symm
    have hxu0 : x = u0 := by
      rw [hxsplit, Finset.sum_eq_zero fun v hv => by rw [hzero v hv, zero_smul],
        show f u0 = 1 by linarith, one_smul, add_zero]
    exact ⟨hneS.choose, hneS.choose_spec, hxu0 ▸ subset_convexHull ℝ _ (by simp)⟩
  · obtain ⟨hyS, hyexp⟩ := hconv_w htpos
    refine ⟨_, hyS, ?_⟩
    rw [convexHull_pair]
    exact ⟨1 - t, t, by linarith, htpos.le, by ring,
      by rw [hyexp, show 1 - t = f u0 by linarith, ← hxsplit]⟩

/-! ### B5 kit: the cover C ⊆ ⋃₀ rogers-family and the mcell cover -/

private theorem p23_u0_mem_rogers (V : Set V3) (u0 u1 : V3) {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : u0 ∈ rogers V vl := by
  have hlen : vl.length = 4 := hvl.1.1
  have h0 : omegaListN V vl 0 = u0 := p23_hdV_eq_u0 hvl
  exact h0 ▸ subset_convexHull ℝ _ ⟨0, Set.mem_ofPred_eq.mpr (by omega), rfl⟩

private theorem p23_S_sub_rogers (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hs : saturated V) (hbar : barV V 1 [u0, u1]) :
    voronoiList V [u0, u1] ⊆ ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1} := by
  rw [grutoti_vor_cover V u0 u1 hp hs hbar]
  rintro w ⟨_, ⟨vl, hvl, rfl⟩, hw⟩
  have hlen : vl.length = 4 := hvl.1.1
  refine ⟨rogers V vl, ⟨vl, hvl, rfl⟩, convexHull_mono (𝕜 := ℝ) (fun z hz => ?_) hw⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> exact ⟨_, Set.mem_ofPred_eq.mpr (by omega), rfl⟩

/-- HL B5 (GRUTOTI.hl:1103-1290): the region `C` is covered by the rogers simplices of the family.
-/
theorem p23_C_sub_rogers (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2)
    (hs : saturated V) (hbar : barV V 1 [u0, u1]) (c : ℝ)
    (hcovW : ∀ x, x ∈ rconeGt u0 u1 c → affGeAlt {u0} (voronoiList V [u0, u1]) x) :
    Metric.ball u0 1 ∩ rconeGt u0 u1 c ⊆ ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1} := by
  have hneS : (voronoiList V [u0, u1]).Nonempty :=
    ⟨u0 + (1 / 2 : ℝ) • (u1 - u0), p23_midpoint_mem_voronoiList V u0 u1 hp hu0 hu1 hne hhl⟩
  rintro z ⟨hball, hrcone⟩
  obtain ⟨w, hwS, zhull⟩ := p23_seg_of_affGeAlt V u0 u1 hp hu0 hu1 hne hneS z (hcovW z hrcone) hball
  obtain ⟨_, ⟨vl, hvl, rfl⟩, hwR⟩ := p23_S_sub_rogers V u0 u1 hp hs hbar hwS
  exact ⟨rogers V vl, ⟨vl, hvl, rfl⟩, convexHull_min
    (Set.pair_subset (p23_u0_mem_rogers V u0 u1 hvl) hwR) (convex_convexHull ℝ _) zhull⟩

/-- HL B5 (GRUTOTI.hl:1295-1537): the mcell cover over `C`. -/
theorem p23_cover_C (V : Set V3) (u0 u1 : V3)
    (hs : saturated V) (hp : Packing V) (_hu0 : u0 ∈ V) (_hu1 : u1 ∈ V) (_hne : u0 ≠ u1)
    (c : ℝ)
    (hcovHl : ∀ x, x ∈ rconeGt u0 u1 c → x ∈ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2))
    (hcover : Metric.ball u0 1 ∩ rconeGt u0 u1 c ⊆
      ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1}) (X : Set V3)
    (hX : X ∈ mcellSet V) (hnull : ¬ nullSet (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c))) :
    ∃ k vl, 2 ≤ k ∧ barV V 3 vl ∧ X = mcell k V vl ∧ truncateSimplex 1 vl = [u0, u1] := by
  obtain ⟨i', ul, hXeq, hbarul⟩ := hX
  set C : Set V3 := Metric.ball u0 1 ∩ rconeGt u0 u1 c
  have hsub1 : X ∩ C ⊆ ⋃ vl ∈ p23Fam V u0 u1, X ∩ rogers V vl := by
    rintro z ⟨hzX, hzC⟩
    obtain ⟨_, ⟨vl, hvl, rfl⟩, hzr⟩ := hcover hzC
    exact Set.mem_biUnion hvl ⟨hzX, hzr⟩
  have ⟨vl0, ⟨hbarvl0, htrvl0⟩, hvol⟩ : ∃ vl ∈ p23Fam V u0 u1, volume (X ∩ rogers V vl) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnull (measure_mono_null hsub1
      ((measure_biUnion_null_iff (p23_family_finite V u0 u1 hp hs).countable).mpr hall))
  have hsub2 : X ∩ rogers V vl0 ⊆ ⋃ i ∈ (Set.Iic 4 : Set ℕ), X ∩ mcell i V vl0 := by
    rintro z ⟨hzX, hzr⟩
    obtain ⟨i, hi, hzr2⟩ := SLTSTLO1 V vl0 z hs hp hbarvl0 hzr
    exact Set.mem_biUnion hi ⟨hzX, hzr2⟩
  have ⟨i, hi4, hvol2⟩ : ∃ i ∈ (Set.Iic 4 : Set ℕ), volume (X ∩ mcell i V vl0) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hvol (measure_mono_null hsub2
      ((measure_biUnion_null_iff (Set.finite_Iic 4).countable).mpr hall))
  have hmem45 : ∀ n : ℕ, n ≤ 4 → n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := fun n hn => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hred : X = mcell (min i' 4) V ul := hXeq.trans (p23_mcell_reduce i' V ul)
  obtain ⟨hieq, hcell⟩ := AJRIPQN V vl0 ul i (min i' 4) hs hp hbarvl0 hbarul
    (hmem45 i hi4) (hmem45 _ (min_le_right _ _)) (by rwa [hred, Set.inter_comm] at hvol2)
  have hXvl0 : X = mcell i V vl0 := by rw [hred, ← hcell, hieq]
  have hi2 : 2 ≤ i := by
    by_contra hlt; push Not at hlt
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · apply hnull
      rw [hXvl0, (MCELL_EXPLICIT 0 V vl0).1, mcell0, p23_hdV_eq_u0 ⟨hbarvl0, htrvl0⟩]
      refine measure_mono_null (Set.subset_empty_iff.mpr (Set.eq_empty_iff_forall_notMem.mpr ?_))
        measure_empty
      rintro z ⟨⟨_, hzball⟩, hzC⟩
      have h1s2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
      exact hzball (lt_trans (Metric.mem_ball.mp hzC.1) h1s2)
    · apply hnull
      rw [hXvl0, (MCELL_EXPLICIT 1 V vl0).2.1, mcell1,
        p23_hdTail_eq_u1 ⟨hbarvl0, htrvl0⟩, p23_hdV_eq_u0 ⟨hbarvl0, htrvl0⟩, htrvl0]
      split_ifs
      · exact measure_mono_null (Set.subset_empty_iff.mpr (Set.eq_empty_iff_forall_notMem.mpr
          fun z ⟨⟨_, hzcone⟩, hzC⟩ => hzcone (hcovHl z hzC.2))) measure_empty
      · simp [nullSet]
  exact ⟨i, vl0, hi2, hbarvl0, hXvl0, htrvl0⟩

/-! ### B6 kit: the P1-P4 extremal bounds (HL 1538-2610) -/

theorem p23_coplanar_triple (a b c : V3) : Coplanar ℝ ({a, b, c} : Set V3) :=
  _root_.coplanar_triple (k := ℝ) a b c

private theorem p23_mcell3_sub_span {V : Set V3} {ul : List V3} {u0 u1 : V3}
    (hb : barV V 3 ul) (htr : truncateSimplex 1 ul = [u0, u1]) :
    ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      elV ul 2 ∈ (affineSpan ℝ S : Set V3) → mxi V ul ∈ (affineSpan ℝ S : Set V3) →
      mcell 3 V ul ⊆ (affineSpan ℝ S : Set V3) := by
  obtain ⟨v2, v3, rfl⟩ := p23_fam_eq hb htr
  intro S h0 h1 h2 hm
  rw [(MCELL_EXPLICIT 3 V [u0, u1, v2, v3]).2.2.2.1]; unfold mcell3; split
  · refine convexHull_min (𝕜 := ℝ) (fun z hz => ?_) (AffineSubspace.convex _)
    rcases hz with hz | hz
    · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 v2 v3).2] at hz
      rcases (by simpa using hz : z = u0 ∨ z = u1 ∨ z = v2) with rfl | rfl | rfl <;> assumption
    · rw [Set.mem_singleton_iff] at hz; exact hz ▸ hm
  · exact Set.empty_subset _

private theorem p23_mcell4_sub_span {V : Set V3} {ul : List V3} {u0 u1 : V3}
    (hb : barV V 3 ul) (htr : truncateSimplex 1 ul = [u0, u1]) :
    ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      elV ul 2 ∈ (affineSpan ℝ S : Set V3) → elV ul 3 ∈ (affineSpan ℝ S : Set V3) →
      mcell 4 V ul ⊆ (affineSpan ℝ S : Set V3) := by
  obtain ⟨v2, v3, rfl⟩ := p23_fam_eq hb htr
  intro S h0 h1 h2 h3
  rw [(MCELL_EXPLICIT 4 V [u0, u1, v2, v3]).2.2.2.2 le_rfl]; unfold mcell4; split
  · refine convexHull_min (𝕜 := ℝ) (fun z hz => ?_) (AffineSubspace.convex _)
    rcases (by simpa using hz : z = u0 ∨ z = u1 ∨ z = v2 ∨ z = v3) with
      rfl | rfl | rfl | rfl <;> assumption
  · exact Set.empty_subset _

private theorem p23_hull4_notIn_plane {X Cst : Set V3} {u0 u1 a b : V3}
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) : u0 ∉ (affineSpan ℝ ({u1, a, b} : Set V3)) := fun hu0 =>
  hnn (measure_mono_null Set.inter_subset_left (p23_coplanar_affineSpan_null
    (p23_coplanar_triple u1 a b) (hspan _ hu0 (mem_affineSpan (k := ℝ) (by simp))
      (mem_affineSpan (k := ℝ) (by simp)) (mem_affineSpan (k := ℝ) (by simp)))))

private theorem p23_hull4_notIn_seg {X Cst : Set V3} {u0 u1 a b : V3}
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) : u0 ∉ convexHull ℝ ({a, b} : Set V3) := fun hu0 =>
  p23_hull4_notIn_plane hspan hnn (convexHull_min (𝕜 := ℝ)
    (Set.pair_subset (mem_affineSpan (k := ℝ) (by simp)) (mem_affineSpan (k := ℝ) (by simp)))
    (AffineSubspace.convex _) hu0)

private theorem p23_collinear_core (u0 u1 a b : V3) (hne : u0 ≠ u1) (xx : V3)
    (hxx : xx ∈ convexHull ℝ ({a, b} : Set V3)) (_hk1 : ‖xx - u0‖ ≠ 0)
    (hcs : inner ℝ (xx - u0) (u1 - u0) = ‖xx - u0‖ * ‖u1 - u0‖) :
    b ∈ (affineSpan ℝ ({u0, u1, a} : Set V3) : Set V3) ∨
      a ∈ (affineSpan ℝ ({u0, u1, b} : Set V3) : Set V3) := by
  have hk2 : ‖u1 - u0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  set k1 := ‖xx - u0‖; set k2 := ‖u1 - u0‖
  have hlin : k2 • (xx - u0) = k1 • (u1 - u0) := inner_eq_norm_mul_iff_real.mp hcs
  obtain ⟨u, v, -, -, huv, hxuv⟩ := convexHull_pair (𝕜 := ℝ) a b ▸ hxx
  have hE : (k2 * u) • a + (k2 * v) • b = k1 • (u1 - u0) + k2 • u0 := by
    rw [← smul_smul, ← smul_smul, ← smul_add, hxuv, ← hlin]; module
  by_cases hv : v = 0
  · right
    have hu1 : u = 1 := by linarith
    refine p23_mem_affineSpan_triple u0 u1 b a (k1 / k2) 0 (smul_right_injective V3 hk2 ?_)
    simp only [smul_add, smul_smul, zero_smul, add_zero, mul_div_cancel₀ _ hk2]
    rw [hu1, hv, mul_one, mul_zero, zero_smul, add_zero] at hE
    rw [hE, add_comm]
  · left
    have hvne : k2 * v ≠ 0 := mul_ne_zero hk2 hv
    refine p23_mem_affineSpan_triple u0 u1 a b (k1 / (k2 * v)) (-(k2 * u) / (k2 * v))
      (smul_right_injective V3 hvne ?_)
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hvne]
    have hadd : (k2 * v) • u0 + (k2 * u) • u0 = k2 • u0 := by
      rw [← add_smul, show k2 * v + k2 * u = k2 * (u + v) by ring, huv, mul_one]
    have hbexp : (k2 * v) • b = k1 • (u1 - u0) + k2 • u0 - (k2 * u) • a := by rw [← hE]; module
    rw [hbexp, neg_smul, smul_sub]
    linear_combination (norm := module) -hadd

private theorem p23_hull4_f_lt_one {X Cst : Set V3} {u0 u1 a b : V3} (hne : u0 ≠ u1)
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) :
    inner ℝ (smallestAngleLine a b u0 u1 - u0) (u1 - u0) /
      (‖smallestAngleLine a b u0 u1 - u0‖ * ‖u1 - u0‖) < 1 := by
  have hu0K := p23_hull4_notIn_seg hspan hnn
  have hxmem := SMALLEST_ANGLE_IN_CONVEX_HULL a b u0 u1 (smallestAngleLine a b u0 u1) hne hu0K rfl
  have hk1p : 0 < ‖smallestAngleLine a b u0 u1 - u0‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hu0K (h ▸ hxmem))
  have hk2p : 0 < ‖u1 - u0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [div_lt_one (mul_pos hk1p hk2p)]
  refine (real_inner_le_norm _ _).lt_of_ne fun hcs => ?_
  rcases p23_collinear_core u0 u1 a b hne _ hxmem hk1p.ne' hcs with horr | horr
  · exact hnn (measure_mono_null Set.inter_subset_left (p23_coplanar_affineSpan_null
      (p23_coplanar_triple u0 u1 a) (hspan _ (mem_affineSpan (k := ℝ) (by simp))
        (mem_affineSpan (k := ℝ) (by simp)) (mem_affineSpan (k := ℝ) (by simp)) horr)))
  · exact hnn (measure_mono_null Set.inter_subset_left (p23_coplanar_affineSpan_null
      (p23_coplanar_triple u0 u1 b) (hspan _ (mem_affineSpan (k := ℝ) (by simp))
        (mem_affineSpan (k := ℝ) (by simp)) horr (mem_affineSpan (k := ℝ) (by simp)))))

private theorem p23_hull4_plane_dist_pos {X Cst : Set V3} {u0 u1 a b : V3}
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ (affineSpan ℝ ({u1, a, b} : Set V3)), ε ≤ dist u0 z := by
  have hclosed : IsClosed (affineSpan ℝ ({u1, a, b} : Set V3) : Set V3) :=
    (AffineSubspace.isClosed_direction_iff _).mp (Submodule.isClosed_of_finiteDimensional (𝕜 := ℝ)
      _)
  by_contra h0; push Not at h0
  have hmem : u0 ∈ closure (affineSpan ℝ ({u1, a, b} : Set V3) : Set V3) :=
    Metric.mem_closure_iff.mpr h0
  rw [hclosed.closure_eq] at hmem
  exact p23_hull4_notIn_plane hspan hnn hmem

/-! ## GT-4 wave: the `grutoti_region` B5-B7 extreme-data export kit -/

private theorem p23_rconeGt_cos_lt {u0 u1 z : V3} {d : ℝ} (hne : u0 ≠ u1)
    (hmem : z ∈ rconeGt u0 u1 d) :
    d < inner ℝ (z - u0) (u1 - u0) / (‖z - u0‖ * ‖u1 - u0‖) := by
  simp only [rconeGt, Set.mem_ofPred_eq, dist_eq_norm] at hmem
  rw [← inner_eq_dot] at hmem
  have hmem' : ‖z - u0‖ * ‖u1 - u0‖ * d < inner ℝ (z - u0) (u1 - u0) := hmem
  have hza : 0 < ‖z - u0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by simp [h] at hmem')
  have hdb : 0 < ‖u1 - u0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  exact (lt_div_iff₀ (mul_pos hza hdb)).mpr (by linarith)

private theorem p23_smallestAngle_cos {u0 u1 a b z : V3} (hne : u0 ≠ u1)
    (hu0K : u0 ∉ convexHull ℝ ({a, b} : Set V3)) (hzmem : z ∈ convexHull ℝ ({a, b} : Set V3)) :
    inner ℝ (z - u0) (u1 - u0) / (‖z - u0‖ * ‖u1 - u0‖) ≤
      inner ℝ (smallestAngleLine a b u0 u1 - u0) (u1 - u0) /
        (‖smallestAngleLine a b u0 u1 - u0‖ * ‖u1 - u0‖) := by
  rw [inner_eq_dot, inner_eq_dot]
  exact SMALLEST_ANGLE_LINE_PROPERTY a b u0 u1 (smallestAngleLine a b u0 u1) z hne hu0K rfl hzmem

/-- Unified finite-family extremal bounds for P1-P4 (`mcell 3` and `mcell 4`). -/
private theorem p23_hull4_fam_bounds {u0 u1 : V3} {C : Set V3}
    (hne : u0 ≠ u1) {c : ℝ} (hc1 : c < 1) {fam : Set (List V3)} (hfam : fam.Finite)
    (X : List V3 → Set V3) (a b : List V3 → V3)
    (hspan : ∀ ul ∈ fam, ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) →
      u1 ∈ (affineSpan ℝ S : Set V3) → a ul ∈ (affineSpan ℝ S : Set V3) →
      b ul ∈ (affineSpan ℝ S : Set V3) → X ul ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ∀ ul ∈ fam, ¬ nullSet (X ul ∩ C)) :
    (∃ d1 : ℝ, d1 < 1 ∧ ∀ ul ∈ fam,
      inner ℝ (smallestAngleLine (a ul) (b ul) u0 u1 - u0) (u1 - u0) /
        (‖smallestAngleLine (a ul) (b ul) u0 u1 - u0‖ * ‖u1 - u0‖) ≤ d1) ∧
    (∃ r1 : ℝ, 0 < r1 ∧ ∀ ul ∈ fam, ∀ z ∈ (affineSpan ℝ ({u1, a ul, b ul} : Set V3)),
      r1 ≤ dist u0 z) := by
  set f : List V3 → ℝ := fun ul =>
    inner ℝ (smallestAngleLine (a ul) (b ul) u0 u1 - u0) (u1 - u0) /
      (‖smallestAngleLine (a ul) (b ul) u0 u1 - u0‖ * ‖u1 - u0‖)
  constructor
  · by_cases hemp : fam = ∅
    · exact ⟨c, hc1, fun _ h => absurd h (hemp ▸ Set.notMem_empty _)⟩
    · obtain ⟨ul0, hul0, hmax⟩ := Set.exists_max_image fam f hfam (Set.nonempty_iff_ne_empty.mpr
      hemp)
      exact ⟨f ul0, p23_hull4_f_lt_one hne (hspan ul0 hul0) (hnn ul0 hul0), hmax⟩
  · by_cases hemp : fam = ∅
    · exact ⟨1 / 2, by norm_num, fun _ h => absurd h (hemp ▸ Set.notMem_empty _)⟩
    · have hex : ∀ ul : List V3, ∃ ε : ℝ, ul ∈ fam →
          0 < ε ∧ ∀ z ∈ (affineSpan ℝ ({u1, a ul, b ul} : Set V3)), ε ≤ dist u0 z := fun ul => by
        by_cases h : ul ∈ fam
        · obtain ⟨ε, hε0, hεle⟩ := p23_hull4_plane_dist_pos (hspan ul h) (hnn ul h)
          exact ⟨ε, fun _ => ⟨hε0, hεle⟩⟩
        · exact ⟨1 / 2, fun h' => absurd h' h⟩
      choose ε hε using hex
      obtain ⟨ul1, hul1, hmin⟩ := Set.exists_min_image fam ε hfam (Set.nonempty_iff_ne_empty.mpr
        hemp)
      exact ⟨ε ul1, (hε ul1 hul1).1, fun ul hul z hz => (hmin ul hul).trans ((hε ul hul).2 z hz)⟩

theorem p23_region_data_full (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) (_he : e = {u0, u1}) :
    ∃ c r d : ℝ, 0 < c ∧ c < 1 ∧ 0 < r ∧ r ≤ 1 ∧ 0 < d ∧ d < 1 ∧ c ≤ d ∧
      (∀ X : Set V3, X ∈ mcellSet V ∧ ¬nullSet (X ∩ grutotiConicCap u0 u1 r d) →
        ∃ k : ℕ, ∃ vl : List V3, 2 ≤ k ∧ barV V 3 vl ∧ X = mcell k V vl ∧
          truncateSimplex 1 vl = [u0, u1]) ∧
      hl [u0, u1] / Real.sqrt 2 ≤ d ∧
      (∀ x : V3, x ∈ rconeGt u0 u1 c → affGeAlt {u0} (voronoiList V [u0, u1]) x) ∧
      (∀ x : V3, x ∈ rconeGt u0 u1 c →
        x ∈ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2)) ∧
      (∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
        ¬nullSet (mcell 3 V vl ∩ grutotiConicCap u0 u1 r d) →
        (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, mxi V vl} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, mxi V vl} : Set V3), z ∉ rconeGt u0 u1 d) ∧
      (∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
        ¬nullSet (mcell 4 V vl ∩ grutotiConicCap u0 u1 r d) →
        (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, elV vl 3} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, elV vl 3} : Set V3), z ∉ rconeGt u0 u1 d) := by
  obtain ⟨c, hc0, hc1, hcW, hcHl⟩ := p23_region_exists_c V u0 u1 hs hp hu0 hu1 hne hhl
  have hbar := grutoti_barV V u0 u1 hs hp hu0 hu1 hne hhl
  set C : Set V3 := Metric.ball u0 1 ∩ rconeGt u0 u1 c
  have hB5 := p23_cover_C V u0 u1 hs hp hu0 hu1 hne c hcHl
    (p23_C_sub_rogers V u0 u1 hp hu0 hu1 hne hhl hs hbar c hcW)
  have hfam_fin := p23_family_finite V u0 u1 hp hs
  set famP3 : Set (List V3) := {vl | barV V 3 vl ∧ ¬ nullSet (mcell 3 V vl ∩ C) ∧ truncateSimplex 1
    vl = [u0, u1]}
  set famP4 : Set (List V3) := {vl | barV V 3 vl ∧ ¬ nullSet (mcell 4 V vl ∩ C) ∧ truncateSimplex 1
    vl = [u0, u1]}
  obtain ⟨⟨d1, hd1lt, hd1ub⟩, ⟨r3, hr3pos, hr3le⟩⟩ :=
    p23_hull4_fam_bounds (C := C) (fam := famP3) hne hc1 (hfam_fin.subset fun _ ⟨hb, _, htr⟩ => ⟨hb,
      htr⟩)
      (mcell 3 V) (fun ul => elV ul 2) (mxi V)
      (fun _ ⟨hb, _, htr⟩ => p23_mcell3_sub_span hb htr) (fun _ h => h.2.1)
  obtain ⟨⟨d2, hd2lt, hd2ub⟩, ⟨r4, hr4pos, hr4le⟩⟩ :=
    p23_hull4_fam_bounds (C := C) (fam := famP4) hne hc1 (hfam_fin.subset fun _ ⟨hb, _, htr⟩ => ⟨hb,
      htr⟩)
      (mcell 4 V) (fun ul => elV ul 2) (fun ul => elV ul 3)
      (fun _ ⟨hb, _, htr⟩ => p23_mcell4_sub_span hb htr) (fun _ h => h.2.1)
  set d := max c (max (hl [u0, u1] / Real.sqrt 2) (max d1 d2))
  set r := min (1 / 2) (min r3 r4)
  have hdd1 : d1 ≤ d := (le_max_left d1 d2).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hdd2 : d2 ≤ d := (le_max_right d1 d2).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hhl1 : hl [u0, u1] / Real.sqrt 2 < 1 := (div_lt_one (Real.sqrt_pos.mpr two_pos)).mpr hhl
  have hrLt1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hDC : grutotiConicCap u0 u1 r d ⊆ C := fun z ⟨hzball, hzr⟩ =>
    ⟨Metric.closedBall_subset_ball hrLt1 hzball, grutoti_rconeGt_subset u0 u1 c d (le_max_left _ _)
      hzr⟩
  have hgateC : ∀ (k : ℕ) (vl : List V3),
      ¬ nullSet (mcell k V vl ∩ grutotiConicCap u0 u1 r d) → ¬ nullSet (mcell k V vl ∩ C) :=
    fun _ _ hnnD h0 => hnnD (measure_mono_null (Set.inter_subset_inter_right _ hDC) h0)
  refine ⟨c, r, d, hc0, hc1, lt_min (by norm_num) (lt_min hr3pos hr4pos), hrLt1.le,
    hc0.trans_le (le_max_left _ _), max_lt hc1 (max_lt hhl1 (max_lt hd1lt hd2lt)),
    le_max_left _ _, fun X ⟨hX, hn⟩ => hB5 X hX fun h0 => hn (measure_mono_null
      (Set.inter_subset_inter_right _ hDC) h0),
    (le_max_left _ _).trans (le_max_right _ _), hcW, hcHl, ?_, ?_⟩
  · intro vl hb htr hnnD
    refine ⟨fun z hz => (min_le_right _ _).trans ((min_le_left _ _).trans
      (hr3le vl ⟨hb, hgateC 3 vl hnnD, htr⟩ z hz)), fun z hzhull hzrcone => ?_⟩
    have hprop := p23_smallestAngle_cos hne
      (p23_hull4_notIn_seg (p23_mcell3_sub_span hb htr) hnnD) hzhull
    linarith [p23_rconeGt_cos_lt hne hzrcone,
      (hd1ub vl ⟨hb, hgateC 3 vl hnnD, htr⟩).trans hdd1]
  · intro vl hb htr hnnD
    refine ⟨fun z hz => (min_le_right _ _).trans ((min_le_right _ _).trans
      (hr4le vl ⟨hb, hgateC 4 vl hnnD, htr⟩ z hz)), fun z hzhull hzrcone => ?_⟩
    have hprop := p23_smallestAngle_cos hne
      (p23_hull4_notIn_seg (p23_mcell4_sub_span hb htr) hnnD) hzhull
    linarith [p23_rconeGt_cos_lt hne hzrcone,
      (hd2ub vl ⟨hb, hgateC 4 vl hnnD, htr⟩).trans hdd2]

end Kepler.Text
end

/-! ### Section: `CapWedgeVol` -/
section
namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Conic-Cap Wedge Arm Kit (HOL `GRUTOTI` Volume Positivity) -/

/-- `truncateSimplex 1` of a list beginning with `[u0, u1]` is `[u0, u1]`. -/
theorem p23_trunc1_of_init {u0 u1 : V3} {zl : List V3}
    (h : initialSublist [u0, u1] zl) : truncateSimplex 1 zl = [u0, u1] := by
  obtain ⟨yl, hy⟩ := h
  have htr := p23_trunc_init_len 1 zl (by rw [hy]; simp)
  obtain ⟨y1, hy1⟩ := htr.1
  have h1 : zl.take 2 = truncateSimplex 1 zl := by
    conv_lhs => rw [hy1]
    rw [List.take_append_of_le_length (by omega), show (2 : ℕ) = (truncateSimplex 1 zl).length by
      omega,
      List.take_length]
  have h2 : zl.take 2 = [u0, u1] := by
    conv_lhs => rw [hy]
    rw [List.take_append_of_le_length (by norm_num), show (2 : ℕ) = [u0, u1].length from rfl,
      List.take_length]
  exact h1.symm.trans h2

private theorem p23_affGe_sub_affineSpan {s t S : Set V3} {u0 v : V3}
    (hu0 : u0 ∈ S) (hsub : s ∪ t ⊆ S) (hv : v ∈ affGe s t) :
    v ∈ (affineSpan ℝ S : Set V3) := by
  obtain ⟨f, hfin, hsum, -, hone⟩ := hv
  have h0 : u0 ∈ affineSpan ℝ S := mem_affineSpan (k := ℝ) hu0
  have hd : ∀ z ∈ S, (z - u0 : V3) ∈ (affineSpan ℝ S).direction :=
    fun z hz => AffineSubspace.vsub_mem_direction (mem_affineSpan (k := ℝ) hz) h0
  have key : v - u0 = ∑ z ∈ hfin.toFinset, f z • (z - u0) := by
    calc v - u0 = (∑ z ∈ hfin.toFinset, f z • z) - (∑ z ∈ hfin.toFinset, f z) • u0 := by
          rw [← hsum, hone, one_smul]
      _ = ∑ z ∈ hfin.toFinset, (f z • z - f z • u0) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      _ = ∑ z ∈ hfin.toFinset, f z • (z - u0) :=
          Finset.sum_congr rfl fun z _ => (smul_sub (f z) z u0).symm
  have hv2 : ((∑ z ∈ hfin.toFinset, f z • (z - u0)) +ᵥ u0) ∈ (affineSpan ℝ S : Set V3) :=
    AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (hd z (hsub (hfin.mem_toFinset.mp
        hz)))) h0
  rwa [show ((∑ z ∈ hfin.toFinset, f z • (z - u0)) +ᵥ u0) = v by
    rw [vadd_eq_add, add_comm, ← key]; simp] at hv2

theorem p23_mem_affineSpan_of_affGe {u0 u1 w v : V3}
    (hv : v ∈ affGe {u0, u1} {w}) : v ∈ (affineSpan ℝ ({u0, u1, w} : Set V3)) :=
  p23_affGe_sub_affineSpan (u0 := u0) (by simp) (fun _ h => by simp at h ⊢; tauto) hv

theorem p23_mem_plane_of_azim_eq {u0 u1 w1 w2 : V3} (hne : u0 ≠ u1)
    (hc1 : ¬ Collinear3 u0 u1 w1) (_hc2 : ¬ Collinear3 u0 u1 w2)
    (hz : azim u0 u1 w1 w2 = 0 ∨ azim u0 u1 w1 w2 = Real.pi) :
    w2 ∈ (affineSpan ℝ ({u0, u1, w1} : Set V3)) := by
  obtain ⟨f1, f2, f3, hf, halign⟩ := exists_on3_eq_smul (u1 - u0) (sub_ne_zero.mpr hne.symm)
  obtain ⟨h1c, h2c, hframe⟩ := (azim_master u0 u1 w1 w2).2.2
  obtain ⟨psi, r1, r2, h1v, h2v, hr1p, -⟩ :=
    hframe f1 f2 f3 hf (by rw [dist_eq_norm]; exact halign) hne.symm
  have hr1ne : r1 ≠ 0 := (hr1p hc1).ne'
  rcases hz with hz | hz
  · rw [hz, add_zero] at h2v
    refine p23_mem_affineSpan_triple u0 u1 w1 w2 (h2c - (r2 / r1) * h1c) (r2 / r1) ?_
    have h3 : w2 - u0 = (h2c - (r2 / r1) * h1c) • (u1 - u0) + (r2 / r1) • (w1 - u0) := by
      rw [h2v, h1v, smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc,
        div_mul_cancel₀ _ hr1ne]; module
    rw [show w2 = w2 - u0 + u0 from (sub_add_cancel w2 u0).symm, h3]; abel
  · rw [hz, Real.cos_add_pi, Real.sin_add_pi] at h2v
    refine p23_mem_affineSpan_triple u0 u1 w1 w2 (h2c + (r2 / r1) * h1c) (-(r2 / r1)) ?_
    have h3 : w2 - u0 = (h2c + (r2 / r1) * h1c) • (u1 - u0) + (-(r2 / r1)) • (w1 - u0) := by
      rw [h2v, h1v, smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc,
        show (-(r2 / r1)) * r1 = -r2 by field_simp [hr1ne]]; module
    rw [show w2 = w2 - u0 + u0 from (sub_add_cancel w2 u0).symm, h3]; abel

private theorem p23_affGt_pair_symm {u0 u1 w1 w2 v : V3}
    (hv : v ∈ affGt {u0, u1} {w1, w2}) : v ∈ affGt {u0, u1} {w2, w1} := by
  simpa only [Set.pair_comm w1 w2] using hv

theorem p23_affGt_sub_affGe (s t : Set V3) : affGt s t ⊆ affGe s t :=
  fun _ ⟨f, hfin, hsum, hpos, hone⟩ => ⟨f, hfin, hsum, fun w hw => (hpos w hw).le, hone⟩

private theorem p23_affGe_drop_zero {u0 u1 w1 w2 v : V3} {f : V3 → ℝ}
    {hfin : (({u0, u1} : Set V3) ∪ {w1, w2}).Finite}
    (hsum : v = ∑ z ∈ hfin.toFinset, f z • z) (hone : ∑ z ∈ hfin.toFinset, f z = 1)
    (hw1 : 0 ≤ f w1) (hw2z : f w2 = 0) : v ∈ affGe {u0, u1} {w1} := by
  have hfin1 : (({u0, u1} : Set V3) ∪ {w1}).Finite := Set.toFinite _
  have hsubF : hfin1.toFinset ⊆ hfin.toFinset := fun z hz =>
    hfin.mem_toFinset.mpr (by have := hfin1.mem_toFinset.mp hz; simp at this ⊢; tauto)
  have hzero : ∀ z ∈ hfin.toFinset, z ∉ hfin1.toFinset → f z = 0 := fun z hz1 hz2 => by
    have h1 := hfin.mem_toFinset.mp hz1
    have h2 : z ∉ ({u0, u1} : Set V3) ∪ {w1} := fun h => hz2 (hfin1.mem_toFinset.mpr h)
    have : z = w2 := by simp at h1 h2; tauto
    exact this ▸ hw2z
  refine ⟨f, hfin1,
    hsum.trans (Finset.sum_subset hsubF fun z h1 h2 => by simp [hzero z h1 h2]).symm,
    fun w hw => (Set.mem_singleton_iff.mp hw) ▸ hw1,
    (Finset.sum_subset hsubF fun z h1 h2 => hzero z h1 h2).trans hone⟩

private theorem p23_affGe_split {u0 u1 w1 w2 v : V3}
    (hv : v ∈ affGe {u0, u1} {w1, w2}) (h0 : ¬ (v ∈ affGt {u0, u1} {w1, w2})) :
    v ∈ affGe {u0, u1} {w1} ∨ v ∈ affGe {u0, u1} {w2} := by
  obtain ⟨f, hfin, hsum, hpos, hone⟩ := hv
  by_cases hp1 : 0 < f w1
  · by_cases hp2 : 0 < f w2
    · exact absurd ⟨f, hfin, hsum, fun w hw => by
        rcases (Set.mem_insert_iff).mp hw with rfl | h
        · exact hp1
        · exact (Set.mem_singleton_iff.mp h) ▸ hp2, hone⟩ h0
    · exact Or.inl (p23_affGe_drop_zero hsum hone hp1.le
        (le_antisymm (not_lt.mp hp2) (hpos w2 (by simp))))
  · have hfin' : (({u0, u1} : Set V3) ∪ {w2, w1}).Finite := Set.pair_comm w1 w2 ▸ hfin
    have hEq : hfin'.toFinset = hfin.toFinset := Finset.coe_injective
      (by simp [Set.pair_comm w1 w2])
    exact Or.inr (p23_affGe_drop_zero (hfin := hfin') (hEq ▸ hsum) (hEq ▸ hone)
      (hpos w2 (by simp)) (le_antisymm (not_lt.mp hp1) (hpos w1 (by simp))))

theorem p23_cap_sub_rconeGe2 {u0 u1 : V3} {r d a : ℝ}
    (h2 : 2 ≤ dist u0 u1) (hr1 : r ≤ 1) (hd : 0 < d) (hda : a ≤ d)
    (ha0 : 0 ≤ a) (_ha1 : a < 1) :
    grutotiConicCap u0 u1 r d ⊆ rconeGe u0 u1 a ∩ rconeGe u1 u0 a := by
  rintro x ⟨hxb, hxc⟩
  have hxb' : dist x u0 ≤ r := hxb
  have hxc' : (x - u0) ⬝ᵥ (u1 - u0) > dist x u0 * dist u1 u0 * d := hxc
  have hwn : ‖u1 - u0‖ = dist u0 u1 := (norm_sub_rev u1 u0).trans (dist_eq_norm u0 u1).symm
  have hwn' : ‖u1 - u0‖ = dist u1 u0 := hwn.trans (dist_comm u0 u1)
  have hpos : 0 < ‖u1 - u0‖ := by linarith
  have hX : ‖x - u0‖ ≤ 1 := (dist_eq_norm x u0).symm.trans_le (hxb'.trans hr1)
  refine ⟨(mul_le_mul_of_nonneg_left hda (mul_nonneg dist_nonneg dist_nonneg)).trans hxc'.le, ?_⟩
  show dist x u1 * dist u0 u1 * a ≤ (x - u1) ⬝ᵥ (u0 - u1)
  rw [← inner_eq_dot]
  have hxcw : 0 < inner ℝ (x - u0) (u1 - u0) :=
    (mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) hd.le).trans_lt (inner_eq_dot _ _ ▸ hxc')
  have hwW : inner ℝ (u1 - u0) (u1 - u0) = ‖u1 - u0‖ * ‖u1 - u0‖ := real_inner_self_eq_norm_mul_norm
    _
  have hwWpos : 0 < inner ℝ (u1 - u0) (u1 - u0) := by rw [hwW]; positivity
  set t := inner ℝ (x - u0) (u1 - u0) / inner ℝ (u1 - u0) (u1 - u0)
  set y := u0 + t • (u1 - u0)
  have hAeq : inner ℝ (x - u0) (u1 - u0) = t * inner ℝ (u1 - u0) (u1 - u0) :=
    (div_mul_cancel₀ _ hwWpos.ne').symm
  have htpos : 0 < t := div_pos hxcw hwWpos
  have hdot : inner ℝ (x - y) (u1 - u0) = 0 := by
    rw [show x - y = (x - u0) - t • (u1 - u0) by simp only [y]; abel,
      inner_sub_left, real_inner_smul_left, ← hAeq, sub_self]
  have hny0 : ‖y - u0‖ = t * ‖u1 - u0‖ := by
    rw [show y - u0 = t • (u1 - u0) by simp only [y]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos
      htpos]
  have py1 : ‖x - u0‖ ^ 2 = ‖y - u0‖ ^ 2 + ‖x - y‖ ^ 2 := by
    have hC : inner ℝ (y - u0) (x - y) = 0 := by
      rw [show y - u0 = t • (u1 - u0) by simp only [y]; abel, real_inner_smul_left, real_inner_comm,
        hdot, mul_zero]
    rw [show x - u0 = (y - u0) + (x - y) by abel, norm_add_pow_two_real, hC]; ring
  have py2 : ‖x - u1‖ ^ 2 = ‖y - u1‖ ^ 2 + ‖x - y‖ ^ 2 := by
    have hC2 : inner ℝ (y - u1) (x - y) = 0 := by
      rw [show y - u1 = (t - 1) • (u1 - u0) by simp only [y]; module,
        real_inner_smul_left, real_inner_comm, hdot, mul_zero]
    rw [show x - u1 = (y - u1) + (x - y) by abel, norm_add_pow_two_real, hC2]; ring
  have htu1 : t ≤ 1 := by
    have hcs := real_inner_le_norm (x - u0) (u1 - u0)
    rw [hAeq, hwW] at hcs; nlinarith only [hcs, hX, hpos, h2, hwn]
  have hYge : ‖x - u0‖ ≤ ‖x - u1‖ := by
    have htri := dist_triangle u0 x u1
    rw [dist_comm u0 x] at htri; rw [← dist_eq_norm, ← dist_eq_norm]; linarith only [htri, h2, hxb',
      hr1]
  have hYge2 : ‖y - u0‖ ^ 2 ≤ ‖y - u1‖ ^ 2 := by
    have hX2 : ‖x - u0‖ ^ 2 ≤ ‖x - u1‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (x - u0)) hYge 2
    linarith only [py1, py2, hX2]
  have hsharp : a * ‖x - u0‖ < ‖y - u0‖ := by
    have h1 : ‖x - u0‖ * ‖u1 - u0‖ * a < t * (‖u1 - u0‖ * ‖u1 - u0‖) := by
      rw [← hwW, ← hAeq, inner_eq_dot, ← dist_eq_norm, hwn']
      exact (mul_le_mul_of_nonneg_left hda (mul_nonneg dist_nonneg dist_nonneg)).trans_lt hxc'
    rw [hny0]; nlinarith only [h1, hpos]
  have hchain : a * ‖x - u1‖ ≤ ‖y - u1‖ := by
    have hsq1 : (a * ‖x - u0‖) ^ 2 < ‖y - u0‖ ^ 2 :=
      pow_lt_pow_left₀ hsharp (mul_nonneg ha0 (norm_nonneg (x - u0))) two_ne_zero
    have hfin : (a * ‖x - u1‖) ^ 2 < ‖y - u1‖ ^ 2 := by
      have ha21 : 0 < 1 - a ^ 2 := by nlinarith only [ha0, _ha1]
      nlinarith only [py1, py2, hYge2, hsq1, ha21]
    exact ((sq_lt_sq₀ (mul_nonneg ha0 (norm_nonneg (x - u1))) (norm_nonneg (y - u1))).mp hfin).le
  have hdott : inner ℝ (x - u1) (u0 - u1) = ‖y - u1‖ * ‖u1 - u0‖ := by
    have hC3 : inner ℝ (x - y) (u0 - u1) = 0 := by
      rw [show u0 - u1 = -(u1 - u0) by abel, inner_neg_right, hdot, neg_zero]
    rw [show x - u1 = (y - u1) + (x - y) by abel, inner_add_left, hC3, add_zero,
      show y - u1 = (t - 1) • (u1 - u0) by simp only [y]; module,
      real_inner_smul_left, show u0 - u1 = -(u1 - u0) by abel, inner_neg_right, hwW,
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith only [htu1] : t - 1 ≤ 0)]
    ring
  change dist x u1 * dist u0 u1 * a ≤ inner ℝ (x - u1) (u0 - u1)
  rw [← hwn, hdott, dist_eq_norm]
  nlinarith only [hchain, norm_nonneg (u1 - u0)]

theorem p23_vol_D_inter_affGe (u0 u1 w1 w2 : V3) (r d : ℝ)
    (_hr : 0 < r) (hd : 0 < d) (_hd1 : d < 1)
    (hc1 : ¬ Collinear3 u0 u1 w1) (hc2 : ¬ Collinear3 u0 u1 w2)
    (hpl : w2 ∉ (affineSpan ℝ ({u0, u1, w1} : Set V3))) :
    volume.real ((affGe {u0, u1} {w1, w2} : Set V3) ∩ grutotiConicCap u0 u1 r d)
      = volume.real (grutotiConicCap u0 u1 r d) * dihV u0 u1 w1 w2 / (2 * Real.pi) := by
  have hne : u0 ≠ u1 := fun h => hc1 (h ▸ collinear3_of_eq rfl)
  have hθ0 : azim u0 u1 w1 w2 ≠ 0 := fun h => hpl (p23_mem_plane_of_azim_eq hne hc1 hc2 (Or.inl h))
  have hθπ : azim u0 u1 w1 w2 ≠ Real.pi := fun h => hpl (p23_mem_plane_of_azim_eq hne hc1 hc2
    (Or.inr h))
  set D := grutotiConicCap u0 u1 r d
  have hP1 : volume (D ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3) : Set V3)) = 0 :=
    p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 w1) Set.inter_subset_right
  have hP2 : volume (D ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3) : Set V3)) = 0 :=
    p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 w2) Set.inter_subset_right
  have hvol_eq : ∀ W : Set V3, (∀ z, z ∈ affGt {u0, u1} {w1, w2} ↔ z ∈ W) →
      volume.real ((affGe {u0, u1} {w1, w2} : Set V3) ∩ D) = volume.real (D ∩ W) := fun W hiff => by
    have hsub : D ∩ (affGe {u0, u1} {w1, w2} : Set V3) ⊆ (D ∩ W) ∪
        ((D ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3))) ∪ (D ∩ (affineSpan ℝ ({u0, u1, w2} : Set
          V3)))) := by
      rintro z ⟨hzD, hzL⟩
      by_cases hzgt : z ∈ affGt {u0, u1} {w1, w2}
      · exact Or.inl ⟨hzD, (hiff z).mp hzgt⟩
      · rcases p23_affGe_split hzL hzgt with h | h
        · exact Or.inr (Or.inl ⟨hzD, p23_mem_affineSpan_of_affGe h⟩)
        · exact Or.inr (Or.inr ⟨hzD, p23_mem_affineSpan_of_affGe h⟩)
    have hAB : volume (D ∩ (affGe {u0, u1} {w1, w2} : Set V3)) ≤ volume (D ∩ W) := by
      have hBC0 : volume ((D ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3))) ∪
          (D ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3)))) = 0 :=
        le_antisymm ((measure_union_le _ _).trans (by rw [hP1, hP2, add_zero])) (by simp)
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hBC0, add_zero]))
    have hBA : volume (D ∩ W) ≤ volume (D ∩ (affGe {u0, u1} {w1, w2} : Set V3)) :=
      measure_mono fun z ⟨hzD, hzW⟩ => ⟨hzD, p23_affGt_sub_affGe _ _ ((hiff z).mpr hzW)⟩
    rw [Set.inter_comm, Measure.real_def, Measure.real_def, le_antisymm hAB hBA]
  rcases lt_or_ge (azim u0 u1 w1 w2) Real.pi with hθ | hθ
  · have hθpos : 0 < azim u0 u1 w1 w2 := (azim_nonneg u0 u1 w1 w2).lt_of_ne' hθ0
    have hw : wedge u0 u1 w1 w2 = affGt {u0, u1} {w1, w2} := wedge_eq_affGt hc1 hc2 hθpos hθ
    have hsame : volume.real (D ∩ wedge u0 u1 w1 w2) =
        volume.real D * azim u0 u1 w1 w2 / (2 * Real.pi) :=
      volumeConicCapWedge u0 u1 w1 w2 r d hd hc1 hc2
    rw [hvol_eq (wedge u0 u1 w1 w2) (fun z => by rw [hw]), hsame, azim_dihv_same hc1 hc2 hθ]
  · have hθ' : azim u0 u1 w2 w1 = 2 * Real.pi - azim u0 u1 w1 w2 := by
      simpa [hθ0] using AZIM_COMPL_EXT u0 u1 w1 w2
    have hθ'pos : 0 < azim u0 u1 w2 w1 := by linarith [azim_lt_two_pi u0 u1 w1 w2]
    have hθ'lt : azim u0 u1 w2 w1 < Real.pi := by linarith [hθ.lt_of_ne' hθπ]
    have hw : wedge u0 u1 w2 w1 = affGt {u0, u1} {w2, w1} := wedge_eq_affGt hc2 hc1 hθ'pos hθ'lt
    have hsame : volume.real (D ∩ wedge u0 u1 w2 w1) =
        volume.real D * azim u0 u1 w2 w1 / (2 * Real.pi) :=
      volumeConicCapWedge u0 u1 w2 w1 r d hd hc2 hc1
    rw [hvol_eq (wedge u0 u1 w2 w1) (fun z => by rw [hw]; exact ⟨p23_affGt_pair_symm,
      p23_affGt_pair_symm⟩),
      hsame, hθ', show 2 * Real.pi - azim u0 u1 w1 w2 = dihV u0 u1 w1 w2 by linarith
        [azim_dihv_compl hc1 hc2 hθ]]

/-! ## GT-3f lane: the k = 2/3/4 arm-closing kit (2026-10-08) -/

theorem p23_affGe_mem_affineSpan2 {u0 u1 w1 w2 v : V3}
    (hv : v ∈ affGe {u0, u1} {w1, w2}) :
    v ∈ (affineSpan ℝ ({u0, u1, w1, w2} : Set V3)) :=
  p23_affGe_sub_affineSpan (u0 := u0) (by simp) (fun _ h => by simp at h ⊢; tauto) hv

theorem p23_quartet_nondeg {u0 u1 w1 w2 : V3} {T : Set V3} (hu01 : u0 ≠ u1)
    (hT : T ⊆ (affineSpan ℝ ({u0, u1, w1, w2} : Set V3))) (hne : volume T ≠ 0) :
    ¬Collinear3 u0 u1 w1 ∧ ¬Collinear3 u0 u1 w2 ∧ w1 ≠ w2 ∧
      w2 ∉ (affineSpan ℝ ({u0, u1, w1} : Set V3)) := by
  have hcop : ¬ Coplanar ℝ ({u0, u1, w1, w2} : Set V3) := fun hcp =>
    hne (p23_coplanar_affineSpan_null hcp hT)
  have hcol_plane : ∀ {a b : V3}, Collinear3 u0 u1 a →
      a ∈ (affineSpan ℝ ({u0, u1, b} : Set V3) : Set V3) := fun {a b} hcl => by
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hu01.symm).mp hcl
    exact p23_mem_affineSpan_triple u0 u1 b a c 0 (by rw [show a = u0 + (a - u0) by abel, hc];
      module)
  have hkill : w2 ∈ (affineSpan ℝ ({u0, u1, w1} : Set V3) : Set V3) → False :=
    fun hmem => hcop (Coplanar.subset (fun z hz => by
      rcases (by simpa using hz : z = u0 ∨ z = u1 ∨ z = w1 ∨ z = w2) with rfl | rfl | rfl | rfl
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact hmem) (p23_coplanar_affineSpan_triple u0 u1 w1))
  refine ⟨fun hcl => hcop (Coplanar.subset (fun z hz => by
      rcases (by simpa using hz : z = u0 ∨ z = u1 ∨ z = w1 ∨ z = w2) with rfl | rfl | rfl | rfl
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact hcol_plane hcl
      · exact mem_affineSpan (k := ℝ) (by simp)) (p23_coplanar_affineSpan_triple u0 u1 w2)),
    fun hcl => hkill (hcol_plane hcl),
    fun hww => hkill (hww ▸ mem_affineSpan (k := ℝ) (by simp)),
    hkill⟩

private theorem p23_angleMono {e v : V3} {t : ℝ} (hve : 0 < inner ℝ v e)
    (hu : t • e + v ≠ 0) (ht : t ≤ 0) :
    inner ℝ (t • e + v) e / ‖t • e + v‖ ≤ inner ℝ v e / ‖v‖ := by
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr fun h => by simp [h] at hve
  have hup : 0 < ‖t • e + v‖ := norm_pos_iff.mpr hu
  have hue : inner ℝ (t • e + v) e = inner ℝ v e + t * inner ℝ e e := by
    rw [inner_add_left, real_inner_smul_left]; ring
  have hDu : inner ℝ (t • e + v) (t • e + v) =
      inner ℝ v v + 2 * t * inner ℝ v e + t * t * inner ℝ e e := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm e v]; ring
  by_cases huepos : 0 < inner ℝ (t • e + v) e
  · have hcs : 0 ≤ inner ℝ e e * (‖v‖ * ‖v‖) - inner ℝ v e * inner ℝ v e := by
      have ⟨h1a, h1b⟩ := abs_le.mp (abs_real_inner_le_norm v e)
      rw [real_inner_self_eq_norm_mul_norm e]; nlinarith only [h1a, h1b, norm_nonneg v, norm_nonneg
        e]
    have h2p : 0 < 2 * inner ℝ v e + t * inner ℝ e e := by linarith only [hve, hue, huepos]
    have hrhs : 0 ≤ (-t) * (2 * inner ℝ v e + t * inner ℝ e e) *
        (inner ℝ e e * (‖v‖ * ‖v‖) - inner ℝ v e * inner ℝ v e) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr ht) h2p.le) hcs
    have hkey : (inner ℝ v e * inner ℝ v e) * (‖t • e + v‖ * ‖t • e + v‖) -
        (inner ℝ v e + t * inner ℝ e e) * (inner ℝ v e + t * inner ℝ e e) * (‖v‖ * ‖v‖) =
        (-t) * (2 * inner ℝ v e + t * inner ℝ e e) *
          (inner ℝ e e * (‖v‖ * ‖v‖) - inner ℝ v e * inner ℝ v e) := by
      rw [← real_inner_self_eq_norm_mul_norm (t • e + v), ← real_inner_self_eq_norm_mul_norm v,
        hDu]; ring
    have hfinal : (inner ℝ v e + t * inner ℝ e e) * ‖v‖ ≤ inner ℝ v e * ‖t • e + v‖ := by
      have hsq : ((inner ℝ v e + t * inner ℝ e e) * ‖v‖) ^ 2 ≤ (inner ℝ v e * ‖t • e + v‖) ^ 2 := by
        nlinarith only [hkey, hrhs]
      exact (sq_le_sq₀ (mul_pos (hue ▸ huepos) hvp).le (mul_nonneg hve.le (norm_nonneg _))).mp hsq
    rw [hue, div_le_iff₀ hup, div_mul_eq_mul_div, le_div_iff₀ hvp]; exact hfinal
  · exact ((div_le_iff₀ hup).mpr (by linarith)).trans (div_pos hve hvp).le

private theorem p23_fan_cap_sub_hull4 {u0 u1 w1 w2 : V3} {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d)
    (hc1 : ¬ Collinear3 u0 u1 w1) (hc2 : ¬ Collinear3 u0 u1 w2) (hw12 : w1 ≠ w2)
    (hface : ∀ z ∈ (affineSpan ℝ ({u1, w1, w2} : Set V3)), r ≤ dist u0 z)
    (hcone : ∀ z ∈ convexHull ℝ ({w1, w2} : Set V3), z ∉ rconeGt u0 u1 d)
    {x : V3} (hxfan : x ∈ affGe {u0, u1} {w1, w2})
    (hxcap : x ∈ grutotiConicCap u0 u1 r d) :
    x ∈ convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
  have hu01 : u0 ≠ u1 := fun h => hc1 (h ▸ collinear3_of_eq rfl)
  have hplane : u0 ∉ (affineSpan ℝ ({u1, w1, w2} : Set V3)) := fun hm => by
    have := hface u0 hm; rw [dist_self] at this; linarith
  have hu0w1 : u0 ≠ w1 := fun h => hplane (h ▸ mem_affineSpan (k := ℝ) (by simp))
  have hu0w2 : u0 ≠ w2 := fun h => hplane (h ▸ mem_affineSpan (k := ℝ) (by simp))
  have hu1w1 : u1 ≠ w1 := fun h => hc1 (h ▸ collinear3_pair_right rfl)
  have hu1w2 : u1 ≠ w2 := fun h => hc2 (h ▸ collinear3_pair_right rfl)
  obtain ⟨f, hfin, hsum, hfpos, hone⟩ := hxfan
  have hFeq : hfin.toFinset = ({u0, u1, w1, w2} : Finset V3) := Finset.ext fun z => by
    rw [hfin.mem_toFinset]; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hFeq] at hsum hone
  have hxv : x = f u0 • u0 + f u1 • u1 + f w1 • w1 + f w2 • w2 := by
    rw [hsum, show ({u0, u1, w1, w2} : Finset V3) = insert u0 (insert u1 (insert w1 {w2})) from rfl,
      Finset.sum_insert (by simp [hu01, hu0w1, hu0w2]), Finset.sum_insert (by simp [hu1w1, hu1w2]),
      Finset.sum_insert (by simp [hw12]), Finset.sum_singleton]; abel
  have hone4 : f u0 + f u1 + f w1 + f w2 = 1 := by
    rw [← hone, show ({u0, u1, w1, w2} : Finset V3) = insert u0 (insert u1 (insert w1 {w2})) from
      rfl,
      Finset.sum_insert (by simp [hu01, hu0w1, hu0w2]), Finset.sum_insert (by simp [hu1w1, hu1w2]),
      Finset.sum_insert (by simp [hw12]), Finset.sum_singleton]; ring
  have hs2p : 0 ≤ f w1 := hfpos w1 (by simp)
  have hs3p : 0 ≤ f w2 := hfpos w2 (by simp)
  have hxball : dist x u0 ≤ r := hxcap.1
  by_cases ht0 : 0 ≤ f u0
  · by_cases ht1 : 0 ≤ f u1
    · rw [CONVEX_HULL_4]; exact ⟨f u0, f u1, f w1, f w2, ht0, ht1, hs2p, hs3p, hone4, hxv⟩
    · have hcgt : dist x u0 * dist u1 u0 * d < inner ℝ (x - u0) (u1 - u0) := inner_eq_dot _ _ ▸
      hxcap.2
      have hdotpos : 0 < inner ℝ (x - u0) (u1 - u0) :=
        (mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) hd.le).trans_lt hcgt
      have hxu0ne : x - u0 ≠ 0 := fun h0 => by simp [h0] at hdotpos
      have hsub : x - u0 = f u1 • (u1 - u0) + f w1 • (w1 - u0) + f w2 • (w2 - u0) := by
        rw [hxv, show f u0 = 1 - (f u1 + f w1 + f w2) by linarith]; module
      have hB0 : 0 ≤ inner ℝ (u1 - u0) (u1 - u0) := real_inner_self_nonneg
      have haxis_contra : x - u0 = f u1 • (u1 - u0) → False := fun h => by
        rw [h, real_inner_smul_left] at hdotpos
        exact not_le_of_gt hdotpos (mul_nonpos_of_nonpos_of_nonneg (not_le.mp ht1).le hB0)
      rcases eq_or_lt_of_le (add_nonneg hs2p hs3p) with hl0 | hlampos
      · exact False.elim (haxis_contra (by
          rw [hsub, show f w1 = 0 by linarith, show f w2 = 0 by linarith]; simp))
      · set lam := f w1 + f w2
        set z : V3 := (f w1 / lam) • w1 + (f w2 / lam) • w2
        have hzconv : z ∈ convexHull ℝ ({w1, w2} : Set V3) := by
          rw [convexHull_pair]
          exact ⟨f w1 / lam, f w2 / lam, div_nonneg hs2p hlampos.le, div_nonneg hs3p hlampos.le,
            by rw [← add_div, div_self hlampos.ne'], rfl⟩
        have hsubz : x - u0 = f u1 • (u1 - u0) + lam • (z - u0) := by
          rw [hsub, show lam • (z - u0) = f w1 • (w1 - u0) + f w2 • (w2 - u0) by
            simp only [z, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hlampos.ne', lam];
              module]
          abel
        have hvdot : 0 < inner ℝ (lam • (z - u0)) (u1 - u0) := by
          have h2 : inner ℝ (x - u0) (u1 - u0) =
              f u1 * inner ℝ (u1 - u0) (u1 - u0) + inner ℝ (lam • (z - u0)) (u1 - u0) := by
            rw [hsubz, inner_add_left, real_inner_smul_left]
          linarith only [h2, hdotpos, mul_nonpos_of_nonpos_of_nonneg (not_le.mp ht1).le hB0]
        have hmono := p23_angleMono (e := u1 - u0) (v := lam • (z - u0)) (t := f u1)
          hvdot (hsubz ▸ hxu0ne) (not_le.mp ht1).le
        have hscale : inner ℝ (lam • (z - u0)) (u1 - u0) / ‖lam • (z - u0)‖ =
            inner ℝ (z - u0) (u1 - u0) / ‖z - u0‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlampos, real_inner_smul_left,
            mul_div_mul_left _ _ hlampos.ne']
        have hcapdiv : dist u1 u0 * d < inner ℝ (x - u0) (u1 - u0) / ‖x - u0‖ := by
          rw [lt_div_iff₀ (norm_pos_iff.mpr hxu0ne), ← dist_eq_norm]; linarith
        by_cases hz0 : z - u0 = 0
        · exact False.elim (haxis_contra (by rw [hsubz, hz0]; simp))
        · have hznd : inner ℝ (z - u0) (u1 - u0) ≤ dist z u0 * dist u1 u0 * d :=
            (inner_eq_dot (z - u0) (u1 - u0)).symm ▸ not_lt.mp (hcone z hzconv)
          have hzdiv : inner ℝ (z - u0) (u1 - u0) / ‖z - u0‖ ≤ dist u1 u0 * d := by
            rw [div_le_iff₀ (norm_pos_iff.mpr hz0), ← dist_eq_norm]; linarith
          rw [← hsubz, hscale] at hmono; linarith
  · set s := 1 - f u0
    have hs1 : 1 < s := by linarith
    have hspos : 0 < s := by linarith
    set y : V3 := (f u1 / s) • u1 + (f w1 / s) • w1 + (f w2 / s) • w2
    have hyspan : y ∈ (affineSpan ℝ ({u1, w1, w2} : Set V3)) :=
      p23_mem_affineSpan_triple u1 w1 w2 y (f w1 / s) (f w2 / s) <| by
        have hc : (1 : ℝ) - f w1 / s - f w2 / s = f u1 / s := by field_simp [hspos.ne']; linarith
        simp only [y]; rw [show u1 + (f w1 / s) • (w1 - u1) + (f w2 / s) • (w2 - u1) =
          (1 - f w1 / s - f w2 / s) • u1 + (f w1 / s) • w1 + (f w2 / s) • w2 by module, hc]
    have hyx : x - u0 = s • (y - u0) := by
      have hfu0 : f u0 = 1 - s := by linarith
      simp only [y, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hspos.ne', hxv, hfu0]; module
    have hdistxy : dist x u0 = s * dist u0 y := by
      rw [dist_eq_norm, hyx, norm_smul, Real.norm_eq_abs, abs_of_pos hspos, dist_eq_norm,
        norm_sub_rev]
    nlinarith only [hdistxy, hxball, hs1, hr, hface y hyspan]

theorem p23_hull_arm_eq {u0 u1 w1 w2 : V3} {r d : ℝ} {T : Set V3}
    (hr : 0 < r) (hd : 0 < d) (hd1 : d < 1) (hu01 : u0 ≠ u1)
    (hT : T = convexHull ℝ ({u0, u1, w1, w2} : Set V3))
    (hTnn : ¬ nullSet (T ∩ grutotiConicCap u0 u1 r d))
    (hface : ∀ z ∈ (affineSpan ℝ ({u1, w1, w2} : Set V3)), r ≤ dist u0 z)
    (hcone : ∀ z ∈ convexHull ℝ ({w1, w2} : Set V3), z ∉ rconeGt u0 u1 d) :
    volume.real (T ∩ grutotiConicCap u0 u1 r d)
      = volume.real (grutotiConicCap u0 u1 r d) * dihV u0 u1 w1 w2 / (2 * Real.pi) := by
  have hvolT : volume T ≠ 0 := fun h0 => hTnn (measure_mono_null Set.inter_subset_left h0)
  have hsub : T ⊆ (affineSpan ℝ ({u0, u1, w1, w2} : Set V3)) :=
    hT ▸ convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)
  obtain ⟨hc1, hc2, hw12, hpl⟩ := p23_quartet_nondeg hu01 hsub hvolT
  have heq : T ∩ grutotiConicCap u0 u1 r d =
      (affGe {u0, u1} {w1, w2} : Set V3) ∩ grutotiConicCap u0 u1 r d :=
    le_antisymm
      (Set.inter_subset_inter (hT ▸ CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 w1 w2) subset_rfl)
      (fun _ ⟨hzL, hzD⟩ => ⟨hT ▸ p23_fan_cap_sub_hull4 hr hd hc1 hc2 hw12 hface hcone hzL hzD, hzD⟩)
  rw [heq, p23_vol_D_inter_affGe u0 u1 w1 w2 r d hr hd hd1 hc1 hc2 hpl]

theorem p23_elV0 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : elV vl 0 = u0 := by
  have h := p23_hdV_eq_u0 hvl; cases vl <;> simpa [hdV, elV, List.headD] using h

theorem p23_elV1 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : elV vl 1 = u1 := by
  have h := p23_hdTail_eq_u1 hvl
  rcases vl with _ | ⟨a, _ | ⟨b, t'⟩⟩ <;> simpa [hdV, elV, List.tail, List.headD] using h

end Kepler.Text
end
