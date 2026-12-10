/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Group
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.Gluing
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.TietzeExtension
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart02

/-!
# Complete metric biconnected space theorems (part 4)

Consolidated module combining the following components:
- `CompleteBiconnectedMetricAmalgam`: Metric amalgams along a common core
- `CompleteBiconnectedMetricAmalgamMaps`: Maps and fibers of metric amalgams
- `CompleteBiconnectedMetricAmalgamConnected`: Connected finite punctures of a metric amalgam
- `CompleteBiconnectedMetricAmalgamNonseparable`: Nonseparability of an uncountable metric
  amalgam
- `CompleteBiconnectedMetricAmalgamNormalize`: Normalizing complete metrics at a closed discrete
  port set
- `CompleteBiconnectedMetricAmalgamPadding`: Padding a bounded piece by its missing core labels
- `CompleteBiconnectedThinSeedData`: Completed-row data for the thin Polish seed

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

universe u v w

/-! ## Metric amalgams along a common core -/

noncomputable section
open Set Function Metric Topology

namespace TopologyByExample.MetricAmalgam


variable {ι : Type u} {K : Type v} {E : ι → Type w}
variable [∀ i, MetricSpace (E i)]
variable (e : ∀ i, K → E i)

/-- The cost of travelling between two pieces through the common core. -/
def crossDist (i j : ι) (x : E i) (y : E j) : ℝ :=
  ⨅ k : K, dist x (e i k) + dist y (e j k)

/-- Travelling costs are nonnegative. -/
theorem crossDist_nonneg (i j : ι) (x : E i) (y : E j) :
    0 ≤ crossDist e i j x y :=
  Real.iInf_nonneg fun _ ↦ add_nonneg dist_nonneg dist_nonneg

/-- Travelling through a specified core point bounds the infimum cost. -/
theorem crossDist_le (i j : ι) (x : E i) (y : E j) (k : K) :
    crossDist e i j x y ≤ dist x (e i k) + dist y (e j k) :=
  ciInf_le ⟨0, forall_mem_range.mpr fun _ ↦ add_nonneg dist_nonneg dist_nonneg⟩ k

/-- The cross-piece cost is symmetric. -/
theorem crossDist_comm (i j : ι) (x : E i) (y : E j) :
    crossDist e i j x y = crossDist e j i y x := by
  simp only [crossDist, add_comm]

variable [Nonempty K]

/-- Moving within the initial piece obeys the triangle inequality. -/
theorem crossDist_triangle_left (i j : ι) (x z : E i) (y : E j) :
    crossDist e i j x y ≤ dist x z + crossDist e i j z y := by
  change crossDist e i j x y ≤ dist x z + ⨅ k, _
  refine le_add_ciInf fun k ↦ ?_
  exact (crossDist_le e i j x y k).trans (by linarith [dist_triangle x z (e i k)])

variable [MetricSpace K] (he : ∀ i, Isometry (e i))

include he in
/-- Leaving and returning to one piece cannot shorten its distances. -/
theorem dist_le_crossDist_add_crossDist (i j : ι) (x z : E i) (y : E j) :
    dist x z ≤ crossDist e i j x y + crossDist e j i y z := by
  unfold crossDist
  refine le_ciInf_add fun p ↦ ?_
  rw [add_comm]
  refine le_ciInf_add fun q ↦ ?_
  have hpq : dist (e i p) (e i q) = dist (e j p) (e j q) := by
    rw [(he i).dist_eq, (he j).dist_eq]
  linarith [dist_triangle4 x (e i p) (e i q) z,
    dist_triangle (e j p) y (e j q), dist_comm z (e i q), dist_comm y (e j p)]

include he in
/-- Cross-piece costs satisfy the triangle inequality. -/
theorem crossDist_triangle (i j k : ι) (x : E i) (y : E j) (z : E k) :
    crossDist e i k x z ≤ crossDist e i j x y + crossDist e j k y z := by
  unfold crossDist
  refine le_ciInf_add fun p ↦ ?_
  rw [add_comm]
  refine le_ciInf_add fun q ↦ ?_
  have hpq : dist (e k p) (e k q) = dist (e j p) (e j q) := by
    rw [(he k).dist_eq, (he j).dist_eq]
  have hc := crossDist_le e i k x z p
  change (⨅ p, dist x (e i p) + dist z (e k p)) ≤ _ at hc ⊢
  linarith [dist_triangle z (e k q) (e k p), dist_triangle (e j q) y (e j p),
    (he k).dist_eq p q, (he k).dist_eq q p, (he j).dist_eq p q,
    (he j).dist_eq q p, dist_comm y (e j p), dist_comm y (e j q),
    dist_comm p q]

/-- Predistance before identifying copies of the same core point. -/
def preDist (a b : Σ i, E i) : ℝ := by
  classical
  exact if h : a.1 = b.1 then dist (h ▸ a.2) b.2
    else crossDist e a.1 b.1 a.2 b.2

omit [Nonempty K] [MetricSpace K] in
/-- The predistance restricts to the metric of each piece. -/
@[simp]
theorem preDist_same (i : ι) (x y : E i) :
    preDist e ⟨i, x⟩ ⟨i, y⟩ = dist x y := by
  simp [preDist]

omit [Nonempty K] [MetricSpace K] in
/-- Between distinct pieces the predistance is the cost through the core. -/
theorem preDist_ne {i j : ι} (h : i ≠ j) (x : E i) (y : E j) :
    preDist e ⟨i, x⟩ ⟨j, y⟩ = crossDist e i j x y := by
  simp [preDist, h]

omit [Nonempty K] [MetricSpace K] in
/-- The predistance is symmetric. -/
theorem preDist_comm (a b : Σ i, E i) : preDist e a b = preDist e b a := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  by_cases hij : i = j
  · subst j
    simp [dist_comm]
  · rw [preDist_ne e hij, preDist_ne e (fun h ↦ hij h.symm), crossDist_comm]

include he in
/-- The predistance satisfies the triangle inequality. -/
theorem preDist_triangle (a b c : Σ i, E i) :
    preDist e a c ≤ preDist e a b + preDist e b c := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  rcases c with ⟨k, z⟩
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      simpa using dist_triangle x y z
    · simp only [preDist_same, preDist_ne e hik]
      exact crossDist_triangle_left e i k x y z
  · by_cases hjk : j = k
    · subst k
      simp only [preDist_same, preDist_ne e hij]
      rw [crossDist_comm e i j x z, crossDist_comm e i j x y, add_comm]
      simpa only [dist_comm y z] using crossDist_triangle_left e j i z y x
    · by_cases hik : i = k
      · subst k
        simp only [preDist_same, preDist_ne e hij, preDist_ne e (fun h ↦ hij h.symm)]
        exact dist_le_crossDist_add_crossDist e he i j x z y
      · simp only [preDist_ne e hij, preDist_ne e hjk, preDist_ne e hik]
        exact crossDist_triangle e he i j k x y z

/-- The pseudometric on the disjoint union, before identifying the common core. -/
@[instance_reducible]
def premetric : PseudoMetricSpace (Σ i, E i) where
  dist := preDist e
  dist_self a := by rcases a with ⟨i, x⟩; simp
  dist_comm := preDist_comm e
  dist_triangle := preDist_triangle e he

/-- The metric amalgam, identifying precisely the zero-distance points. -/
def Space : Type (max u w) :=
  @SeparationQuotient (Σ i, E i) (premetric e he).toUniformSpace.toTopologicalSpace

instance : MetricSpace (Space e he) :=
  inferInstanceAs <| MetricSpace <|
    @SeparationQuotient (Σ i, E i) (premetric e he).toUniformSpace.toTopologicalSpace

/-- The canonical inclusion of one piece in the amalgam. -/
def ofPiece (i : ι) (x : E i) : Space e he :=
  Quotient.mk'' ⟨i, x⟩

/-- Each original piece embeds isometrically in the amalgam. -/
theorem isometry_ofPiece (i : ι) : Isometry (ofPiece e he i) :=
  Isometry.of_dist_eq fun x y ↦ preDist_same e i x y

/-- Every point of the amalgam belongs to an original piece. -/
theorem exists_piece (x : Space e he) : ∃ i y, ofPiece e he i y = x := by
  induction x using Quotient.inductionOn with
  | h a => exact ⟨a.1, a.2, rfl⟩

/-- Distances in the quotient are the original predistances. -/
theorem dist_ofPiece (i j : ι) (x : E i) (y : E j) :
    dist (ofPiece e he i x) (ofPiece e he j y) = preDist e ⟨i, x⟩ ⟨j, y⟩ := rfl

/-- The different copies of each core point are identified. -/
theorem ofPiece_core_eq (i j : ι) (k : K) :
    ofPiece e he i (e i k) = ofPiece e he j (e j k) := by
  apply dist_eq_zero.mp
  rw [dist_ofPiece]
  by_cases hij : i = j
  · subst j
    simp
  · rw [preDist_ne e hij]
    exact le_antisymm (by simpa using crossDist_le e i j (e i k) (e j k) k)
      (crossDist_nonneg e i j _ _)

variable [Nonempty ι]

/-- The common core in the amalgam. -/
def core (k : K) : Space e he :=
  ofPiece e he (Classical.arbitrary ι) (e (Classical.arbitrary ι) k)

/-- The common core agrees with its copy in every piece. -/
theorem core_eq_ofPiece (i : ι) (k : K) : core e he k = ofPiece e he i (e i k) :=
  ofPiece_core_eq e he _ i k

/-- The core embeds isometrically in the amalgam. -/
theorem isometry_core : Isometry (core e he) := by
  have h := (isometry_ofPiece e he (Classical.arbitrary ι)).comp (he (Classical.arbitrary ι))
  exact h

/-- The common core is the image of the core in any one piece. -/
theorem range_core_eq_image (i : ι) :
    range (core e he) = ofPiece e he i '' range (e i) := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨e i k, mem_range_self k, (core_eq_ofPiece e he i k).symm⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, core_eq_ofPiece e he i k⟩

/-- Distance to the core can be computed within one piece. -/
theorem infDist_core_ofPiece (i : ι) (x : E i) :
    infDist (ofPiece e he i x) (range (core e he)) = infDist x (range (e i)) := by
  rw [range_core_eq_image e he i]
  exact infDist_image (isometry_ofPiece e he i)

/-- Reaching another piece costs at least the distance to the core. -/
theorem infDist_core_le_dist_of_ne {i j : ι} (hij : i ≠ j) (x : E i) (y : E j) :
    infDist (ofPiece e he i x) (range (core e he)) ≤
      dist (ofPiece e he i x) (ofPiece e he j y) := by
  rw [infDist_core_ofPiece, dist_ofPiece, preDist_ne e hij, crossDist]
  refine le_ciInf fun k ↦ ?_
  exact (infDist_le_dist_of_mem (mem_range_self k)).trans
    (le_add_of_nonneg_right dist_nonneg)

/-- A ball smaller than the distance to the core stays in one piece. -/
theorem ball_infDist_core_subset (i : ι) (x : E i) :
    ball (ofPiece e he i x) (infDist (ofPiece e he i x) (range (core e he))) ⊆
      range (ofPiece e he i) := by
  intro y hy
  obtain ⟨j, z, rfl⟩ := exists_piece e he y
  by_cases hij : i = j
  · subst j
    exact mem_range_self z
  · exact False.elim ((mem_ball'.mp hy).not_ge (infDist_core_le_dist_of_ne e he hij x z))

/-- A complete core is closed in the amalgam. -/
theorem isClosed_range_core [CompleteSpace K] : IsClosed (range (core e he)) :=
  (isometry_core e he).isUniformInducing.isComplete_range.isClosed

omit [Nonempty ι] in
/-- A complete piece is closed in the amalgam. -/
theorem isClosed_range_ofPiece (i : ι) [CompleteSpace (E i)] :
    IsClosed (range (ofPiece e he i)) :=
  (isometry_ofPiece e he i).isUniformInducing.isComplete_range.isClosed

/-- The part of each piece outside a complete core is open. -/
theorem isOpen_bulk [CompleteSpace K] (i : ι) :
    IsOpen (range (ofPiece e he i) \ range (core e he)) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨⟨y, rfl⟩, hx⟩
  refine ⟨infDist (ofPiece e he i y) (range (core e he)),
    (isClosed_range_core e he).notMem_iff_infDist_pos (range_nonempty _ ) |>.mp hx, ?_⟩
  exact fun z hz ↦ ⟨ball_infDist_core_subset e he i y hz, ball_infDist_subset_compl hz⟩

/-- Distinct pieces intersect only in the complete core. -/
theorem ofPiece_eq_of_ne_mem_core [CompleteSpace K] {i j : ι} (hij : i ≠ j)
    {x : E i} {y : E j} (hxy : ofPiece e he i x = ofPiece e he j y) :
    ofPiece e he i x ∈ range (core e he) := by
  apply ((isClosed_range_core e he).mem_iff_infDist_zero (range_nonempty _)).mpr
  apply le_antisymm _ infDist_nonneg
  simpa [hxy] using infDist_core_le_dist_of_ne e he hij x y

/-- Gluing complete pieces along a complete common core preserves completeness. -/
instance [CompleteSpace K] [∀ i, CompleteSpace (E i)] : CompleteSpace (Space e he) := by
  let X := Space e he
  let j : X → UniformSpace.Completion X := (↑)
  have hj : Isometry j := UniformSpace.Completion.coe_isometry
  let s : Set (UniformSpace.Completion X) := range (j ∘ core e he)
  have hs : IsClosed s := (hj.comp (isometry_core e he)).isUniformInducing.isComplete_range.isClosed
  have hsn : s.Nonempty := range_nonempty _
  have hsurj : Surjective j := by
    intro p
    by_cases hps : p ∈ s
    · obtain ⟨k, hk⟩ := hps
      exact ⟨core e he k, hk⟩
    have hpos : 0 < infDist p s := (hs.notMem_iff_infDist_pos hsn).mp hps
    obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt p
      (show 0 < infDist p s / 4 by positivity)
    obtain ⟨i, x, rfl⟩ := exists_piece e he a
    have hheight : infDist (ofPiece e he i x) (range (core e he)) =
        infDist (j (ofPiece e he i x)) s := by
      rw [show s = j '' range (core e he) from range_comp j (core e he)]
      exact (infDist_image hj).symm
    have hnear : ∀ b : X, dist p (j b) < infDist p s / 4 →
        b ∈ range (ofPiece e he i) := by
      intro b hb
      apply ball_infDist_core_subset e he i x
      rw [mem_ball', hheight, ← hj.dist_eq]
      have htri := dist_triangle (j (ofPiece e he i x)) p (j b)
      have hinf := infDist_le_infDist_add_dist (x := p) (y := j (ofPiece e he i x)) (s := s)
      change dist p (j (ofPiece e he i x)) < infDist p s / 4 at ha
      rw [dist_comm (j (ofPiece e he i x)) p] at htri
      linarith
    have hclosed : IsClosed (range (j ∘ ofPiece e he i)) :=
      (hj.comp (isometry_ofPiece e he i)).isUniformInducing.isComplete_range.isClosed
    have hp : p ∈ closure (range (j ∘ ofPiece e he i)) := by
      rw [Metric.mem_closure_iff]
      intro r hr
      obtain ⟨b, hb⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt p
        (lt_min hr (show 0 < infDist p s / 4 by positivity))
      rcases hnear b (lt_of_lt_of_le hb (min_le_right _ _)) with ⟨y, rfl⟩
      exact ⟨j (ofPiece e he i y), ⟨y, rfl⟩, lt_of_lt_of_le hb (min_le_left _ _)⟩
    rw [hclosed.closure_eq] at hp
    obtain ⟨y, hy⟩ := hp
    exact ⟨ofPiece e he i y, hy⟩
  exact hj.isUniformInducing.completeSpace_congr hsurj |>.mpr inferInstance

end TopologyByExample.MetricAmalgam
end

/-! ## Maps and fibers of metric amalgams -/

noncomputable section
open Set Function Metric Topology

namespace TopologyByExample.MetricAmalgam

variable {ι K M : Type*} {E : ι → Type*}
variable [Nonempty K] [MetricSpace K] [∀ i, MetricSpace (E i)] [MetricSpace M]
variable (e : ∀ i, K → E i) (he : ∀ i, Isometry (e i))
variable (g : ∀ i, E i → M) (c : K → M)
variable (hg : ∀ i, LipschitzWith 1 (g i)) (hc : ∀ i k, g i (e i k) = c k)

omit [MetricSpace K] in
include hg hc in
/-- Compatible nonexpanding maps do not increase the predistance. -/
theorem dist_pieceMap_le_preDist (a b : Σ i, E i) :
    dist (g a.1 a.2) (g b.1 b.2) ≤ preDist e a b := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  by_cases hij : i = j
  · subst j
    simpa using (hg i).dist_le_mul x y
  · rw [preDist_ne e hij, crossDist]
    refine le_ciInf fun k ↦ ?_
    have hi := (hg i).dist_le_mul x (e i k)
    have hj := (hg j).dist_le_mul (e j k) y
    simp only [NNReal.coe_one, one_mul, hc] at hi hj
    linarith [dist_triangle (g i x) (c k) (g j y), dist_comm (e j k) y]

/-- The map induced by compatible nonexpanding maps on all pieces. -/
def map : Space e he → M := by
  letI : PseudoMetricSpace (Σ i, E i) := premetric e he
  letI : UniformSpace (Σ i, E i) := (premetric e he).toUniformSpace
  letI : TopologicalSpace (Σ i, E i) := (premetric e he).toUniformSpace.toTopologicalSpace
  exact SeparationQuotient.lift (fun a : Σ i, E i ↦ g a.1 a.2) fun a b hab ↦ by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have hz : preDist e a b = 0 := Metric.inseparable_iff.mp hab
    simpa [hz] using dist_pieceMap_le_preDist e g c hg hc a b

/-- The amalgam map restricts to its prescribed map on each piece. -/
@[simp]
theorem map_ofPiece (i : ι) (x : E i) : map e he g c hg hc (ofPiece e he i x) = g i x := rfl

/-- The induced amalgam map is nonexpanding. -/
theorem lipschitz_map : LipschitzWith 1 (map e he g c hg hc) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨i, a, rfl⟩ := exists_piece e he x
  obtain ⟨j, b, rfl⟩ := exists_piece e he y
  simpa only [map_ofPiece, NNReal.coe_one, one_mul, dist_ofPiece] using
    dist_pieceMap_le_preDist e g c hg hc ⟨i, a⟩ ⟨j, b⟩

variable [Nonempty ι]

/-- The induced map takes the prescribed values on the common core. -/
@[simp]
theorem map_core (k : K) : map e he g c hg hc (core e he k) = c k := by
  rw [core_eq_ofPiece e he (Classical.arbitrary ι), map_ofPiece, hc]

/-- Singleton core fibers in every piece remain singleton in the amalgam. -/
theorem map_eq_core_iff (hcore : ∀ i x k, g i x = c k → x = e i k)
    (x : Space e he) (k : K) : map e he g c hg hc x = c k ↔ x = core e he k := by
  constructor
  · obtain ⟨i, y, rfl⟩ := exists_piece e he x
    intro h
    rw [map_ofPiece] at h
    rw [hcore i y k h, ← core_eq_ofPiece]
  · rintro rfl
    exact map_core e he g c hg hc k

variable [CompleteSpace K] [∀ i, CompleteSpace (E i)]

/-- Outside the complete core, totally disconnected pieces remain disconnected. -/
theorem isTotallyDisconnected_compl_core [∀ i, TotallyDisconnectedSpace (E i)] :
    IsTotallyDisconnected (range (core e he))ᶜ := by
  intro A hA hcA
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact subsingleton_empty
  obtain ⟨i, y, rfl⟩ := exists_piece e he x
  have hcover : A ⊆ (range (ofPiece e he i) \ range (core e he)) ∪
      (range (ofPiece e he i))ᶜ := by
    intro z hz
    by_cases hzi : z ∈ range (ofPiece e he i)
    · exact Or.inl ⟨hzi, hA hz⟩
    · exact Or.inr hzi
  have hsub := hcA.subset_left_of_subset_union (isOpen_bulk e he i)
    (isClosed_range_ofPiece e he i).isOpen_compl
    (disjoint_left.mpr fun _ hz hn ↦ hn hz.1) hcover
    ⟨ofPiece e he i y, hx, mem_range_self y, hA hx⟩
  exact ((isometry_ofPiece e he i).isEmbedding.isTotallyDisconnected_range.mpr inferInstance)
    A (fun z hz ↦ (hsub hz).1) hcA

/-- Singleton core fibers and totally disconnected pieces give disconnected fibers. -/
theorem isTotallyDisconnected_fiber [∀ i, TotallyDisconnectedSpace (E i)]
    (hcore : ∀ i x k, g i x = c k → x = e i k) (m : M) :
    IsTotallyDisconnected (map e he g c hg hc ⁻¹' {m}) := by
  by_cases hm : m ∈ range c
  · obtain ⟨k, rfl⟩ := hm
    have hset : map e he g c hg hc ⁻¹' {c k} = {core e he k} := by
      ext x
      exact map_eq_core_iff e he g c hg hc hcore x k
    rw [hset]
    exact isTotallyDisconnected_singleton
  · intro A hA hconn
    apply isTotallyDisconnected_compl_core e he A _ hconn
    rintro x hx ⟨k, rfl⟩
    exact hm ⟨k, (map_core e he g c hg hc k).symm.trans (hA hx)⟩

end TopologyByExample.MetricAmalgam
end

/-! ## Connected finite punctures of a metric amalgam -/

noncomputable section
open Set Function Metric Topology

namespace TopologyByExample.MetricAmalgam

variable {ι K : Type*} {E : ι → Type*}
variable [Nonempty K] [MetricSpace K] [∀ i, MetricSpace (E i)]
variable (e : ∀ i, K → E i) (he : ∀ i, Isometry (e i))

/-- Every color occurring after a finite deletion occurs at a surviving port. -/
def DetectsColors : Prop :=
  ∀ i (P : Set (E i)), P.Finite → ∀ f : ↥(Pᶜ) → Bool, Continuous f →
    ∀ x : ↥(Pᶜ), ∃ (k : K) (hk : e i k ∉ P), f ⟨e i k, hk⟩ = f x

/-- A surviving core point regarded as a point of a punctured piece. -/
def puncturedPort (i : ι) (P : Set K) (k : ↥(Pᶜ)) : ↥((e i '' P)ᶜ) :=
  ⟨e i k, by
    rintro ⟨l, hl, h⟩
    exact k.property ((he i).injective h ▸ hl)⟩

/-- A piece prohibits extending the specified core coloring after deleting its
specified core ports. -/
def ObstructsColor (i : ι) (P : Set K) (χ : K → Bool) : Prop :=
  ∀ f : ↥((e i '' P)ᶜ) → Bool, Continuous f →
    ¬∀ k : ↥(Pᶜ), f (puncturedPort e he i P k) = χ k

variable [Nonempty ι] [CompleteSpace K]

/-- Infinitely many pieces contain one whose bulk misses a prescribed finite set. -/
theorem exists_piece_bulk_disjoint_finite (F : Set (Space e he)) (hF : F.Finite)
    (I : Set ι) (hI : I.Infinite) :
    ∃ i ∈ I, ∀ x ∈ F, x ∉ range (core e he) → x ∉ range (ofPiece e he i) := by
  classical
  by_contra! h
  choose x hxF hxC hxi using fun i : I ↦ h i i.property
  have hinj : Injective x := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    obtain ⟨a, ha⟩ := hxi i
    obtain ⟨b, hb⟩ := hxi j
    have hab : ofPiece e he i a = ofPiece e he j b := ha.trans (hij.trans hb.symm)
    exact hxC i (ha ▸ ofPiece_eq_of_ne_mem_core e he hne hab)
  have : Infinite I := hI.to_subtype
  exact (infinite_range_of_injective hinj) (hF.subset (range_subset_iff.mpr hxF))

omit [CompleteSpace K] in
/-- A color occurring in a finite puncture of the amalgam occurs on its core. -/
theorem exists_core_same_color (hdet : DetectsColors e) (F : Set (Space e he))
    (hF : F.Finite) (f : ↥(Fᶜ) → Bool) (hf : Continuous f) (x : ↥(Fᶜ)) :
    ∃ (k : K) (hk : core e he k ∉ F), f ⟨core e he k, hk⟩ = f x := by
  obtain ⟨i, y, hy⟩ := exists_piece e he x.val
  let P : Set (E i) := ofPiece e he i ⁻¹' F
  have hP : P.Finite := hF.preimage (isometry_ofPiece e he i).injective.injOn
  let into : ↥(Pᶜ) → ↥(Fᶜ) := fun z ↦ ⟨ofPiece e he i z, z.property⟩
  have hi : Continuous into :=
    ((isometry_ofPiece e he i).continuous.comp continuous_subtype_val).subtype_mk _
  have hyP : y ∉ P := by
    change ofPiece e he i y ∉ F
    rw [hy]
    exact x.property
  obtain ⟨k, hk, heq⟩ := hdet i P hP (f ∘ into) (hf.comp hi) ⟨y, hyP⟩
  have hk' : core e he k ∉ F := by simpa [P, ← core_eq_ofPiece e he i k] using hk
  refine ⟨k, hk', ?_⟩
  convert heq using 1
  · congr 1
    exact Subtype.ext (core_eq_ofPiece e he i k)
  · congr 1
    exact Subtype.ext hy.symm

/-- Infinite repetition of every coloring obstruction gives connected finite
punctures of the actual complete metric amalgam. -/
theorem preconnectedSpace_compl_finite (hdet : DetectsColors e)
    (hobs : ∀ (P : Set K), P.Finite → ∀ χ : K → Bool,
      (∃ k ∉ P, ∃ l ∉ P, χ k ≠ χ l) →
      ∃ I : Set ι, I.Infinite ∧ ∀ i ∈ I, ObstructsColor e he i P χ)
    (F : Set (Space e he)) (hF : F.Finite) : PreconnectedSpace ↥(Fᶜ) := by
  classical
  apply preconnectedSpace_of_forall_constant
  intro f hf x y
  by_contra hxy
  obtain ⟨k, hk, hkf⟩ := exists_core_same_color e he hdet F hF f hf x
  obtain ⟨l, hl, hlf⟩ := exists_core_same_color e he hdet F hF f hf y
  let P : Set K := core e he ⁻¹' F
  have hP : P.Finite := hF.preimage (isometry_core e he).injective.injOn
  let χ : K → Bool := fun k ↦ if hk : core e he k ∈ F then false else f ⟨core e he k, hk⟩
  have hχ : ∃ k ∉ P, ∃ l ∉ P, χ k ≠ χ l := by
    refine ⟨k, hk, l, hl, ?_⟩
    simpa only [χ, dite_eq_right hk, dite_eq_right hl, hkf, hlf] using hxy
  obtain ⟨I, hI, hIo⟩ := hobs P hP χ hχ
  obtain ⟨i, hiI, hi⟩ := exists_piece_bulk_disjoint_finite e he F hF I hI
  have hsafe : ∀ z : ↥((e i '' P)ᶜ), ofPiece e he i z ∉ F := by
    intro z hz
    have hc : ofPiece e he i z ∈ range (core e he) := by
      by_contra hn
      exact hi _ hz hn (mem_range_self z.val)
    obtain ⟨k, hki⟩ := hc
    have hki' : e i k = z :=
      (isometry_ofPiece e he i).injective ((core_eq_ofPiece e he i k).symm.trans hki)
    exact z.property ⟨k, (show k ∈ P by simpa [P, hki] using hz), hki'⟩
  let into : ↥((e i '' P)ᶜ) → ↥(Fᶜ) := fun z ↦ ⟨ofPiece e he i z, hsafe z⟩
  have hinto : Continuous into :=
    ((isometry_ofPiece e he i).continuous.comp continuous_subtype_val).subtype_mk _
  apply hIo i hiI (f ∘ into) (hf.comp hinto)
  intro k
  have hk : core e he k ∉ F := k.property
  simp only [χ, dite_eq_right hk, comp_apply]
  congr 1
  exact Subtype.ext (core_eq_ofPiece e he i k).symm

omit [Nonempty K] [Nonempty ι] [CompleteSpace K] in
/-- Repeating each piece countably often supplies infinitely many copies of
every obstruction. -/
theorem repeated_obstructions
    (hobs : ∀ (P : Set K), P.Finite → ∀ χ : K → Bool,
      (∃ k ∉ P, ∃ l ∉ P, χ k ≠ χ l) → ∃ i, ObstructsColor e he i P χ)
    (P : Set K) (hP : P.Finite) (χ : K → Bool)
    (hχ : ∃ k ∉ P, ∃ l ∉ P, χ k ≠ χ l) :
    ∃ I : Set (ι × ℕ), I.Infinite ∧ ∀ q ∈ I,
      ObstructsColor (fun q : ι × ℕ ↦ e q.1) (fun q ↦ he q.1) q P χ := by
  obtain ⟨i, hi⟩ := hobs P hP χ hχ
  refine ⟨range (fun n : ℕ ↦ (i, n)), infinite_range_of_injective ?_, ?_⟩
  · intro n m h
    exact congrArg Prod.snd h
  · rintro _ ⟨n, rfl⟩
    exact hi

/-- The countably repeated family of a set of obstruction pieces has connected
finite punctures. -/
theorem preconnectedSpace_compl_finite_repeated (hdet : DetectsColors e)
    (hobs : ∀ (P : Set K), P.Finite → ∀ χ : K → Bool,
      (∃ k ∉ P, ∃ l ∉ P, χ k ≠ χ l) → ∃ i, ObstructsColor e he i P χ)
    (F : Set (Space (fun q : ι × ℕ ↦ e q.1) (fun q ↦ he q.1))) (hF : F.Finite) :
    PreconnectedSpace ↥(Fᶜ) :=
  preconnectedSpace_compl_finite _ _ (fun q ↦ hdet q.1)
    (repeated_obstructions e he hobs) F hF

variable [∀ i, CompleteSpace (E i)] [∀ i, TotallyDisconnectedSpace (E i)] [Infinite K]

/-- The complete metric amalgam is biconnected without a dispersion point when
its carrier has the core intersection property and its pieces detect and
obstruct the required colors. -/
theorem biconnected_no_dispersion
    (hdet : DetectsColors e)
    (hobs : ∀ (P : Set K), P.Finite → ∀ χ : K → Bool,
      (∃ k ∉ P, ∃ l ∉ P, χ k ≠ χ l) →
      ∃ I : Set ι, I.Infinite ∧ ∀ i ∈ I, ObstructsColor e he i P χ)
    {M : Type*} [MetricSpace M] (g : ∀ i, E i → M) (c : K → M)
    (hg : ∀ i, LipschitzWith 1 (g i)) (hc : ∀ i k, g i (e i k) = c k)
    (hcore : ∀ i x k, g i x = c k → x = e i k)
    (hinter : ∀ A B : Set M, IsPreconnected A → IsPreconnected B →
      ¬A.Subsingleton → ¬B.Subsingleton → (A ∩ B ∩ range c).Nonempty) :
    BiconnectedSpace (Space e he) ∧ ¬HasDispersionPoint (Space e he) := by
  have hpunct (F : Set (Space e he)) (hF : F.Finite) : IsPreconnected Fᶜ :=
    isPreconnected_iff_preconnectedSpace.mpr
      (preconnectedSpace_compl_finite e he hdet hobs F hF)
  let : PreconnectedSpace (Space e he) :=
    ⟨by simpa only [compl_empty] using hpunct ∅ finite_empty⟩
  have : Infinite (Space e he) := Infinite.of_injective (core e he) (isometry_core e he).injective
  refine ⟨biconnectedSpace_of_core_intersection (lipschitz_map e he g c hg hc).continuous
    (isTotallyDisconnected_fiber e he g c hg hc hcore) (range c) ?_ hinter,
    not_hasDispersionPoint_of_preconnected_punctures (fun x ↦ hpunct {x} (finite_singleton x))⟩
  rintro _ ⟨k, rfl⟩ x hx y hy
  exact ((map_eq_core_iff e he g c hg hc hcore x k).mp hx).trans
    ((map_eq_core_iff e he g c hg hc hcore y k).mp hy).symm

end TopologyByExample.MetricAmalgam
end

/-! ## Nonseparability of an uncountable metric amalgam -/

noncomputable section
open Set Function Topology TopologicalSpace

namespace TopologyByExample.MetricAmalgam

variable {ι K : Type*} {E : ι → Type*}
variable [Nonempty ι] [Nonempty K] [MetricSpace K] [∀ i, MetricSpace (E i)]
variable (e : ∀ i, K → E i) (he : ∀ i, Isometry (e i))

/-- A noncore point in an original piece gives a nonempty bulk in the amalgam. -/
theorem bulk_nonempty (i : ι) (h : ∃ x : E i, x ∉ range (e i)) :
    (range (ofPiece e he i) \ range (core e he)).Nonempty := by
  obtain ⟨x, hx⟩ := h
  refine ⟨ofPiece e he i x, mem_range_self x, ?_⟩
  rintro ⟨k, hk⟩
  rw [core_eq_ofPiece e he i k] at hk
  exact hx ⟨k, (isometry_ofPiece e he i).injective hk⟩

variable [CompleteSpace K]

/-- The open bulks of distinct pieces are disjoint. -/
theorem pairwise_disjoint_bulk : Pairwise (fun i j ↦ Disjoint
    (range (ofPiece e he i) \ range (core e he))
    (range (ofPiece e he j) \ range (core e he))) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro p ⟨⟨x, hx⟩, hp⟩ ⟨⟨y, hy⟩, _⟩
  exact hp (hx ▸ ofPiece_eq_of_ne_mem_core e he hij (hx.trans hy.symm))

/-- A separable amalgam with nonempty bulks has only countably many pieces. -/
theorem countable_index_of_separable [SeparableSpace (Space e he)]
    (hbulk : ∀ i, ∃ x : E i, x ∉ range (e i)) : Countable ι :=
  (pairwise_disjoint_bulk e he).countable_of_isOpen_disjoint (isOpen_bulk e he)
    (fun i ↦ bulk_nonempty e he i (hbulk i))

/-- Uncountably many nonempty bulks force the amalgam to be nonseparable. -/
theorem not_separableSpace (hι : ¬Countable ι)
    (hbulk : ∀ i, ∃ x : E i, x ∉ range (e i)) : ¬SeparableSpace (Space e he) := by
  intro h
  exact hι (countable_index_of_separable e he hbulk)

end TopologyByExample.MetricAmalgam
end

/-! ## Normalizing complete metrics at a closed discrete port set -/

noncomputable section
open Set Function Metric Topology

namespace TopologyByExample.MetricAmalgam

/-- The same topological space with its metric truncated at one. -/
structure BoundedMetric (X : Type*) where
  /-- The underlying point. -/
  val : X

namespace BoundedMetric

variable {X : Type*}

instance [TopologicalSpace X] : TopologicalSpace (BoundedMetric X) :=
  TopologicalSpace.induced val inferInstance

/-- Truncation preserves the original topology exactly. -/
def homeomorph [TopologicalSpace X] : BoundedMetric X ≃ₜ X where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Truncating a distance at one preserves its triangle inequality. -/
theorem truncated_triangle [MetricSpace X] (x y z : X) :
    min 1 (dist x z) ≤ min 1 (dist x y) + min 1 (dist y z) := by
  by_cases hxy : 1 ≤ dist x y
  · rw [min_eq_left hxy]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  by_cases hyz : 1 ≤ dist y z
  · rw [min_eq_left hyz]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (by positivity))
  rw [min_eq_right (le_of_not_ge hxy), min_eq_right (le_of_not_ge hyz)]
  exact (min_le_right _ _).trans (dist_triangle x y z)

instance [MetricSpace X] : MetricSpace (BoundedMetric X) := by
  letI : MetricSpace (BoundedMetric X) :=
    MetricSpace.induced (val : BoundedMetric X → X) homeomorph.injective inferInstance
  refine MetricSpace.ofDistTopology (fun x y : BoundedMetric X ↦ min 1 (dist x.val y.val))
    (by intro x; simp) (by intro x y; simp only [dist_comm])
    (fun x y z ↦ truncated_triangle x.val y.val z.val) ?_ ?_
  · intro s
    rw [Metric.isOpen_iff]
    constructor
    · intro hs x hx
      obtain ⟨r, hr, hsub⟩ := hs x hx
      refine ⟨min r (1 / 2), lt_min hr (by norm_num), fun y hy ↦ hsub ?_⟩
      rw [min_lt_iff] at hy
      rcases hy with hy | hy
      · exact False.elim (by linarith [min_le_right r (1 / 2 : ℝ)])
      · exact mem_ball'.mpr (hy.trans_le (min_le_left _ _))
    · intro hs x hx
      obtain ⟨r, hr, hsub⟩ := hs x hx
      exact ⟨r, hr, fun y hy ↦ hsub y ((min_le_right _ _).trans_lt (mem_ball'.mp hy))⟩
  · intro x y h
    have hd : dist x.val y.val = 0 := by
      rcases (min_eq_iff.mp h) with h | h
      · norm_num at h
      · exact h.1
    exact homeomorph.injective (dist_eq_zero.mp hd)

/-- Truncation changes distance to its minimum with one. -/
theorem dist_eq [MetricSpace X] (x y : BoundedMetric X) :
    dist x y = min 1 (dist x.val y.val) := rfl

/-- The identity from the original metric is nonexpanding. -/
theorem lipschitz_from [MetricSpace X] : LipschitzWith 1 (mk : X → BoundedMetric X) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change min 1 (dist x y) ≤ (1 : ℝ) * dist x y
  simpa only [one_mul] using min_le_right (1 : ℝ) (dist x y)

/-- The reverse identity is uniformly continuous. -/
theorem uniformContinuous_to [MetricSpace X] : UniformContinuous (val : BoundedMetric X → X) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun x y hxy ↦ ?_⟩
  rw [dist_eq, min_lt_iff] at hxy
  rcases hxy with hxy | hxy
  · exact False.elim (by linarith [min_le_right ε (1 / 2 : ℝ)])
  · exact hxy.trans_le (min_le_left _ _)

instance [MetricSpace X] [CompleteSpace X] : CompleteSpace (BoundedMetric X) :=
  CompleteSpace.of_comp_eq_id mk val (by funext x; cases x; rfl)
    lipschitz_from.continuous uniformContinuous_to

instance [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    TotallyDisconnectedSpace (BoundedMetric X) :=
  homeomorph.isEmbedding.isTotallyDisconnected_range.mp (by
    simpa using isTotallyDisconnected_of_totallyDisconnectedSpace (Set.univ : Set X))

/-- The truncated metric has diameter at most one. -/
theorem dist_le_one [MetricSpace X] (x y : BoundedMetric X) : dist x y ≤ 1 :=
  min_le_left _ _

end BoundedMetric

/-- Adding two continuous coordinate metrics without changing the topology. -/
def EnhancedMetric {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (_h : C(X, ℝ)) (_g : C(X, M)) := X

namespace EnhancedMetric

variable {X M : Type*} [MetricSpace X] [MetricSpace M]
variable (h : C(X, ℝ)) (g : C(X, M))

instance : TopologicalSpace (EnhancedMetric h g) := inferInstanceAs (TopologicalSpace X)

instance : MetricSpace (EnhancedMetric h g) :=
  (isEmbedding_graph (h.continuous.prodMk g.continuous)).comapMetricSpace
    (fun x : EnhancedMetric h g ↦ (show X from x, (h x, g x)))

/-- The enhanced metric records both auxiliary coordinates. -/
theorem dist_eq (x y : EnhancedMetric h g) :
    dist x y = max (dist (show X from x) y) (max (dist (h x) (h y)) (dist (g x) (g y))) := rfl

/-- Forgetting the auxiliary coordinates is nonexpanding. -/
theorem lipschitz_to : LipschitzWith 1 (fun x : EnhancedMetric h g ↦ (show X from x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq, NNReal.coe_one, one_mul]
  exact le_max_left _ _

/-- The enhanced metric induces the original topology. -/
def homeomorph : EnhancedMetric h g ≃ₜ X := Homeomorph.refl X

instance [CompleteSpace X] : CompleteSpace (EnhancedMetric h g) :=
  CompleteSpace.of_comp_eq_id (homeomorph h g).symm (homeomorph h g) rfl
    (homeomorph h g).symm.continuous (lipschitz_to h g).uniformContinuous

instance [TotallyDisconnectedSpace X] : TotallyDisconnectedSpace (EnhancedMetric h g) :=
  inferInstanceAs (TotallyDisconnectedSpace X)

end EnhancedMetric

/-- The normalized complete metric associated with a real separating function
and a continuous carrier map. -/
abbrev NormalizedMetric {X M : Type*} [MetricSpace X] [MetricSpace M]
    (h : C(X, ℝ)) (g : C(X, M)) := BoundedMetric (EnhancedMetric h g)

/-- The normalized metric induces the original topology. -/
def normalizedHomeomorph {X M : Type*} [MetricSpace X] [MetricSpace M]
    (h : C(X, ℝ)) (g : C(X, M)) : NormalizedMetric h g ≃ₜ X :=
  BoundedMetric.homeomorph.trans (EnhancedMetric.homeomorph h g)

/-- The carrier coordinate is nonexpanding after normalization when its image
has diameter at most one. -/
theorem lipschitz_normalized_map {X M : Type*} [MetricSpace X] [MetricSpace M]
    (h : C(X, ℝ)) (g : C(X, M)) (hg : ∀ x y, dist (g x) (g y) ≤ 1) :
    LipschitzWith 1 (g ∘ normalizedHomeomorph h g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (g x.val) (g y.val) ≤ (1 : ℝ) *
    min 1 (max (dist (show X from x.val) y.val)
      (max (dist (h x.val) (h y.val)) (dist (g x.val) (g y.val))))
  rw [one_mul]
  exact le_min (hg _ _) ((le_max_right _ _).trans (le_max_right _ _))

/-- Real separation of the ports becomes exact unit distance after normalization. -/
theorem normalized_dist_eq_one {X M : Type*} [MetricSpace X] [MetricSpace M]
    (h : C(X, ℝ)) (g : C(X, M)) {x y : X} (hxy : 1 ≤ dist (h x) (h y)) :
    dist ((normalizedHomeomorph h g).symm x) ((normalizedHomeomorph h g).symm y) = 1 := by
  apply min_eq_left
  exact hxy.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- A countable closed discrete set can be uniformly separated by one continuous
real-valued function, using Tietze extension. -/
theorem exists_separating_function {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (F : Set X) [Countable F] [DiscreteTopology F] (hF : IsClosed F) :
    ∃ h : C(X, ℝ), ∀ x y : F, x ≠ y → 1 ≤ dist (h x) (h y) := by
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat F
  let f : C(F, ℝ) := ⟨fun x ↦ (n x : ℝ), continuous_of_discreteTopology⟩
  obtain ⟨h, hh⟩ := f.exists_restrict_eq hF
  refine ⟨h, fun x y hxy ↦ ?_⟩
  have hx : h x = (n x : ℝ) := congrArg (fun q : C(F, ℝ) ↦ q x) hh
  have hy : h y = (n y : ℝ) := congrArg (fun q : C(F, ℝ) ↦ q y) hh
  rw [hx, hy, Real.dist_eq]
  rcases lt_or_gt_of_ne (fun h ↦ hxy (hn h)) with hlt | hlt
  · have hle : (n x : ℝ) + 1 ≤ n y := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [neg_le_abs ((n x : ℝ) - n y)]
  · have hle : (n y : ℝ) + 1 ≤ n x := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [le_abs_self ((n x : ℝ) - n y)]

/-- A chosen continuous real function separating the prescribed ports. -/
def separatingFunction {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (F : Set X) [Countable F] [DiscreteTopology F] (hF : IsClosed F) : C(X, ℝ) :=
  (exists_separating_function F hF).choose

/-- The chosen separating function separates distinct ports by at least one. -/
theorem separatingFunction_dist {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (F : Set X) [Countable F] [DiscreteTopology F] (hF : IsClosed F)
    (x y : F) (hxy : x ≠ y) :
    1 ≤ dist (separatingFunction F hF x) (separatingFunction F hF y) :=
  (exists_separating_function F hF).choose_spec x y hxy

end TopologyByExample.MetricAmalgam
end

/-! ## Padding a bounded piece by its missing core labels -/

noncomputable section
open Set Function Metric Topology

namespace TopologyByExample.MetricAmalgam

/-- A type equipped with the discrete metric of unit separation. -/
structure DiscreteCore (K : Type*) where
  /-- The underlying label. -/
  val : K

namespace DiscreteCore

variable {K : Type*}

instance : MetricSpace (DiscreteCore K) := by
  classical
  exact
    { dist := fun x y ↦ if x = y then 0 else 1
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by simp only [eq_comm]
      dist_triangle := fun x y z ↦ by
        by_cases hxy : x = y <;> by_cases hyz : y = z <;>
          by_cases hxz : x = z <;> simp_all
      eq_of_dist_eq_zero := fun {x y} h ↦ by simpa using h }

/-- Distinct labels have distance one. -/
theorem dist_eq_one {x y : DiscreteCore K} (h : x ≠ y) : dist x y = 1 := by
  classical
  change (if x = y then 0 else 1) = 1
  simp [h]

instance : DiscreteUniformity (DiscreteCore K) := by
  constructor
  apply Metric.uniformSpace_eq_bot.mpr
  refine ⟨1, zero_lt_one, fun x y hxy ↦ ?_⟩
  exact le_of_eq (dist_eq_one hxy).symm

/-- Every discrete-core distance is at most one. -/
theorem dist_le_one (x y : DiscreteCore K) : dist x y ≤ 1 := by
  classical
  change (if x = y then (0 : ℝ) else 1) ≤ 1
  split_ifs <;> norm_num

/-- The discrete wrapper is equivalent to the underlying labels. -/
def equiv : DiscreteCore K ≃ K where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance [Nonempty K] : Nonempty (DiscreteCore K) := ⟨⟨Classical.arbitrary K⟩⟩

instance [Infinite K] : Infinite (DiscreteCore K) :=
  Infinite.of_injective equiv.symm equiv.symm.injective

end DiscreteCore

/-- The usual disjoint sum with its standard complete sum metric. -/
def SumMetric (X Y : Type*) := X ⊕ Y

namespace SumMetric

variable {X Y : Type*}

instance [TopologicalSpace X] [TopologicalSpace Y] : TopologicalSpace (SumMetric X Y) :=
  inferInstanceAs (TopologicalSpace (X ⊕ Y))

instance [MetricSpace X] [MetricSpace Y] : MetricSpace (SumMetric X Y) := Metric.metricSpaceSum

instance [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y] :
    CompleteSpace (SumMetric X Y) := inferInstanceAs (CompleteSpace (X ⊕ Y))

instance [TopologicalSpace X] [TopologicalSpace Y]
    [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y] :
    TotallyDisconnectedSpace (SumMetric X Y) := inferInstanceAs (TotallyDisconnectedSpace (X ⊕ Y))

end SumMetric

/-- A disjoint sum whose cross-distances are one. -/
abbrev UnitSum (X Y : Type*) := BoundedMetric (SumMetric X Y)

namespace UnitSum

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The left inclusion into the unit-distance sum. -/
def inl (x : X) : UnitSum X Y := ⟨Sum.inl x⟩

/-- The right inclusion into the unit-distance sum. -/
def inr (y : Y) : UnitSum X Y := ⟨Sum.inr y⟩

/-- The unit-distance sum has the ordinary disjoint-sum topology. -/
def homeomorph : UnitSum X Y ≃ₜ X ⊕ Y := BoundedMetric.homeomorph

/-- Left distances are the truncated original distances. -/
theorem dist_inl (x y : X) : dist (inl (Y := Y) x) (inl y) = min 1 (dist x y) := rfl

/-- Right distances are the truncated original distances. -/
theorem dist_inr (x y : Y) : dist (inr (X := X) x) (inr y) = min 1 (dist x y) := rfl

/-- Cross-distances in the unit-distance sum are one. -/
theorem dist_inl_inr (x : X) (y : Y) : dist (inl x) (inr y) = 1 := by
  apply min_eq_left
  exact Metric.Sum.one_le_dist_inl_inr

/-- A unit-bounded left summand embeds isometrically. -/
theorem isometry_inl (hX : ∀ x y : X, dist x y ≤ 1) : Isometry (inl (X := X) (Y := Y)) :=
  Isometry.of_dist_eq fun x y ↦ (dist_inl x y).trans (min_eq_right (hX x y))

/-- A unit-bounded right summand embeds isometrically. -/
theorem isometry_inr (hY : ∀ x y : Y, dist x y ≤ 1) : Isometry (inr (X := X) (Y := Y)) :=
  Isometry.of_dist_eq fun x y ↦ (dist_inr x y).trans (min_eq_right (hY x y))

end UnitSum

/-- Add every missing label as an isolated point. -/
abbrev Padding (X K : Type*) (L : Set K) := UnitSum X (DiscreteCore ↥(Lᶜ))

namespace Padding

variable {X K : Type*} [MetricSpace X] (L : Set K) (p : L → X)

/-- The common-core inclusion in a padded piece. -/
def port (k : DiscreteCore K) : Padding X K L := by
  classical
  exact if hk : k.val ∈ L then UnitSum.inl (p ⟨k.val, hk⟩)
    else UnitSum.inr ⟨⟨k.val, hk⟩⟩

omit [MetricSpace X] in
/-- A present label is sent to its original port. -/
theorem port_mem (k : K) (hk : k ∈ L) :
    port L p ⟨k⟩ = UnitSum.inl (p ⟨k, hk⟩) := by simp [port, hk]

omit [MetricSpace X] in
/-- A missing label is sent to its added isolated point. -/
theorem port_notMem (k : K) (hk : k ∉ L) :
    port L p ⟨k⟩ = UnitSum.inr ⟨⟨k, hk⟩⟩ := by simp [port, hk]

/-- Unit-separated original ports and isolated missing labels give an isometric
copy of the entire core. -/
theorem isometry_port (hp : ∀ a b : L, a ≠ b → dist (p a) (p b) = 1) : Isometry (port L p) := by
  classical
  apply Isometry.of_dist_eq
  intro a b
  by_cases hab : a = b
  · simp [hab]
  rw [DiscreteCore.dist_eq_one hab]
  have hv : a.val ≠ b.val := fun h ↦ hab (DiscreteCore.equiv.injective h)
  by_cases ha : a.val ∈ L <;> by_cases hb : b.val ∈ L
  · rw [show a = DiscreteCore.mk a.val from rfl, show b = DiscreteCore.mk b.val from rfl,
      port_mem L p _ ha, port_mem L p _ hb, UnitSum.dist_inl]
    rw [hp _ _ (fun h ↦ hv (congrArg Subtype.val h))]
    simp
  · rw [show a = DiscreteCore.mk a.val from rfl, show b = DiscreteCore.mk b.val from rfl,
      port_mem L p _ ha, port_notMem L p _ hb, UnitSum.dist_inl_inr]
  · rw [dist_comm, show a = DiscreteCore.mk a.val from rfl,
      show b = DiscreteCore.mk b.val from rfl, port_mem L p _ hb, port_notMem L p _ ha,
      UnitSum.dist_inl_inr]
  · rw [show a = DiscreteCore.mk a.val from rfl, show b = DiscreteCore.mk b.val from rfl,
      port_notMem L p _ ha, port_notMem L p _ hb, UnitSum.dist_inr]
    have hn : (DiscreteCore.mk (⟨a.val, ha⟩ : ↥(Lᶜ))) ≠ ⟨⟨b.val, hb⟩⟩ :=
      fun h ↦ hv (congrArg (fun k ↦ k.val.val) h)
    rw [DiscreteCore.dist_eq_one hn]
    simp

/-- Every color in a punctured piece occurs on one of its surviving ports. -/
def DetectsPortColors : Prop :=
  ∀ (F : Set X), F.Finite → ∀ f : ↥(Fᶜ) → Bool, Continuous f →
    ∀ x : ↥(Fᶜ), ∃ (k : L) (hk : p k ∉ F), f ⟨p k, hk⟩ = f x

/-- Adding missing labels preserves robust detection of colors by ports. -/
theorem detectsPortColors (hX : ∀ x y : X, dist x y ≤ 1)
    (hdet : DetectsPortColors L p) (F : Set (Padding X K L)) (hF : F.Finite)
    (f : ↥(Fᶜ) → Bool) (hf : Continuous f) (x : ↥(Fᶜ)) :
    ∃ (k : DiscreteCore K) (hk : port L p k ∉ F), f ⟨port L p k, hk⟩ = f x := by
  let inc : X → Padding X K L := UnitSum.inl
  have hi : Isometry inc := UnitSum.isometry_inl hX
  let P : Set X := inc ⁻¹' F
  have hP : P.Finite := hF.preimage hi.injective.injOn
  let into : ↥(Pᶜ) → ↥(Fᶜ) := fun z ↦ ⟨inc z, z.property⟩
  have hinto : Continuous into := (hi.continuous.comp continuous_subtype_val).subtype_mk _
  rcases x with ⟨⟨x | x⟩, hx⟩
  · obtain ⟨k, hk, heq⟩ := hdet P hP (f ∘ into) (hf.comp hinto) ⟨x, hx⟩
    have hport : port L p ⟨k.val⟩ = inc (p k) := port_mem L p k.val k.property
    refine ⟨⟨k.val⟩, hport ▸ hk, ?_⟩
    convert heq using 1
    · congr 1
      exact Subtype.ext hport
    · rfl
  · have heq : port L p ⟨x.val.val⟩ = UnitSum.inr x := port_notMem L p _ x.val.property
    refine ⟨⟨x.val.val⟩, heq ▸ hx, ?_⟩
    congr 1
    exact Subtype.ext heq

variable {M : Type*} [MetricSpace M] (g : X → M) (c : K → M)

/-- Extend the carrier map to the newly added labels. -/
def map (x : Padding X K L) : M := Sum.elim g (fun k ↦ c k.val.val) x.val

omit [MetricSpace X] [MetricSpace M] in
/-- The extended map agrees with the original map on the original summand. -/
theorem map_inl (x : X) : map L g c (UnitSum.inl x) = g x := rfl

omit [MetricSpace X] [MetricSpace M] in
/-- The extended map sends a missing label to its carrier point. -/
theorem map_inr (k : DiscreteCore ↥(Lᶜ)) : map L g c (UnitSum.inr k) = c k.val.val := rfl

/-- Padding preserves a unit Lipschitz bound when the carrier has diameter at most one. -/
theorem lipschitz_map (hg : LipschitzWith 1 g) (hM : ∀ a b : M, dist a b ≤ 1) :
    LipschitzWith 1 (map L g c) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨a | a⟩ ⟨b | b⟩ <;> simp only [NNReal.coe_one, one_mul]
  · exact le_min (hM _ _) (hg.dist_le_mul a b |>.trans_eq (one_mul _))
  · exact (hM _ _).trans_eq (UnitSum.dist_inl_inr a b).symm
  · exact (hM _ _).trans_eq ((dist_comm (UnitSum.inr a) (UnitSum.inl b)).trans
      (UnitSum.dist_inl_inr b a)).symm
  · by_cases hab : a = b
    · simp [hab]
    · change dist (c a.val.val) (c b.val.val) ≤ min 1 (dist a b)
      rw [DiscreteCore.dist_eq_one hab, min_self]
      exact hM _ _

omit [MetricSpace X] [MetricSpace M] in
/-- The padded map has the prescribed value at every core port. -/
theorem map_port (hc : ∀ k : L, g (p k) = c k) (k : DiscreteCore K) :
    map L g c (port L p k) = c k.val := by
  classical
  by_cases hk : k.val ∈ L
  · rw [show k = DiscreteCore.mk k.val from rfl, port_mem L p _ hk, map_inl, hc]
  · rw [show k = DiscreteCore.mk k.val from rfl, port_notMem L p _ hk, map_inr]

omit [MetricSpace X] [MetricSpace M] in
/-- Singleton core fibers are preserved when missing labels are padded in. -/
theorem eq_port_of_map_eq (hc : Injective c)
    (hcore : ∀ x k, g x = c k → ∃ hk : k ∈ L, x = p ⟨k, hk⟩)
    (x : Padding X K L) (k : DiscreteCore K) (hx : map L g c x = c k.val) :
    x = port L p k := by
  classical
  rcases x with ⟨x | x⟩
  · obtain ⟨hk, heq⟩ := hcore x k.val hx
    rw [show k = DiscreteCore.mk k.val from rfl, port_mem L p _ hk, heq]
    rfl
  · have heq : x.val.val = k.val := hc hx
    have hk : k.val ∉ L := heq ▸ x.val.property
    rw [show k = DiscreteCore.mk k.val from rfl, port_notMem L p _ hk]
    exact congrArg (fun z ↦ UnitSum.inr (X := X) (DiscreteCore.mk z))
      (Subtype.ext heq)

end Padding

end TopologyByExample.MetricAmalgam
end

/-! ## Completed-row data for the thin Polish seed -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.Conj5ThinSeed

/-- The compact horizontal Cantor coordinate. -/
abbrev Horizontal := ↥cantorSet

/-- The ambient plane relative to the horizontal Cantor set. -/
abbrev Ambient := Horizontal × ℝ

/-- The closed vertical band between two endpoint functions. -/
def band (lower upper : Horizontal → ℝ) : Set Ambient :=
  {p | lower p.1 ≤ p.2 ∧ p.2 ≤ upper p.1}

/-- Geometric data for pairwise disjoint completed rows with dense jump ports. -/
structure StripData where
  /-- The lower endpoint of each vertical row fiber. -/
  lower : ℕ → Horizontal → ℝ
  /-- The upper endpoint of each vertical row fiber. -/
  upper : ℕ → Horizontal → ℝ
  /-- Lower endpoints are lower semicontinuous. -/
  lower_semicontinuous : ∀ n, LowerSemicontinuous (lower n)
  /-- Upper endpoints are upper semicontinuous. -/
  upper_semicontinuous : ∀ n, UpperSemicontinuous (upper n)
  /-- Every vertical row fiber is nonempty. -/
  lower_le_upper : ∀ n c, lower n c ≤ upper n c
  /-- Every completed row is compact. -/
  compact_band : ∀ n, IsCompact (band (lower n) (upper n))
  /-- Distinct completed rows are disjoint. -/
  disjoint_band : Pairwise (fun n m ↦ Disjoint (band (lower n) (upper n))
    (band (lower m) (upper m)))
  /-- The coordinate of each prescribed midpoint port. -/
  coordinate : ℕ × ℕ → Horizontal
  /-- No two midpoint ports, even in different rows, share a coordinate. -/
  coordinate_injective : Function.Injective coordinate
  /-- The jump coordinates are dense in each row. -/
  dense_coordinate : ∀ n, DenseRange (fun k ↦ coordinate (n, k))
  /-- Every jump coordinate is accumulated from the left. -/
  left_accumulation : ∀ j, coordinate j ∈ closure (Iio (coordinate j))
  /-- Every jump coordinate is accumulated from the right. -/
  right_accumulation : ∀ j, coordinate j ∈ closure (Ioi (coordinate j))
  /-- The height of each prescribed midpoint port. -/
  midpoint : ℕ × ℕ → ℝ
  /-- Every midpoint lies strictly above its lower endpoint. -/
  lower_lt_midpoint : ∀ j, lower j.1 (coordinate j) < midpoint j
  /-- Every midpoint lies strictly below its upper endpoint. -/
  midpoint_lt_upper : ∀ j, midpoint j < upper j.1 (coordinate j)
  /-- Away from its own jump coordinates, a row has singleton fibers. -/
  singleton_fiber : ∀ n c, c ∉ range (fun k ↦ coordinate (n, k)) →
    lower n c = upper n c
  /-- Both row endpoints approach the lower endpoint from the left of a jump. -/
  left_limit : ∀ j, Tendsto (fun c ↦ (lower j.1 c, upper j.1 c))
    (𝓝[Iio (coordinate j)] (coordinate j))
    (𝓝 (lower j.1 (coordinate j), lower j.1 (coordinate j)))
  /-- Both row endpoints approach the upper endpoint from the right of a jump. -/
  right_limit : ∀ j, Tendsto (fun c ↦ (lower j.1 c, upper j.1 c))
    (𝓝[Ioi (coordinate j)] (coordinate j))
    (𝓝 (upper j.1 (coordinate j), upper j.1 (coordinate j)))
  /-- Each row has vertical oscillation at most one. -/
  vertical_bound : ∀ (n : ℕ) (p : Ambient), p ∈ band (lower n) (upper n) →
    ∀ (q : Ambient), q ∈ band (lower n) (upper n) → dist p.2 q.2 ≤ 1
  /-- Every nonempty open vertical interval meets a completed row. -/
  vertical_dense : ∀ (c : Horizontal) (a b : ℝ), a < b →
    ∃ n t, t ∈ Ioo a b ∧ (c, t) ∈ band (lower n) (upper n)

namespace StripData

variable (d : StripData)

/-- One completed row. -/
def row (n : ℕ) : Set Ambient := band (d.lower n) (d.upper n)

/-- The point of the ambient plane at a prescribed midpoint. -/
def port (j : ℕ × ℕ) : Ambient := (d.coordinate j, d.midpoint j)

/-- The retained midpoint ports in one row. -/
def ports (n : ℕ) : Set Ambient := range (fun k ↦ d.port (n, k))

/-- All exceptional horizontal jump coordinates. -/
def exceptional : Set Horizontal := range d.coordinate

/-- The full strip retains midpoint ports and deletes the rest of every row. -/
def strip : Set Ambient := (⋃ n, d.row n \ d.ports n)ᶜ

/-- The open region strictly above the boundary row. -/
def upperDomain : Set Ambient := {p | d.upper 0 p.1 < p.2}

/-- The horizontal coordinates of the boundary ports. -/
def boundaryCoordinates : Set Horizontal := range (fun k ↦ d.coordinate (0, k))

/-- The thin upper seed retains only the port on every boundary-port fiber. -/
def thin : Set Ambient := d.ports 0 ∪
  ((d.strip ∩ d.upperDomain) \ Prod.fst ⁻¹' d.boundaryCoordinates)

/-- Generic coordinates avoid every jump and every point in a specified deleted set. -/
def genericCoordinates (F : Set Ambient) : Set Horizontal :=
  (d.exceptional ∪ Prod.fst '' F)ᶜ

/-- The full open upper rays over generic coordinates. -/
def genericDomain (F : Set Ambient) : Set Ambient :=
  d.upperDomain ∩ Prod.fst ⁻¹' d.genericCoordinates F

/-- The actual topological seed. -/
abbrev Space := ↥d.thin

/-- Every retained midpoint belongs to its completed row. -/
theorem port_mem_row (j : ℕ × ℕ) : d.port j ∈ d.row j.1 :=
  ⟨(d.lower_lt_midpoint j).le, (d.midpoint_lt_upper j).le⟩

/-- A retained midpoint is not deleted by any row. -/
theorem port_mem_strip (j : ℕ × ℕ) : d.port j ∈ d.strip := by
  intro h
  obtain ⟨n, hn, hnot⟩ := mem_iUnion.mp h
  by_cases hnj : n = j.1
  · subst n
    exact hnot ⟨j.2, rfl⟩
  · exact (disjoint_left.mp (d.disjoint_band hnj)) hn (d.port_mem_row j)

/-- Every boundary port survives in the thinned seed. -/
theorem boundary_port_mem_thin (k : ℕ) : d.port (0, k) ∈ d.thin :=
  Or.inl ⟨k, rfl⟩

/-- The boundary port inclusion in the actual seed. -/
def boundaryPort (k : ℕ) : d.Space := ⟨d.port (0, k), d.boundary_port_mem_thin k⟩

/-- The horizontal coordinate map of the actual seed. -/
def projection (x : d.Space) : Horizontal := x.val.1

/-- The seed coordinate map is continuous. -/
theorem continuous_projection : Continuous d.projection :=
  continuous_fst.comp continuous_subtype_val

/-- Every thin-seed point belongs to the full strip. -/
theorem thin_subset_strip : d.thin ⊆ d.strip := by
  rintro x (⟨k, rfl⟩ | hx)
  · exact d.port_mem_strip (0, k)
  · exact hx.1.1

/-- Projection fibers over the boundary coordinates contain only their port. -/
theorem projection_eq_iff (x : d.Space) (k : ℕ) :
    d.projection x = d.coordinate (0, k) ↔ x = d.boundaryPort k := by
  constructor
  · intro h
    apply Subtype.ext
    rcases x.property with ⟨l, hl⟩ | hx
    · have heq : d.coordinate (0, l) = d.coordinate (0, k) :=
        (congrArg Prod.fst hl).trans h
      have hlk : l = k := congrArg Prod.snd (d.coordinate_injective heq)
      simpa [hlk, boundaryPort] using hl.symm
    · exact False.elim (hx.2 ⟨k, h.symm⟩)
  · rintro rfl
    rfl

end StripData

end TopologyByExample.Conj5ThinSeed
end
