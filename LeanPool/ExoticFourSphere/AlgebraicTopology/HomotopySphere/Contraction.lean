/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.AlgebraicTopology.HomotopySphere.PolyhedralExtension
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Kuratowski
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Metrizable.Urysohn

/-!
A finite nerve approximates a compact subspace of a normed space. Neighborhood extension
transfers a contraction from the finite complex to the original map.
-/

namespace ExoticFourSphere

open AlgebraicTopology.SimplexGeometry

@[expose] public section

namespace AlgebraicTopology.HomotopySphere
open Set Function Filter Topology TopologicalSpace Metric
open SingularChains SingularChains.Chains SimplexHomotopy SkeletalHomotopy FaceEmbedding
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X]
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {n : ℕ} (p : Fin (n + 1) → V) (K : Set V) (r : ℝ)
/-- The condition `∀ i : Fin (n + 1), H i ≠ 0 → p i ∈ ball x r`. -/
abbrev SupportsNear (H : DomainSimplex n) (x : V) := ∀ i : Fin (n + 1), H i ≠ 0 → p i ∈ ball x r
/-- The subset of `x : DomainSimplex n` satisfying `∃ y ∈ K, SupportsNear p r x y`. -/
def nerve := {x : DomainSimplex n | ∃ y ∈ K, SupportsNear p r x y}
omit [NormedSpace ℝ V] in
lemma nerve_coveredByFaces : FaceEmbedding.CoveredByFaces (nerve p K r) := by
  rintro x ⟨y, hy, h⟩
  obtain ⟨k, f, hf, heq, hpos⟩ := FaceEmbedding.exists_relative_interior_face x
  refine ⟨k, f, ⟨hf, heq.symm⟩, ?_⟩
  rintro _ ⟨c, rfl⟩
  refine ⟨y, hy, fun i hi => ?_⟩
  by_cases hmem : i ∈ range f
  · obtain ⟨j, rfl⟩ := hmem
    apply h
    rw [heq, faceMap_coord]
    exact fun hz => hpos ⟨j, hz⟩
  · exact (hi (coord_zero_of_notMem f c hmem)).elim

/-- Barycentric map defined by `∑ i, x i • p i`. -/
def barycentricMap (x : DomainSimplex n) := ∑ i, x i • p i
lemma continuous_barycentricMap : Continuous
    (barycentricMap p) := by apply continuous_finsetSum; intro i _; exact (((continuous_apply
      i).comp continuous_subtype_val).smul continuous_const)
lemma barycentricMap_mem_ball (x : DomainSimplex n) (v : V) (t : SupportsNear p r x v) :
    barycentricMap p x ∈ ball v r := by
 unfold barycentricMap; rw [← finsum_eq_sum_of_fintype]; exact (convex_ball v r).finsum_mem (fun
   i => simplexSet.zero_le x i) (by rw [finsum_eq_sum_of_fintype]; exact simplexSet.sum_eq_one x) t

-- finite carrier choose
namespace Approximation
variable {K r} {p}
omit [NormedSpace ℝ V] in
lemma exists_finite_ball_cover (t : IsCompact K) (v : K.Nonempty) (r : ℝ) (h : 0 < r) : ∃ n :
    ℕ,∃ p : Fin (n + 1) → V, ∀ y ∈ K,∃ i, y ∈ ball (p i) r := by
  classical
  obtain ⟨x, hx⟩ := v
  obtain ⟨W, hW⟩ := t.elim_finite_subcover (fun y : K => ball y.val r)
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self h⟩)
  obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (hW hx)
  have hcard : Fintype.card W ≠ 0 := (Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩).ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨n, fun i => (e.symm i).val.val, fun y hy => ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hW hy)
  refine ⟨e ⟨z, hz⟩, ?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply]
  exact hyz

omit [NormedSpace ℝ V] in
lemma exists_nerve_map (t : IsCompact K) (h : ∀ y ∈ K, ∃ i, y ∈ ball (p i) r) : ∃ f : C(K,
  DomainSimplex n), ∀ x : K, SupportsNear (n := n) p r (f x) x.val := by
  let : CompactSpace (↥K) := isCompact_iff_compactSpace.mp t
  let U (i : Fin (n + 1)) := {x : K | x.val ∈ ball (p i) r}
  obtain ⟨f, hu⟩ := PartitionOfUnity.exists_isSubordinate (X := ↥K)
    isClosed_univ U (fun _ => isOpen_ball.preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr (h x.val x.prop))
  let g (x : K) : DomainSimplex n := ⟨fun i => f i x, fun i => f.nonneg _ _, by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (mem_univ x)⟩
  refine ⟨⟨g, Continuous.subtype_mk (continuous_pi fun i => (f i).continuous) _⟩,
    fun x i hi => Metric.mem_ball_comm.mpr ?_⟩
  exact hu i (subset_closure hi)

-- approximate inclusion of K into U, returning homotopy to a map through finite-homot card
omit [NormedSpace ℝ V] in
lemma approximate_by_nerve [NormedSpace ℝ V] {U : Set V} (e : IsOpen U) (a : IsCompact K)
    (c : K.Nonempty)
    (h : K ⊆ U) : ∃ k : ℕ,∃ B : Set (DomainSimplex k), FaceEmbedding.CoveredByFaces B ∧ ∃
    (f : C(K, B)) (g : C(B, U)), Nonempty ((ContinuousMap.inclusion h).Homotopy (g.comp f)) := by
  obtain ⟨r, hr, hU⟩ := a.exists_thickening_subset_open e h
  obtain ⟨n, p, hp⟩ := exists_finite_ball_cover a c _ hr
  obtain ⟨f, hf⟩ := exists_nerve_map a hp
  let B := nerve p K r
  have hball (v : K) : ball v.val r ⊆ U :=
    fun x hx => hU (mem_thickening_iff.mpr ⟨v.val, v.prop, hx⟩)
  let g : C(B, U) := ⟨fun x => ⟨barycentricMap p x.val, by
    obtain ⟨z, hz, hx⟩ := x.prop
    exact hball ⟨z, hz⟩ (barycentricMap_mem_ball p r _ _ hx)⟩,
    by
      apply Continuous.subtype_mk
      exact (continuous_barycentricMap p).comp continuous_subtype_val⟩
  let lift : C(K, B) :=
    ⟨fun x => ⟨f x, x.val, x.prop, hf x⟩, f.continuous.subtype_mk _⟩
  have hnear (v : K) : (g (lift v)).val ∈ ball v.val r :=
    barycentricMap_mem_ball p r _ _ (hf v)
  let interpolation (x : I × K) : U :=
    ⟨(1 - x.1.val) • x.2.val + x.1.val • (g (lift x.2)).val,
      hball x.2 (convex_ball x.2.val r (mem_ball_self hr) (hnear x.2)
        (unitInterval.one_sub_nonneg x.1) x.1.prop.1 (by simp))⟩
  refine ⟨n, B, nerve_coveredByFaces p K r, lift, g, ?_⟩
  exact ⟨{ toContinuousMap := ⟨interpolation, by unfold interpolation; fun_prop⟩
           map_zero_left x := Subtype.ext (by
             change (1 - (0 : ℝ)) • _ + (0 : ℝ) • _ = _
             simp)
           map_one_left x := Subtype.ext (by
             change (1 - (1 : ℝ)) • _ + (1 : ℝ) • _ = _
             simp) }⟩

variable (x : X)

omit [NormedSpace ℝ V] in
lemma homotopy_of_empty (f : C(K, X)) (h : K = ∅) :
    Nonempty (f.Homotopy (ContinuousMap.const _ x)) := by
  subst K
  have r : f = ContinuousMap.const _ x := ContinuousMap.ext (fun v => False.elim v.prop)
  exact ⟨(ContinuousMap.Homotopy.refl f).cast rfl r⟩

lemma exists_nullHomotopy (f : C(K, X)) (k : IsCompact K) (v : LocallyEuclidean X)
    (t : ∀ n, Nonempty (ContractionSystem x (fun _ => True) n)) :
    Nonempty (f.Homotopy (ContinuousMap.const _ x)) := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact homotopy_of_empty x f h
  · let : Nonempty X := ⟨x⟩
    obtain ⟨U, hKU, hU, F, hF⟩ := LocallyEuclidean.agrees_on_domain f v k
    obtain ⟨n, B, hB, D, H, w⟩ := approximate_by_nerve hU k h hKU
    let Q : C(B, X) := F.comp H
    have contraction := FaceEmbedding.exists_contraction (t n).some Q (fun _ _ => trivial) hB
    have hcomp : f.Homotopic (Q.comp D) := by
      have eq : f = F.comp (ContinuousMap.inclusion hKU) := ContinuousMap.ext hF
      rw [eq]
      exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl F) w
    exact hcomp.trans (ContinuousMap.Homotopic.comp contraction (ContinuousMap.Homotopic.refl D))

end Approximation
end
-- general compact domain metrized
variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
namespace LocallyEuclidean
variable (p : LocallyEuclidean X) (x : X)
include p
theorem nullHomotopic_of_contractions
    (t : ∀ n, Nonempty (ContractionSystem x (fun _ => True) n)) (f : C(Z, X)) : Nonempty
    (f.Homotopy (ContinuousMap.const _ x)) := by
  let := TopologicalSpace.metrizableSpaceMetric Z
  let g := kuratowskiEmbedding Z
  let S := range g
  have hg : IsEmbedding g := (kuratowskiEmbedding.isometry Z).isEmbedding
  let h : Z ≃ₜ S := hg.toHomeomorph
  let F : C(S, X) := f.comp ⟨h.symm, h.symm.continuous⟩
  let w : C(Z, S) := ⟨h, h.continuous⟩
  have A : f = F.comp w := by
    ext y
    change f y = f (h.symm (h y))
    rw [Homeomorph.symm_apply_apply]
  exact A ▸ ContinuousMap.Homotopic.comp
    (Approximation.exists_nullHomotopy x F (isCompact_range hg.continuous) p t)
    (ContinuousMap.Homotopic.refl w)

variable [SimplyConnectedSpace X]
lemma nullHomotopic_of_acyclic (puncture : ∀ i, Subsingleton (Homology ℤ X (i + 1)))
    (f : C(Z, X)) : Nonempty (f.Homotopy (ContinuousMap.const _ x)) :=
    p.nullHomotopic_of_contractions x (SkeletalHomotopy.exists_contractionSystem x puncture) f
end LocallyEuclidean
end
end AlgebraicTopology.HomotopySphere

end

end ExoticFourSphere
