/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketAction

/-! # Uniform control of any smooth field by a compact full-rank system -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}

variable [FiniteDimensional ℝ E]
local notation "J" => 𝓘(ℝ,E)

theorem euclidean_control {Y : ι → Field J E} (w : Field J E) {K : Set E}
    (k : IsCompact K) (s : ∀ x ∈ K, Parabolic.Spanning Y x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ,
      (l (w.val x))^2 ≤ C * ∑ i, (l ((Y i).val x))^2 := by
  classical
  have a (v : Field J E) : Continuous (fun x => (v.val x : E)) :=
    (contMDiff_vectorSpace_iff_contDiff.mp v.property).continuous
  obtain ⟨S,c,p,b⟩ := compact_frame_bound _ (fun i => a (Y i)) k (by
    intro x j l m
    by_contra! h
    have e : l = 0 := s x j l fun i => sq_eq_zero_iff.mp (le_antisymm (h i) (sq_nonneg _))
    simp [e] at m)
  obtain ⟨M,h⟩ := k.exists_bound_of_continuousOn (a w).continuousOn
  refine ⟨M^2/c,by positivity,?_⟩
  intro x i l
  have r := (l.le_opNorm (w.val x)).trans (mul_le_mul_of_nonneg_left (h _ i) (norm_nonneg _))
  have g : c * ‖l‖^2 ≤ ∑ j, (l ((Y j).val x))^2 :=
    (b x i l).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => sq_nonneg _))
  calc
    _ ≤ (‖l‖ * M)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) r _
    _ = M^2/c * (c * ‖l‖^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left g (by positivity)

omit [FiniteDimensional ℝ E] in
theorem pair_pos (V : ι → Field I X) (f : X → ℝ) (x : X) :
    0 ≤ horizontalPair V f f x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _


variable [MeasurableSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [Nontrivial E]
  (s : SmoothDensity I μ ν)
include s

theorem SmoothDensity.local_control (b : ∀ x, FullRank V x) (w : Field I X) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ U, ∀ f : X → ℝ, CMDiff ∞ f →
        (horizontal w f y)^2 ≤ C * horizontalPair V f f y := by
  obtain ⟨_,h,m⟩ := s.volume_chart x
  obtain ⟨e,Y,d,j,a⟩ := h.fields m (fun i : Option ι => i.elim w V)
  obtain ⟨W,o,l,t,k⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e x)) e.open_target (singleton_subset_iff.mpr (e.map_source j))
  have g : ChartFields V (fun i => Y (some i)) e := fun y i u => a y i (some u)
  obtain ⟨C,p,r⟩ := euclidean_control (Y none) k (Y := fun i => Y (some i)) (by
    intro z i
    have q := d.spanning g (e.map_target (t i)) (b _)
    rwa [e.right_inv (t i)] at q)
  refine ⟨e.source ∩ e ⁻¹' W,e.isOpen_inter_preimage o,⟨j,l rfl⟩,C,p,?_⟩
  intro y i f c
  have v := r _ (subset_closure i.2) (mvfderiv J (f ∘ e.symm) (e y))
  have u (q : Option ι) : horizontal (Y q) (f ∘ e.symm) (e y) =
      horizontal (q.elim w V) f y := by
    simpa [e.left_inv i.1] using d.pull_test a (e.map_source i.1) (c _) q
  change (horizontal (Y none) (f ∘ e.symm) (e y))^2 ≤
    C * ∑ i, (horizontal (Y (some i)) (f ∘ e.symm) (e y))^2 at v
  simpa only [u,Option.elim,horizontalPair,sq] using v


theorem SmoothDensity.field_bound [CompactSpace X] (b : ∀ x, FullRank V x) (w : Field I X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ f : X → ℝ, CMDiff ∞ f →
        (horizontal w f x)^2 ≤ C * horizontalPair V f f x := by
  choose U o j M p h using s.local_control b w
  obtain ⟨S,t⟩ := isCompact_univ.elim_finite_subcover U o
    (fun x _ => mem_iUnion.mpr ⟨x,j x⟩)
  refine ⟨∑ x ∈ S, M x,Finset.sum_nonneg fun x _ => p x,?_⟩
  intro x f c
  obtain ⟨y,i,l⟩ := mem_iUnion₂.mp (t (mem_univ x))
  exact (h y x l f c).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := M) (fun u _ => p u) i) (pair_pos _ _ _))

end
end LiYau.VectorForm
