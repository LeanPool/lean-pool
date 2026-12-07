/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FiniteProductRiskDraft
public import LeanPool.CyclicCompressionKMS.C126ContinuousCyclicCorrelation
public import LeanPool.CyclicCompressionKMS.C126TraceNormContinuity

/-!
# Compact orbit approximation

Finite-outcome choices are made directly on the compact group. The
hypothesis is full stabilizer inclusion for that same group.
-/

@[expose] public section

noncomputable section
namespace C126CompactOrbitAccuracyDraft
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126TraceNormCore C126TraceNormProducts
open C126TraceNormContinuity C126ContinuousCyclicCorrelation
open scoped BigOperators Matrix Topology
attribute [local instance] Classical.propDecidable

/-- The sum of the absolute entrywise differences of two matrices. -/
def coord {A : Type} [Fintype A] (X Z : Mat A) : ℝ := ∑ i, ∑ j, ‖X i j - Z i j‖

theorem coord_nonneg {A : Type} [Fintype A] (X Z : Mat A) : 0 ≤ coord X Z := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem coord_symm {A : Type} [Fintype A] (X Z : Mat A) : coord X Z = coord Z X := by
  simp only [coord, norm_sub_rev]

theorem coord_triangle {A : Type} [Fintype A] (X Y Z : Mat A) :
    coord X Z ≤ coord X Y + coord Y Z := by
  unfold coord
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => norm_sub_le_norm_sub_add_norm_sub _ _ _)

theorem coord_eq_zero_iff {A : Type} [Fintype A] (X Z : Mat A) :
    coord X Z = 0 ↔ X = Z := by
  classical
  constructor
  · intro h
    funext i j
    have hrow : ∑ k, ‖X i k - Z i k‖ ≤ coord X Z := by
      exact Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg (fun l _ => norm_nonneg (X k l-Z k l))) (Finset.mem_univ i)
    have hij : ‖X i j - Z i j‖ ≤ ∑ k, ‖X i k - Z i k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (X i k-Z i k)) (Finset.mem_univ j)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  · rintro rfl
    simp [coord]

theorem continuous_coord {A : Type} [Fintype A] :
    Continuous (fun q : Mat A × Mat A => coord q.1 q.2) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((show Continuous (fun q : Mat A × Mat A => q.1 i j) from
    (continuous_apply_apply i j).comp continuous_fst).sub
    (show Continuous (fun q : Mat A × Mat A => q.2 i j) from
    (continuous_apply_apply i j).comp continuous_snd)).norm

section GroupOrbit
variable {G A T : Type} [Group G] [TopologicalSpace G] [groupTopology : IsTopologicalGroup G]
  [CompactSpace G] [Fintype A] [Fintype T] [DecidableEq A] [DecidableEq T]

/-- The source seed conjugated by the representation matrix of a group element. -/
def orbit (U : Rep G A) (ρ : Mat A) (g : G) : Mat A :=
  Matrix.of.symm (conjugate (U.matrix g) (Matrix.of ρ))

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_continuous (U : Rep G A) (ρ : Mat A) : Continuous (orbit U ρ) :=
  (U.continuous.matrix_mul continuous_const).matrix_mul U.continuous.matrix_conjTranspose

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_one (U : Rep G A) (ρ : Mat A) : orbit U ρ 1 = ρ := by
  simp [orbit, conjugate, U.one]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_mul (U : Rep G A) (ρ : Mat A) (g h : G) :
    orbit U ρ (g*h) = orbit U (orbit U ρ h) g := by
  unfold orbit
  rw [U.mul, conjugate_mul]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_cancel (U : Rep G A) (ρ : Mat A) (g : G) :
    orbit U (orbit U ρ g⁻¹) g = ρ := by
  rw [← orbit_mul, mul_inv_cancel, orbit_one]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_density (U : Rep G A) (ρ : Mat A)
    (hρ : Density (Matrix.of ρ)) (g : G) : Density (Matrix.of (orbit U ρ g)) :=
  conjugate_density _ _ (U.unitary g).1 hρ

omit groupTopology in
/-- For each finite outcome, use this theorem separately and make finite
choice. No measurable nearest-point section on all ambient matrices. -/
theorem exists_nearest (U : Rep G A) (ρ X : Mat A) :
    ∃ h : G, ∀ k : G, coord X (orbit U ρ h) ≤ coord X (orbit U ρ k) := by
  have hc : Continuous (fun h : G => coord X (orbit U ρ h)) :=
    (continuous_coord (A := A)).comp (show Continuous (fun h : G => (X, orbit U ρ h)) from
      continuous_const.prodMk (orbit_continuous U ρ))
  obtain ⟨h,_,hm⟩ := isCompact_univ.exists_isMinOn
    (show (Set.univ : Set G).Nonempty from ⟨1, Set.mem_univ 1⟩) hc.continuousOn
  exact ⟨h, isMinOn_univ_iff.mp hm⟩

/-- A group element chosen to minimize the coordinate discrepancy between the orbit and the given
matrix. -/
def nearest (U : Rep G A) (ρ X : Mat A) : G := Classical.choose (exists_nearest U ρ X)

omit groupTopology in
theorem nearest_min (U : Rep G A) (ρ X : Mat A) (k : G) :
    coord X (orbit U ρ (nearest U ρ X)) ≤ coord X (orbit U ρ k) :=
  Classical.choose_spec (exists_nearest U ρ X) k

omit groupTopology in
theorem nearest_error (U : Rep G A) (ρ X : Mat A) (k : G) :
    coord (orbit U ρ (nearest U ρ X)) (orbit U ρ k) ≤
      2 * coord X (orbit U ρ k) := by
  have ht := coord_triangle (orbit U ρ (nearest U ρ X)) X (orbit U ρ k)
  rw [coord_symm (orbit U ρ (nearest U ρ X)) X] at ht
  have hm := nearest_min U ρ X k
  linarith

theorem distance_nonneg {B : Type} [Fintype B] (X Z : Mat B) :
    0 ≤ distance X Z := div_nonneg (traceNorm_nonneg _) (by norm_num)

theorem distance_density_le_one {B : Type} [Fintype B]
    (X Z : Mat B) (hX : Density (Matrix.of X)) (hZ : Density (Matrix.of Z)) :
    distance X Z ≤ 1 := by
  have hx : traceNorm X = 1 := by
    refine (traceNorm_positive_trace (Matrix.of X) hX.1).trans ?_
    change (Matrix.trace (Matrix.of X)).re = 1
    rw [hX.2]
    rfl
  have hz : traceNorm Z = 1 := by
    refine (traceNorm_positive_trace (Matrix.of Z) hZ.1).trans ?_
    change (Matrix.trace (Matrix.of Z)).re = 1
    rw [hZ.2]
    rfl
  have ht := traceNorm_add_le X (-Z)
  rw [traceNorm_neg, hx, hz] at ht
  change traceNorm (X-Z) / 2 ≤ 1
  rw [sub_eq_add_neg]
  linarith

theorem continuous_distance {B : Type} [Fintype B] :
    Continuous (fun q : Mat B × Mat B => distance q.1 q.2) :=
  (continuous_traceNorm.comp (continuous_fst.sub continuous_snd)).div_const 2

theorem zero_distance {B : Type} [Fintype B] (X : Mat B) : distance X X = 0 := by
  simp [distance, traceNorm_zero]

/-- The stabilizer is literally every g in the same estimated group. -/
def FullStabilizerInclusion (U : Rep G A) (V : Rep G T) (ρ : Mat A) (σ : Mat T) : Prop :=
  ∀ g : G, orbit U ρ g = ρ → orbit V σ g = σ

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_fiber_target_zero (U : Rep G A) (V : Rep G T) (ρ : Mat A) (σ : Mat T)
    (hH : FullStabilizerInclusion U V ρ σ) (g h : G)
    (ha : coord (orbit U ρ h) (orbit U ρ g⁻¹) = 0) :
    distance (orbit V σ (g*h)) σ = 0 := by
  have he := (coord_eq_zero_iff _ _).mp ha
  have hs : orbit U ρ (g*h) = ρ := by
    rw [orbit_mul, he, orbit_cancel]
  rw [hH (g*h) hs, zero_distance]

/-- Compact bad-pair minimum. Empty bad set is handled by the installed
positive-lower-bound theorem; no positivity/faithfulness is added to ρ. -/
theorem compact_fiber_accuracy {K : Type} [TopologicalSpace K] [CompactSpace K]
    (a b : K → ℝ) (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ q, 0 ≤ a q) (hzero : ∀ q, a q = 0 → b q = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q, a q < δ → b q < η := by
  let B : Set K := {q | η ≤ b q}
  have hB : IsCompact B := by
    have hc : IsClosed B := isClosed_le continuous_const hb
    simpa only [Set.univ_inter] using isCompact_univ.inter_right hc
  have hpos : ∀ q ∈ B, (0 : ℝ) < a q := by
    intro q hq
    by_contra hn
    have he : a q = 0 := le_antisymm (le_of_not_gt hn) (ha0 q)
    have hz := hzero q he
    have : η ≤ 0 := by simpa only [B, Set.mem_ofPred_eq, hz] using hq
    linarith
  obtain ⟨δ,hδ,hmin⟩ := hB.exists_forall_le' ha.continuousOn hpos
  refine ⟨δ,hδ,?_⟩
  intro q hq
  by_contra hbad
  have hm := hmin q (by exact le_of_not_gt hbad)
  linarith

theorem full_stabilizer_uniform_accuracy (U : Rep G A) (V : Rep G T)
    (ρ : Mat A) (σ : Mat T) (hH : FullStabilizerInclusion U V ρ σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g h : G,
      coord (orbit U ρ h) (orbit U ρ g⁻¹) < δ →
        distance (orbit V σ (g*h)) σ < η := by
  let a : G × G → ℝ := fun q => coord (orbit U ρ q.2) (orbit U ρ q.1⁻¹)
  let b : G × G → ℝ := fun q => distance (orbit V σ (q.1*q.2)) σ
  have hc1 : Continuous (fun q : G × G => orbit U ρ q.2) :=
    (orbit_continuous U ρ).comp continuous_snd
  have hc2 : Continuous (fun q : G × G => orbit U ρ q.1⁻¹) :=
    (orbit_continuous U ρ).comp (show Continuous (fun q : G × G => q.1⁻¹) from
      continuous_fst.inv)
  have hpair : Continuous (fun q : G × G => (orbit U ρ q.2, orbit U ρ q.1⁻¹)) :=
    hc1.prodMk hc2
  have ha : Continuous a := by
    change Continuous (fun q : G × G => ∑ i : A, ∑ j : A,
      ‖orbit U ρ q.2 i j - orbit U ρ q.1⁻¹ i j‖)
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((continuous_apply_apply i j).comp hc1).sub
      ((continuous_apply_apply i j).comp hc2)).norm
  have hc3 : Continuous (fun q : G × G => orbit V σ (q.1*q.2)) :=
    (orbit_continuous V σ).comp (show Continuous (fun q : G × G => q.1*q.2) from
      continuous_fst.mul continuous_snd)
  have htpair : Continuous (fun q : G × G => (orbit V σ (q.1*q.2), σ)) :=
    hc3.prodMk continuous_const
  have hb : Continuous b := by
    change Continuous (fun q : G × G => traceNorm (orbit V σ (q.1*q.2) - σ) / 2)
    exact (continuous_traceNorm.comp (hc3.sub continuous_const)).div_const 2
  obtain ⟨δ,hδ,hm⟩ := compact_fiber_accuracy a b ha hb
    (fun q => coord_nonneg _ _)
    (fun q => orbit_fiber_target_zero U V ρ σ hH q.1 q.2) hη
  exact ⟨δ,hδ,fun g h => hm (g,h)⟩

end GroupOrbit
end C126CompactOrbitAccuracyDraft

-- Ordinary exact-owner axiom audits.
