module

public import LeanPool.C19WeylLaw.CutoffExistence
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The three-dimensional unit ball used by the Weyl count

The full continuum box spectrum is indexed by integer triples. The unit
Euclidean ball is represented in the same coordinate space, with its volume
transported from Mathlib's Euclidean-space measure. No action coefficient
or spectral multiplicity is selected here.
-/

@[expose] public section

namespace WeylC19

open MeasureTheory Metric Pointwise
open scoped Topology
noncomputable section

#check tendsto_card_div_pow_atTop_volume
#check PiLp.volume_preserving_toLp
#check WithLp.toLp
#check PiLp.homeomorph
#check EuclideanSpace.volume_closedBall_fin_three

/-- The Euclidean unit ball in the coordinate space used by integer triples. -/
def unitIntegerBall : Set (Fin 3 → ℝ) :=
  (WithLp.toLp 2) ⁻¹' (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The coordinate ball is compact, hence bounded and measurable. -/
theorem unit_integer_ball_compact : IsCompact unitIntegerBall := by
  let h := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  have himage :
      unitIntegerBall =
        h '' (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    change h.symm ⁻¹' _ = _
    rw [h.preimage_symm]
  rw [himage]
  exact (isCompact_closedBall _ _).image h.continuous

theorem unit_integer_ball_bounded : Bornology.IsBounded unitIntegerBall :=
  unit_integer_ball_compact.isBounded

theorem unit_integer_ball_measurable : MeasurableSet unitIntegerBall :=
  unit_integer_ball_compact.isClosed.measurableSet

/-- The coordinate ball has the ordinary three-dimensional Euclidean volume. -/
theorem unit_integer_ball_volume :
    volume.real unitIntegerBall = Real.pi * 4 / 3 := by
  have hmeasure :
      volume unitIntegerBall =
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet
  change (volume unitIntegerBall).toReal = _
  rw [hmeasure]
  simp only [EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]

/-- The boundary of the coordinate ball has zero three-dimensional volume. -/
theorem unit_integer_ball_frontier_null :
    volume (frontier unitIntegerBall) = 0 := by
  let h := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  have hfrontier :
      frontier unitIntegerBall =
        h.symm ⁻¹' frontier (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    change frontier (h.symm ⁻¹' _) = _
    exact (h.symm.preimage_frontier _).symm
  rw [hfrontier]
  change volume ((WithLp.toLp 2) ⁻¹'
    frontier (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) = 0
  rw [(PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    measurableSet_frontier.nullMeasurableSet]
  rw [frontier_closedBall _ one_ne_zero]
  exact Measure.addHaar_sphere volume _ _

/-- Mathlib's direct integer-grid theorem specialized to the exact
three-dimensional coordinate ball, with its volume evaluated explicitly. -/
theorem unit_integer_ball_grid_count_limit :
    Filter.Tendsto (fun N : ℕ =>
      (Nat.card ↑(unitIntegerBall ∩
        (N : ℝ)⁻¹ • (Submodule.span ℤ
          (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ)) : ℝ) /
        (N : ℝ) ^ 3)
      Filter.atTop (𝓝 (Real.pi * 4 / 3)) := by
  have hlimit := tendsto_card_div_pow_atTop_volume unitIntegerBall
    unit_integer_ball_bounded unit_integer_ball_measurable
    unit_integer_ball_frontier_null
  simpa only [Fintype.card_fin, unit_integer_ball_volume] using hlimit

/-- Membership in the measured unit ball is exactly the ordinary quadratic
condition on three coordinates. -/
theorem mem_unit_integer_ball_iff (x : Fin 3 → ℝ) :
    x ∈ unitIntegerBall ↔
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 := by
  change (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) ∈
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ _
  rw [mem_closedBall_zero_iff]
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  simp [Fin.sum_univ_three, sq_abs]

end
end WeylC19
