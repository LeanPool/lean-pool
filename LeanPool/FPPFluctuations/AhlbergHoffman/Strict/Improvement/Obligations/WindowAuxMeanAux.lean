/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodSlopeMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStripAux

/-! # Geometry and finite summation for the window auxiliary mean. -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal Topology
attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace
namespace AhlbergHoffman.Strict.Improvement.WindowAuxMeanAux
variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- Finite summation with a bound on the number of terms; mean bounds are only required on the index
set.
-/
theorem finite_mean_bound {α Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (s : Finset α) (M E T : ℝ) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hcard : (s.card : ℝ) ≤ M) (H : α → Ω → ℝ≥0∞)
    (hm : ∀ a ∈ s, Measurable (H a))
    (hb : ∀ a ∈ s, ∫⁻ x, H a x ∂ν ≤ ENNReal.ofReal (E * T)) :
    ∫⁻ x, ∑ a ∈ s, H a x ∂ν ≤ ENNReal.ofReal (M * E * T) := by
  rw [lintegral_finsetSum s hm]
  calc ∑ a ∈ s, ∫⁻ x, H a x ∂ν ≤ ∑ _a ∈ s, ENNReal.ofReal (E * T) :=
      Finset.sum_le_sum hb
    _ = ENNReal.ofReal ((s.card : ℝ) * (E * T)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hE hT)]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (M * E * T) := by
      rw [mul_assoc M E T]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (mul_nonneg hE hT))

/-- Sum a measurable term over bounded windows, with estimates only on the selected copies and
periods.
-/
theorem sum_bound (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (m : ℕ) (L E T : ℝ) (hE : 0 ≤ E) (hT : 0 ≤ T) (hS : S.card ≤ m)
    (hlo : ∀ c ∈ S, lo c ≤ hi c ∧ hi c - lo c ≤ L)
    (H : RoadCopy Λ → ℤ → World π.U Λ → ℝ≥0∞)
    (hHm : ∀ c i, Measurable (H c i))
    (hH : ∀ c ∈ S, ∀ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋,
      ∫⁻ x, H c i x ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (E * T)) :
    ∫⁻ x, ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, H c i x ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (((m : ℝ) * (|L| + 2) * E) * T) := by
  classical
  have hc (c : RoadCopy Λ) (hc : c ∈ S) :
      ((Finset.Icc ⌊lo c⌋ ⌊hi c⌋).card : ℝ) ≤ |L| + 2 := by
    have hfloor := Int.floor_mono (hlo c hc).1
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ ⌊hi c⌋ + 1 - ⌊lo c⌋)]
    push_cast
    have htop := Int.floor_le (hi c)
    have hbot := Int.lt_floor_add_one (lo c)
    have hlen := (hlo c hc).2
    have hL := le_abs_self L
    linarith only [htop, hbot, hlen, hL]
  have hb (c : RoadCopy Λ) (hc' : c ∈ S) :=
    finite_mean_bound (worldLaw P π.U Λ) (Finset.Icc ⌊lo c⌋ ⌊hi c⌋) (|L| + 2) E T hE hT
      (hc c hc') (H c) (fun i _ => hHm c i) (hH c hc')
  have h := finite_mean_bound (worldLaw P π.U Λ) S (m : ℝ) ((|L| + 2) * E) T
    (by positivity) hT (by exact_mod_cast hS)
    (fun c x => ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, H c i x)
    (fun c _ => Finset.measurable_sum _ fun i _ => hHm c i) hb
  simpa only [mul_assoc] using h

/-- A marked period starts less than one nominal unit before a point in the window. -/
theorem nominal_near (c : RoadCopy Λ) (o : Plane) (lo hi ρ : ℝ)
    (hlo : lo ≤ hi)
    (hb : ∀ t ∈ Icc lo hi, ‖abCoord g (copyNominal g n c t - o)‖ ≤ ρ)
    (i : ℤ) (hi' : i ∈ Finset.Icc ⌊lo⌋ ⌊hi⌋) :
    ‖abCoord g (copyNominal g n c i - o)‖ ≤ ρ + 1 := by
  let t : ℝ := max lo i
  have hii := Finset.mem_Icc.mp hi'
  have hiFloor : (i : ℝ) ≤ (⌊hi⌋ : ℝ) := by exact_mod_cast hii.2
  have hit : (i : ℝ) ≤ hi := hiFloor.trans (Int.floor_le hi)
  have ht : t ∈ Icc lo hi := ⟨le_max_left _ _, max_le hlo hit⟩
  have hdiff : |(i : ℝ) - t| ≤ 1 := by
    have hfloor : (⌊lo⌋ : ℝ) ≤ i := by exact_mod_cast hii.1
    have hlt := Int.lt_floor_add_one lo
    rw [abs_of_nonpos (sub_nonpos.mpr (le_max_right _ _))]
    dsimp only [t]
    have hm : max lo (i : ℝ) ≤ (i : ℝ) + 1 := max_le (by linarith only [hfloor, hlt]) (by linarith)
    linarith only [hm]
  have hd : ‖abCoord g (copyDirection g c)‖ ≤ 1 := by
    cases hb : c.isB <;>
      simp [copyDirection, hb, CommonPointExistsAux.coord_A, CommonPointExistsAux.coord_B,
        pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  have he : copyNominal g n c i - o =
      ((i : ℝ) - t) • copyDirection g c + (copyNominal g n c t - o) := by
    simp only [copyNominal, sub_smul]; module
  rw [he, WallStripAux.abCoord_add, WallStripAux.abCoord_smul]
  calc ‖((i : ℝ) - t) • abCoord g (copyDirection g c) + abCoord g (copyNominal g n c t - o)‖
      ≤ ‖((i : ℝ) - t) • abCoord g (copyDirection g c)‖ + ‖abCoord g (copyNominal g n c t - o)‖ :=
        norm_add_le _ _
    _ ≤ 1 + ρ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add ((mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans (by simpa using hdiff))
        (hb t ht)
    _ = ρ + 1 := add_comm _ _

/-- Sum of the magnitude of the period slope and the nonnegative occurrence defect. -/
noncomputable def term (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (x : World π.U Λ) : ℝ≥0∞ :=
  ENNReal.ofReal |periodSlope π c x i| + ENNReal.ofReal (PeriodSlopeMeanAux.defect π c i x)

theorem term_eq (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (x : World π.U Λ) :
    term π c i x = ENNReal.ofReal |periodSlope π c x i| +
      ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π c x)
        (copyCut π c x i) (copyCut π c x ((i : ℝ) + 1))) := by
  simp only [term, PeriodSlopeMeanAux.defect, Int.cast_add, Int.cast_one]

/-- Absolute difference of gauge errors at the two cuts, as an extended nonnegative real. -/
noncomputable def discrepancy (π : RoadPair P g n) (c d : RoadCopy Λ) (i j : ℤ)
    (x : World π.U Λ) : ℝ≥0∞ :=
  ENNReal.ofReal |MarkedGaugeIncrementAux.error π d j x - MarkedGaugeIncrementAux.error π c i x|

theorem measurable_term (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) : Measurable (term π c i) :=
  by
  have hf := MarkedGaugeIncrementTransverseAux.measurable_copyForward (Λ := Λ) π
  have hg (j : ℤ) : Measurable (fun x : World π.U Λ => markedGauge π c x j) :=
    measurable_const.sub (copyMeasurable_centered π _ (hf c j 100))
  have hs : Measurable (fun x : World π.U Λ => periodSlope π c x i) :=
    ((hf c i 1).sub (hg (i + 1))).add (hg i)
  have hd : Measurable (PeriodSlopeMeanAux.defect π c i) := by
    convert ((hf c i 1).sub (ExteriorProjectionAux.measurable_pot π c (i + 1))).add
      (ExteriorProjectionAux.measurable_pot π c i) using 1
    funext x
    simp only [PeriodSlopeMeanAux.defect, occurrenceDefect, copyForward, ExteriorProjectionAux.pot,
      Nat.cast_one, Int.cast_add, Int.cast_one, Pi.add_apply, Pi.sub_apply]
  exact (continuous_abs.measurable.comp hs).ennreal_ofReal.add hd.ennreal_ofReal

theorem measurable_discrepancy (π : RoadPair P g n) (c d : RoadCopy Λ) (i j : ℤ) :
    Measurable (discrepancy π c d i j) :=
  (continuous_abs.measurable.comp ((MarkedGaugeIncrementAux.measurable_error π d j).sub
    (MarkedGaugeIncrementAux.measurable_error π c i))).ennreal_ofReal

theorem discrepancy_eq (π : RoadPair P g n) (c d : RoadCopy Λ) (i j : ℤ) (x : World π.U Λ) :
    discrepancy π c d i j x = ENNReal.ofReal
      |markedGauge π d x j - markedGauge π c x i -
        ((occurrencePotential f.h n x.1 (copyWalk π d x) (copyCut π d x j)).toReal -
          (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal)| := by
  unfold discrepancy MarkedGaugeIncrementAux.error ExteriorProjectionAux.pot
  congr 2
  ring

end AhlbergHoffman.Strict.Improvement.WindowAuxMeanAux
