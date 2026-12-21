/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.LevelRelabel

/-! # Shifted limits -/

@[expose] public section

/-!
# Shifted zero-temperature limits

Z, `eq:shifted-zero-temperature-limit`, using R, Lemma 2.7 (`FE_blpp`).
The moment limit and its measurability input are explicit dependencies for
parallel proof assembly. Relabeling transports the full environment law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY.R

private theorem uniform_error_mono {α : ℝ} {n : ℕ} (M : Model α n)
    (β : PositiveReal) (k : Fin (n + 1)) {J K : Set ℝ} (hJK : J ⊆ K) :
    uniformError M β k J ≤ uniformError M β k K := by
  unfold uniformError StationaryOneLevel.compactError
  apply iSup_le
  intro u
  exact le_iSup_of_le ⟨u.val, hJK u.property⟩ le_rfl

/-- Relabeling the upper Brownian environment gives the shifted compact
moment limit, including the terminal level; Z, `eq:shifted-zero-temperature-limit`.
The inputs are R's unshifted moment theorem and the compact-error
measurability contract used to extend compact intervals to compact sets. -/
theorem shifted_free_energy_zero_temperature_of_deps
    (hlimit : ∀ (n : ℕ+) (α : ℝ)
      (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (_ : iIndepFun (fun i => fun M : Model α n.val => M.val i) P)
      (J : Set ℝ) (_ : IsCompact J) (_ : OrdConnected J) (p : ℝ) (_ : 0 < p),
      (∀ β : PositiveReal,
        AEMeasurable (fun M => uniformError M β 0 J ^ p) P ∧
          (∫⁻ M, uniformError M β 0 J ^ p ∂P) < ∞) ∧
        Filter.Tendsto (fun β : PositiveReal => ∫⁻ M, uniformError M β 0 J ^ p ∂P)
          zeroTemperatureLimit (𝓝 0))
    (hmeas : ∀ (n : ℕ+) (α : ℝ)
      (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (J : Set ℝ) (_ : IsCompact J),
      (∀ β u, AEMeasurable (fun M => R.F M β u) P) ∧
      (∀ u, AEMeasurable (fun M => R.L M u) P) ∧
      ∀ (β : PositiveReal) (p : ℝ), 0 < p →
        AEMeasurable (fun M => R.uniformError M β 0 J ^ p) P)
    (n : ℕ+)
    (P : Measure (Model 1 n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model 1 n.val => M.val i) P)
    (k : Fin (n.val + 1)) (J : Set ℝ) (hJ : IsCompact J) (p : ℝ) (hp : 0 < p) :
    (∀ β : PositiveReal,
      AEMeasurable (fun M => uniformError M β k J ^ p) P ∧
        (∫⁻ M, uniformError M β k J ^ p ∂P) < ∞) ∧
      Filter.Tendsto (fun β : PositiveReal => ∫⁻ M, uniformError M β k J ^ p ∂P)
        zeroTemperatureLimit (𝓝 0) := by
  have hall : ∀ (m : ℕ) (Q : Measure (Model 1 m)) [IsProbabilityMeasure Q],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) Q) →
      iIndepFun (fun i => fun M : Model 1 m => M.val i) Q →
      ∀ i : Fin (m + 1),
      (∀ β : PositiveReal,
        AEMeasurable (fun M => uniformError M β i J ^ p) Q ∧
          (∫⁻ M, uniformError M β i J ^ p ∂Q) < ∞) ∧
        Tendsto (fun β : PositiveReal => ∫⁻ M, uniformError M β i J ^ p ∂Q)
          zeroTemperatureLimit (𝓝 0) := by
    intro m
    induction m with
    | zero =>
      intro Q _ _ _ i
      -- With no remaining jumps, both profiles are the same terminal path.
      have hi : i = Fin.last 0 := by
        apply Fin.ext
        have hi := i.isLt
        simp only [Fin.val_last]
        omega
      subst i
      simp only [LevelRelabel.uniform_error_terminal, ENNReal.zero_rpow_of_pos hp,
        lintegral_zero]
      exact ⟨fun _ => ⟨aemeasurable_const, ENNReal.zero_lt_top⟩, tendsto_const_nhds⟩
    | succ m ih =>
      intro Q hQ hBQ hIQ i
      have : IsProbabilityMeasure Q := hQ
      refine Fin.cases ?_ (fun j => ?_) i
      · -- Dominate an arbitrary compact set by a compact interval.
        obtain ⟨a, ha⟩ := hJ.bddBelow
        obtain ⟨b, hb⟩ := hJ.bddAbove
        have hJK : J ⊆ Icc a b := fun u hu => ⟨ha hu, hb hu⟩
        have hlarge := @hlimit ⟨m + 1, Nat.zero_lt_succ m⟩ 1 Q hQ hBQ hIQ
          (Icc a b) isCompact_Icc ordConnected_Icc p hp
        have hsmall (β : PositiveReal) :
            (∫⁻ M, uniformError M β 0 J ^ p ∂Q) ≤
              ∫⁻ M, uniformError M β 0 (Icc a b) ^ p ∂Q :=
          lintegral_mono fun M => ENNReal.rpow_le_rpow
            (uniform_error_mono M β 0 hJK) hp.le
        constructor
        · intro β
          exact ⟨(@hmeas ⟨m + 1, Nat.zero_lt_succ m⟩ 1 Q hQ hBQ J hJ).2.2 β p hp,
            (hsmall β).trans_lt (hlarge.1 β).2⟩
        · exact tendsto_const_nhds.squeeze hlarge.2 (fun _ => bot_le) hsmall
      · -- Remove one level and retain the complete joint Brownian law.
        let Q' : Measure (Model 1 m) := Q.map LevelRelabel.dropModel
        have hB' := LevelRelabel.brownian_drop Q hBQ
        have hI' := LevelRelabel.independent_drop Q hIQ
        have hupper := ih Q' hB' hI' j
        have heq (β : PositiveReal) :
            (∫⁻ M, uniformError M β j J ^ p ∂Q') =
              ∫⁻ M, uniformError M β j.succ J ^ p ∂Q := by
          rw [lintegral_map' (hupper.1 β).1
            (LevelRelabel.measurable_dropModel m).aemeasurable]
          simp only [LevelRelabel.uniform_error_drop]
        constructor
        · intro β
          have hm := (hupper.1 β).1.comp_measurable
            (LevelRelabel.measurable_dropModel m)
          refine ⟨?_, ?_⟩
          · simpa only [Function.comp_def, LevelRelabel.uniform_error_drop] using hm
          · rw [← heq β]
            exact (hupper.1 β).2
        · -- The error integrals agree for every temperature before taking limits.
          simpa only [heq] using hupper.2
  exact hall n.val P hB hind k

end PathLaws.StationaryOCY.R

end
