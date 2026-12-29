/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.NetworkComparisonAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyPeriodDefectMeanAux

/-!
# Assembly helpers for `networkComparison`

The period defects of a prepared copy are measurable (`measurable_periodDefect`), so the lower
integral of the sum of the
period defects of a window of cuts is the sum of the lower integrals, each of which is at most the
lower integral of the
supremum of the defects of the subintervals of that period (`lintegral_sum_period_le`; this needs no
integrability of the
defects). The signed trip through the canonical crossing vertex differs from the potential increment
by the sum of the
two signed leg defects, which are covered by the periods of the explicit windows `[winLo, winHi)` of
the two copies
(`main_bound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.NetworkComparisonAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The defect of the period `[X_j, X_{j+1}]` of a prepared copy, as a function of the world. -/
noncomputable def periodDefect (π : RoadPair P g n) (c : RoadCopy Λ) (j : ℤ) (x : World π.U Λ) : ℝ
  :=
  occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x j) (copyCut π c x (j + 1))

/-- The defect of a period of a prepared copy is a measurable function of the world. -/
theorem measurable_periodDefect (π : RoadPair P g n) (c : RoadCopy Λ) (j : ℤ) :
    Measurable (periodDefect π c j) := by
  have hR := copyMeasurable_walk π c
  have hcut (s : ℝ) : Measurable (fun x : World π.U Λ => copyCut π c x s) :=
    Roads.measurable_cutParameter hR s
  have hpot (s : ℝ) := copyMeasurable_occurrencePotential f.h n measurable_fst hR (hcut s)
  exact ((copyMeasurable_forward f.h n measurable_fst hR (hcut j) (hcut (j + 1))).sub
    (hpot (j + 1))).add (hpot j)

/-- The lower integral of the sum of the period defects of a window of cuts is at most the number of
periods times
the common bound of the lower integrals of the suprema of the subinterval defects of each period. -/
theorem lintegral_sum_period_le (π : RoadPair P g n) (c : RoadCopy Λ) (m : ℝ)
    (hcov : ∀ j : ℤ, ∫⁻ x, ⨆ (a : ℝ) (b : ℝ)
        (_ : copyCut π c x j ≤ a ∧ a ≤ b ∧ b ≤ copyCut π c x ((j + 1 : ℤ) : ℝ)),
        ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π c x) a b) ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (((j + 1 - j : ℤ) : ℝ) * m))
    (i₀ i₁ : ℤ) (hi : i₀ ≤ i₁) :
    ∫⁻ x, ∑ j ∈ Finset.Ico i₀ i₁, ENNReal.ofReal (periodDefect π c j x) ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (((i₁ - i₀ : ℤ) : ℝ)) * ENNReal.ofReal m := by
  rw [lintegral_finsetSum _ fun j _ => (measurable_periodDefect π c j).ennreal_ofReal]
  have hper : ∀ j : ℤ, ∫⁻ x, ENNReal.ofReal (periodDefect π c j x) ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal m := by
    intro j
    have h1 : (((j + 1 - j : ℤ)) : ℝ) = 1 := by push_cast; ring
    refine le_trans (lintegral_mono fun x => ?_) ((hcov j).trans ?_)
    · have hle : copyCut π c x (j : ℝ) ≤ copyCut π c x (((j + 1 : ℤ)) : ℝ) :=
        Roads.monotone_cutParameter (copyWalk π c x) (by push_cast; linarith only)
      refine le_iSup_of_le (copyCut π c x j) (le_iSup_of_le (copyCut π c x (((j + 1 : ℤ)) : ℝ))
        (le_iSup_of_le ⟨le_rfl, hle, le_rfl⟩ ?_))
      unfold periodDefect
      push_cast
      exact le_rfl
    · rw [h1, one_mul]
  calc ∑ j ∈ Finset.Ico i₀ i₁, ∫⁻ x, ENNReal.ofReal (periodDefect π c j x) ∂(worldLaw P π.U Λ)
      ≤ ∑ _j ∈ Finset.Ico i₀ i₁, ENNReal.ofReal m := Finset.sum_le_sum fun j _ => hper j
    _ = ENNReal.ofReal (((i₁ - i₀ : ℤ) : ℝ)) * ENNReal.ofReal m := by
        have hnat : (((i₁ - i₀).toNat : ℕ) : ℝ) = ((i₁ - i₀ : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hi)]
        rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, ← hnat, ENNReal.ofReal_natCast]

theorem ofReal_abs_add_le (u v : ℝ) :
    ENNReal.ofReal |u + v| ≤ ENNReal.ofReal |u| + ENNReal.ofReal |v| := by
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le u v)

/-- The `L¹` bound of the signed trip through the canonical crossing vertex. -/
theorem main_bound (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane) (i i' : ℤ) (ρ m : ℝ)
    (hA : |(i : ℝ) - copyParameterAt g n cA o| ≤ ρ) (hB : |(i' : ℝ) - copyParameterAt g n cB o| ≤ ρ)
    (hspec : ∀ᵐ x ∂(worldLaw P π.U Λ), ∃ kA kB : ℤ,
        crossingVertex π cA cB o x = some (kA, kB) ∧
        (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
        |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) / 1000) ∧
        |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000))
    (hpath : ∀ᵐ ω ∂P, CoveringPathwise f.h n ω)
    (hcovA : ∀ j : ℤ, ∫⁻ x, ⨆ (a : ℝ) (b : ℝ)
        (_ : copyCut π cA x j ≤ a ∧ a ≤ b ∧ b ≤ copyCut π cA x ((j + 1 : ℤ) : ℝ)),
        ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π cA x) a b) ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (((j + 1 - j : ℤ) : ℝ) * m))
    (hcovB : ∀ j : ℤ, ∫⁻ x, ⨆ (a : ℝ) (b : ℝ)
        (_ : copyCut π cB x j ≤ a ∧ a ≤ b ∧ b ≤ copyCut π cB x ((j + 1 : ℤ) : ℝ)),
        ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π cB x) a b) ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (((j + 1 - j : ℤ) : ℝ) * m)) :
    ∫⁻ x, ENNReal.ofReal
        |(Option.elim (crossingVertex π cA cB o x) 0 fun k =>
            signedExcess f.h n x.1 (copyWalk π cA x) (copyCut π cA x i) (k.1 : ℝ) +
              signedExcess f.h n x.1 (copyWalk π cB x) (k.2 : ℝ) (copyCut π cB x i')) -
          ((occurrencePotential f.h n x.1 (copyWalk π cB x) (copyCut π cB x i')).toReal -
            (occurrencePotential f.h n x.1 (copyWalk π cA x) (copyCut π cA x i)).toReal)|
        ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal ((4 * ρ + 8) * m) := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hA
  have hr : 6 * ((g.s : ℝ) / 1000) ≤ 1 := by
    have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    have : (g.s : ℝ) < 1 / 4 := by simpa using h
    linarith only [this]
  set tA := copyParameterAt g n cA o
  set tB := copyParameterAt g n cB o
  set r6 : ℝ := 6 * ((g.s : ℝ) / 1000)
  have hpath' := (CopyPeriodDefectMeanAux.measurePreserving_world_fst (P := P) π.U
  Λ).quasiMeasurePreserving.ae
    hpath
  have hmeas : Measurable (fun x : World π.U Λ =>
      ∑ j ∈ Finset.Ico (winLo tA r6 i) (winHi tA r6 i), ENNReal.ofReal (periodDefect π cA j x)) :=
    Finset.measurable_sum _ fun j _ => (measurable_periodDefect π cA j).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal
        |(Option.elim (crossingVertex π cA cB o x) 0 fun k =>
            signedExcess f.h n x.1 (copyWalk π cA x) (copyCut π cA x i) (k.1 : ℝ) +
              signedExcess f.h n x.1 (copyWalk π cB x) (k.2 : ℝ) (copyCut π cB x i')) -
          ((occurrencePotential f.h n x.1 (copyWalk π cB x) (copyCut π cB x i')).toReal -
            (occurrencePotential f.h n x.1 (copyWalk π cA x) (copyCut π cA x i)).toReal)|
        ∂(worldLaw P π.U Λ)
      ≤ ∫⁻ x, ((∑ j ∈ Finset.Ico (winLo tA r6 i) (winHi tA r6 i),
            ENNReal.ofReal (periodDefect π cA j x)) +
          ∑ j ∈ Finset.Ico (winLo tB r6 i') (winHi tB r6 i'), ENNReal.ofReal (periodDefect π cB j
          x))
          ∂(worldLaw P π.U Λ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hspec, hpath'] with x hx hxp
        obtain ⟨kA, kB, hcv, hvert, hkA, hkB⟩ := hx
        rw [hcv]
        simp only [Option.elim]
        obtain ⟨a1, a2, a3, a4⟩ := window_mem (copyWalk π cA x) tA r6 i kA hkA
        obtain ⟨b1, b2, b3, b4⟩ := window_mem (copyWalk π cB x) tB r6 i' kB hkB
        have legA := leg_le hxp (copyWalk π cA x) (winLo tA r6 i) (winHi tA r6 i)
          (copyCut π cA x i) kA a1 a2 a3 a4
        have legB := leg_le hxp (copyWalk π cB x) (winLo tB r6 i') (winHi tB r6 i')
          kB (copyCut π cB x i') b3 b4 b1 b2
        have hPeq : (occurrencePotential f.h n x.1 (copyWalk π cA x) (kA : ℝ)).toReal =
            (occurrencePotential f.h n x.1 (copyWalk π cB x) (kB : ℝ)).toReal := by
          rw [occurrencePotential_intCast, occurrencePotential_intCast, hvert]
        rw [← hPeq] at legB
        have key : (signedExcess f.h n x.1 (copyWalk π cA x) (copyCut π cA x i) (kA : ℝ) +
              signedExcess f.h n x.1 (copyWalk π cB x) (kB : ℝ) (copyCut π cB x i')) -
            ((occurrencePotential f.h n x.1 (copyWalk π cB x) (copyCut π cB x i')).toReal -
              (occurrencePotential f.h n x.1 (copyWalk π cA x) (copyCut π cA x i)).toReal) =
            (signedExcess f.h n x.1 (copyWalk π cA x) (copyCut π cA x i) (kA : ℝ) -
              ((occurrencePotential f.h n x.1 (copyWalk π cA x) (kA : ℝ)).toReal -
                (occurrencePotential f.h n x.1 (copyWalk π cA x) (copyCut π cA x i)).toReal)) +
            (signedExcess f.h n x.1 (copyWalk π cB x) (kB : ℝ) (copyCut π cB x i') -
              ((occurrencePotential f.h n x.1 (copyWalk π cB x) (copyCut π cB x i')).toReal -
                (occurrencePotential f.h n x.1 (copyWalk π cA x) (kA : ℝ)).toReal)) := by
          ring
        rw [key]
        exact (ofReal_abs_add_le _ _).trans (add_le_add legA legB)
    _ = ∫⁻ x, (∑ j ∈ Finset.Ico (winLo tA r6 i) (winHi tA r6 i),
            ENNReal.ofReal (periodDefect π cA j x)) ∂(worldLaw P π.U Λ) +
          ∫⁻ x, (∑ j ∈ Finset.Ico (winLo tB r6 i') (winHi tB r6 i'),
            ENNReal.ofReal (periodDefect π cB j x)) ∂(worldLaw P π.U Λ) :=
        lintegral_add_left hmeas _
    _ ≤ ENNReal.ofReal (2 * ρ + 4) * ENNReal.ofReal m +
        ENNReal.ofReal (2 * ρ + 4) * ENNReal.ofReal m := by
        refine add_le_add ?_ ?_
        · refine (lintegral_sum_period_le π cA m hcovA _ _ (winLo_le_winHi tA r6 i)).trans ?_
          gcongr
          exact winSize_le tA r6 ρ i hr hA
        · refine (lintegral_sum_period_le π cB m hcovB _ _ (winLo_le_winHi tB r6 i')).trans ?_
          gcongr
          exact winSize_le tB r6 ρ i' hr hB
    _ = ENNReal.ofReal ((4 * ρ + 8) * m) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith only [hρ]) (by linarith only [hρ]),
          ← ENNReal.ofReal_mul (by linarith only [hρ])]
        congr 1
        ring

end AhlbergHoffman.Strict.Improvement.NetworkComparisonAux
