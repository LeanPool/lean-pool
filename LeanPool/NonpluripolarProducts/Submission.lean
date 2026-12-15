/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.GlobalNonPluripolarKahler
public import LeanPool.NonpluripolarProducts.NPP.NonPluripolarCurrent3Currents
public import LeanPool.NonpluripolarProducts.NPP.NonPluripolarCurrent4Bounded
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_currentProduct_restrict.{u_1} :
    ∀ {m : ℕ} {M : Type u_1} [TopologicalSpace M]
      [ChartedSpace (SGPT.Foundations.Analysis.FirstPass.ComplexModel (m + 1)) M]
      [
        IsManifold (E := SGPT.Foundations.Analysis.FirstPass.ComplexModel (m + 1))
          (modelWithCornersSelf ℂ
            (SGPT.Foundations.Analysis.FirstPass.ComplexModel (m + 1)))
          (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      {p q : ℕ} (hqp : q + p = m + 1) {T : Fin p → SGPT.NPP.PositiveCurrent (m + 1) M m}
      (hT : SGPT.NPP.IsCurrentProductWellDefined hqp T) {O : TopologicalSpace.Opens M}
      {ψ : Fin p → M → EReal},
      SGPT.NPP.IsLocalPotential T O ψ →
        SGPT.NPP.IsNonPluripolarWellDefinedOn hqp ψ O ∧
          ∀ (e : SGPT.Foundations.Analysis.FirstPass.ComplexChart (m + 1) M),
            SGPT.Foundations.Analysis.Pending.LocalBedfordTaylorLocality.restrict
                (SGPT.NPP.chartDomain_le e O)
                ((SGPT.NPP.currentProduct hqp T hT).inChart e) =
              SGPT.NPP.NonPluripolarCurrent.nonPluripolarProduct hqp
                (SGPT.NPP.chartDomain e O)
                fun (i : Fin p)
                  (z : SGPT.Foundations.Analysis.FirstPass.ComplexModel (m + 1)) ↦
                ψ i
                  ((↑(↑e :
                            OpenPartialHomeomorph M
                              (SGPT.Foundations.Analysis.FirstPass.ComplexModel
                                (m + 1))).symm :
                      SGPT.Foundations.Analysis.FirstPass.ComplexModel (m + 1) → M)
                    z) :=
  _root_.SGPT.NPP.currentProduct_restrict

public theorem problem_nonPluripolarProduct_append_bounded :
    ∀ {n : ℕ}
      {U : TopologicalSpace.Opens (SGPT.Foundations.Analysis.FirstPass.ComplexModel n)}
      (q : ℕ) {r p' : ℕ} (hqp' : r + q + p' = n) (hqp : r + (q + p') = n)
      {v : Fin q → SGPT.Foundations.Analysis.FirstPass.ComplexModel n → ℝ},
      (∀ (i : Fin q),
          SGPT.Foundations.Analysis.FirstPass.MongeAmpere.IsLocallyBoundedPshOn U (v i)) →
        ∀ {φ : Fin p' → SGPT.Foundations.Analysis.FirstPass.ComplexModel n → EReal},
          (∀ (i : Fin p'),
              SGPT.Foundations.Analysis.PlurisubharmonicOn (φ i)
                (↑U : Set (SGPT.Foundations.Analysis.FirstPass.ComplexModel n))) →
            SGPT.NPP.NonPluripolarCurrent.IsWellDefinedOn hqp' U φ →
              SGPT.NPP.NonPluripolarCurrent.IsWellDefinedOn hqp U
                  (Fin.append
                    (fun (i : Fin q)
                        (z : SGPT.Foundations.Analysis.FirstPass.ComplexModel n) ↦
                      (↑(v i z) : EReal))
                    φ) ∧
                SGPT.NPP.NonPluripolarCurrent.nonPluripolarProduct hqp U
                    (Fin.append
                      (fun (i : Fin q)
                          (z : SGPT.Foundations.Analysis.FirstPass.ComplexModel n) ↦
                        (↑(v i z) : EReal))
                      φ) =
                  SGPT.Foundations.Analysis.Pending.LocalBedfordTaylorProducts.btProduct q r
                    v (SGPT.NPP.NonPluripolarCurrent.nonPluripolarProduct hqp' U φ) :=
  _root_.SGPT.NPP.NonPluripolarCurrent.nonPluripolarProduct_append_bounded

public theorem problem_globalMixedMeasure_isFiniteMeasure.{u_1} :
    ∀ {n : ℕ} {M : Type u_1} [TopologicalSpace M] [inst_1 : MeasurableSpace M]
      [BorelSpace M]
      [ChartedSpace (SGPT.Foundations.Analysis.FirstPass.ComplexModel n) M]
      [SGPT.Foundations.Analysis.FirstPass.IsComplexManifold n M]
      {θ : Fin n → SGPT.Foundations.Analysis.FirstPass.ClosedRealOneOneForm n M}
      {u : Fin n → M → EReal} [_compactM : CompactSpace M]
      (_omega : SGPT.Foundations.Analysis.FirstPass.PositiveClasses.KahlerBackground n M)
      (hu :
        ∀ (i : Fin n),
          SGPT.Foundations.Analysis.FirstPass.ThetaPlurisubharmonic
            (θ i).val (u i)),
      MeasureTheory.IsFiniteMeasure (m0 := inst_1)
        (SGPT.Foundations.Analysis.Pending.GlobalNonPluripolar.globalMixedMeasure θ u hu) :=
  _root_.SGPT.Foundations.Analysis.Pending.GlobalNonPluripolar.globalMixedMeasure_isFiniteMeasure
