/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200NativeTable
public import LeanPool.ConservedThermalRegister.C200Exponents
public import LeanPool.ConservedThermalRegister.C200ObservedWindow

/-! # Certified maximal error of the constructed near-capacity native inner code -/

@[expose] public section

namespace C200.Coding
open Finset Real U3
open scoped ENNReal
noncomputable section

/-- First admissible center index on an observed bundle; none marks erasure.
There is no dependence on raw carries, injected messages, or knowledge of noise. -/
def hardIndex {L k m : ℕ} (c : Fin m → G L) (A : Side L k → Finset (G L))
    (H : Finset (Bundle L k)) (v : Bundle L k) : Option (Fin m) :=
  let S := univ.filter (fun z => c z ∈ hits A H v)
  if hs : S.Nonempty then some (S.min' hs) else none

/-- If the raw certificate holds then the computed hard decision is guaranteed
to be the sent index, even for a nuisance shift depending on every other block. -/
theorem hardIndex_good {L k m : ℕ} (c : Fin m → G L) (A : Side L k → Finset (G L))
    (H : Finset (Bundle L k)) (v : Bundle L k) (i : Fin m)
    (uniq : univ.filter (fun z => c z ∈ hits A H v) = { i }) : hardIndex c A H v = some i :=
  by simp [hardIndex, uniq]

/-- A strictly positive exponential per-block maximal error, for the code that
actually computes its rational native table from finite integer labels, performs
the top-fiber selection, scans its finite address space and expurgates. The
hypotheses on the short thermal digit approximants are single-site certificates;
they include no assumption of a code, decoder, typical set or joint approximation.
Threshold B and write rate r are expressed in natural logarithms. -/
theorem certified_inner {R k : ℕ} {u T : Fin R → ℝ} (hT : ∀ j, 0 < T j) {blank : Fin R}
    {read : Fin (k + 1) → Fin R} {B r τ : ℝ} (P : TypicalParams u T blank read B) (hB : 0 ≤ B)
    (hpτ : 0 < τ) (hτ : r + B + 2 * τ ≤ Real.log 2) :
    ∃ a : ℝ,
      0 < a ∧
        ∃ L₀ : ℝ,
          ∀ (t D m : ℕ) (_hm : 0 < m),
            let L := t * P.n
            (m : ℝ) ≤ Real.exp (r * L) →
              L₀ ≤ L →
                8 * (k + 1 : ℕ) * Real.log ((D : ℝ) + 1) ≤ τ * L →
                  ∀ {X : Type} [Fintype X] (q : Fin R → X → ℚ) (_qp : ∀ j z, 0 ≤ q j z)
                    (_qn : ∀ j, ∑ z, q j z = 1) (e : X → ℤ) (w : Fin R → ℤ → ℝ≥0∞)
                    (_wp : ∀ j z, w j z ≤ Physical.thermalSite (u j) (T j) z)
                    (_wq : ∀ j z, w j z ≤ Physical.epush (fun x => posRat (q j x)) e z)
                    (_eps : 2 * (1 - ((∏ j, ∑' z, w j z) ^ L).toReal) ≤ Real.exp (-τ * L))
                    (g₁ g₂ : G L),
                    let Q := finiteReport R k L q e blank read
                    let A := fun s =>
                      topList ⌈Real.exp ((L : ℝ) * B)⌉₊ (fun z => Q (packReports s z))
                    let H := vectorWindow k (D ^ 2) g₁ g₂
                    let W := rivalTable Q A H
                    let c := scannedBook L W (2 * m)
                    let keep :=
                      retained W c ((2 * (m : ℚ) - 1) * (∑ z, W z) / (Fintype.card (G L) : ℚ))
                    m ≤ keep.card ∧
                      ∀ i ∈ keep,
                        (∑ v,
                              if rawBad c A H i v then
                                (directLaw R (k + 1) L u T (shared blank read) v).toReal
                              else 0) ≤
                            Real.exp (-a * L) ∧
                          ∀ v,
                            ¬rawBad c A H i v →
                              ∀ h ∈ H, hardIndex c A H (diagonal (c i) + v + h) = some i :=
  by
  obtain ⟨b, hb, rho⟩ := common_slope P
  let v := min b τ
  have vp : 0 < v := lt_min hb hpτ
  let a := v / 2
  have ap : 0 < a := by dsimp [a]; positivity
  refine ⟨a, ap, Real.log 12 / a, ?_⟩
  intro t D m hm L M large length X fin q qp qn e w wp wq eps g₁ g₂
  let Q := finiteReport R k L q e blank read
  let err := ∑ y, |(Q y : ℝ) - (directLaw R (k + 1) L u T (shared blank read) y).toReal|
  have hq := finite_report_nonneg R k L q qp e blank read
  have hn := finite_report_norm R k L q qp qn e blank read
  obtain ⟨size, each⟩ := actual_maximal_inner hT P t Q hq hn (D ^ 2) m hm g₁ g₂
  refine ⟨size, ?_⟩
  intro i hi
  obtain ⟨risk, det⟩ := each i hi
  refine ⟨risk.trans ?_, fun y h z hz => hardIndex_good _ _ _ _ _ (det y h z hz)⟩
  have d1 : err ≤ Real.exp (-τ * L) :=
    (finite_report_accuracy R k L q qp qn e blank read u T hT w wp wq).trans eps
  have ll := packing_exp (k + 1) L D m hB M hτ length
  have bb : Real.exp (-b * L) ≤ Real.exp (-v * L) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg L))
  have tt : Real.exp (-τ * L) ≤ Real.exp (-v * L) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg L))
  have b1 : rhoLeft P ^ t ≤ Real.exp (-v * L) := (rho t).1.trans (by simpa [L] using bb)
  have b2 : rhoRight P ^ t ≤ Real.exp (-v * L) := (rho t).2.trans (by simpa [L] using bb)
  have last : 12 * Real.exp (-v * L) ≤ Real.exp (-a * L) :=
    by
    rw [show (12 : ℝ) = Real.exp (Real.log 12) from (Real.exp_log (by norm_num)).symm, ←
      Real.exp_add]
    apply Real.exp_le_exp.mpr
    have aux : Real.log 12 ≤ (L : ℝ) * a := (div_le_iff₀ ap).mp large
    dsimp [a] at aux ⊢; nlinarith
  apply le_trans _ last
  change rhoLeft P ^ t + rhoRight P ^ t + 2 * err + _ ≤ _
  linarith only [b1, b2, d1, tt, ll]
end
end C200.Coding
