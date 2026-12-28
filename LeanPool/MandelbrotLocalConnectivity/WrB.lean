/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ParamFacts

/-! # The sizes of the copies without Dudko-Lyubich

`Wr.sizes`: from the hypotheses of `mlc₇₂` other than `dudkoLyubich`, the size estimates of
[Jas26a] (primitive copies) and of [Jas26b] at WEAK records, together with the accepted facts on
`T` that the reduction uses.
The proof is the chain `mlc₇₂`, `mlc₇₁`, …, `mlc_of_inputs` in one theorem; the record condition
occurs in it from `mlc₂₀` on only. -/

public section

open Set Filter Topology Metric Complex

namespace MLC.Wr
open MLC.Fib
open scoped Real
open MLC.Primitive MLC.SatFam MLC.Prim

/-- `period_redundant` (`MLC/TopClean.lean`) from the fields it uses -/
theorem period_three {T : TuningData} {rot : T.P → ℝ} {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ}
    (hT : TuningFacts T) (S : ParamFacts.SatTuning T rot R)
    (D : ParamFacts.AngleTuning T rot Φ R) (F : SizeFacts T) :
    ∀ i, ¬T.satellite i → 3 ≤ T.period i :=
  by
  have key : ∀ i, T.period i = 2 → T.center [i] = -1 :=
    by
    intro i hi
    have h := F.center_per [i]
    have h2 : T.wordPeriod [i] = 2 := by simp [TuningData.wordPeriod, hi]
    rw [h2] at h
    have h3 : T.center [i] * (T.center [i] + 1) = 0 :=
      by
      have : (f (T.center [i]))^[2] 0 = (0 ^ 2 + T.center [i]) ^ 2 + T.center [i] := rfl
      rw [this] at h; linear_combination h
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exfalso
      refine hT.card_disj i ⟨0, zero_mem_M⟩ ?_
      have h5 : ((T.τ i ⟨0, zero_mem_M⟩ : M) : ℂ) = 0 := h4
      rw [h5]
      exact
        ⟨0, by simp [f],
          by
          have : f 0 = fun z : ℂ => z ^ 2 := by funext z; simp [f]
          rw [this]; simp⟩
    · linear_combination h4
  intro i hi
  by_contra hlt
  have hp : T.period i = 2 := by have := T.two_le_period i; omega
  obtain ⟨j, hj, hej⟩ := D.all 2 le_rfl
  have hj2 : T.period j = 2 := by
    have h1 := S.prim j hj
    have h2 : Chart.e (rot j) = -1 := by
      rw [hej, Chart.e]
      have : 2 * (Real.pi : ℂ) * I * ((1 / (2 : ℕ) : ℝ) : ℂ) = Real.pi * I := by push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [h2] at h1
    exact h1.unique (IsPrimitiveRoot.neg_one 0 (by norm_num))
  have hne : i ≠ j := fun h => hi (h ▸ hj)
  have h : T.τ i ⟨0, zero_mem_M⟩ = T.τ j ⟨0, zero_mem_M⟩ :=
    Subtype.ext ((key i hp).trans (key j hj2).symm)
  exact Set.disjoint_left.1 (T.disj i j hne) ⟨_, rfl⟩ ⟨_, h.symm⟩

/--
**[Jas26a, Theorem 1.1]** for `T`: the first half of `Primitive.mlc` with `mlc_of_amplification'`
and `mlc_of_inputs`
-/
theorem primitive_sizes {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop} (h31 : Height.Theorem31)
    (hQ : Funnel.QCFacts Q) (hcov : Pseudo.CoverFact Q) (hCC : CoverConf)
    (hRM : Ident.RiemannMapping) (hDC : Pseudo.DiskChart) (hCF : Pseudo.CollapseFact)
    (hJ : Prim.JordanFact) (hAF : Prim.ArcFact) (M71 : McM71) {T : TuningData} [T.Quarter]
    {𝒦 : List T.P → M → Set ℂ} {R : ℂ → ℝ → ℝ → ℂ} (hM : IsPreconnected M) (F : SizeFacts T)
    (hLR : LemniscateRiemann) (A8 : HC.Lit8 T) (S : Prim.SmallJuliaSets T 𝒦)
    (hT : TuningClass T 𝒦) (hR : Pseudo.Rays R) (hC : CenterFacts T R) :
    ∃ C : ℝ,
      ∀ w i,
        ¬T.satellite i →
          ∀ ψ,
            Unif ψ (T.main (w ++ [i])) (T.center (w ++ [i])) →
              ∀ x ∈ T.copy (w ++ [i]), ‖(x : ℂ) - T.center (w ++ [i])‖ ≤ C * ‖deriv ψ 0‖ :=
  by
  obtain ⟨b, hb, D, hD, h⟩ := Height.apriori_of_amplification h31
  obtain ⟨L₂, -, k2⟩ := Primitive.primitive h31 hQ hcov hCC hRM hDC hCF hJ hAF M71
  set D' := max D (b * √L₂) with hD'
  have hL : L₂ ≤ D' ^ 2 / b ^ 2 + 1 :=
    by
    rcases le_or_gt L₂ 0 with h0 | h0
    · have : 0 ≤ D' ^ 2 / b ^ 2 := by positivity
      linarith
    have h1 : L₂ ≤ D' ^ 2 / b ^ 2 :=
      by
      rw [le_div_iff₀ (by positivity)]
      calc
        L₂ * b ^ 2 = (b * √L₂) ^ 2 := by rw [mul_pow, Real.sq_sqrt h0.le]; ring
        _ ≤ D' ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    linarith
  obtain ⟨k3, k4⟩ := k2 _ hL hM F A8 S hT hR hC
  have hA : APriori T b D' := fun w i hi y =>
    by
    obtain ⟨d, hd, h3, h4⟩ := h T k3 w i hi y
    have h5 : D * d ≤ D' * d := mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le
    exact ⟨d, hd, fun z hz => (h3 z hz).trans h5, h4.trans h5⟩
  have hB := sizeBase hM F hLR (returnBound hb (hD.le.trans (le_max_left _ _)) hA)
  refine primitive_size hM (⟨hB, fun y hy => ?_⟩ : SizeInput T _ _ _)
  obtain ⟨a, n, O, Ψ, J, e, S, R, δ, K, hδ, H⟩ := k4 y hy
  exact Charts.near hδ H hB.isOpen hB.copy_sub

end MLC.Wr
