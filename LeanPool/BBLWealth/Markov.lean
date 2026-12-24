/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import LeanPool.BBLWealth.Stationary
public import LeanPool.BBLWealth.Ergodic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Upstream: https://github.com/alexisakira/BBL-lean
Commit: f4f821850156143ea9b523378f3431f5a2ceb331
-/

/-!
# The chain of types on a probability space, and almost sure divergence (Theorem 1)

Types `z_n` are random variables on a probability space `(Ω, μ)` with a filtration `ℱ`. The
Markov property is stated as: for every `A ∈ ℱ_n` and `j ∈ Z`,
`μ(A ∩ {z_{n+1} = j}) = ∫_A P(z_n, j) dμ` (`IsMarkovChain`), which is
`Pr(z_{n+1} = j | ℱ_n) = P(z_n, j)`. As in the paper, `a_n` is the bequest of generation `n`, which
is the initial wealth of generation `n + 1`: `a_0` is any positive `ℱ_0`-measurable random
variable, and `a_n = g(a_{n-1}, z_n)` (`Economy.wealth`).

## Main results

* `lintegral_mul_trans_iterate`: `E[X f(a_{n+k}, z_{n+k})] = E[X (T^k f)(a_n, z_n)]` for
  `ℱ_n`-measurable `X ≥ 0`.
* `Assumptions.tendsto_wealth_ae` (Theorem 1): under (7), `a_n → ∞` almost surely.

The paper waits for a run of `N` draws of `z*`. Here the probability of staying below `Mbar`
shrinks by the factor `1 - δ` every `M` generations, where `δ` comes from
`Assumptions.exists_uniform_lower`, which formalizes that run.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace BBL

variable {Z : Type*} [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

namespace Economy

variable {E : Economy Z}

variable (E) in
/-- Dynastic wealth: `a_n` is the bequest of generation `n`, with `a_n = g(a_{n-1}, z_n)`. -/
def wealth (a₀ : Ω → ℝ) (z : ℕ → Ω → Z) : ℕ → Ω → ℝ
  | 0 => a₀
  | n + 1 => fun ω => E.g (wealth a₀ z n ω) (z (n + 1) ω)

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
lemma wealth_succ (a₀ : Ω → ℝ) (z : ℕ → Ω → Z) (n : ℕ) (ω : Ω) :
    E.wealth a₀ z (n + 1) ω = E.g (E.wealth a₀ z n ω) (z (n + 1) ω) := rfl

namespace Assumptions

variable [Fintype Z]

variable (hE : E.Assumptions) {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {z : ℕ → Ω → Z}
  {a₀ : Ω → ℝ}
include hE

lemma measurable_g_uncurry : Measurable fun x : ℝ × Z => E.g x.1 x.2 :=
  measurable_from_prod_countable_left fun j => hE.measurable j

lemma measurable_wealth (hz : IsMarkovChain μ ℱ E.P z) (ha₀ : Measurable[ℱ 0] a₀) (n : ℕ) :
    Measurable[ℱ n] (E.wealth a₀ z n) := by
  induction n with
  | zero => exact ha₀
  | succ n ih =>
    have h : Measurable[ℱ (n + 1)] fun ω => (E.wealth a₀ z n ω, z (n + 1) ω) :=
      (ih.mono (ℱ.mono n.le_succ) le_rfl).prodMk (hz.adapted (n + 1))
    exact hE.measurable_g_uncurry.comp h

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
lemma wealth_pos (ha₀ : ∀ ω, 0 < a₀ ω) (n : ℕ) (ω : Ω) : 0 < E.wealth a₀ z n ω := by
  induction n with
  | zero => exact ha₀ ω
  | succ n ih => exact hE.g_pos ih _

variable [Nonempty Z]

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
lemma Mbar_lt_wealth_add {n : ℕ} {ω : Ω} (h : E.Mbar < E.wealth a₀ z n ω) (m : ℕ) :
    E.Mbar < E.wealth a₀ z (n + m) ω := by
  induction m with
  | zero => exact h
  | succ m ih => exact hE.Mbar_lt_g ih _

omit [Nonempty Z] in
/-- `E[X f(a_{n+1}, z_{n+1})] = E[X (T f)(a_n, z_n)]` for `ℱ_n`-measurable `X ≥ 0`. -/
lemma lintegral_mul_trans (hz : IsMarkovChain μ ℱ E.P z) (ha₀ : Measurable[ℱ 0] a₀) (n : ℕ)
    {X : Ω → ℝ≥0∞} (hX : Measurable[ℱ n] X) {f : ℝ × Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, X ω * f (E.wealth a₀ z (n + 1) ω, z (n + 1) ω) ∂μ =
      ∫⁻ ω, X ω * E.trans f (E.wealth a₀ z n ω, z n ω) ∂μ := by
  have ha := hE.measurable_wealth hz ha₀ n
  have := hz.lintegral_comp_succ n (F := fun ω j => X ω * f (E.g (E.wealth a₀ z n ω) j, j))
    fun j => hX.mul (hf.comp (((hE.measurable j).comp ha).prodMk measurable_const))
  simp only [wealth_succ]
  rw [this]
  refine lintegral_congr fun ω => ?_
  simp only [trans, mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

omit [Nonempty Z] in
/-- `E[X f(a_{n+k}, z_{n+k})] = E[X (T^k f)(a_n, z_n)]` for `ℱ_n`-measurable `X ≥ 0`. -/
lemma lintegral_mul_trans_iterate (hz : IsMarkovChain μ ℱ E.P z) (ha₀ : Measurable[ℱ 0] a₀)
    (n : ℕ) {X : Ω → ℝ≥0∞} (hX : Measurable[ℱ n] X) (k : ℕ) {f : ℝ × Z → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, X ω * f (E.wealth a₀ z (n + k) ω, z (n + k) ω) ∂μ =
      ∫⁻ ω, X ω * E.trans^[k] f (E.wealth a₀ z n ω, z n ω) ∂μ := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, hE.lintegral_mul_trans hz ha₀ (n + k)
      (hX.mono (ℱ.mono (Nat.le_add_right n k)) le_rfl) hf, ih (hE.measurable_trans hf),
      Function.iterate_succ_apply]

/-- **Theorem 1** (divergence): under (7) with `P(z*, z*) > 0`, `a_n → ∞` almost surely, from
every positive `ℱ_0`-measurable `a_0` and every initial type. -/
theorem tendsto_wealth_ae [IsProbabilityMeasure μ] (hz : IsMarkovChain μ ℱ E.P z)
    (ha₀m : Measurable[ℱ 0] a₀) (ha₀ : ∀ ω, 0 < a₀ ω) {zs : Z} (hdiag : 0 < E.P zs zs)
    (hL : (E.L zs).Lc < (E.L zs).Y) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => E.wealth a₀ z n ω) atTop atTop := by
  obtain ⟨M, δ₀, hδ₀, hlow₀⟩ := hE.exists_uniform_lower hdiag hL
  set δ := min δ₀ 1 with hδ_def
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hlow : ∀ a, 0 < a → ∀ j, δ ≤ E.trans^[M] (E.U.indicator 1) (a, j) :=
    fun a ha j => le_trans (min_le_left _ _) (hlow₀ a ha j)
  set a := E.wealth a₀ z
  let B : ℕ → Set Ω := fun n => {ω | a n ω ≤ E.Mbar}
  have hBℱ : ∀ n, MeasurableSet[ℱ n] (B n) := fun n =>
    hE.measurable_wealth hz ha₀m n measurableSet_Iic
  have hB : ∀ n, MeasurableSet (B n) := fun n => ℱ.le n _ (hBℱ n)
  -- one block of `M` generations
  have hstep : ∀ n, μ (B (n + M)) + δ * μ (B n) ≤ μ (B n) := by
    intro n
    let C : Set Ω := {ω | E.Mbar < a (n + M) ω}
    have hC : MeasurableSet C := measurableSet_lt measurable_const
      ((hE.measurable_wealth hz ha₀m (n + M)).mono (ℱ.le _) le_rfl)
    have h1 : δ * μ (B n) ≤ μ (B n ∩ C) := by
      have hX : Measurable[ℱ n] ((B n).indicator (1 : Ω → ℝ≥0∞)) :=
        Measurable.indicator (m := ℱ n) (measurable_const : Measurable[ℱ n] fun _ : Ω => (1 : ℝ≥0∞))
          (hBℱ n)
      have := hE.lintegral_mul_trans_iterate hz ha₀m n hX M
        (measurable_one.indicator (measurableSet_U (E := E)))
      calc δ * μ (B n) = ∫⁻ ω, (B n).indicator 1 ω * δ ∂μ := by
            rw [lintegral_mul_const _ (measurable_one.indicator (hB n)),
              lintegral_indicator_one (hB n), mul_comm]
        _ ≤ ∫⁻ ω, (B n).indicator 1 ω * E.trans^[M] (E.U.indicator 1) (a n ω, z n ω) ∂μ :=
            lintegral_mono fun ω => mul_le_mul_right
              (hlow _ (hE.wealth_pos ha₀ n ω) _) _
        _ = ∫⁻ ω, (B n).indicator 1 ω * E.U.indicator 1 (a (n + M) ω, z (n + M) ω) ∂μ :=
            this.symm
        _ = μ (B n ∩ C) := by
            rw [← lintegral_indicator_one ((hB n).inter hC)]
            refine lintegral_congr fun ω => ?_
            by_cases h1 : ω ∈ B n <;> by_cases h2 : ω ∈ C <;>
              simp_all [Set.indicator_apply, U, C]
    have hsub : B (n + M) ⊆ B n := fun ω hω => by
      by_contra h
      exact absurd hω (not_le.2 (hE.Mbar_lt_wealth_add (not_le.1 h) M))
    have hdisj : Disjoint (B (n + M)) (B n ∩ C) :=
      Set.disjoint_left.2 fun ω h1 h2 => by
        simp only [B, C, Set.mem_ofPred_eq, Set.mem_inter_iff] at h1 h2; linarith [h2.2]
    calc μ (B (n + M)) + δ * μ (B n) ≤ μ (B (n + M)) + μ (B n ∩ C) := by gcongr
      _ = μ (B (n + M) ∪ (B n ∩ C)) := (measure_union hdisj ((hB n).inter hC)).symm
      _ ≤ μ (B n) := measure_mono (Set.union_subset hsub Set.inter_subset_left)
  -- geometric decay
  set d := δ.toReal
  have hd0 : 0 < d := ENNReal.toReal_pos hδ.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hδ1)
  have hd1 : d ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hδ1)
  have hdecay : ∀ k, μ.real (B (k * M)) ≤ (1 - d) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep (k * M)
      rw [show (k + 1) * M = k * M + M by ring]
      have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ1
      have hfin1 : μ (B (k * M + M)) ≠ ⊤ := measure_ne_top _ _
      have hfin2 : δ * μ (B (k * M)) ≠ ⊤ := ENNReal.mul_ne_top hδtop (measure_ne_top _ _)
      have h' := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩)
        (measure_ne_top _ _)).2 h
      rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul] at h'
      have h'' : μ.real (B (k * M + M)) + d * μ.real (B (k * M)) ≤ μ.real (B (k * M)) := h'
      have hnn : 0 ≤ μ.real (B (k * M)) := measureReal_nonneg
      calc μ.real (B (k * M + M)) ≤ (1 - d) * μ.real (B (k * M)) := by
            linarith
        _ ≤ (1 - d) * (1 - d) ^ k := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - d) ^ (k + 1) := (pow_succ' _ _).symm
  -- almost surely, wealth exceeds `Mbar` at some generation
  have hnever : μ {ω | ∀ n, a n ω ≤ E.Mbar} = 0 := by
    have hle : ∀ k, μ.real {ω | ∀ n, a n ω ≤ E.Mbar} ≤ (1 - d) ^ k := fun k =>
      le_trans (measureReal_mono fun ω hω => hω (k * M)) (hdecay k)
    have hlim : Tendsto (fun k : ℕ => (1 - d) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have : μ.real {ω | ∀ n, a n ω ≤ E.Mbar} ≤ 0 := ge_of_tendsto' hlim hle
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm this measureReal_nonneg)
  have hex : ∀ᵐ ω ∂μ, ∃ n, E.Mbar < a n ω := by
    rw [ae_iff]
    convert hnever using 2
    simp only [not_exists, not_lt]
  filter_upwards [hex] with ω ⟨n, hn⟩
  have hrec : ∀ m, a (m + 1 + n) ω = E.g (a (m + n) ω) (z (m + 1 + n) ω) := by
    intro m
    rw [show m + 1 + n = m + n + 1 by omega]
    rfl
  have h0 : E.Mbar < a (0 + n) ω := by simpa using hn
  exact (tendsto_add_atTop_iff_nat n).1 (hE.explosive (a := fun m => a (m + n) ω)
    (zs := fun m => z (m + n) ω) hrec h0).2

end Assumptions

end Economy

end BBL
