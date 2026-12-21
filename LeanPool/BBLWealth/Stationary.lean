/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import LeanPool.BBLWealth.Dynamics
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith

/-
Upstream: https://github.com/alexisakira/BBL-lean
Commit: f4f821850156143ea9b523378f3431f5a2ceb331
-/

/-!
# Stationary distributions of `(a_n, z_n)` (Lemma 2.2, second part; Theorem 1, nonexistence)

The Markov chain `(a_n, z_n)` on `(0, ∞) × Z` has transition kernel
`κ((a, z), ·) = ∑_j P(z, j) δ_{(g(a, j), j)}`. We work with the transition operator on
nonnegative functions, `(T f)(a, z) = ∑_j P(z, j) f(g(a, j), j)` (`Economy.trans`). A stationary
distribution is a probability measure `π` on `ℝ × Z` with `π{a ≤ 0} = 0` and
`π(S) = ∫ κ(x, S) dπ(x)` for all measurable `S` (`Economy.IsStationary`).

## Main results

* `Assumptions.stationary_measure_U_eq_zero` (Lemma 2.2, second part): `π((Mbar, ∞) × Z) = 0`.
* `exists_uniform_lower` : under (7), there are `M` and `δ > 0` such that, from every state with
  positive wealth, the chain is above `Mbar` after `M` generations with probability at least `δ`.
  This is the "run of `N` draws of `z*`" argument of the proof of Theorem 1.
* `not_isStationary` (Theorem 1, nonexistence): no stationary distribution exists.

The paper deduces nonexistence from almost sure divergence; here it is deduced directly from
the two results above, without constructing the chain.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace BBL

namespace Economy

variable {Z : Type*} [Fintype Z] [Nonempty Z] [MeasurableSpace Z]
  [DiscreteMeasurableSpace Z]
  {E : Economy Z}

variable (E) in
/-- The transition operator `(T f)(a, z) = ∑_j P(z, j) f(g(a, j), j)`. -/
noncomputable def trans (f : ℝ × Z → ℝ≥0∞) (x : ℝ × Z) : ℝ≥0∞ :=
  ∑ j, ENNReal.ofReal (E.P x.2 j) * f (E.g x.1 j, j)

variable (E) in
/-- A stationary distribution of `(a_n, z_n)`: a probability measure on `(0, ∞) × Z` (as a
measure on `ℝ × Z` with no mass on `a ≤ 0`) that is invariant under the transition kernel. -/
structure IsStationary (π : Measure (ℝ × Z)) : Prop where
  prob : IsProbabilityMeasure π
  pos : π {x | x.1 ≤ 0} = 0
  invariant : ∀ S, MeasurableSet S → π S = ∫⁻ x, E.trans (S.indicator 1) x ∂π

variable (E) in
/-- The explosive region `U = (Mbar, ∞) × Z`. -/
def U : Set (ℝ × Z) := {x | E.Mbar < x.1}

omit [DiscreteMeasurableSpace Z] in
lemma measurableSet_U : MeasurableSet E.U := measurableSet_lt measurable_const measurable_fst

omit [Nonempty Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
lemma trans_mono : Monotone E.trans := fun _ _ h _ =>
  sum_le_sum fun _ _ => mul_le_mul_right (h _) _

omit [Nonempty Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
lemma trans_iterate_mono (k : ℕ) : Monotone (E.trans^[k]) := trans_mono.iterate k

namespace Assumptions

variable (hE : E.Assumptions)
include hE

omit [Nonempty Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
lemma sum_ofReal_P (z : Z) : ∑ j, ENNReal.ofReal (E.P z j) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hE.nonneg z j), hE.rowsum, ENNReal.ofReal_one]

omit [Nonempty Z] in
lemma measurable_trans {f : ℝ × Z → ℝ≥0∞} (hf : Measurable f) : Measurable (E.trans f) := by
  unfold trans
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  exact (ENNReal.measurable_ofReal.comp
    ((Measurable.of_discrete (f := fun i => E.P i j)).comp measurable_snd)).mul
    (hf.comp (((hE.measurable j).comp measurable_fst).prodMk measurable_const))

omit [Nonempty Z] in
lemma measurable_trans_iterate {f : ℝ × Z → ℝ≥0∞} (hf : Measurable f) (k : ℕ) :
    Measurable (E.trans^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact hE.measurable_trans ih

omit [Nonempty Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
/-- If every successor state satisfies `1 ≤ f`, then `1 ≤ T f`. -/
lemma one_le_trans {f : ℝ × Z → ℝ≥0∞} {x : ℝ × Z} (h : ∀ j, 1 ≤ f (E.g x.1 j, j)) :
    1 ≤ E.trans f x := by
  calc (1 : ℝ≥0∞) = ∑ j, ENNReal.ofReal (E.P x.2 j) * 1 := by simp [hE.sum_ofReal_P]
    _ ≤ E.trans f x := sum_le_sum fun j _ => mul_le_mul_right (h j) _

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
/-- `U` is absorbing: `1_U ≤ T 1_U`. -/
lemma indicator_U_le_trans : E.U.indicator 1 ≤ E.trans (E.U.indicator 1) := by
  intro x
  by_cases hx : x ∈ E.U
  · rw [Set.indicator_of_mem hx]
    exact hE.one_le_trans fun j => by
      rw [Set.indicator_of_mem (show (E.g x.1 j, j) ∈ E.U from hE.Mbar_lt_g hx j)]; rfl
  · rw [Set.indicator_of_notMem hx]; exact zero_le

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
lemma trans_iterate_U_mono : Monotone fun k => E.trans^[k] (E.U.indicator 1) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [Function.iterate_succ_apply]
  exact trans_iterate_mono k hE.indicator_U_le_trans

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
/-- A run of `m` draws of `z*` from wealth `a` with `h_{z*}^m(a) > Mbar` brings wealth above `Mbar`
with probability at least `P(z*, z*)^m`. -/
lemma run_le (zs : Z) (m : ℕ) {a : ℝ} (ha : 0 < a) (hm : E.Mbar < (hE.life zs).h^[m] a) :
    ENNReal.ofReal (E.P zs zs) ^ m ≤ E.trans^[m] (E.U.indicator 1) (a, zs) := by
  induction m generalizing a with
  | zero =>
    simp only [pow_zero, Function.iterate_zero, id] at hm ⊢
    rw [Set.indicator_of_mem (show (a, zs) ∈ E.U from hm)]; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hg := hE.g_pos ha zs
    have hm' : E.Mbar < (hE.life zs).h^[m] (E.g a zs) := by
      rw [Function.iterate_succ_apply] at hm
      exact lt_of_lt_of_le hm (((hE.life zs).h_monotone.iterate m) (hE.h_le_g ha zs))
    calc ENNReal.ofReal (E.P zs zs) ^ (m + 1)
        = ENNReal.ofReal (E.P zs zs) * ENNReal.ofReal (E.P zs zs) ^ m := pow_succ' _ _
      _ ≤ ENNReal.ofReal (E.P zs zs) * E.trans^[m] (E.U.indicator 1) (E.g a zs, zs) :=
          mul_le_mul_right (ih hg hm') _
      _ ≤ E.trans (E.trans^[m] (E.U.indicator 1)) (a, zs) :=
          single_le_sum (f := fun j => ENNReal.ofReal (E.P zs j) *
            E.trans^[m] (E.U.indicator 1) (E.g a j, j)) (fun _ _ => zero_le) (mem_univ zs)

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
/-- Reaching `z*` in `ℓ` steps and then a run of `N` draws of `z*`. -/
lemma reach_le [DecidableEq Z] (zs : Z) {N : ℕ} (hN : E.Mbar < (hE.life zs).h^[N] 0) (ℓ : ℕ) {a : ℝ}
    (ha : 0 < a) (z : Z) :
    ENNReal.ofReal ((E.P ^ ℓ) z zs) * ENNReal.ofReal (E.P zs zs) ^ N ≤
      E.trans^[ℓ + N] (E.U.indicator 1) (a, z) := by
  induction ℓ generalizing a z with
  | zero =>
    rw [pow_zero, Matrix.one_apply, zero_add]
    split_ifs with h
    · subst h
      rw [ENNReal.ofReal_one, one_mul]
      exact hE.run_le z N ha (lt_of_lt_of_le hN (((hE.life z).h_monotone.iterate N) ha.le))
    · simp
  | succ ℓ ih =>
    rw [show ℓ + 1 + N = ℓ + N + 1 by omega, Function.iterate_succ_apply', pow_succ',
      Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg
        (fun j _ => mul_nonneg (hE.nonneg z j) (Matrix.pow_apply_nonneg hE.nonneg ℓ j zs)),
      sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [ENNReal.ofReal_mul (hE.nonneg z j), mul_assoc]
    exact mul_le_mul_right (ih (hE.g_pos ha j) j) _

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
/-- Under (7), there are `M` and `δ > 0` such that `(T^M 1_U)(a, z) ≥ δ` for all `a > 0` and
`z`: from every state, wealth exceeds `Mbar` after `M` generations with probability at least `δ`. -/
theorem exists_uniform_lower {zs : Z} (hdiag : 0 < E.P zs zs)
    (hL : (E.L zs).Lc < (E.L zs).Y) :
    ∃ M : ℕ, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ a, 0 < a → ∀ z, δ ≤ E.trans^[M] (E.U.indicator 1) (a, z) := by
  classical
  obtain ⟨N, hN⟩ := hE.exists_iterate_gt_Mbar hL
  have hirr := (Matrix.isIrreducible_iff_exists_pow_pos hE.nonneg).1 hE.irreducible
  choose ℓ _ hℓpos using fun z => hirr z zs
  refine ⟨univ.sup ℓ + N,
    univ.inf' univ_nonempty (fun z => ENNReal.ofReal ((E.P ^ ℓ z) z zs)) *
      ENNReal.ofReal (E.P zs zs) ^ N, ?_, ?_⟩
  · refine ENNReal.mul_pos ?_ ?_
    · exact ((lt_inf'_iff univ_nonempty).2 fun z _ => ENNReal.ofReal_pos.2 (hℓpos z)).ne'
    · exact (ENNReal.pow_pos (ENNReal.ofReal_pos.2 hdiag) N).ne'
  · intro a ha z
    calc univ.inf' univ_nonempty (fun z => ENNReal.ofReal ((E.P ^ ℓ z) z zs)) *
          ENNReal.ofReal (E.P zs zs) ^ N
        ≤ ENNReal.ofReal ((E.P ^ ℓ z) z zs) * ENNReal.ofReal (E.P zs zs) ^ N :=
          mul_le_mul_left (inf'_le _ (mem_univ z)) _
      _ ≤ E.trans^[ℓ z + N] (E.U.indicator 1) (a, z) := hE.reach_le zs hN (ℓ z) ha z
      _ ≤ E.trans^[univ.sup ℓ + N] (E.U.indicator 1) (a, z) :=
          hE.trans_iterate_U_mono (by have := le_sup (f := ℓ) (mem_univ z); omega) _

omit [Nonempty Z] in
/-- Invariance extends from indicators to all measurable nonnegative functions. -/
theorem stationary_lintegral_trans {π : Measure (ℝ × Z)} (hπ : E.IsStationary π)
    {f : ℝ × Z → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, E.trans f x ∂π = ∫⁻ x, f x ∂π := by
  refine Measurable.ennreal_induction
    (motive := fun f => ∫⁻ x, E.trans f x ∂π = ∫⁻ x, f x ∂π) ?_ ?_ ?_ hf
  · intro c s hs
    have hind : ∀ y, s.indicator (fun _ => c) y = c * s.indicator 1 y := by
      intro y; by_cases hy : y ∈ s <;> simp [hy]
    have : E.trans (s.indicator fun _ => c) = fun x => c * E.trans (s.indicator 1) x := by
      funext x
      simp only [trans, hind, mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [this, lintegral_const_mul _ (hE.measurable_trans (measurable_one.indicator hs)),
      lintegral_indicator_const hs, ← hπ.invariant s hs]
  · intro f g _ hfm hgm hf hg
    have : E.trans (f + g) = fun x => E.trans f x + E.trans g x := by
      funext x; simp [trans, mul_add, sum_add_distrib]
    rw [this, lintegral_add_left (hE.measurable_trans hfm), hf, hg,
      ← lintegral_add_left hfm]
    rfl
  · intro f hfm hmono hf
    have : E.trans (fun x => ⨆ n, f n x) = fun x => ⨆ n, E.trans (f n) x := by
      funext x
      simp only [trans, ENNReal.mul_iSup]
      exact ENNReal.finsetSum_iSup_of_monotone fun j _ _ hmn =>
        mul_le_mul_right (hmono hmn _) _
    rw [this, lintegral_iSup (fun n => hE.measurable_trans (hfm n))
      (fun _ _ hmn => trans_mono (hmono hmn)), lintegral_iSup hfm hmono]
    simp_rw [hf]

omit [Nonempty Z] in
theorem stationary_lintegral_trans_iterate {π : Measure (ℝ × Z)} (hπ : E.IsStationary π)
    {f : ℝ × Z → ℝ≥0∞} (hf : Measurable f) (k : ℕ) :
    ∫⁻ x, E.trans^[k] f x ∂π = ∫⁻ x, f x ∂π := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', hE.stationary_lintegral_trans hπ
      (hE.measurable_trans_iterate hf k), ih]

/-- **Lemma 2.2** (second part): a stationary distribution puts no mass on `(Mbar, ∞) × Z`. -/
theorem stationary_measure_U_eq_zero {π : Measure (ℝ × Z)} (hπ : E.IsStationary π) :
    π E.U = 0 := by
  have := hπ.prob
  let V : ℕ → Set (ℝ × Z) := fun k => {x | E.Mbar + k < x.1}
  have hVm : ∀ k, MeasurableSet (V k) := fun k => measurableSet_lt measurable_const measurable_fst
  -- for each `k`, `π(U) ≤ π(V_k)`
  have hUV : ∀ k, π E.U ≤ π (V k) := by
    intro k
    let W : ℕ → Set (ℝ × Z) := fun m => {x | E.Mbar < x.1 ∧ E.Mbar + k < hE.hmin^[m] x.1}
    have hWm : ∀ m, MeasurableSet (W m) := fun m =>
      (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const
        ((hE.hmin_continuous.iterate m).measurable.comp measurable_fst))
    have hclaim : ∀ m x, E.Mbar < x.1 → E.Mbar + k < hE.hmin^[m] x.1 →
        1 ≤ E.trans^[m] ((V k).indicator 1) x := by
      intro m
      induction m with
      | zero =>
        intro x _ hx
        rw [Function.iterate_zero, id, Set.indicator_of_mem (show x ∈ V k from hx)]; rfl
      | succ m ih =>
        intro x hx hxk
        rw [Function.iterate_succ_apply']
        refine hE.one_le_trans fun j => ih _ (hE.Mbar_lt_g hx j) ?_
        rw [Function.iterate_succ_apply] at hxk
        exact lt_of_lt_of_le hxk ((hE.hmin_monotone.iterate m)
          (hE.hmin_le_g (lt_of_le_of_lt E.Mbar_nonneg hx) j))
    have hW : ∀ m, π (W m) ≤ π (V k) := by
      intro m
      rw [← lintegral_indicator_one (hWm m), ← lintegral_indicator_one (hVm k),
        ← hE.stationary_lintegral_trans_iterate hπ (measurable_one.indicator (hVm k)) m]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ W m
      · rw [Set.indicator_of_mem hx]; exact hclaim m x hx.1 hx.2
      · rw [Set.indicator_of_notMem hx]; exact zero_le
    have hmono : Monotone W := by
      intro m m' hmm' x ⟨hx, hxk⟩
      refine ⟨hx, lt_of_lt_of_le hxk ?_⟩
      exact ((tendsto_iterate_atTop hE.hmin_continuous (x₀ := x.1)
        fun y hy => hE.lt_hmin (lt_of_lt_of_le hx hy)).1.monotone hmm')
    have hUW : E.U ⊆ ⋃ m, W m := by
      intro x hx
      obtain ⟨m, hm⟩ := ((tendsto_iterate_atTop hE.hmin_continuous (x₀ := x.1)
        fun y hy => hE.lt_hmin (lt_of_lt_of_le hx hy)).2.eventually_gt_atTop
          (E.Mbar + k)).exists
      exact Set.mem_iUnion.2 ⟨m, hx, hm⟩
    calc π E.U ≤ π (⋃ m, W m) := measure_mono hUW
      _ = ⨆ m, π (W m) := hmono.measure_iUnion
      _ ≤ π (V k) := iSup_le hW
  -- and `π(V_k) → 0`
  have hlim : Tendsto (fun k => π (V k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := π) (fun k => (hVm k).nullMeasurableSet)
      (fun k k' hkk' x hx => by
        simp only [V, Set.mem_ofPred_eq] at hx ⊢
        have : (k : ℝ) ≤ k' := Nat.cast_le.2 hkk'
        linarith)
      ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ k, V k) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨k, hk⟩ := exists_nat_gt (x.1 - E.Mbar)
      exact ⟨k, by simp only [V, Set.mem_ofPred_eq]; linarith⟩
    rw [hempty, measure_empty] at h
    exact h
  exact le_antisymm (ge_of_tendsto' hlim hUV) (zero_le)

/-- **Theorem 1** (nonexistence): under (7) with `P(z*, z*) > 0`, the chain `(a_n, z_n)` has no
stationary distribution. -/
theorem not_isStationary {zs : Z} (hdiag : 0 < E.P zs zs) (hL : (E.L zs).Lc < (E.L zs).Y)
    (π : Measure (ℝ × Z)) : ¬ E.IsStationary π := by
  intro hπ
  have := hπ.prob
  obtain ⟨M, δ, hδ, hlow⟩ := hE.exists_uniform_lower hdiag hL
  have hpos : π {x : ℝ × Z | 0 < x.1} = 1 := by
    have : {x : ℝ × Z | 0 < x.1} = {x : ℝ × Z | x.1 ≤ 0}ᶜ := by ext x; simp
    rw [this, prob_compl_eq_one_iff (measurableSet_le measurable_fst measurable_const)]
    exact hπ.pos
  have hmeas : MeasurableSet {x : ℝ × Z | 0 < x.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h : δ ≤ π E.U := by
    calc δ = ∫⁻ x, {x : ℝ × Z | 0 < x.1}.indicator (fun _ => δ) x ∂π := by
          rw [lintegral_indicator_const hmeas, hpos, mul_one]
      _ ≤ ∫⁻ x, E.trans^[M] (E.U.indicator 1) x ∂π := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ {x : ℝ × Z | 0 < x.1}
          · rw [Set.indicator_of_mem hx]; exact hlow x.1 hx x.2
          · rw [Set.indicator_of_notMem hx]; exact zero_le
      _ = π E.U := by
          rw [hE.stationary_lintegral_trans_iterate hπ
            (measurable_one.indicator measurableSet_U) M, lintegral_indicator_one measurableSet_U]
  rw [hE.stationary_measure_U_eq_zero hπ] at h
  exact absurd h (not_le.2 hδ)

end Assumptions

end Economy

end BBL
