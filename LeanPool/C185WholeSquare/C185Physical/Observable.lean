/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Physical.Words
public import LeanPool.C185WholeSquare.C185Poisson.Shuffle

/-!
# Four-site material observations

Critical block counts and their limiting product-Poisson intensities.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace C185Physical

/-- The law of four ordered independent heights with common distribution `μ`. -/
abbrev physicalBlock (μ : Measure ℝ) := Measure.pi fun _ : Fin 4 => μ

/-- Reports the critical `>><` word on a four-site block as the sole rare label. -/
def label (s : ℝ) (x : Fin 4 → ℝ) : Option Unit := by
  classical exact if x ∈ word3 s true true false then some () else none

/-- The mass of histogram `k` for critical-word reports from `n` independent blocks. -/
def rawCount (μ : Measure ℝ) (s : ℝ) (n : ℕ) (k : Unit → ℕ) : ℝ :=
  (Measure.pi fun _ : Fin n => physicalBlock μ).real
    {x | C185Poisson.hist (fun j => label s (x j)) = k}

private theorem crit_meas (s : ℝ) : MeasurableSet (word3 s true true false) := by
  exact (measurableSet_lt (measurable_pi_apply (0 : Fin 4))
    (measurable_const.mul (measurable_pi_apply (1 : Fin 4)))).inter
    ((measurableSet_lt (measurable_pi_apply (1 : Fin 4))
      (measurable_const.mul (measurable_pi_apply (2 : Fin 4)))).inter
      (measurableSet_lt (measurable_pi_apply (3 : Fin 4))
        (measurable_const.mul (measurable_pi_apply (2 : Fin 4)))))

/-- Pushforward under the literal >>< count of n disjoint four-site iid blocks. -/
theorem rawCount_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (n : ℕ) :
    rawCount μ s n = C185Poisson.trials n (fun _ : Unit => wordMass μ s true true false) := by
  classical
  let B := physicalBlock μ
  let S (l : Option Unit) := {x : Fin 4 → ℝ | label s x = l}
  have hS (l) : MeasurableSet (S l) ∧ B.real (S l) =
      C185Poisson.wt (fun _ : Unit => wordMass μ s true true false) l := by
    cases l with
    | none =>
      have he : S none = (word3 s true true false)ᶜ := by ext; simp [S,label]
      rw [he]
      constructor
      · exact (crit_meas s).compl
      · rw [measureReal_compl (crit_meas s), probReal_univ]
        simp [C185Poisson.wt,C185Poisson.q,wordMass,B]
    | some a =>
      cases a
      have he : S (some ()) = word3 s true true false := by ext; simp [S,label]
      rw [he]; exact ⟨crit_meas s,rfl⟩
  let fiber (w : Fin n → Option Unit) := (Set.univ.pi fun j => S (w j))
  have hmem (w) (x) : x ∈ fiber w ↔ (fun j => label s (x j)) = w := by
    simp [fiber, S, funext_iff]
  funext k
  let D (w : Fin n → Option Unit) := if C185Poisson.hist w = k then fiber w else ∅
  have hm (w) : MeasurableSet (D w) := by
    dsimp [D]; split_ifs
    · exact MeasurableSet.univ_pi fun i => (hS _).1
    · exact MeasurableSet.empty
  have hd : Pairwise (fun u v => Disjoint (D u) (D v)) := by
    intro u v huv
    dsimp [D]; split_ifs <;> try simp
    apply Set.disjoint_left.mpr
    intro x hxu hxv
    exact huv ((hmem _ _).mp hxu |>.symm.trans ((hmem _ _).mp hxv))
  have he : {x | C185Poisson.hist (fun j => label s (x j)) = k} = ⋃ w, D w := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx; change C185Poisson.hist (fun j => label s (x j)) = k at hx
      refine ⟨fun j => label s (x j), ?_⟩
      dsimp only [D]
      rw [ite_eq_left hx]
      exact (hmem _ _).mpr rfl
    · rintro ⟨w, hw⟩
      by_cases h : C185Poisson.hist w = k
      · simp only [D,ite_eq_left h] at hw
        exact (congrArg C185Poisson.hist ((hmem _ _).mp hw)).trans h
      · simp [D,h] at hw
  unfold rawCount C185Poisson.trials
  rw [he, measureReal_iUnion_fintype hd hm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : C185Poisson.hist w = k
  · simp only [D, ite_eq_left h]
    simp only [fiber, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ => (hS _).2
  · simp [D,h]

/-- TV Poisson limit for an observed physical word. Only the sampling exposure
    and shrinking widths are assumed; the intensity is computed from the material. -/
theorem critical_count_poisson {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r : ℝ} (H : LinearTail μ c r) {n : ℕ → ℕ} {s : ℕ → ℝ} {A : ℝ≥0}
    (hn : Tendsto n atTop atTop) (hpos : ∀ᶠ t in atTop, 0 < s t)
    (hs : Tendsto s atTop (𝓝 0))
    (hA : Tendsto (fun t => (n t : ℝ) * (s t) ^ 4) atTop (𝓝 (A : ℝ))) :
    Tendsto (fun t => C185Poisson.tv (rawCount μ (s t) (n t))
      (C185Poisson.pois (fun _ : Unit => A * Real.toNNReal (leading4 μ c)))) atTop (𝓝 0) := by
  simp_rw [rawCount_eq]
  apply C185Poisson.fourth_order_blocks hn (hpos.mono fun t h => h.ne') hA
  · exact fun _ _ => measureReal_nonneg
  · intro t; simp only [C185Poisson.q, Fintype.sum_unique]; exact
      (measureReal_le_one (μ := physicalBlock μ) (s := word3 (s t) true true false))
  · intro i
    have hnon : 0 ≤ leading4 μ c := by
      unfold leading4
      have hm : 0 ≤ ∫ y : ℝ, y^3 ∂μ :=
        integral_nonneg_of_ae (H.supported.mono fun _ hy => pow_nonneg hy.1.le _)
      exact div_nonneg (mul_nonneg (pow_nonneg H.slope.le _) hm) (by norm_num)
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos,hs.eventually_lt_const zero_lt_one,hs.eventually_lt_const H.radius]
      with t ht ht1 htr
    rw [(three_word_rates H ht ht1.le htr.le).2.2, Real.coe_toNNReal _ hnon]
    field_simp
end C185Physical
