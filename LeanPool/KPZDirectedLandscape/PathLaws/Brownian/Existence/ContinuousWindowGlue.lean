/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.DenseEmbedding

/-!
# Gluing continuous modifications on bounded real windows

The localization argument of Krätschmer–Urusov, Proposition 2.1
(`lokalHoelder`), used for `prop:polyexist`, is carried out on a measurable
event of probability one. No value in the state space is needed off that event.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory Set Filter

universe u v

/-- Continuous modifications on increasing bounded windows of a closed real time
set glue measurably on one event of probability one. This is the gluing step of
Krätschmer–Urusov Proposition 2.1 (`lokalHoelder`), used for `prop:polyexist`. -/
theorem exists_glued_window_modification
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Type u} [MetricSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    ∀ (I : Set ℝ), IsClosed I →
    ∀ (X : ↥I → Ω → S), (∀ u, Measurable (X u)) →
    ∀ (Y : ∀ n : ℕ, Ω → C(↥{u : ↥I | abs (u : ℝ) ≤ (n : ℝ) + 1}, S)),
    (∀ n, Measurable (Y n)) →
    (∀ n u, ∀ᵐ ω ∂μ, Y n ω u = X u.val ω) →
    ∃ (E : Set Ω), MeasurableSet E ∧ μ E = 1 ∧
      ∃ H : E → C(↥I, S), Measurable H ∧
        ∀ u, ∀ᵐ ω ∂(μ.comap (Subtype.val : E → Ω)), H ω u = X u ω.val := by
  classical
  intro I hI X _hX Y hY hmod
  let : LocallyCompactSpace ↥I := hI.locallyCompactSpace
  let K : ℕ → Set ↥I := fun n => {u | abs (u : ℝ) ≤ (n : ℝ) + 1}
  have hK : Monotone K := by
    intro n m hnm u hu
    change abs (u : ℝ) ≤ (m : ℝ) + 1
    have hu' : abs (u : ℝ) ≤ (n : ℝ) + 1 := hu
    exact hu'.trans (add_le_add_left (show (n : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hnm) 1)
  -- Choose countable dense sets, allowing the windows themselves to be empty.
  choose D hDc hDd using fun n => TopologicalSpace.exists_countable_dense ↥(K n)
  let : ∀ n, Countable ↥(D n) := fun n => (hDc n).to_subtype
  let E : Set Ω := {ω | ∀ n, ∀ q : D n,
    Y n ω q.val = Y (n + 1) ω ⟨q.val.val, hK (Nat.le_succ n) q.val.property⟩}
  -- Intersect the countably many measurable dense-point agreement events.
  have hEm : MeasurableSet E := by
    simp only [E, ofPred_forall]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun q => ?_
    exact measurableSet_eq_fun
      ((ContinuousMap.measurable_eval q.val).comp (hY n))
      ((ContinuousMap.measurable_eval _).comp (hY (n + 1)))
  have hEae : ∀ᵐ ω ∂μ, ω ∈ E := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun q => ?_
    filter_upwards [hmod n q.val,
      hmod (n + 1) ⟨q.val.val, hK (Nat.le_succ n) q.val.property⟩] with ω hn hnext
    exact hn.trans hnext.symm
  have hEone : μ E = 1 := (prob_compl_eq_zero_iff hEm).1 (mem_ae_iff.1 hEae)
  -- Continuity extends adjacent-window agreement from the dense sets.
  have hadj : ∀ ω ∈ E, ∀ n (q : ↥I) (hq : q ∈ K n),
      Y n ω ⟨q, hq⟩ = Y (n + 1) ω ⟨q, hK (Nat.le_succ n) hq⟩ := by
    intro ω hω n
    have hnext : Continuous fun q : K n =>
        Y (n + 1) ω ⟨q.val, hK (Nat.le_succ n) q.property⟩ :=
      (Y (n + 1) ω).continuous.comp (continuous_subtypeVal.subtype_mk _)
    have heq := (hDd n).denseRange_subtypeVal.equalizer (Y n ω).continuous hnext
      (funext fun q => hω n q)
    intro q hq
    exact congrFun heq ⟨q, hq⟩
  -- Propagate adjacent agreement to every pair of windows.
  have hchain : ∀ ω ∈ E, ∀ n k (q : ↥I) (hq : q ∈ K n) (hk : q ∈ K (n + k)),
      Y n ω ⟨q, hq⟩ = Y (n + k) ω ⟨q, hk⟩ := by
    intro ω hω n k
    induction k with
    | zero => intro q hq hk; rfl
    | succ k ih =>
      intro q hq hk
      rw [ih q hq (hK (Nat.le_add_right n k) hq)]
      exact hadj ω hω (n + k) q _
  have hcompat : ∀ ω ∈ E, ∀ i j (q : ↥I) (hi : q ∈ K i) (hj : q ∈ K j),
      Y i ω ⟨q, hi⟩ = Y j ω ⟨q, hj⟩ := by
    intro ω hω i j q hi hj
    rcases le_total i j with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hchain ω hω i k q hi hj
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hchain ω hω j k q hj hi).symm
  -- Strictly larger radii place every time in a relative interior.
  have hnhds : ∀ q : ↥I, ∃ n, K n ∈ nhds q := by
    intro q
    obtain ⟨n, hn⟩ := exists_nat_gt (abs (q : ℝ))
    have hlt : abs (q : ℝ) < (n : ℝ) + 1 := hn.trans (lt_add_one _)
    refine ⟨n, mem_of_superset
      ((isOpen_lt continuous_subtypeVal.abs continuous_const).mem_nhds hlt) ?_⟩
    exact fun u hu => le_of_lt hu
  let H : E → C(↥I, S) := fun ω =>
    ContinuousMap.liftCover K (fun n => Y n ω.val) (hcompat ω.val ω.property) hnhds
  have hH : ∀ (ω : E) n (q : K n), H ω q.val = Y n ω.val q := by
    intro ω n q
    exact ContinuousMap.liftCover_coe q
  refine ⟨E, hEm, hEone, H, ?_, ?_⟩
  -- Each evaluation of the glued path is a measurable window evaluation.
  · refine ContinuousMap.measurable_iff_eval.2 fun q => ?_
    obtain ⟨n, hn⟩ := hnhds q
    have hq : q ∈ K n := mem_of_mem_nhds hn
    have heval : (fun ω : E => H ω q) = fun ω => Y n ω.val ⟨q, hq⟩ :=
      funext fun ω => hH ω n ⟨q, hq⟩
    rw [heval]
    exact ((ContinuousMap.measurable_eval _).comp (hY n)).comp measurable_subtypeVal
  -- Pull the original modification equality back to the full-measure subtype.
  · intro u
    obtain ⟨n, hn⟩ := hnhds u
    have hu : u ∈ K n := mem_of_mem_nhds hn
    have hmodE := (ae_restrict_iff_subtype hEm).1
      (ae_restrict_of_ae (s := E) (hmod n ⟨u, hu⟩))
    filter_upwards [hmodE] with ω hω
    exact (hH ω n ⟨u, hu⟩).trans hω

end PathLaws

end
