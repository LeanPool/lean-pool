/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! A compact-subsequence principle for continuous convergence at infinite
real time. No continuity or monotonicity of the finite-time functions is
required. The strong moving-input conclusion is proved by extending strictly
increasing sampled times to a genuine real input path. -/

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology
namespace C149.CompactPathUniformConvergence

/-- A converging nonnegative sequence at strictly increasing times extends to
an everywhere nonnegative real path with precisely the same limit. -/
theorem exists_nonnegative_path
    (time u : ℕ → ℝ) (xi : ℝ) (ht : StrictMono time)
    (hu : Tendsto u atTop (𝓝 xi)) (hxi : 0 ≤ xi) (hupos : ∀ n, 0 ≤ u n) :
    ∃ a : ℝ → ℝ, (∀ T, 0 ≤ a T) ∧ Tendsto a atTop (𝓝 xi) ∧
      ∀ n, a (time n)=u n := by
  classical
  let a (T : ℝ) := if h : ∃ n, time n=T then u h.choose else xi
  have heq (n : ℕ) : a (time n)=u n := by
    dsimp only [a]
    split_ifs with h
    · congr 1
      exact ht.injective h.choose_spec
    · exact (h ⟨n,rfl⟩).elim
  refine ⟨a,?_,?_,heq⟩
  · intro T
    dsimp only [a]
    split_ifs with h
    · exact hupos h.choose
    · exact hxi
  · apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu eps heps)
    filter_upwards [eventually_ge_atTop (time N)] with T hT
    by_cases h : ∃ n, time n=T
    · have hn : N ≤ h.choose := by
        by_contra hn
        have hh := ht (lt_of_not_ge hn)
        rw [h.choose_spec] at hh
        exact (not_lt_of_ge hT) hh
      simpa only [a,dite_eq_left h] using hN h.choose hn
    · simpa only [a,dite_eq_right h,dist_self] using heps

/-- Convergence along all genuine nonnegative real input paths implies
convergence along arbitrary moving sample inputs and divergent time sequences.
Repeated sampled times are allowed; a strictly increasing subsubsequence is
extracted only inside the proof. -/
theorem moving_inputs_tendsto
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hpath : ∀ (a : ℝ → ℝ) (xi : ℝ), 0 ≤ xi → (∀ T, 0 ≤ a T) →
      Tendsto a atTop (𝓝 xi) → Tendsto (fun T => f T (a T)) atTop (𝓝 (g xi)))
    (time u : ℕ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (ht : Tendsto time atTop atTop) (hu : Tendsto u atTop (𝓝 xi))
    (hupos : ∀ n, 0 ≤ u n) :
    Tendsto (fun n => f (time n) (u n)) atTop (𝓝 (g xi)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,hstrict⟩ := strictMono_subseq_of_tendsto_atTop (ht.comp hns)
  obtain ⟨a,ha,halim,haeq⟩ := exists_nonnegative_path
    (time ∘ ns ∘ ms) (u ∘ ns ∘ ms) xi hstrict
    ((hu.comp hns).comp hms.tendsto_atTop) hxi (fun n => hupos _)
  refine ⟨ms,?_⟩
  have hh := (hpath a xi hxi ha halim).comp ((ht.comp hns).comp hms.tendsto_atTop)
  have haeq' (n : ℕ) : a (time (ns (ms n)))=u (ns (ms n)) := haeq n
  simpa only [Function.comp_def,haeq'] using hh

/-- A continuous limiting profile and strong moving-input convergence give
uniform convergence on each compact subset of the nonnegative half-line. -/
theorem uniformlyOn_compact_of_moving
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hcontinuous : ContinuousOn g (Ici 0))
    (hmoving : ∀ (time u : ℕ → ℝ) (xi : ℝ), 0 ≤ xi →
      Tendsto time atTop atTop → Tendsto u atTop (𝓝 xi) → (∀ n, 0 ≤ u n) →
      Tendsto (fun n => f (time n) (u n)) atTop (𝓝 (g xi)))
    (K : Set ℝ) (hK : IsCompact K) (hKpos : K ⊆ Ici 0) :
    TendstoUniformlyOn f g atTop K := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  by_contra hn
  have hf : ∃ᶠ T : ℝ in atTop, ∃ x ∈ K, eps ≤ dist (g x) (f T x) := by
    simpa only [Filter.not_eventually,not_forall,not_imp,not_lt,exists_prop] using hn
  have hex (n : ℕ) : ∃ T : ℝ, (n:ℝ) ≤ T ∧ ∃ x ∈ K, eps ≤ dist (g x) (f T x) :=
    frequently_atTop.mp hf (n:ℝ)
  choose time htime u hu hbad using hex
  have ht : Tendsto time atTop atTop := tendsto_atTop_mono htime tendsto_natCast_atTop_atTop
  obtain ⟨xi,hxi,phi,hphi,huconv⟩ := hK.tendsto_subseq hu
  have hout := hmoving (time ∘ phi) (u ∘ phi) xi (hKpos hxi)
    (ht.comp hphi.tendsto_atTop) huconv (fun n => hKpos (hu _))
  have hglim : Tendsto (g ∘ u ∘ phi) atTop (𝓝 (g xi)) :=
    (hcontinuous xi (hKpos hxi)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨huconv,Eventually.of_forall (fun n => hKpos (hu _))⟩)
  have hdist : Tendsto (fun n => dist (g (u (phi n))) (f (time (phi n)) (u (phi n))))
      atTop (𝓝 0) := by simpa using hglim.dist hout
  obtain ⟨n,hn⟩ := (hdist.eventually (gt_mem_nhds heps)).exists
  exact (not_lt_of_ge (hbad (phi n))) hn

/-- The complete path-to-uniform principle, useful when the source physical
limit is already known for every prescribed input path. -/
theorem uniformlyOn_compact_of_paths
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hcontinuous : ContinuousOn g (Ici 0))
    (hpath : ∀ (a : ℝ → ℝ) (xi : ℝ), 0 ≤ xi → (∀ T, 0 ≤ a T) →
      Tendsto a atTop (𝓝 xi) → Tendsto (fun T => f T (a T)) atTop (𝓝 (g xi)))
    (K : Set ℝ) (hK : IsCompact K) (hKpos : K ⊆ Ici 0) :
    TendstoUniformlyOn f g atTop K :=
  uniformlyOn_compact_of_moving f g hcontinuous (moving_inputs_tendsto f g hpath) K hK hKpos

end C149.CompactPathUniformConvergence
