/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.List.OfFn

/-! # Skorokhod prefix stability -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace PathLaws

/-- In the common-uniform construction underlying the Skorokhod representation
cited in DOV L:Sn-tight, convergent binary prefix weights give almost sure eventual
agreement of every finite prefix. -/
theorem ae_eventually_eq_binary_prefix_of_tendsto_weights
    (w : ℕ → List Bool → ℝ) (w_lim : List Bool → ℝ)
    (lo : ℕ → List Bool → ℝ) (lo_lim : List Bool → ℝ)
    (s : ℕ → ℝ → ℕ → Bool) (s_lim : ℝ → ℕ → Bool)
    (hlim : ∀ p, Tendsto (fun n => w n p) atTop (𝓝 (w_lim p)))
    (hroot : ∀ n, lo n [] = 0) (hroot_lim : lo_lim [] = 0)
    (hnext : ∀ n p b, lo n (p ++ [b]) =
      lo n p + if b then w n (p ++ [false]) else 0)
    (hnext_lim : ∀ p b, lo_lim (p ++ [b]) =
      lo_lim p + if b then w_lim (p ++ [false]) else 0)
    (hs : ∀ n (p : List Bool) u, u ∈ Ico (0 : ℝ) 1 →
      (List.ofFn (fun i : Fin p.length => s n u i.val) = p ↔
        u ∈ Ico (lo n p) (lo n p + w n p)))
    (hs_lim : ∀ (p : List Bool) u, u ∈ Ico (0 : ℝ) 1 →
      (List.ofFn (fun i : Fin p.length => s_lim u i.val) = p ↔
        u ∈ Ico (lo_lim p) (lo_lim p + w_lim p))) :
    ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ico 0 1)), ∀ k : ℕ,
      ∀ᶠ n in atTop,
        List.ofFn (fun i : Fin k => s n u i.val) =
          List.ofFn (fun i : Fin k => s_lim u i.val) := by
  -- The recurrence gives convergence of all left endpoints by reverse induction.
  have hlo : ∀ p, Tendsto (fun n => lo n p) atTop (𝓝 (lo_lim p)) := by
    intro p
    induction p using List.reverseRecOn with
    | nil =>
        simpa only [hroot, hroot_lim] using
          (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | append_singleton p b ih =>
        cases b with
        | false =>
            simpa [hnext, hnext_lim] using ih
        | true =>
            simpa [hnext, hnext_lim] using
              ih.add (hlim (p ++ [false]))
  -- The countably many limiting left endpoints form a null set.
  have hnull : (volume : Measure ℝ) (Set.range lo_lim) = 0 :=
    (Set.countable_range lo_lim).measure_zero volume
  have hout : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ Set.range lo_lim := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  rw [ae_restrict_iff' measurableSet_Ico]
  filter_upwards [hout] with u hu
  intro huI k
  -- The limiting prefix contains this point strictly between its endpoints.
  let p : List Bool := List.ofFn (fun i : Fin k => s_lim u i.val)
  have hp : List.ofFn (fun i : Fin p.length => s_lim u i.val) = p := by
    simp [p]
  have hmem_lim : u ∈ Ico (lo_lim p) (lo_lim p + w_lim p) :=
    (hs_lim p u huI).1 hp
  have hne : lo_lim p ≠ u := by
    intro h
    exact hu ⟨p, h⟩
  have hlower : lo_lim p < u := lt_of_le_of_ne hmem_lim.1 hne
  have hupper : u < lo_lim p + w_lim p := hmem_lim.2
  -- Both strict inequalities persist as the endpoints converge.
  have hup :
      Tendsto (fun n => lo n p + w n p) atTop
        (𝓝 (lo_lim p + w_lim p)) :=
    (hlo p).add (hlim p)
  have hevlo : ∀ᶠ n in atTop, lo n p < u :=
    (hlo p).eventually (Iio_mem_nhds hlower)
  have hevup : ∀ᶠ n in atTop, u < lo n p + w n p :=
    hup.eventually (Ioi_mem_nhds hupper)
  filter_upwards [hevlo, hevup] with n hnlo hnup
  -- The sampler characterization then identifies the approximating prefix.
  have hn : List.ofFn (fun i : Fin p.length => s n u i.val) = p :=
    (hs n p u huI).2 ⟨hnlo.le, hnup⟩
  simpa [p] using hn

end PathLaws
