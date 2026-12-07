/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! An analytic zero-set descent step for the nine column-minor equations
of the thirteen-mark recurrence. The selected regular cut contains the point,
not necessarily the whole local recurrence locus. -/

open Filter Set Topology

namespace C179Analytic.RecurrenceRegularJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace.SeparableSpace E]

noncomputable section

/-- A fixed countable menu: order and index in one dense sequence of directions. -/
@[expose] public def jet (f : E → ℝ) (n k : ℕ) (x : E) : ℝ :=
  iteratedFDeriv ℝ n f x (fun _ => TopologicalSpace.denseSeq E k)

private theorem nonzero_jet {f : E → ℝ} {x : E} (ha : AnalyticAt ℝ f x)
    (hg : ¬ f =ᶠ[𝓝 x] (fun _ => 0)) : ∃ n k : ℕ, jet f n k x ≠ 0 := by
  classical
  by_contra! h
  apply hg
  obtain ⟨p, r, hp⟩ := ha
  have hz (n : ℕ) (v : E) : iteratedFDeriv ℝ n f x (fun _ => v) = 0 := by
    have hc : Continuous (fun w : E => iteratedFDeriv ℝ n f x (fun _ => w)) :=
      (iteratedFDeriv ℝ n f x).cont.comp (continuous_pi (fun _ => continuous_id))
    exact (TopologicalSpace.denseRange_denseSeq E).induction_on v
      (p := fun w => iteratedFDeriv ℝ n f x (fun _ => w) = 0)
      (isClosed_eq hc continuous_const) (h n)
  filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with y hy
  have hy' : y - x ∈ Metric.eball (0 : E) r := by simpa [eDist_eq_eNorm_sub] using hy
  have hs : HasSum (fun _ : ℕ => (0 : ℝ)) (f y) := by
    simpa only [hz, smul_zero, add_sub_cancel] using hp.hasSum_iteratedFDeriv hy'
  exact hs.unique hasSum_zero

/-- Any nonzero analytic germ vanishing at the point lies on a regular
level of one of its own iterated directional derivatives. -/
public theorem regular_jet_at_nonflat_zero {U : Set E} {f : E → ℝ} {x : E}
    (hf : AnalyticOnNhd ℝ f U) (hx : x ∈ U) (h0 : f x = 0)
    (hg : ¬ f =ᶠ[𝓝 x] (fun _ => 0)) :
    ∃ n k : ℕ, AnalyticOnNhd ℝ (jet f n k) U ∧ jet f n k x = 0 ∧
      fderiv ℝ (jet f n k) x (TopologicalSpace.denseSeq E k) ≠ 0 := by
  classical
  have hex := nonzero_jet (hf x hx) hg
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  cases hN : Nat.find hex with
  | zero =>
    rw [hN] at hk
    exact (hk (by simpa [jet] using h0)).elim
  | succ n =>
    rw [hN] at hk
    have hlt : n < Nat.find hex := by rw [hN]; exact Nat.lt_succ_self n
    have hvan : jet f n k x = 0 := by
      by_contra hn
      exact (Nat.find_min hex hlt) ⟨k, hn⟩
    have hder := ((hf.iteratedFDeriv n) x hx).differentiableAt
    refine ⟨n, k, ?_, hvan, ?_⟩
    · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ
        (fun _ => TopologicalSpace.denseSeq E k)).comp_analyticOnNhd (hf.iteratedFDeriv n)
    · intro hz
      exact hk ((hder.iteratedFDeriv_succ_apply_left'
        (m := fun _ => TopologicalSpace.denseSeq E k)).trans hz)

/-- For i = n-1, this is O_n M_0 - O_0 M_n, n = 1,...,9,
for exactly thirteen labelled values, not an arbitrary longer recurrence. -/
@[expose] public def residual (Y : Fin 13 → E → ℝ) (i : Fin 9) (x : E) : ℝ :=
  (Y ⟨i.val + 4, by omega⟩ x - Y ⟨i.val + 1, by omega⟩ x) * (Y 2 x - Y 1 x) -
    (Y 3 x - Y 0 x) * (Y ⟨i.val + 3, by omega⟩ x - Y ⟨i.val + 2, by omega⟩ x)

/-- On any analytic pullback of the original ordered sample map, each
recurrence fit is either an interior fit or lies on a listed regular cut.
The index set Fin 9 × ℕ × ℕ is independent of the point. -/
public theorem thirteen_mark_fit_flat_or_regular_cut {U : Set E}
    (Y : Fin 13 → E → ℝ) (hY : ∀ i, AnalyticOnNhd ℝ (Y i) U)
    {x : E} (hx : x ∈ U) (hfit : ∀ i, residual Y i x = 0) :
    (∀ᶠ z in 𝓝 x, ∀ i, residual Y i z = 0) ∨
    ∃ (i : Fin 9) (n k : ℕ), AnalyticOnNhd ℝ (jet (residual Y i) n k) U ∧
      jet (residual Y i) n k x = 0 ∧
      fderiv ℝ (jet (residual Y i) n k) x (TopologicalSpace.denseSeq E k) ≠ 0 := by
  classical
  by_cases h : ∀ i, residual Y i =ᶠ[𝓝 x] (fun _ => 0)
  · exact Or.inl (eventually_all.2 h)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have ha : AnalyticOnNhd ℝ (residual Y i) U :=
      (((hY _).sub (hY _)).mul ((hY _).sub (hY _))).sub
        (((hY _).sub (hY _)).mul ((hY _).sub (hY _)))
    exact Or.inr ⟨i, regular_jet_at_nonflat_zero ha hx (hfit i) hi⟩

end
end C179Analytic.RecurrenceRegularJet
