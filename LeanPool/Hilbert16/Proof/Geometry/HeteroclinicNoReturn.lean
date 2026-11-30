/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Tactic.Linarith

/-! # Heteroclinic No Return -/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap

/-- A complete integral curve with distinct backward and forward limits cannot return
at nonzero time to its value at zero.

Source: §2.3 lines 232–250, the uniqueness argument expanded in
G05_ReferenceConnectionLocalSection. On a compact interval containing zero and any
specified time, the images of two time translates have a common Lipschitz bound.
ODE uniqueness identifies the translates. A return therefore gives a nonzero period;
replace it by its negative if necessary to obtain a positive period. The positive and
negative integer multiples have the same orbit value, so their limits force the two
endpoints to agree, a contradiction. -/
theorem heteroclinic_no_return
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : IsOpen D) {V : E → E} (hV : ContDiffOn ℝ 1 V D)
    {a b : E} (hab : a ≠ b) {γ : ℝ → E}
    (hγ : IsIntegralCurve γ (fun _ ↦ V)) (hγD : ∀ t, γ t ∈ D)
    (hbackward : Tendsto γ atBot (𝓝 a)) (hforward : Tendsto γ atTop (𝓝 b)) :
    ∀ t : ℝ, γ t = γ 0 → t = 0 := by
  intro p hp
  by_contra hp0
  have hper : Function.Periodic γ p := by
    intro t
    let f := fun s ↦ γ (s + p)
    have hf : IsIntegralCurve f (fun _ ↦ V) := by
      intro s
      simpa [f, Function.comp_def] using (hγ (s + p)).scomp s ((hasDerivAt_id s).add_const p)
    let l := min t 0 - 1
    let u := max t 0 + 1
    let Kset := f '' Icc l u ∪ γ '' Icc l u
    have hK : IsCompact Kset :=
      (isCompact_Icc.image hf.continuous).union (isCompact_Icc.image hγ.continuous)
    have hKD : Kset ⊆ D := by
      rintro x (⟨s, _, rfl⟩ | ⟨s, _, rfl⟩) <;> exact hγD _
    have hloc : LocallyLipschitzOn Kset V := by
      intro x hx
      obtain ⟨L, N, hN, hL⟩ :=
        (hV.contDiffAt (hD.mem_nhds (hKD hx))).exists_lipschitzOnWith
      exact ⟨L, N, mem_nhdsWithin_of_mem_nhds hN, hL⟩
    obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
    have hzero : (0 : ℝ) ∈ Ioo l u := by
      dsimp [l, u]; constructor <;> linarith [min_le_right t 0, le_max_right t 0]
    have ht : t ∈ Icc l u := by
      dsimp [l, u]; constructor <;> linarith [min_le_left t 0, le_max_left t 0]
    exact ODE_solution_unique_of_mem_Icc (v := fun _ ↦ V) (s := fun _ ↦ Kset)
      (fun _ _ ↦ hL) hzero hf.continuous.continuousOn (fun s _ ↦ hf s)
      (fun s hs ↦ Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
      hγ.continuous.continuousOn (fun s _ ↦ hγ s)
      (fun s hs ↦ Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
      (by simpa [f] using hp) ht
  obtain ⟨q, hq, hperiod⟩ : ∃ q : ℝ, 0 < q ∧ Function.Periodic γ q := by
    rcases lt_or_gt_of_ne hp0 with h | h
    · exact ⟨-p, neg_pos.mpr h, hper.neg⟩
    · exact ⟨p, h, hper⟩
  have hseq : Tendsto (fun n : ℕ ↦ (n : ℝ) * q) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hq
  have hpos : Tendsto (fun _ : ℕ ↦ γ 0) atTop (𝓝 b) := by
    simpa only [Function.comp_def, fun n ↦ (hperiod.nat_mul n).eq] using hforward.comp hseq
  have hneg : Tendsto (fun _ : ℕ ↦ γ 0) atTop (𝓝 a) := by
    simpa only [Function.comp_def, fun n ↦ (hperiod.neg_nat_mul n).eq] using
      hbackward.comp (tendsto_neg_atTop_atBot.comp hseq)
  exact hab ((tendsto_nhds_unique hneg tendsto_const_nhds).trans
    (tendsto_nhds_unique tendsto_const_nhds hpos))

end Hilbert16.SeparatrixGap
