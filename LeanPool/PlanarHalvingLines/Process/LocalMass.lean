/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Lemma5_2
public import LeanPool.PlanarHalvingLines.Process

/-! # Local mass and bounds along a sampled path -/

@[expose] public section

noncomputable section


namespace Halving
namespace Process

open Finset Flags

open Classical in
theorem flag_R_eq5_1 {p : ℝ} (hp : 1 ≤ p) (h4 : Prop_eq2_1 p) {q : ℝ} (hq : p < q) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ {N : ℕ} (F : FlagSetup N), R_eq5_1 F.r q Cq := by
  obtain ⟨C, hC0, hC⟩ := lemma5_2_eq5_1 hp h4 hq
  refine ⟨C + 1, by linarith, ?_⟩
  intro N F U I hI ι _ J hJ hJI hdisj
  have h1 := hC F U I hI ι J hJ hJI hdisj
  have h0 : 0 ≤ F.r I U ^ q := Real.rpow_nonneg (FlagSetup.r_nonneg F I U) q
  nlinarith

open Classical in
theorem flag_R_eq5_4 : ∃ Cv : ℝ, 0 < Cv ∧ ∀ {N : ℕ} (F : FlagSetup N), REq54 F.x F.y F.r Cv := by
  obtain ⟨C', hC', h⟩ := Chains.Chain.chains_eq5_4
  exact ⟨C', hC', fun {N} F => h N F⟩

open Classical in
theorem flag_R_eq5_3 : ∃ C8 : ℝ, 0 < C8 ∧ ∀ {N : ℕ} (F : FlagSetup N), REq53 F.x F.y F.r C8 := by
  obtain ⟨C, hC, h⟩ := Chains.Chain.chains_eq5_3
  refine ⟨C * C, mul_pos hC hC, ?_⟩
  intro N F I hI sI θ hθ U X Y hX hY
  obtain ⟨κ, hκ, w, ch, hw0, hwsum, -, -, hcov⟩ := h N F I hI sI θ hθ U
  refine (hcov X Y hX hY).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun k _ => ?_) hwsum) hC.le
  split_ifs
  · exact le_rfl
  · exact hw0 k

open Classical in
theorem flag_r_pos {N : ℕ} (F : FlagSetup N) {f : ℕ × Fin N} (hf : f ∈ F.flags) {I : Set ℝ}
    {U : Finset (Fin N)} (hS : F.flagSlope f ∈ I) (hU : f.2 ∈ U) : 0 < F.r I U := by
  rw [F.mem_flags] at hf
  obtain ⟨hx, hPo⟩ := F.exit_isEx hf.1 hf.2
  have hA : f.2 ∈ F.active I ∩ U :=
    mem_inter.2 ⟨(StepSys.mem_active _).2 ⟨F.exit f.1 f.2,
      (StepSys.mem_exSteps _).2 ⟨hx, hS⟩, Or.inl hPo⟩, hU⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos f.2
  have hc : (1 : ℝ) ≤ ((F.active I ∩ U).card : ℝ) := by
    exact_mod_cast card_pos.2 ⟨_, hA⟩
  have h1 := FlagSetup.Bm_nonneg F I U
  have h2 := FlagSetup.B'_nonneg F I U
  have h3 : 0 < ((F.active I ∩ U).card : ℝ) / N := div_pos (by linarith) hN
  unfold FlagSetup.r
  linarith

open Classical in
theorem flag_r_le_one {N : ℕ} (F : FlagSetup N) (I : Set ℝ) : F.r I univ ≤ 1 := by
  have hB : F.Bm I univ = 0 := by
    unfold StepSys.Bm
    have : F.crossSteps I univ = ∅ := by
      ext j; simp [StepSys.mem_crossSteps]
    simp [this]
  have hB' : F.B' I univ = 0 := by
    unfold FlagSetup.B'
    refine sum_eq_zero fun s _ => ?_
    have hsd : ∀ s : Finset (Fin N), s \ univ = ∅ := fun s => by simp
    split_ifs
    · unfold StepSys.cross; simp [hsd]
    · rfl
  unfold FlagSetup.r
  rw [hB, hB', add_zero, add_zero]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · rw [div_le_one (by exact_mod_cast hN)]
    exact_mod_cast ((card_le_univ _).trans_eq (Fintype.card_fin N))

end Process
end Halving
