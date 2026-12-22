/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Defs
public import LeanPool.PlanarHalvingLines.Chains.ChainsAbstract
public import LeanPool.PlanarHalvingLines.Chains.ChainsCyclic

/-! # Chain flow at the crossings of a sweep -/

@[expose] public section

namespace Halving.Chains.Chain

open Finset Halving.Flags

section Step

variable {N : ℕ} (S : StepSys N)

theorem σ_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ S.T) : S.σ a ≤ S.σ b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact le_trans (ih (by omega) (by omega))
        (le_of_lt (S.thr.mono b (Nat.zero_le _) (by omega)))

theorem σ_strict {a b : ℕ} (hab : a < b) (hb : b ≤ S.T) : S.σ a < S.σ b := by
  have h1 := σ_mono S (show a ≤ b - 1 by omega) (by omega)
  have h2 := S.thr.mono (b - 1) (Nat.zero_le _) (by omega)
  rw [show b - 1 + 1 = b by omega] at h2
  exact lt_of_le_of_lt h1 h2

theorem mem_M {j : ℕ} {i : Fin N} : i ∈ S.M j ↔ S.θ j < S.σ j * S.x i - S.y i := by
  unfold StepSys.M; exact mem_thrSet

theorem cross_slope {j₁ j₂ : ℕ} (hσ : S.σ j₁ < S.σ j₂) {l g : Fin N}
    (hl1 : l ∈ S.M j₁) (hg1 : g ∉ S.M j₁) (hl2 : l ∉ S.M j₂) (hg2 : g ∈ S.M j₂) :
    S.x l < S.x g ∧ S.σ j₁ < (S.y g - S.y l) / (S.x g - S.x l) ∧
      (S.y g - S.y l) / (S.x g - S.x l) < S.σ j₂ := by
  rw [mem_M] at hl1 hg1 hl2 hg2
  push Not at hg1 hl2
  have hx : S.x l < S.x g := by
    by_contra h
    push Not at h
    have := mul_nonneg (sub_pos.2 hσ).le (sub_nonneg.2 h)
    nlinarith
  have hd : 0 < S.x g - S.x l := by linarith
  refine ⟨hx, ?_, ?_⟩
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem ex_struct {j : ℕ} (hj : j < S.T) (hne : S.M (j + 1) ≠ S.M j) :
    S.out j ∈ S.M j ∧ S.inn j ∉ S.M j ∧
      S.M (j + 1) = insert (S.inn j) ((S.M j).erase (S.out j)) := by
  rcases S.step j hj with h | h
  · exact absurd h hne
  · exact h

theorem Ls_ex {j : ℕ} (hj : j < S.T) (hne : S.M (j + 1) ≠ S.M j) :
    Ls S.M j = {S.out j} := by
  obtain ⟨h1, h2, h3⟩ := ex_struct S hj hne
  have hne' : S.out j ≠ S.inn j := fun h => h2 (h ▸ h1)
  ext i
  simp only [Ls, mem_sdiff, h3, mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro ⟨hi, hn⟩
    by_contra hio
    exact hn (Or.inr ⟨hio, hi⟩)
  · rintro rfl
    refine ⟨h1, ?_⟩
    rintro (h | ⟨h, -⟩)
    · exact hne' h
    · exact h rfl

theorem Gs_ex {j : ℕ} (hj : j < S.T) (hne : S.M (j + 1) ≠ S.M j) :
    Gs S.M j = {S.inn j} := by
  obtain ⟨h1, h2, h3⟩ := ex_struct S hj hne
  ext i
  simp only [Gs, mem_sdiff, h3, mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro ⟨hi | ⟨-, hi⟩, hn⟩
    · exact hi
    · exact absurd hi hn
  · rintro rfl
    exact ⟨Or.inl rfl, h2⟩

theorem Ls_nonex {j : ℕ} (h : S.M (j + 1) = S.M j) : Ls S.M j = ∅ := by
  simp [Ls, h]

theorem exSlope_mem {j : ℕ} (hj : j < S.T) (hne : S.M (j + 1) ≠ S.M j) :
    S.x (S.out j) < S.x (S.inn j) ∧ S.σ j < S.exSlope j ∧ S.exSlope j < S.σ (j + 1) := by
  obtain ⟨h1, h2, h3⟩ := ex_struct S hj hne
  have hne' : S.out j ≠ S.inn j := fun h => h2 (h ▸ h1)
  have ho : S.out j ∉ S.M (j + 1) := by
    rw [h3]; simp [hne']
  have hi : S.inn j ∈ S.M (j + 1) := by rw [h3]; simp
  exact cross_slope S (σ_strict S (Nat.lt_succ_self j) hj) h1 h2 ho hi

theorem exSlope_lt {j j' : ℕ} (hjj : j < j') (hj' : j' < S.T) (hne : S.M (j + 1) ≠ S.M j)
    (hne' : S.M (j' + 1) ≠ S.M j') : S.exSlope j < S.exSlope j' := by
  have a := (exSlope_mem S (by omega) hne).2.2
  have b := (exSlope_mem S hj' hne').2.1
  have c := σ_mono S (show j + 1 ≤ j' by omega) hj'.le
  linarith

theorem mem_exSteps {I : Set ℝ} {j : ℕ} :
    j ∈ S.exSteps I ↔ j < S.T ∧ S.M (j + 1) ≠ S.M j ∧ S.exSlope j ∈ I := by
  classical
  unfold StepSys.exSteps
  rw [mem_filter, mem_range]

theorem mem_active {I : Set ℝ} {i : Fin N} :
    i ∈ S.active I ↔ ∃ j ∈ S.exSteps I, i = S.out j ∨ i = S.inn j := by
  classical
  unfold StepSys.active
  simp

theorem act_flow {I : Set ℝ} (hI : I.OrdConnected) :
    FlowSpec S.M (S.exSteps I) (fun j _ => S.inn j) where
  maps := by
    intro k hk l _
    obtain ⟨h1, h2, -⟩ := (mem_exSteps S).1 hk
    rw [Gs_ex S h1 h2]; exact mem_singleton_self _
  inj := by
    intro k hk l₁ h₁ l₂ h₂ _
    obtain ⟨a1, a2, -⟩ := (mem_exSteps S).1 hk
    rw [Ls_ex S a1 a2, mem_singleton] at h₁ h₂
    rw [h₁, h₂]
  conv := by
    intro k₁ hk₁ k₂ hk₂ k hlt hgt hne
    obtain ⟨a1, a2, a3⟩ := (mem_exSteps S).1 hk₁
    obtain ⟨b1, b2, b3⟩ := (mem_exSteps S).1 hk₂
    have hk : k < S.T := by omega
    have hmk : S.M (k + 1) ≠ S.M k := by
      intro h; rw [Ls_nonex S h] at hne; exact not_nonempty_empty hne
    refine (mem_exSteps S).2 ⟨hk, hmk, hI.out a3 b3 ⟨?_, ?_⟩⟩
    · exact (exSlope_lt S hlt hk a2 hmk).le
    · exact (exSlope_lt S hgt b1 hmk b2).le

end Step

section Geom

theorem rel_of_slope {xl yl xg yg sI θ : ℝ} (hx : xl < xg)
    (h1 : sI ≤ (yg - yl) / (xg - xl)) (h2 : (yg - yl) / (xg - xl) ≤ sI + θ) :
    xl < xg ∧ 0 ≤ (yg - sI * xg) - (yl - sI * xl) ∧
      (yg - sI * xg) - (yl - sI * xl) ≤ θ * (xg - xl) := by
  have hd : 0 < xg - xl := by linarith
  set s := (yg - yl) / (xg - xl) with hs
  have hy : yg - yl = s * (xg - xl) := by rw [hs]; field_simp
  have e : (yg - sI * xg) - (yl - sI * xl) = (s - sI) * (xg - xl) := by linear_combination hy
  refine ⟨hx, ?_, ?_⟩
  · rw [e]; exact mul_nonneg (by linarith) hd.le
  · rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) hd.le

end Geom

section Comp

variable {N : ℕ} (F : FlagSetup N)

/-- The mc given by `F.M (F.ρ i)`. -/
noncomputable def Mc (i : ℕ) : Finset (Fin N) := F.M (F.ρ i)

open Classical in
/--
The filtered set `(range (2 * F.m - 1)).filter fun i => Set.Icc (F.σ (F.ρ i)) (F.σ (F.ρ (i +
1))) ⊆ I` used by `Chain`.
-/
noncomputable def compR (I : Set ℝ) : Finset ℕ :=
  (range (2 * F.m - 1)).filter fun i => Set.Icc (F.σ (F.ρ i)) (F.σ (F.ρ (i + 1))) ⊆ I

theorem mem_compR {I : Set ℝ} {i : ℕ} :
    i ∈ compR F I ↔ i < 2 * F.m - 1 ∧ Set.Icc (F.σ (F.ρ i)) (F.σ (F.ρ (i + 1))) ⊆ I := by
  classical
  unfold compR; rw [mem_filter, mem_range]

theorem ρ_le_succ {i : ℕ} (hi : i + 1 < 2 * F.m) : F.ρ i ≤ F.ρ (i + 1) := by
  unfold FlagSetup.ρ
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have h' : (i + 1) % 2 = 1 := by omega
    rw [ite_eq_left h, ite_eq_right (by omega), show (i + 1) / 2 = i / 2 by omega]
    exact (F.uv (i / 2) (by omega)).le
  · have h' : (i + 1) % 2 = 0 := by omega
    rw [ite_eq_right (by omega), ite_eq_left h', show (i + 1) / 2 = i / 2 + 1 by omega]
    exact F.vu (i / 2) (by omega)

theorem ρ_mono {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * F.m) : F.ρ a ≤ F.ρ b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact le_trans (ih (by omega) (by omega)) (ρ_le_succ F (by omega))

theorem ρ_le_T {i : ℕ} (hi : i < 2 * F.m) : F.ρ i ≤ F.T := by
  unfold FlagSetup.ρ
  split_ifs
  · exact le_trans (F.uv (i / 2) (by omega)).le (F.vT (i / 2) (by omega))
  · exact F.vT (i / 2) (by omega)

theorem σρ_mono {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * F.m) : F.σ (F.ρ a) ≤ F.σ (F.ρ b) :=
  σ_mono F.toStepSys (ρ_mono F hab hb) (ρ_le_T F hb)

theorem compR_lt {I : Set ℝ} {i : ℕ} (hi : i ∈ compR F I) : i + 1 < 2 * F.m := by
  have := ((mem_compR F).1 hi).1; omega

theorem card_Lc_eq {i : ℕ} (hi : i + 1 < 2 * F.m) :
    (Ls (Mc F) i).card = (Gs (Mc F) i).card := by
  have r1 := F.thr.rank (F.ρ i) (Nat.zero_le _) (ρ_le_T F (by omega))
  have r2 := F.thr.rank (F.ρ (i + 1)) (Nat.zero_le _) (ρ_le_T F hi)
  have e1 := card_sdiff_add_card_inter (Mc F i) (Mc F (i + 1))
  have e2 := card_sdiff_add_card_inter (Mc F (i + 1)) (Mc F i)
  rw [inter_comm] at e2
  have c1 : (Mc F i).card = (Mc F (i + 1)).card := by
    unfold Mc; unfold StepSys.M; rw [r1, r2]
  unfold Ls Gs
  omega

theorem comp_flow {I : Set ℝ} (hI : I.OrdConnected) (c : ℕ) :
    FlowSpec (Mc F) (compR F I) (fun i => shift (Ls (Mc F) i) (Gs (Mc F) i) c) where
  maps := by
    intro k hk l hl
    exact shift_mem (card_Lc_eq F (compR_lt F hk)) hl c
  inj := by
    intro k hk l₁ h₁ l₂ h₂ he
    exact shift_inj (card_Lc_eq F (compR_lt F hk)) c h₁ h₂ he
  conv := by
    intro k₁ hk₁ k₂ hk₂ k hlt hgt _
    have a := (mem_compR F).1 hk₁
    have b := (mem_compR F).1 hk₂
    refine (mem_compR F).2 ⟨by omega, ?_⟩
    have hl : F.σ (F.ρ k₁) ∈ I :=
      a.2 ⟨le_rfl, σρ_mono F (Nat.le_succ k₁) (by omega)⟩
    have hr : F.σ (F.ρ (k₂ + 1)) ∈ I :=
      b.2 ⟨σρ_mono F (Nat.le_succ k₂) (by omega), le_rfl⟩
    intro s hs
    refine hI.out hl hr ⟨le_trans (σρ_mono F hlt.le (by omega)) hs.1,
      le_trans hs.2 (σρ_mono F (by omega) (by omega))⟩

theorem Gc_active {I : Set ℝ} {i : ℕ} (hi : i ∈ compR F I) {g : Fin N}
    (hg : g ∈ Gs (Mc F) i) : g ∈ F.active I := by
  have hi1 := compR_lt F hi
  have hρ := ρ_le_succ F hi1
  have hT := ρ_le_T F hi1
  simp only [Gs, Mc, mem_sdiff] at hg
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_entry F.M hρ hg.2 hg.1
  have hjT : j < F.T := by omega
  have hne : F.M (j + 1) ≠ F.M j := by
    intro h; simp [Gs, h] at hj3
  rw [Gs_ex F.toStepSys hjT hne, mem_singleton] at hj3
  have hs := exSlope_mem F.toStepSys hjT hne
  have hI := ((mem_compR F).1 hi).2
  have hj : j ∈ F.exSteps I := by
    refine (mem_exSteps F.toStepSys).2 ⟨hjT, hne, hI ⟨?_, ?_⟩⟩
    · exact le_trans (σ_mono F.toStepSys hj1 hjT.le) hs.2.1.le
    · exact le_trans hs.2.2.le (σ_mono F.toStepSys (by omega) hT)
  exact (mem_active F.toStepSys).2 ⟨j, hj, Or.inr hj3⟩

theorem comp_slope {I : Set ℝ} {i : ℕ} (hi : i ∈ compR F I) {l g : Fin N}
    (hl : l ∈ Ls (Mc F) i) (hg : g ∈ Gs (Mc F) i) :
    F.x l < F.x g ∧ (F.y g - F.y l) / (F.x g - F.x l) ∈ I := by
  have hi1 := compR_lt F hi
  simp only [Ls, Gs, Mc, mem_sdiff] at hl hg
  have hρne : F.ρ i ≠ F.ρ (i + 1) := by
    intro h; rw [h] at hl; exact hl.2 hl.1
  have hσ : F.σ (F.ρ i) < F.σ (F.ρ (i + 1)) :=
    σ_strict F.toStepSys (lt_of_le_of_ne (ρ_le_succ F hi1) hρne) (ρ_le_T F hi1)
  have h := cross_slope F.toStepSys hσ hl.1 hg.2 hl.2 hg.1
  exact ⟨h.1, ((mem_compR F).1 hi).2 ⟨h.2.1.le, h.2.2.le⟩⟩

end Comp

end Halving.Chains.Chain
