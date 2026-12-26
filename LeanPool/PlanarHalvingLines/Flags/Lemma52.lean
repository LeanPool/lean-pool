/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.AuxSystem
public import LeanPool.PlanarHalvingLines.Flags.Num
public import Mathlib.Algebra.BigOperators.Field

/-! # Comparing flag activity with a weighted subsystem -/

@[expose] public section

namespace Halving.Flags

open Finset

theorem card_filter_subtype_mem {α : Type*} [DecidableEq α] (s X : Finset α)
    [inst : DecidablePred (fun a : {i // i ∈ s} => a.val ∈ X)] :
    (univ.filter (fun a : {i // i ∈ s} => a.val ∈ X)).card = (X ∩ s).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, mem_inter]
  constructor
  · rintro ⟨⟨y, hy⟩, hX, rfl⟩; exact ⟨hX, hy⟩
  · rintro ⟨hX, hs⟩; exact ⟨⟨x, hs⟩, hX, rfl⟩

namespace StepSys

variable {N : ℕ} {S : StepSys N}

theorem card_aux_thrSet {U : Finset (Fin N)} {I : Set ℝ} {L : ℕ → ℝ × ℝ} {a b α : ℕ}
    (hL : S.AuxSpec U I a b L) (ha : a ≤ α) (hb : α ≤ b) :
    (thrSet (S.auxX U I L) (S.auxY U I L) S.σ S.θ α).card =
      ∑ i ∈ U, (if i ∈ S.M α then 1 else 0) +
        ∑ j ∈ S.crossSteps I U, (if (S.inn j ∈ U ↔ α ≤ j) then 1 else 0) := by
  classical
  have e : thrSet (S.auxX U I L) (S.auxY U I L) S.σ S.θ α =
      univ.filter (fun k => k ∈ thrSet (S.auxX U I L) (S.auxY U I L) S.σ S.θ α) := by
    ext; simp
  rw [e, card_filter_sum, card_filter, card_filter]
  congr 1
  · rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [aux_mem_inl]
  · rw [← Finset.sum_coe_sort (S.crossSteps I U)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [aux_mem_inr hL ha hb]

theorem aux_count_step {U : Finset (Fin N)} {I : Set ℝ} (hI : I.OrdConnected)
    (h : (S.exSteps I).Nonempty) {α : ℕ} (h1 : S.lo I h ≤ α) (h2 : α < S.hi I h) :
    ∑ i ∈ U, (if i ∈ S.M (α + 1) then 1 else 0) +
        ∑ j ∈ S.crossSteps I U, (if (S.inn j ∈ U ↔ α + 1 ≤ j) then 1 else 0) =
      ∑ i ∈ U, (if i ∈ S.M α then 1 else 0) +
        ∑ j ∈ S.crossSteps I U, (if (S.inn j ∈ U ↔ α ≤ j) then 1 else 0) := by
  classical
  have hT : α < S.T := lt_of_lt_of_le h2 (hi_le_T h)
  by_cases hx : S.IsEx α
  · have hα : α ∈ S.exSteps I := mem_exSteps_of_block hI h h1 h2 hx
    obtain ⟨ho1, ho2, hn1, hn2⟩ := S.ex_facts hx
    have hon := S.out_ne_inn hx
    have hpt1 : ∀ i, (if i ∈ S.M (α + 1) then 1 else 0) + (if S.out α = i then 1 else 0) =
        (if i ∈ S.M α then 1 else 0) + (if S.inn α = i then (1 : ℕ) else 0) := by
      intro i
      by_cases hio : S.out α = i
      · subst hio; simp [ho1, ho2, Ne.symm hon]
      · by_cases hin : S.inn α = i
        · subst hin; simp [hn1, hn2, hon]
        · have := S.mem_succ_iff hT (fun _ => ⟨Ne.symm hio, Ne.symm hin⟩)
          simp [this, hio, hin]
    have hs1 := Finset.sum_congr rfl (fun i (_ : i ∈ U) => hpt1 i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      at hs1
    have hpt2 : ∀ j, (if (S.inn j ∈ U ↔ α + 1 ≤ j) then 1 else 0) +
        (if α = j then (if S.inn j ∈ U then 1 else 0) else 0) =
        (if (S.inn j ∈ U ↔ α ≤ j) then 1 else 0) +
          (if α = j then (if S.inn j ∈ U then 0 else (1 : ℕ)) else 0) := by
      intro j
      by_cases hj : α = j
      · subst hj; by_cases hu : S.inn α ∈ U <;> simp [hu]
      · have hiff : (α + 1 ≤ j ↔ α ≤ j) := by omega
        simp [hj, hiff]
    have hs2 := Finset.sum_congr rfl (fun j (_ : j ∈ S.crossSteps I U) => hpt2 j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      at hs2
    have hc : α ∈ S.crossSteps I U ↔ (S.out α ∈ U ↔ S.inn α ∉ U) := by
      rw [S.mem_crossSteps]; exact and_iff_right hα
    by_cases ho : S.out α ∈ U <;> by_cases hn : S.inn α ∈ U
    · have : α ∉ S.crossSteps I U := by rw [hc]; tauto
      simp only [ho, hn, this, ite_true, ite_false] at hs1 hs2; omega
    · have : α ∈ S.crossSteps I U := by rw [hc]; tauto
      simp only [ho, hn, this, ite_true, ite_false] at hs1 hs2; omega
    · have : α ∈ S.crossSteps I U := by rw [hc]; tauto
      simp only [ho, hn, this, ite_true, ite_false] at hs1 hs2; omega
    · have : α ∉ S.crossSteps I U := by rw [hc]; tauto
      simp only [ho, hn, this, ite_false] at hs1 hs2; omega
  · rw [S.M_succ_eq hT hx]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjx : S.IsEx j := ((S.mem_exSteps).mp ((S.mem_crossSteps).mp hj).1).1
    have hne : j ≠ α := fun e => hx (e ▸ hjx)
    have hiff : (α + 1 ≤ j ↔ α ≤ j) := by omega
    simp only [hiff]

theorem aux_isThr {U : Finset (Fin N)} {I : Set ℝ} (hI : I.OrdConnected)
    (h : (S.exSteps I).Nonempty) {L : ℕ → ℝ × ℝ} (hL : S.AuxSpec U I (S.lo I h) (S.hi I h) L) :
    IsThr (S.auxX U I L) (S.auxY U I L) S.σ S.θ (S.lo I h) (S.hi I h) where
  mono j _ h2 := S.thr.mono j (Nat.zero_le _) (lt_of_lt_of_le h2 (hi_le_T h))
  noTie j h1 h2 k := by
    rcases k with i | jj
    · exact S.thr.noTie j (Nat.zero_le _) (h2.trans (hi_le_T h)) i.val
    · exact (hL jj.val jj.property j h1 h2).2
  rank j h1 h2 := by
    rw [card_aux_thrSet hL h1 h2, card_aux_thrSet hL le_rfl (lo_lt_hi h).le]
    induction j, h1 using Nat.le_induction with
    | base => rfl
    | succ α hα ih => rw [aux_count_step hI h hα (by omega), ih (by omega)]

theorem aux_blockAct {U : Finset (Fin N)} {I : Set ℝ} (_hI : I.OrdConnected)
    (h : (S.exSteps I).Nonempty) {L : ℕ → ℝ × ℝ} (hL : S.AuxSpec U I (S.lo I h) (S.hi I h) L)
    {K : Set ℝ} (hK : K.OrdConnected) (hKI : K ⊆ I) (hK' : (S.exSteps K).Nonempty) :
    blockAct (S.auxX U I L) (S.auxY U I L) S.σ S.θ (S.lo K hK') (S.hi K hK') =
      (S.active K ∩ U).card + (S.crossSteps K U).card := by
  classical
  have hlo := lo_le_lo hKI hK' h
  have hhi := hi_le_hi hKI hK' h
  unfold blockAct
  rw [card_filter_sum]
  congr 1
  · have hiff : ∀ a : {i // i ∈ U}, (∃ j ∈ Finset.Icc (S.lo K hK') (S.hi K hK'),
        ∃ j' ∈ Finset.Icc (S.lo K hK') (S.hi K hK'),
          (Sum.inl a : S.AuxPt U I) ∈ thrSet (S.auxX U I L) (S.auxY U I L) S.σ S.θ j ∧
          (Sum.inl a : S.AuxPt U I) ∉ thrSet (S.auxX U I L) (S.auxY U I L) S.σ S.θ j') ↔
        a.val ∈ S.active K := by
      intro a
      simp only [aux_mem_inl]
      exact changes_iff hK hK' a.val
    calc _ = (univ.filter (fun a : {i // i ∈ U} => a.val ∈ S.active K)).card := by
          congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff a
      _ = (S.active K ∩ U).card := card_filter_subtype_mem U (S.active K)
  · have hiff : ∀ a : {j // j ∈ S.crossSteps I U}, (∃ j ∈ Finset.Icc (S.lo K hK') (S.hi K hK'),
        ∃ j' ∈ Finset.Icc (S.lo K hK') (S.hi K hK'),
          (Sum.inr a : S.AuxPt U I) ∈ thrSet (S.auxX U I L) (S.auxY U I L) S.σ S.θ j ∧
          (Sum.inr a : S.AuxPt U I) ∉ thrSet (S.auxX U I L) (S.auxY U I L) S.σ S.θ j') ↔
        a.val ∈ S.exSteps K := by
      intro a
      have haE := ((S.mem_crossSteps).mp a.property).1
      have hax := ((S.mem_exSteps).mp haE).1
      constructor
      · rintro ⟨α, hα, α', hα', h1, h2⟩
        rw [Finset.mem_Icc] at hα hα'
        rw [aux_mem_inr hL (by omega) (by omega)] at h1 h2
        have : (α ≤ a.val ∧ a.val < α') ∨ (α' ≤ a.val ∧ a.val < α) := by
          by_cases hu : S.inn a.val ∈ U
          · simp only [hu, true_iff] at h1 h2; omega
          · simp only [hu, false_iff] at h1 h2; omega
        exact mem_exSteps_of_block hK hK' (by omega) (by omega) hax
      · intro hj
        have h1 := lo_le (h := hK') hj
        have h2 := lt_hi (h := hK') hj
        by_cases hu : S.inn a.val ∈ U
        · refine ⟨a.val, Finset.mem_Icc.mpr ⟨h1, h2.le⟩, a.val + 1, Finset.mem_Icc.mpr ⟨by omega,
            by omega⟩,
            ?_, ?_⟩
          · rw [aux_mem_inr hL (by omega) (by omega)]; simp [hu]
          · rw [aux_mem_inr hL (by omega) (by omega)]; simp [hu]
        · refine ⟨a.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, a.val, Finset.mem_Icc.mpr ⟨h1,
            h2.le⟩,
            ?_, ?_⟩
          · rw [aux_mem_inr hL (by omega) (by omega)]; simp [hu]
          · rw [aux_mem_inr hL (by omega) (by omega)]; simp [hu]
    calc _ = (univ.filter (fun a : {j // j ∈ S.crossSteps I U} => a.val ∈ S.exSteps K)).card := by
          congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff a
      _ = (S.crossSteps K U).card := by
          rw [card_filter_subtype_mem]
          congr 1
          ext j
          simp only [Finset.mem_inter, S.mem_crossSteps]
          constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, S.exSteps_mono hKI h1, h2⟩

theorem block_order {J J' : Set ℝ} (hJ : J.OrdConnected) (hJ' : J'.OrdConnected)
    (hd : Disjoint J J') (h : (S.exSteps J).Nonempty) (h' : (S.exSteps J').Nonempty) :
    S.hi J h ≤ S.lo J' h' ∨ S.hi J' h' ≤ S.lo J h := by
  have m1 := (S.mem_exSteps).mp (Finset.min'_mem _ h)
  have M1 := (S.mem_exSteps).mp (Finset.max'_mem _ h)
  have m2 := (S.mem_exSteps).mp (Finset.min'_mem _ h')
  have M2 := (S.mem_exSteps).mp (Finset.max'_mem _ h')
  unfold hi lo
  by_contra hc
  push Not at hc
  rcases le_or_gt ((S.exSteps J).min' h) ((S.exSteps J').min' h') with hle | hlt
  · have hin : S.exSlope ((S.exSteps J').min' h') ∈ J :=
      hJ.out m1.2 M1.2 ⟨(S.exSlope_le_iff m1.1 m2.1).mpr hle,
        (S.exSlope_le_iff m2.1 M1.1).mpr (by omega)⟩
    exact Set.disjoint_left.mp hd hin m2.2
  · have hin : S.exSlope ((S.exSteps J).min' h) ∈ J' :=
      hJ'.out m2.2 M2.2 ⟨(S.exSlope_le_iff m2.1 m1.1).mpr hlt.le,
        (S.exSlope_le_iff m1.1 M2.1).mpr (by omega)⟩
    exact Set.disjoint_left.mp hd m1.2 hin

end StepSys

namespace StepSys

variable {N : ℕ}

/-- The xc given by `((S.active K ∩ U).card : ℝ) + (S.crossSteps K U).card`. -/
noncomputable def Xc (S : StepSys N) (K : Set ℝ) (U : Finset (Fin N)) : ℝ :=
  ((S.active K ∩ U).card : ℝ) + (S.crossSteps K U).card

theorem Xc_nonneg (S : StepSys N) (K : Set ℝ) (U : Finset (Fin N)) : 0 ≤ S.Xc K U := by
  unfold Xc; positivity

theorem Xc_eq_zero (S : StepSys N) {K : Set ℝ} (U : Finset (Fin N)) (h : S.exSteps K = ∅) :
    S.Xc K U = 0 := by
  simp [Xc, S.active_eq_empty h, S.crossSteps_eq_empty U h]

theorem Xc_bound {p : ℝ} (h4 : Prop_eq2_1 p) {q : ℝ} (hq : p < q) (hq0 : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (S : StepSys N) (U : Finset (Fin N)) (I : Set ℝ),
      I.OrdConnected → ∀ (ι : Type) [Fintype ι] (J : ι → Set ℝ), (∀ i, (J i).OrdConnected) →
      (∀ i, J i ⊆ I) → (Pairwise fun i i' => Disjoint (J i) (J i')) →
      ∑ i, S.Xc (J i) U ^ q ≤ C * S.Xc I U ^ q := by
  obtain ⟨C, hC0, hC⟩ := h4 q hq
  refine ⟨C, hC0, ?_⟩
  intro N S U I hI ι _ J hJ hJI hdisj
  classical
  by_cases hE : (S.exSteps I).Nonempty
  · obtain ⟨L, hL, hL1, hL2⟩ := S.exists_auxSpec U hE
    have hthr := aux_isThr hI hE hL
    let e := Fintype.equivFin ι
    let blk : Fin (Fintype.card ι) → ℕ × ℕ := fun k =>
      if h : (S.exSteps (J (e.symm k))).Nonempty then
        (S.lo (J (e.symm k)) h, S.hi (J (e.symm k)) h)
      else (S.lo I hE, S.lo I hE)
    have hblk : ∀ k, S.lo I hE ≤ (blk k).1 ∧ (blk k).1 ≤ (blk k).2 ∧ (blk k).2 ≤ S.hi I hE := by
      intro k
      simp only [blk]
      split_ifs with h
      · exact ⟨lo_le_lo (hJI _) h hE, (lo_lt_hi h).le, hi_le_hi (hJI _) h hE⟩
      · exact ⟨le_rfl, le_rfl, (lo_lt_hi hE).le⟩
    have hov : ∀ k k', k ≠ k' → (blk k).2 ≤ (blk k').1 ∨ (blk k').2 ≤ (blk k).1 := by
      intro k k' hkk
      have hne : e.symm k ≠ e.symm k' := fun h => hkk (e.symm.injective h)
      simp only [blk]
      split_ifs with h1 h2 h3
      · exact block_order (hJ _) (hJ _) (hdisj hne) h1 h2
      · exact Or.inr (lo_le_lo (hJI _) h1 hE)
      · exact Or.inl (lo_le_lo (hJI _) h3 hE)
      · exact Or.inl le_rfl
    have key := hC (S.AuxPt U I) (S.auxX U I L) (S.auxY U I L) S.σ S.θ (S.lo I hE) (S.hi I hE)
      (auxX_injective hL1 hL2) hthr _ blk hblk hov
    have hval : ∀ k, ((blockAct (S.auxX U I L) (S.auxY U I L) S.σ S.θ (blk k).1 (blk k).2 : ℕ) : ℝ)
        = S.Xc (J (e.symm k)) U := by
      intro k
      simp only [blk]
      split_ifs with h
      · rw [aux_blockAct hI hE hL (hJ _) (hJI _) h]; unfold Xc; push_cast; ring
      · rw [blockAct_self, Xc_eq_zero S U (Finset.not_nonempty_iff_eq_empty.mp h)]; simp
    have hpar : ((blockAct (S.auxX U I L) (S.auxY U I L) S.σ S.θ (S.lo I hE) (S.hi I hE) : ℕ) : ℝ)
        = S.Xc I U := by
      rw [aux_blockAct hI hE hL hI subset_rfl hE]; unfold Xc; push_cast; ring
    rw [hpar] at key
    simp only [hval] at key
    rwa [Equiv.sum_comp e.symm (fun i => S.Xc (J i) U ^ q)] at key
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    have h0 : ∀ i, S.Xc (J i) U = 0 := fun i =>
      S.Xc_eq_zero U (Finset.subset_empty.mp (hE ▸ S.exSteps_mono (hJI i)))
    simp only [h0, Real.zero_rpow hq0.ne', Finset.sum_const_zero]
    exact mul_nonneg hC0 (Real.rpow_nonneg (S.Xc_nonneg I U) _)

end StepSys

namespace FlagSetup

variable {N : ℕ} (F : FlagSetup N)

theorem ρ_le (s : ℕ) (hs : s < 2 * F.m - 1) : F.ρ s ≤ F.ρ (s + 1) ∧ F.ρ (s + 1) ≤ F.T := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' s
  · have ht : t < F.m := by omega
    have e1 : F.ρ (2 * t) = F.u t := by
      simp only [ρ]; rw [ite_eq_left (by omega)]; congr 1; omega
    have e2 : F.ρ (2 * t + 1) = F.v t := by
      simp only [ρ]; rw [ite_eq_right (by omega)]; congr 1; omega
    rw [e1, e2]; exact ⟨(F.uv t ht).le, F.vT t ht⟩
  · have ht : t + 1 < F.m := by omega
    have e1 : F.ρ (2 * t + 1) = F.v t := by
      simp only [ρ]; rw [ite_eq_right (by omega)]; congr 1; omega
    have e2 : F.ρ (2 * t + 1 + 1) = F.u (t + 1) := by
      simp only [ρ]; rw [ite_eq_left (by omega)]; congr 1; omega
    rw [e1, e2]; exact ⟨F.vu t ht, (F.uv _ ht).le.trans (F.vT _ ht)⟩

theorem cross_nonneg (α β : ℕ) (U : Finset (Fin N)) : 0 ≤ F.cross α β U := by
  unfold StepSys.cross; positivity

theorem B'_nonneg (I : Set ℝ) (U : Finset (Fin N)) : 0 ≤ F.B' I U := by
  classical
  unfold B'
  exact Finset.sum_nonneg fun s _ => by split_ifs <;> [exact F.cross_nonneg _ _ _; exact le_rfl]

theorem Bm_nonneg (I : Set ℝ) (U : Finset (Fin N)) : 0 ≤ F.Bm I U := by
  unfold StepSys.Bm; positivity

theorem sum_B'_le (I : Set ℝ) (U : Finset (Fin N)) {ι : Type} [Fintype ι] (J : ι → Set ℝ)
    (hJI : ∀ i, J i ⊆ I) (hdisj : Pairwise fun i i' => Disjoint (J i) (J i')) :
    ∑ i, F.B' (J i) U ≤ F.B' I U := by
  classical
  unfold B'
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s hs => ?_
  have hρ := F.ρ_le s (Finset.mem_range.mp hs)
  have hne : F.σ (F.ρ s) ∈ Set.Icc (F.σ (F.ρ s)) (F.σ (F.ρ (s + 1))) :=
    ⟨le_rfl, F.σ_le_σ hρ.1 hρ.2⟩
  by_cases hex : ∃ i, Set.Icc (F.σ (F.ρ s)) (F.σ (F.ρ (s + 1))) ⊆ J i
  · obtain ⟨i0, hi0⟩ := hex
    rw [Finset.sum_eq_single i0]
    · rw [ite_eq_left hi0, ite_eq_left (hi0.trans (hJI i0))]
    · intro i _ hi
      rw [ite_eq_right]
      intro hsub
      exact Set.disjoint_left.mp (hdisj hi) (hsub hne) (hi0 hne)
    · intro h; exact absurd (Finset.mem_univ i0) h
  · push Not at hex
    rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (hex i))]
    split_ifs <;> [exact F.cross_nonneg _ _ _; exact le_rfl]

theorem r_eq (I : Set ℝ) (U : Finset (Fin N)) : F.r I U = F.Xc I U / N + F.B' I U := by
  unfold r StepSys.Xc StepSys.Bm; ring

theorem r_nonneg (I : Set ℝ) (U : Finset (Fin N)) : 0 ≤ F.r I U := by
  rw [r_eq]
  exact add_nonneg (div_nonneg (F.Xc_nonneg I U) (Nat.cast_nonneg _)) (F.B'_nonneg I U)

end FlagSetup

theorem lemma5_2_eq5_1 {p : ℝ} (hp : 1 ≤ p) (h4 : Prop_eq2_1 p) {q : ℝ} (hq : p < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (F : FlagSetup N) (U : Finset (Fin N)) (I : Set ℝ),
      I.OrdConnected → ∀ (ι : Type) [Fintype ι] (J : ι → Set ℝ), (∀ i, (J i).OrdConnected) →
      (∀ i, J i ⊆ I) → (Pairwise fun i i' => Disjoint (J i) (J i')) →
      ∑ i, F.r (J i) U ^ q ≤ C * F.r I U ^ q := by
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨C, hC0, hC⟩ := StepSys.Xc_bound h4 hq (by linarith)
  refine ⟨2 ^ (q - 1) * (C + 1), by positivity, ?_⟩
  intro N F U I hI ι _ J hJ hJI hdisj
  have hX := hC F.toStepSys U I hI ι J hJ hJI hdisj
  have hX' : ∑ i, (F.Xc (J i) U / N) ^ q ≤ C * (F.Xc I U / N) ^ q := by
    simp only [Real.div_rpow (F.Xc_nonneg _ U) (Nat.cast_nonneg N)]
    rw [← Finset.sum_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hX (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  simp only [FlagSetup.r_eq]
  exact sum_add_rpow_le Finset.univ (fun i => F.Xc (J i) U / N) (fun i => F.B' (J i) U)
    (fun i _ => div_nonneg (F.Xc_nonneg _ U) (Nat.cast_nonneg N)) (fun i _ => F.B'_nonneg _ U)
    q hq1 C (F.Xc I U / N) (F.B' I U) hC0 (div_nonneg (F.Xc_nonneg _ U) (Nat.cast_nonneg N))
    (F.B'_nonneg I U) hX' (F.sum_B'_le I U J hJI hdisj)

end Halving.Flags
