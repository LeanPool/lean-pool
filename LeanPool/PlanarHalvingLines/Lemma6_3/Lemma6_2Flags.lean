/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Lemma6_3.Lemma6_2Sweep
public import LeanPool.PlanarHalvingLines.Flags.Critical
public import LeanPool.PlanarHalvingLines.Chains
public import LeanPool.PlanarHalvingLines.LowerBound.Leaves

/-! # The application of Lemma 6.2 to flags -/

@[expose] public section

noncomputable section


namespace Halving
namespace Lemma62Flags

open Finset Flags

open Classical in
theorem prop_eq2_1_of {p : ℝ} (h4 : Lemma62.Hyp_eq2_1 p) : Flags.Prop_eq2_1 p := by
  intro q hq
  obtain ⟨Cq, hCq, hsum⟩ := h4 hq
  refine ⟨Cq, hCq.le, ?_⟩
  intro κ _ x y σ θ a b hx hthr l blk hblk hdisj
  by_cases hab : a ≤ b
  swap
  · rw [Finset.sum_eq_zero fun i _ => absurd (hblk i) (by omega)]
    exact mul_nonneg hCq.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨e, hmono⟩ : ∃ e : Equiv.Perm (Fin l),
      Monotone (fun j => (blk (e j)).1 + (blk (e j)).2) :=
    ⟨Tuple.sort (fun i => (blk i).1 + (blk i).2),
      Tuple.monotone_sort (fun i => (blk i).1 + (blk i).2)⟩
  have hsorted : ∀ j j' : Fin l, j < j' → (blk (e j)).2 ≤ (blk (e j')).1 := by
    intro j j' hjj'
    have hm := hmono hjj'.le
    have hne : e j ≠ e j' := e.injective.ne hjj'.ne
    have hd := hdisj (e j) (e j') hne
    have h1 := hblk (e j)
    have h2 := hblk (e j')
    dsimp only at hm
    omega
  have hlt0 : ∀ j, (blk (e j)).1 - a < b - a + 1 := fun j => by have := hblk (e j); omega
  have hlt1 : ∀ j, (blk (e j)).2 - a < b - a + 1 := fun j => by have := hblk (e j); omega
  let I : SIntervals (b - a + 1) l :=
    { t₀ := fun j => ⟨(blk (e j)).1 - a, hlt0 j⟩
      t₁ := fun j => ⟨(blk (e j)).2 - a, hlt1 j⟩
      le := fun j => by
        have := hblk (e j)
        change (blk (e j)).1 - a ≤ (blk (e j)).2 - a
        omega
      disj := fun j j' hjj' => by
        have := hsorted j j' hjj'
        change (blk (e j)).2 - a ≤ (blk (e j')).1 - a
        omega }
  have hin : TSys.Inside I ⟨0, by omega⟩ ⟨b - a, by omega⟩ := fun j => by
    have := hblk (e j)
    constructor
    · change 0 ≤ (blk (e j)).1 - a
      omega
    · change (blk (e j)).2 - a ≤ b - a
      omega
  have key := hsum (FlagsCrit.thrTSys x y σ θ a (b - a + 1)) (FlagsCrit.thrTSys_valid hx hthr hab)
    (FlagsCrit.thrTSys_rat x y σ θ a (b - a + 1)) (FlagsCrit.thrTSys_fixedRank hthr hab) I hin
  have hact : ∀ j, (FlagsCrit.thrTSys x y σ θ a (b - a + 1)).act (I.t₀ j) (I.t₁ j) =
      ((Flags.blockAct x y σ θ (blk (e j)).1 (blk (e j)).2 : ℕ) : ℝ) := by
    intro j
    rw [FlagsCrit.thrTSys_act]
    have := hblk (e j)
    have e0 : a + ((I.t₀ j : Fin (b - a + 1)) : ℕ) = (blk (e j)).1 := by
      change a + ((blk (e j)).1 - a) = _
      omega
    have e1 : a + ((I.t₁ j : Fin (b - a + 1)) : ℕ) = (blk (e j)).2 := by
      change a + ((blk (e j)).2 - a) = _
      omega
    rw [e0, e1]
  have hpar : (FlagsCrit.thrTSys x y σ θ a (b - a + 1)).act ⟨0, by omega⟩ ⟨b - a, by omega⟩ =
      ((Flags.blockAct x y σ θ a b : ℕ) : ℝ) := by
    rw [FlagsCrit.thrTSys_act]
    change ((Flags.blockAct x y σ θ (a + 0) (a + (b - a)) : ℕ) : ℝ) = _
    rw [add_zero, show a + (b - a) = b by omega]
  calc ∑ i, ((Flags.blockAct x y σ θ (blk i).1 (blk i).2 : ℕ) : ℝ) ^ q
      = ∑ j, ((Flags.blockAct x y σ θ (blk (e j)).1 (blk (e j)).2 : ℕ) : ℝ) ^ q :=
        (Equiv.sum_comp e
          (fun i => ((Flags.blockAct x y σ θ (blk i).1 (blk i).2 : ℕ) : ℝ) ^ q)).symm
    _ = ∑ j, (FlagsCrit.thrTSys x y σ θ a (b - a + 1)).act (I.t₀ j) (I.t₁ j) ^ q :=
        Finset.sum_congr rfl fun j _ => by rw [hact j]
    _ ≤ Cq * (FlagsCrit.thrTSys x y σ θ a (b - a + 1)).act ⟨0, by omega⟩ ⟨b - a, by omega⟩ ^ q :=
        key
    _ = Cq * ((Flags.blockAct x y σ θ a b : ℕ) : ℝ) ^ q := by rw [hpar]

open Classical in
theorem dyadicRange_sdyadicRange {z : ℝ} (hz : z ≠ 0) {D : Bool × ℤ}
    (h : Lemma62.dyadicRange z = D) :
    LowerBound.SDyadicRange D.1 D.2 z := by
  subst h
  have hav : 0 < |z| := abs_pos.2 hz
  change (0 < z ↔ decide (0 < z) = true) ∧ (2 : ℝ) ^ (Int.log 2 |z|) ≤ |z| ∧
    |z| < (2 : ℝ) ^ (Int.log 2 |z| + 1)
  exact ⟨by simp, Int.zpow_log_le_self (by norm_num) hav, Int.lt_zpow_succ_log_self (by norm_num) _⟩

open Classical in
theorem ex_lt {N : ℕ} (S : StepSys N) {A B : Set ℝ} (hAB : ∀ s ∈ A, ∀ s' ∈ B, s < s') {j j' : ℕ}
    (hj : j ∈ S.exSteps A) (hj' : j' ∈ S.exSteps B) : j < j' := by
  rw [StepSys.mem_exSteps] at hj hj'
  by_contra h
  push Not at h
  have h1 := (S.exSlope_le_iff hj'.1 hj.1).2 h
  have h2 := hAB _ hj.2 _ hj'.2
  linarith

open Classical in
theorem Nr_eq {N : ℕ} (F : FlagSetup N) (hN : 0 < N) (K : Set ℝ) (U : Finset (Fin N)) :
    (N : ℝ) * F.r K U = F.Xc K U + N * F.B' K U := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [F.r_eq]
  field_simp

open Classical in
private theorem threshold_system_mass_bound {N : ℕ} (F : FlagSetup N) (I : Set ℝ)
    (U : Finset (Fin N)) (hN : 0 < N) (x0 y0 : ℝ) :
    let S' := refine F.toStepSys x0 y0
    let U' := U ∩ F.active I
    ∀ (hE : (S'.exSteps I).Nonempty) (L : ℕ → ℝ × ℝ),
      S'.Xc I U' = F.Xc I U →
      (FlagsCrit.thrTSys (S'.auxX U' I L) (S'.auxY U' I L) S'.σ S'.θ (S'.lo I hE)
        (S'.hi I hE - S'.lo I hE + 1)).mass univ ≤ (N : ℝ) * F.r I U := by
  intro S' U' hE L hXc
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [FlagsCrit.thrTSys_mass, Finset.card_univ, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe]
  have hU'eq : S'.active I ∩ U' = U' := by
    rw [refine_active]
    exact Finset.inter_eq_right.2 Finset.inter_subset_right
  have h1 : ((U'.card + (S'.crossSteps I U').card : ℕ) : ℝ) = F.Xc I U := by
    rw [← hXc]
    unfold StepSys.Xc
    rw [hU'eq]
    push_cast
    ring
  rw [h1, Nr_eq F hN]
  have := F.B'_nonneg I U
  have : 0 ≤ (N : ℝ) * F.B' I U := mul_nonneg hNr.le this
  linarith

open Classical in
private theorem threshold_exit_coordinate_bound {N : ℕ} {Φ : Type} (F : FlagSetup N)
    (I : Set ℝ) (fl : Φ → ℕ × Fin N) (Fs : Finset Φ) (x0 y0 : ℝ)
    (hz : ∀ f ∈ Fs, F.aS (fl f) - F.flagSlope (fl f) * x0 + y0 ≠ 0)
    (e : Φ → ℕ) (he : ∀ f, e f = F.exit (fl f).1 (fl f).2)
    (hexe : ∀ f, F.IsEx (e f)) (houte : ∀ f, (fl f).2 = F.out (e f)) :
    let S' := refine F.toStepSys x0 y0
    ∀ (hE : (S'.exSteps I).Nonempty) (U' : Finset (Fin N)) (L : ℕ → ℝ × ℝ)
      (hstI : ∀ f, S'.lo I hE ≤ 2 * e f + 1 ∧ 2 * e f + 1 < S'.hi I hE),
      let T := FlagsCrit.thrTSys (S'.auxX U' I L) (S'.auxY U' I L) S'.σ S'.θ (S'.lo I hE)
        (S'.hi I hE - S'.lo I hE + 1)
      let st : Φ → Fin (S'.hi I hE - S'.lo I hE + 1) := fun f =>
        ⟨2 * e f + 1 - S'.lo I hE, by have := hstI f; omega⟩
      ∀ f ∈ Fs,
        |T.a (st f) - T.s (st f) * x0 + y0 - (F.aS (fl f) - F.flagSlope (fl f) * x0 + y0)| ≤
          |F.aS (fl f) - F.flagSlope (fl f) * x0 + y0| / 2 := by
  intro S' hE U' L hstI T st f hf
  have hidx : S'.lo I hE + (2 * e f + 1 - S'.lo I hE) = 2 * e f + 1 := by
    have := hstI f
    omega
  have ha : T.a (st f) = insT F.toStepSys (e f) (δs F.toStepSys x0 y0 (e f)) := by
    change S'.θ (S'.lo I hE + (2 * e f + 1 - S'.lo I hE)) = _
    rw [hidx]
    exact refine_θ_odd F.toStepSys x0 y0 (e f)
  have hs : T.s (st f) = insS F.toStepSys (e f) (δs F.toStepSys x0 y0 (e f)) := by
    change S'.σ (S'.lo I hE + (2 * e f + 1 - S'.lo I hE)) = _
    rw [hidx]
    exact refine_σ_odd F.toStepSys x0 y0 (e f)
  have hzf : F.aS (fl f) - F.flagSlope (fl f) * x0 + y0 = zV F.toStepSys x0 y0 (e f) := by
    have h2 := houte f
    unfold zV aV FlagSetup.aS FlagSetup.flagSlope
    rw [← h2, he f]
  rw [ha, hs, hzf]
  exact (δs_spec F.toStepSys x0 y0 (e f)).2.app (hexe f) (hzf ▸ hz f hf)

open Classical in
theorem lemma6_2_flags {p : ℝ} (hp : 1 < p) (h4 : Lemma62.Hyp_eq2_1 p)
    (h5 : Lemma62.Hyp_lemma2_2 p) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c3 : ℝ, 0 < c3 ∧
    ∀ q : ℝ, p < q → q ≤ p + 1 → ∃ K : ℝ, ∀ u0 : ℝ, 0 ≤ u0 →
    ∀ {N : ℕ} (F : FlagSetup N) (I : Set ℝ) (U : Finset (Fin N)) {n : ℕ} (Jc : Fin n → Set ℝ)
      {Φ : Type} [Fintype Φ] (ν : Φ → ℝ) (fl : Φ → ℕ × Fin N) (cell : Φ → Fin n)
      (Fs : Finset Φ) (x0 y0 : ℝ),
      I.OrdConnected → (∀ J, (Jc J).OrdConnected) → (∀ J, Jc J ⊆ I) →
      (∀ J J', J < J' → ∀ s ∈ Jc J, ∀ s' ∈ Jc J', s < s') →
      (∀ f, fl f ∈ F.flags) → (∀ f, F.flagSlope (fl f) ∈ Jc (cell f)) → (∀ f, (fl f).2 ∈ U) →
      (∀ J, ∃ f, cell f = J) → (∀ f, 0 ≤ ν f) → ∑ f, ν f = 1 →
      (∀ f ∈ Fs, F.aS (fl f) - F.flagSlope (fl f) * x0 + y0 ≠ 0) → α ≤ ∑ f ∈ Fs, ν f →
      (∀ (pos : Bool) (i : ℤ),
        ∑ f ∈ Fs with LowerBound.SDyadicRange pos i (F.aS (fl f) - F.flagSlope (fl f) * x0 + y0),
            ν f ≤
          (2 : ℝ) ^ (-u0)) →
      ∑ J ∈ univ.filter (fun J => (2 : ℝ) ^ (-(c2 * u0)) < ∑ f with cell f = J, ν f),
          (∑ f with cell f = J, ν f) ≤ α / 4 →
      (1 / q) * ∑ J, (∑ f with cell f = J, ν f) * (-Real.logb 2 (∑ f with cell f = J, ν f))
          + c3 * u0 - K ≤
        ∑ J, (∑ f with cell f = J, ν f) * Real.logb 2 (F.r I U / F.r (Jc J) U) := by
  obtain ⟨c2, hc2, hrest⟩ := Chains.lemma6_2 p hp h4 h5
  refine ⟨c2, hc2, fun α hα hα1 => ?_⟩
  obtain ⟨c3, hc3, hrest⟩ := hrest α hα hα1
  refine ⟨c3, hc3, fun q hpq hq1 => ?_⟩
  obtain ⟨C10, hC10, h10⟩ := Flags.lemma5_2_eq5_1 hp.le (prop_eq2_1_of h4) hpq
  obtain ⟨K, hK⟩ := hrest q hpq hq1 C10
  refine ⟨K, fun u0 hu0 => ?_⟩
  intro N F I U n Jc Φ _ ν fl cell Fs x0 y0 hI hJ hJI hord hfl hS hP hcell hν hν1 hz hFs
      hdyadicRange
    h57
  have hex : ∀ f, F.IsEx (F.exit (fl f).1 (fl f).2) ∧
      (fl f).2 = F.out (F.exit (fl f).1 (fl f).2) := by
    intro f
    have h := (F.mem_flags).1 (hfl f)
    exact F.exit_isEx h.1 h.2
  let e : Φ → ℕ := fun f => F.exit (fl f).1 (fl f).2
  have hexe : ∀ f, F.IsEx (e f) := fun f => (hex f).1
  have houte : ∀ f, (fl f).2 = F.out (e f) := fun f => (hex f).2
  have heJ : ∀ f, e f ∈ F.exSteps (Jc (cell f)) := fun f =>
    (F.mem_exSteps).2 ⟨hexe f, hS f⟩
  have hdisj : Pairwise fun J J' : Fin n => Disjoint (Jc J) (Jc J') := by
    intro J J' hne
    rw [Set.disjoint_left]
    intro s hs hs'
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_irrefl s (hord J J' h s hs s hs')
    · exact lt_irrefl s (hord J' J h s hs' s hs)
  obtain ⟨f0, -, -⟩ : ∃ f ∈ (univ : Finset Φ), ν f ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hν1]; norm_num)
  have hN : 0 < N := Fin.pos ((fl f0).2)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNr.ne'
  have hXc1 : ∀ (K : Set ℝ) (f : Φ), e f ∈ F.exSteps K → 1 ≤ F.Xc K U := by
    intro K f hf
    unfold StepSys.Xc
    have h1 : 0 < (F.active K ∩ U).card := Finset.card_pos.2
      ⟨(fl f).2, Finset.mem_inter.2 ⟨(F.mem_active).2 ⟨e f, hf, Or.inl (houte f)⟩, hP f⟩⟩
    have h2 : (1 : ℝ) ≤ (F.active K ∩ U).card := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ (F.crossSteps K U).card := Nat.cast_nonneg _
    linarith
  have hrpos' : ∀ (K : Set ℝ) (f : Φ), e f ∈ F.exSteps K → 0 < (N : ℝ) * F.r K U := by
    intro K f hf
    rw [Nr_eq F hN]
    have h1 := hXc1 K f hf
    have h2 := F.B'_nonneg K U
    have h3 : 0 ≤ (N : ℝ) * F.B' K U := mul_nonneg hNr.le h2
    linarith
  let S' : StepSys N := refine F.toStepSys x0 y0
  have he' : ∀ f, 2 * e f + 1 ∈ S'.exSteps (Jc (cell f)) := fun f =>
    odd_mem_refine_exSteps F.toStepSys x0 y0 (heJ f)
  have heI : ∀ f, 2 * e f + 1 ∈ S'.exSteps I := fun f => S'.exSteps_mono (hJI _) (he' f)
  have hE : (S'.exSteps I).Nonempty := ⟨_, heI f0⟩
  have hJne : ∀ J, (S'.exSteps (Jc J)).Nonempty := fun J => by
    obtain ⟨f, rfl⟩ := hcell J
    exact ⟨_, he' f⟩
  let U' : Finset (Fin N) := U ∩ F.active I
  obtain ⟨L, hL, hL1, hL2⟩ := S'.exists_auxSpec U' hE
  have hlohi : S'.lo I hE < S'.hi I hE := StepSys.lo_lt_hi hE
  let T := FlagsCrit.thrTSys (S'.auxX U' I L) (S'.auxY U' I L) S'.σ S'.θ (S'.lo I hE)
    (S'.hi I hE - S'.lo I hE + 1)
  have hthr := StepSys.aux_isThr hI hE hL
  have hTv : T.Valid := FlagsCrit.thrTSys_valid (StepSys.auxX_injective hL1 hL2) hthr hlohi.le
  have hTr : T.Rat := FlagsCrit.thrTSys_rat _ _ _ _ _ _
  have hTf : T.FixedRank := FlagsCrit.thrTSys_fixedRank hthr hlohi.le
  have hXc : ∀ K, K ⊆ I → S'.Xc K U' = F.Xc K U := fun K hK => by
    rw [refine_Xc, Xc_inter F.toStepSys hK]
  have hloJ : ∀ J, S'.lo I hE ≤ S'.lo (Jc J) (hJne J) := fun J =>
    StepSys.lo_le_lo (hJI J) (hJne J) hE
  have hhiJ : ∀ J, S'.hi (Jc J) (hJne J) ≤ S'.hi I hE := fun J =>
    StepSys.hi_le_hi (hJI J) (hJne J) hE
  have hloJhi : ∀ J, S'.lo (Jc J) (hJne J) < S'.hi (Jc J) (hJne J) := fun J =>
    StepSys.lo_lt_hi (hJne J)
  have hstI : ∀ f, S'.lo I hE ≤ 2 * e f + 1 ∧ 2 * e f + 1 < S'.hi I hE := fun f =>
    ⟨StepSys.lo_le (heI f), StepSys.lt_hi (heI f)⟩
  let sJ0 : Fin n → Fin (S'.hi I hE - S'.lo I hE + 1) := fun J =>
    ⟨S'.lo (Jc J) (hJne J) - S'.lo I hE, by have := hloJhi J; have := hhiJ J; omega⟩
  let sJ1 : Fin n → Fin (S'.hi I hE - S'.lo I hE + 1) := fun J =>
    ⟨S'.hi (Jc J) (hJne J) - S'.lo I hE, by have := hhiJ J; have := hloJ J; omega⟩
  let st : Φ → Fin (S'.hi I hE - S'.lo I hE + 1) := fun f =>
    ⟨2 * e f + 1 - S'.lo I hE, by have := hstI f; omega⟩
  have hlt : ∀ {J J' : Fin n}, J < J' → ∀ {j j' : ℕ}, j ∈ S'.exSteps (Jc J) →
      j' ∈ S'.exSteps (Jc J') → j < j' := fun h _ _ hj hj' => ex_lt S' (hord _ _ h) hj hj'
  have hloeq : ∀ J, S'.lo (Jc J) (hJne J) = (S'.exSteps (Jc J)).min' (hJne J) := fun J => rfl
  have hhieq : ∀ J, S'.hi (Jc J) (hJne J) = (S'.exSteps (Jc J)).max' (hJne J) + 1 :=
    fun J => rfl
  have hst : ∀ f f', cell f < cell f' → st f < st f' := by
    intro f f' h
    have h1 := hlt h (he' f) (he' f')
    have h2 := hstI f
    rw [Fin.lt_def]
    change 2 * e f + 1 - S'.lo I hE < 2 * e f' + 1 - S'.lo I hE
    omega
  have hsJ : ∀ J, sJ0 J ≤ sJ1 J := by
    intro J
    rw [Fin.le_def]
    change S'.lo (Jc J) (hJne J) - S'.lo I hE ≤ S'.hi (Jc J) (hJne J) - S'.lo I hE
    have := hloJhi J
    omega
  have hsJJ : ∀ J J', J < J' → sJ1 J ≤ sJ0 J' := by
    intro J J' h
    have h1 := hlt h (Finset.max'_mem _ (hJne J)) (Finset.min'_mem _ (hJne J'))
    rw [Fin.le_def]
    change S'.hi (Jc J) (hJne J) - S'.lo I hE ≤ S'.lo (Jc J') (hJne J') - S'.lo I hE
    rw [hhieq J, hloeq J']
    omega
  have hcl : ∀ f J, cell f < J → st f ≤ sJ0 J := by
    intro f J h
    have h1 := hlt h (he' f) (Finset.min'_mem _ (hJne J))
    rw [Fin.le_def]
    change 2 * e f + 1 - S'.lo I hE ≤ S'.lo (Jc J) (hJne J) - S'.lo I hE
    rw [hloeq J]
    omega
  have hcr : ∀ f J, J < cell f → sJ1 J ≤ st f := by
    intro f J h
    have h1 := hlt h (Finset.max'_mem _ (hJne J)) (he' f)
    rw [Fin.le_def]
    change S'.hi (Jc J) (hJne J) - S'.lo I hE ≤ 2 * e f + 1 - S'.lo I hE
    rw [hhieq J]
    omega
  have hact : ∀ J, (F.Xc (Jc J) U : ℝ) = T.act (sJ0 J) (sJ1 J) := by
    intro J
    rw [FlagsCrit.thrTSys_act]
    have e0 : S'.lo I hE + ((sJ0 J : Fin _) : ℕ) = S'.lo (Jc J) (hJne J) := by
      change S'.lo I hE + (S'.lo (Jc J) (hJne J) - S'.lo I hE) = _
      have := hloJ J
      omega
    have e1 : S'.lo I hE + ((sJ1 J : Fin _) : ℕ) = S'.hi (Jc J) (hJne J) := by
      change S'.lo I hE + (S'.hi (Jc J) (hJne J) - S'.lo I hE) = _
      have := hloJ J
      have := hloJhi J
      omega
    rw [e0, e1, StepSys.aux_blockAct hI hE hL (hJ J) (hJI J) (hJne J), ← hXc _ (hJI J)]
    unfold StepSys.Xc
    push_cast
    ring
  have hmass : T.mass univ ≤ (N : ℝ) * F.r I U := by
    exact threshold_system_mass_bound F I U hN x0 y0 hE L (hXc I subset_rfl)
  have happ : ∀ f ∈ Fs, |T.a (st f) - T.s (st f) * x0 + y0 -
      (F.aS (fl f) - F.flagSlope (fl f) * x0 + y0)| ≤
      |F.aS (fl f) - F.flagSlope (fl f) * x0 + y0| / 2 := by
    exact threshold_exit_coordinate_bound F I fl Fs x0 y0 hz e
        (fun _ => rfl) hexe houte hE U' L hstI
  have h10' : ∑ J, ((N : ℝ) * F.r (Jc J) U) ^ q ≤ C10 * ((N : ℝ) * F.r I U) ^ q := by
    have h := h10 F U I hI (Fin n) Jc hJ hJI hdisj
    simp only [Real.mul_rpow hNr.le (F.r_nonneg _ _)]
    rw [← Finset.mul_sum]
    calc (N : ℝ) ^ q * ∑ J, F.r (Jc J) U ^ q ≤ (N : ℝ) ^ q * (C10 * F.r I U ^ q) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = C10 * ((N : ℝ) ^ q * F.r I U ^ q) := by ring
  have hbsum : ∑ J, (N : ℝ) * F.B' (Jc J) U ≤ (N : ℝ) * F.r I U := by
    rw [← Finset.mul_sum]
    have h1 := F.sum_B'_le I U Jc hJI hdisj
    have h2 : F.B' I U ≤ F.r I U := by
      rw [F.r_eq]
      have := div_nonneg (F.Xc_nonneg I U) (Nat.cast_nonneg N)
      linarith
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hNr.le
  have hdyadicRange' : ∀ D : Bool × ℤ, ∑ f ∈ Fs.filter
      (fun f => Lemma62.dyadicRange (F.aS (fl f) - F.flagSlope (fl f) * x0 + y0) = D), ν f ≤
      (2 : ℝ) ^ (-u0) := by
    intro D
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ => hν f))
        (hdyadicRange D.1 D.2)
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨hf.1, dyadicRange_sdyadicRange (hz f hf.1) hf.2⟩
  have hrI : 0 < (N : ℝ) * F.r I U :=
    hrpos' I f0 (F.exSteps_mono (hJI _) (heJ f0))
  have hrpos : ∀ J, 0 < ∑ f with cell f = J, ν f → 0 < (N : ℝ) * F.r (Jc J) U := by
    intro J _
    obtain ⟨f, rfl⟩ := hcell J
    exact hrpos' _ f (heJ f)
  have key := hK u0 hu0 n (fun J => ∑ f with cell f = J, ν f) (fun J => (N : ℝ) * F.r (Jc J) U)
    (fun J => (F.Xc (Jc J) U : ℝ)) (fun J => (N : ℝ) * F.B' (Jc J) U) ((N : ℝ) * F.r I U) Φ ν cell
    (fun f => F.aS (fl f) - F.flagSlope (fl f) * x0 + y0) Fs (S'.AuxPt U' I)
    (S'.hi I hE - S'.lo I hE + 1) T st sJ0 sJ1 x0 y0
    (fun J => Finset.sum_nonneg fun f _ => hν f)
    (by rw [Finset.sum_fiberwise univ cell ν]; exact hν1)
    (fun J => rfl) hν hrI hrpos
    (fun J => mul_nonneg hNr.le (F.B'_nonneg _ _))
    (fun J => by
      show (F.Xc (Jc J) U : ℝ) ≤ (N : ℝ) * F.r (Jc J) U
      rw [Nr_eq F hN]
      have := mul_nonneg hNr.le (F.B'_nonneg (Jc J) U)
      linarith)
    (fun J => by
      show (N : ℝ) * F.r (Jc J) U ≤ (F.Xc (Jc J) U : ℝ) + (N : ℝ) * F.B' (Jc J) U
      rw [Nr_eq F hN])
    hbsum h10' hFs hz hdyadicRange' h57 hTv hTr hTf hmass hst hsJ hsJJ hact hcl hcr happ
  refine le_of_le_of_eq key (Finset.sum_congr rfl fun J _ => ?_)
  show (∑ f with cell f = J, ν f) * Real.logb 2 ((N : ℝ) * F.r I U / ((N : ℝ) * F.r (Jc J) U)) = _
  rw [mul_div_mul_left _ _ hNne]

end Lemma62Flags
end Halving
