/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fin.Tuple.Sort
public import LeanPool.PlanarHalvingLines.Core.Lemma2_2
public import LeanPool.PlanarHalvingLines.Core.Lemma4_1
public import LeanPool.PlanarHalvingLines.Flags.Intervals

/-! # Critical thresholds in a weighted sweep -/

@[expose] public section

namespace Halving

open Filter

namespace FlagsCrit

open Finset

variable {κ : Type*}

/--
The threshold tsys given by `x y := y μ := fun _ => 1 s := fun k => σ (a + (k : ℕ)) a := fun
k => θ (a + (k : ℕ))`.
-/
noncomputable def thrTSys (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a n : ℕ) : TSys κ n where
  x := x
  y := y
  μ := fun _ => 1
  s := fun k => σ (a + (k : ℕ))
  a := fun k => θ (a + (k : ℕ))
theorem thrTSys_Mk [Fintype κ] (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a n : ℕ) (k : Fin n) (i : κ) :
    (thrTSys x y σ θ a n).Mk k i ↔ i ∈ Flags.thrSet x y σ θ (a + (k : ℕ)) := by
  rw [Flags.mem_thrSet]
  rfl

theorem thrTSys_mass [Finite κ] (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a n : ℕ) (U : Finset κ) :
    (thrTSys x y σ θ a n).mass U = U.card := by
  let := Fintype.ofFinite κ
  simp [TSys.mass, thrTSys]

theorem thrTSys_markedSet [Fintype κ] (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a n : ℕ) (k : Fin n) :
    (thrTSys x y σ θ a n).markedSet k = Flags.thrSet x y σ θ (a + (k : ℕ)) := by
  classical
  ext i
  unfold TSys.markedSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact thrTSys_Mk x y σ θ a n k i

theorem thrTSys_act [Fintype κ] (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a n : ℕ) (k₀ k₁ : Fin n) :
    (thrTSys x y σ θ a n).act k₀ k₁ =
      ((Flags.blockAct x y σ θ (a + (k₀ : ℕ)) (a + (k₁ : ℕ)) : ℕ) : ℝ) := by
  classical
  rw [TSys.act, thrTSys_mass, Flags.blockAct, Nat.cast_inj]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  unfold TSys.ActiveOn
  have hk1 := k₁.isLt
  constructor
  · rintro ⟨t, t', h1, h2, h3, h4, h5, h6⟩
    rw [Fin.le_def] at h1 h2 h3 h4
    refine ⟨a + (t : ℕ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, a + (t' : ℕ),
      Finset.mem_Icc.2 ⟨by omega, by omega⟩, (thrTSys_Mk x y σ θ a n t i).1 h5,
      fun h => h6 ((thrTSys_Mk x y σ θ a n t' i).2 h)⟩
  · rintro ⟨j, hj, j', hj', h5, h6⟩
    rw [Finset.mem_Icc] at hj hj'
    refine ⟨⟨j - a, by omega⟩, ⟨j' - a, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (k₀ : ℕ) ≤ j - a
      omega
    · change j - a ≤ (k₁ : ℕ)
      omega
    · change (k₀ : ℕ) ≤ j' - a
      omega
    · change j' - a ≤ (k₁ : ℕ)
      omega
    · rw [thrTSys_Mk]
      change i ∈ Flags.thrSet x y σ θ (a + (j - a))
      rwa [show a + (j - a) = j by omega]
    · rw [thrTSys_Mk]
      change i ∉ Flags.thrSet x y σ θ (a + (j' - a))
      rwa [show a + (j' - a) = j' by omega]

theorem sigma_lt_of_thr [Fintype κ] {x y : κ → ℝ} {σ θ : ℕ → ℝ} {a b : ℕ}
    (h : Flags.IsThr x y σ θ a b) : ∀ d j, a ≤ j → j + d + 1 ≤ b → σ j < σ (j + d + 1) := by
  intro d
  induction d with
  | zero =>
    intro j hj hjb
    exact h.mono j hj (by omega)
  | succ d ih =>
    intro j hj hjb
    have h1 := ih j hj (by omega)
    have h2 := h.mono (j + d + 1) (by omega) (by omega)
    have e : j + (d + 1) + 1 = j + d + 1 + 1 := by omega
    rw [e]
    exact lt_trans h1 h2

theorem thrTSys_valid [Fintype κ] {x y : κ → ℝ} {σ θ : ℕ → ℝ} {a b : ℕ}
    (hx : Function.Injective x) (h : Flags.IsThr x y σ θ a b) (hab : a ≤ b) :
    (thrTSys x y σ θ a (b - a + 1)).Valid where
  hx := hx
  hs := by
    intro k k' hkk'
    have hk' := k'.isLt
    have hlt : (k : ℕ) < k' := hkk'
    have := sigma_lt_of_thr h ((k' : ℕ) - k - 1) (a + k) (by omega) (by omega)
    have e : a + (k : ℕ) + ((k' : ℕ) - k - 1) + 1 = a + k' := by omega
    rw [e] at this
    exact this
  hμ := fun _ => by
    change (0 : ℝ) ≤ 1
    norm_num

theorem thrTSys_rat (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a n : ℕ) : (thrTSys x y σ θ a n).Rat :=
  fun _ => ⟨1, by simp [thrTSys]⟩

theorem thrTSys_fixedRank [Fintype κ] {x y : κ → ℝ} {σ θ : ℕ → ℝ} {a b : ℕ}
    (h : Flags.IsThr x y σ θ a b) (hab : a ≤ b) :
    (thrTSys x y σ θ a (b - a + 1)).FixedRank := by
  intro t t'
  have ht := t.isLt
  have ht' := t'.isLt
  rw [thrTSys_mass, thrTSys_mass, thrTSys_markedSet, thrTSys_markedSet,
    h.rank (a + (t : ℕ)) (by omega) (by omega), h.rank (a + (t' : ℕ)) (by omega) (by omega)]

end FlagsCrit

open FlagsCrit in
theorem prop_eq2_1_dExp : Flags.Prop_eq2_1 (1 / dExp) := by
  intro q hq
  obtain ⟨Cq, hCq, hsum⟩ := sum_act_rpow_le hq
  refine ⟨Cq, hCq.le, ?_⟩
  intro κ _ x y σ θ a b hx hthr l blk hblk hdisj
  classical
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
  have key := hsum (thrTSys x y σ θ a (b - a + 1)) (thrTSys_valid hx hthr hab)
    (thrTSys_rat x y σ θ a (b - a + 1)) (thrTSys_fixedRank hthr hab) I hin
  have hact : ∀ j, (thrTSys x y σ θ a (b - a + 1)).act (I.t₀ j) (I.t₁ j) =
      ((Flags.blockAct x y σ θ (blk (e j)).1 (blk (e j)).2 : ℕ) : ℝ) := by
    intro j
    rw [thrTSys_act]
    have := hblk (e j)
    have e0 : a + ((I.t₀ j : Fin (b - a + 1)) : ℕ) = (blk (e j)).1 := by
      change a + ((blk (e j)).1 - a) = _
      omega
    have e1 : a + ((I.t₁ j : Fin (b - a + 1)) : ℕ) = (blk (e j)).2 := by
      change a + ((blk (e j)).2 - a) = _
      omega
    rw [e0, e1]
  have hpar : (thrTSys x y σ θ a (b - a + 1)).act ⟨0, by omega⟩ ⟨b - a, by omega⟩ =
      ((Flags.blockAct x y σ θ a b : ℕ) : ℝ) := by
    rw [thrTSys_act]
    change ((Flags.blockAct x y σ θ (a + 0) (a + (b - a)) : ℕ) : ℝ) = _
    rw [add_zero, show a + (b - a) = b by omega]
  calc ∑ i, ((Flags.blockAct x y σ θ (blk i).1 (blk i).2 : ℕ) : ℝ) ^ q
      = ∑ j, ((Flags.blockAct x y σ θ (blk (e j)).1 (blk (e j)).2 : ℕ) : ℝ) ^ q :=
        (Equiv.sum_comp e
          (fun i => ((Flags.blockAct x y σ θ (blk i).1 (blk i).2 : ℕ) : ℝ) ^ q)).symm
    _ = ∑ j, (thrTSys x y σ θ a (b - a + 1)).act (I.t₀ j) (I.t₁ j) ^ q :=
        Finset.sum_congr rfl fun j _ => by rw [hact j]
    _ ≤ Cq * (thrTSys x y σ θ a (b - a + 1)).act ⟨0, by omega⟩ ⟨b - a, by omega⟩ ^ q := key
    _ = Cq * ((Flags.blockAct x y σ θ a b : ℕ) : ℝ) ^ q := by rw [hpar]

theorem hlow_dExp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ β, Flags.DVal m β ∧ (m : ℝ) ^ (-(dExp + ε)) ≤ β := by
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (-ε)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with m hm hsmall
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlow := Dfun_lower hm
  have hd1 := dExp_le_one
  have h2 : ((2 * m : ℕ) : ℝ) ^ (-dExp) = (2 : ℝ) ^ (-dExp) * (m : ℝ) ^ (-dExp) := by
    push_cast
    exact Real.mul_rpow (by norm_num) hm0.le
  have h2d : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-dExp) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (-1 : ℝ) ≤ -dExp by linarith)
    rw [Real.rpow_neg_one] at h
    norm_num at h ⊢
    linarith
  have hmd : 0 < (m : ℝ) ^ (-dExp) := Real.rpow_pos_of_pos hm0 _
  have e : (m : ℝ) ^ (-(dExp + ε)) = (m : ℝ) ^ (-dExp) * (m : ℝ) ^ (-ε) := by
    rw [← Real.rpow_add hm0]
    congr 1
    ring
  have hlt : (m : ℝ) ^ (-(dExp + ε)) < Dfun m := by
    calc (m : ℝ) ^ (-(dExp + ε)) = (m : ℝ) ^ (-dExp) * (m : ℝ) ^ (-ε) := e
      _ < (m : ℝ) ^ (-dExp) * (1 / 16) := mul_lt_mul_of_pos_left hsmall hmd
      _ ≤ ((2 * m : ℕ) : ℝ) ^ (-dExp) / 8 := by
        rw [h2]
        nlinarith [mul_le_mul_of_nonneg_right h2d hmd.le]
      _ ≤ Dfun m := hlow
  have hne : (DValues m).Nonempty := by
    rcases (DValues m).eq_empty_or_nonempty with h | h
    · exfalso
      have h0 : Dfun m = 0 := by
        change sSup (DValues m) = 0
        rw [h, Real.sSup_empty]
      have hpos : 0 < (m : ℝ) ^ (-(dExp + ε)) := Real.rpow_pos_of_pos hm0 _
      linarith
    · exact h
  obtain ⟨β, hβ, hlt'⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨β, hβ, hlt'.le⟩

theorem hup_dExp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ β, Flags.DVal m β → β ≤ (m : ℝ) ^ (-(dExp - ε)) := by
  obtain ⟨C, hC, hA⟩ := A_le_rpow_of_lt_dExp (half_pos hε)
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (-(ε / 2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (gt_mem_nhds (inv_pos.2 hC))] with m hm hsmall β hβ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : β ≤ Dfun m := le_csSup (DFunAux.DValues_bddAbove hm) hβ
  have h2 := Dfun_le_A hm
  have h3 := hA m hm
  have e : (m : ℝ) ^ (-(dExp - ε / 2)) = (m : ℝ) ^ (-(dExp - ε)) * (m : ℝ) ^ (-(ε / 2)) := by
    rw [← Real.rpow_add hm0]
    congr 1
    ring
  have hp : 0 < (m : ℝ) ^ (-(dExp - ε)) := Real.rpow_pos_of_pos hm0 _
  have hCs : C * (m : ℝ) ^ (-(ε / 2)) ≤ 1 := by
    have h := mul_lt_mul_of_pos_left hsmall hC
    rw [mul_inv_cancel₀ hC.ne'] at h
    exact h.le
  calc β ≤ C * (m : ℝ) ^ (-(dExp - ε / 2)) := h1.trans (h2.trans h3)
    _ = (C * (m : ℝ) ^ (-(ε / 2))) * (m : ℝ) ^ (-(dExp - ε)) := by rw [e]; ring
    _ ≤ 1 * (m : ℝ) ^ (-(dExp - ε)) := mul_le_mul_of_nonneg_right hCs hp.le
    _ = (m : ℝ) ^ (-(dExp - ε)) := one_mul _

end Halving
