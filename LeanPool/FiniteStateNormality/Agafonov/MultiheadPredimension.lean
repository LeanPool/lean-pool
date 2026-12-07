/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.MultiheadGales
public import LeanPool.FiniteStateNormality.Agafonov.FiniteStateDimension
public import LeanPool.FiniteStateNormality.Agafonov.RationalWeightedGambler
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Multi-Head Finite-State Predimensions (Huang et al., arXiv:2509.22912v2).
-/

@[expose] public section

namespace Agafonov
namespace Multihead
open Filter
open scoped BigOperators
/-- Definition 4.3: parameters of h-head gales successful on every
member of X, using one rational-wager finite-state machine. -/
def successParameters {b : ℕ} (h : ℕ) (X : Set (ℕ → Fin b)) : Set ℝ :=
  {s | 0 < h ∧ 0 ≤ s ∧
    ∃ t q : ℕ, 0 < t ∧ 0 < q ∧
      ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h - 1),
        ∃ c0 : ℝ, 0 ≤ c0 ∧ ∀ x ∈ X, Success (G.gale c0 s) x}
/-- Definition 4.3: strong-success parameters, with the same
common-gambler quantifier and explicit initial capital. -/
def strongSuccessParameters {b : ℕ} (h : ℕ) (X : Set (ℕ → Fin b)) : Set ℝ :=
  {s | 0 < h ∧ 0 ≤ s ∧
    ∃ t q : ℕ, 0 < t ∧ 0 < q ∧
      ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h - 1),
        ∃ c0 : ℝ, 0 ≤ c0 ∧ ∀ x ∈ X, StrongSuccess (G.gale c0 s) x}
/-- Uniform wager with constant capital for any number of trailing heads. -/
def uniformGambler {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    MultiheadGambler (Fin b) (Fin 1) (Fin 1) k where
  alphabet_card := by simpa only [Fintype.card_fin] using hb
  nextPosition := id
  nextBet q _ _ := q
  move _ _ := false
  bet _ _ := (b : ℚ)⁻¹
  bet_nonneg := by
    intro _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  bet_sum := by
    intro _
    change (∑ _ : Fin b, (b : ℚ)⁻¹) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))
  startPosition := 0
  startBet := 0
  initialCapital := 1
  initialCapital_nonneg := zero_le_one
private theorem uniform_factor {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (q : Fin 1) (a : Fin b) :
    (uniformGambler hb k).factor q a = 1 := by
  unfold MultiheadGambler.factor
  change (Fintype.card (Fin b) : ℝ) * (((b : ℚ)⁻¹ : ℚ) : ℝ) = 1
  rw [Fintype.card_fin, Rat.cast_inv, Rat.cast_natCast]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))
private theorem uniform_finiteCapital {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (w : List (Fin b)) :
    (uniformGambler hb k).finiteCapital 1 w = 1 := by
  have hnorm : ∀ w : List (Fin b),
      (uniformGambler hb k).finiteNormalizedCapital w = 1 := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
        rw [MultiheadGambler.finiteNormalizedCapital_snoc, ih,
          uniform_factor hb k]
        norm_num
  change 1 * (uniformGambler hb k).finiteNormalizedCapital w = 1
  rw [hnorm w]
  ring
private theorem uniform_gale {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (s : ℝ) (w : List (Fin b)) :
    (uniformGambler hb k).gale 1 s w =
      (b : ℝ) ^ ((s - 1) * (w.length : ℝ)) := by
  unfold MultiheadGambler.gale
  rw [uniform_finiteCapital hb k w]
  simp
theorem uniform_strongSuccess {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (s : ℝ) (hs : 1 < s) (x : ℕ → Fin b) :
    StrongSuccess ((uniformGambler hb k).gale 1 s) x := by
  have hbReal : (1 : ℝ) < (b : ℝ) := by
    have hbOne : 1 < b := by omega
    exact_mod_cast hbOne
  have hbase : (0 : ℝ) ≤ (b : ℝ) := by positivity
  have hr : 1 < (b : ℝ) ^ (s - 1) :=
    Real.one_lt_rpow hbReal (sub_pos.mpr hs)
  have hlim :
      Tendsto (fun n : ℕ => ((b : ℝ) ^ (s - 1)) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  have heq :
      (fun n : ℕ => (uniformGambler hb k).gale 1 s (prefixList x n)) =
        (fun n : ℕ => ((b : ℝ) ^ (s - 1)) ^ n) := by
    funext n
    rw [uniform_gale, prefix_length]
    exact Real.rpow_mul_natCast hbase (s - 1) n
  change Tendsto (fun n => (uniformGambler hb k).gale 1 s
    (prefixList x n)) atTop atTop
  rw [heq]
  exact hlim
theorem zeroCapital_not_success {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (s : ℝ) (x : ℕ → Fin b) :
    ¬ Success (G.gale 0 s) x := by
  intro hs
  obtain ⟨n, hn⟩ := hs 1
  rw [G.gale_zero] at hn
  norm_num at hn
theorem strongParameters_above_one {b : ℕ} (hb : 2 ≤ b)
    {h : ℕ} (hh : 0 < h) (X : Set (ℕ → Fin b))
    {s : ℝ} (hs : 1 < s) :
    s ∈ strongSuccessParameters h X := by
  refine ⟨hh, le_trans zero_lt_one.le hs.le, 1, 1, by decide,
    by decide, uniformGambler hb (h - 1), 1, zero_le_one, ?_⟩
  intro x _hx
  exact uniform_strongSuccess hb (h - 1) s hs x
theorem parameters_above_one {b : ℕ} (hb : 2 ≤ b)
    {h : ℕ} (hh : 0 < h) (X : Set (ℕ → Fin b))
    {s : ℝ} (hs : 1 < s) :
    s ∈ successParameters h X := by
  obtain ⟨hpos, hspos, t, q, ht, hq, G, c0, hc0, hSucc⟩ :=
    strongParameters_above_one hb hh X hs
  exact ⟨hpos, hspos, t, q, ht, hq, G, c0, hc0,
    fun x hx => strongSuccess_implies_success _ _ (hSucc x hx)⟩
theorem parameters_nonempty {b : ℕ} (hb : 2 ≤ b)
    {h : ℕ} (hh : 0 < h) (X : Set (ℕ → Fin b)) :
    (successParameters h X).Nonempty :=
  ⟨2, parameters_above_one hb hh X (by norm_num)⟩
theorem strongParameters_nonempty {b : ℕ} (hb : 2 ≤ b)
    {h : ℕ} (hh : 0 < h) (X : Set (ℕ → Fin b)) :
    (strongSuccessParameters h X).Nonempty :=
  ⟨2, strongParameters_above_one hb hh X (by norm_num)⟩
theorem parameters_bddBelow {b h : ℕ} (X : Set (ℕ → Fin b)) :
    BddBelow (successParameters h X) :=
  ⟨0, fun _ hs => hs.2.1⟩
theorem strongParameters_bddBelow {b h : ℕ} (X : Set (ℕ → Fin b)) :
    BddBelow (strongSuccessParameters h X) :=
  ⟨0, fun _ hs => hs.2.1⟩
theorem strongParameters_subset {b h : ℕ} (X : Set (ℕ → Fin b)) :
    strongSuccessParameters h X ⊆ successParameters h X := by
  rintro s ⟨hh, hs, t, q, ht, hq, G, c0, hc0, hStrong⟩
  exact ⟨hh, hs, t, q, ht, hq, G, c0, hc0,
    fun x hx => strongSuccess_implies_success _ _ (hStrong x hx)⟩
theorem parameters_antitone {b h : ℕ} {X Y : Set (ℕ → Fin b)}
    (hXY : X ⊆ Y) :
    successParameters h Y ⊆ successParameters h X := by
  rintro s ⟨hh, hs, t, q, ht, hq, G, c0, hc0, hSucc⟩
  exact ⟨hh, hs, t, q, ht, hq, G, c0, hc0,
    fun x hx => hSucc x (hXY hx)⟩
theorem strongParameters_antitone {b h : ℕ} {X Y : Set (ℕ → Fin b)}
    (hXY : X ⊆ Y) :
    strongSuccessParameters h Y ⊆ strongSuccessParameters h X := by
  rintro s ⟨hh, hs, t, q, ht, hq, G, c0, hc0, hSucc⟩
  exact ⟨hh, hs, t, q, ht, hq, G, c0, hc0,
    fun x hx => hSucc x (hXY hx)⟩
theorem parameters_upward {b h : ℕ} (X : Set (ℕ → Fin b))
    {s t : ℝ} (hst : s ≤ t) :
    s ∈ successParameters h X → t ∈ successParameters h X := by
  rintro ⟨hh, hs, a, q, ha, hq, G, c0, hc0, hSucc⟩
  exact ⟨hh, le_trans hs hst, a, q, ha, hq, G, c0, hc0,
    fun x hx => success_gale_mono G c0 hc0 hst x (hSucc x hx)⟩
theorem strongParameters_upward {b h : ℕ} (X : Set (ℕ → Fin b))
    {s t : ℝ} (hst : s ≤ t) :
    s ∈ strongSuccessParameters h X → t ∈ strongSuccessParameters h X := by
  rintro ⟨hh, hs, a, q, ha, hq, G, c0, hc0, hSucc⟩
  exact ⟨hh, le_trans hs hst, a, q, ha, hq, G, c0, hc0,
    fun x hx => strongSuccess_gale_mono G c0 hc0 hst x (hSucc x hx)⟩
/-- Ordinary finite-state dimension of a class at a fixed head count. -/
noncomputable def dimH {b : ℕ} (h : ℕ) (X : Set (ℕ → Fin b)) : ℝ :=
  sInf (successParameters h X)
/-- Strong finite-state dimension of a class at a fixed head count. -/
noncomputable def DimH {b : ℕ} (h : ℕ) (X : Set (ℕ → Fin b)) : ℝ :=
  sInf (strongSuccessParameters h X)
theorem dimH_nonneg {b h : ℕ} (X : Set (ℕ → Fin b)) :
    0 ≤ dimH h X :=
  Real.sInf_nonneg (fun _ hs => hs.2.1)
theorem DimH_nonneg {b h : ℕ} (X : Set (ℕ → Fin b)) :
    0 ≤ DimH h X :=
  Real.sInf_nonneg (fun _ hs => hs.2.1)
theorem dimH_le_of_mem {b h : ℕ} {X : Set (ℕ → Fin b)}
    {s : ℝ} (hs : s ∈ successParameters h X) :
    dimH h X ≤ s :=
  csInf_le (parameters_bddBelow X) hs
theorem DimH_le_of_mem {b h : ℕ} {X : Set (ℕ → Fin b)}
    {s : ℝ} (hs : s ∈ strongSuccessParameters h X) :
    DimH h X ≤ s :=
  csInf_le (strongParameters_bddBelow X) hs
theorem dimH_le_one {b : ℕ} (hb : 2 ≤ b)
    {h : ℕ} (hh : 0 < h) (X : Set (ℕ → Fin b)) :
    dimH h X ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hs : 1 < (1 : ℝ) + ε := by linarith
  exact dimH_le_of_mem (parameters_above_one hb hh X hs)
theorem DimH_le_one {b : ℕ} (hb : 2 ≤ b)
    {h : ℕ} (hh : 0 < h) (X : Set (ℕ → Fin b)) :
    DimH h X ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hs : 1 < (1 : ℝ) + ε := by linarith
  exact DimH_le_of_mem (strongParameters_above_one hb hh X hs)
theorem dimH_mono {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h)
    {X Y : Set (ℕ → Fin b)} (hXY : X ⊆ Y) :
    dimH h X ≤ dimH h Y :=
  csInf_le_csInf (parameters_bddBelow X)
    (parameters_nonempty hb hh Y) (parameters_antitone hXY)
theorem DimH_mono {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h)
    {X Y : Set (ℕ → Fin b)} (hXY : X ⊆ Y) :
    DimH h X ≤ DimH h Y :=
  csInf_le_csInf (strongParameters_bddBelow X)
    (strongParameters_nonempty hb hh Y) (strongParameters_antitone hXY)
theorem dimH_le_DimH {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h)
    (X : Set (ℕ → Fin b)) : dimH h X ≤ DimH h X :=
  csInf_le_csInf (parameters_bddBelow X)
    (strongParameters_nonempty hb hh X) (strongParameters_subset X)
/-- Ordinary dimensions of a class attained at positive head counts. -/
def dimHeadRange {b : ℕ} (X : Set (ℕ → Fin b)) : Set ℝ :=
  {d | ∃ h : ℕ, 0 < h ∧ d = dimH h X}
/-- Strong dimensions of a class attained at positive head counts. -/
def strongDimHeadRange {b : ℕ} (X : Set (ℕ → Fin b)) : Set ℝ :=
  {d | ∃ h : ℕ, 0 < h ∧ d = DimH h X}
theorem dimHeadRange_nonempty {b : ℕ} (X : Set (ℕ → Fin b)) :
    (dimHeadRange X).Nonempty :=
  ⟨dimH 1 X, ⟨1, by omega, rfl⟩⟩
theorem strongDimHeadRange_nonempty {b : ℕ} (X : Set (ℕ → Fin b)) :
    (strongDimHeadRange X).Nonempty :=
  ⟨DimH 1 X, ⟨1, by omega, rfl⟩⟩
private theorem dimHeadRange_bddBelow {b : ℕ} (X : Set (ℕ → Fin b)) :
    BddBelow (dimHeadRange X) := by
  refine ⟨0, ?_⟩
  rintro d ⟨h, _hh, rfl⟩
  exact dimH_nonneg X
private theorem strongDimHeadRange_bddBelow {b : ℕ} (X : Set (ℕ → Fin b)) :
    BddBelow (strongDimHeadRange X) := by
  refine ⟨0, ?_⟩
  rintro d ⟨h, _hh, rfl⟩
  exact DimH_nonneg X
/-- Ordinary multihead dimension as the infimum over positive head counts. -/
noncomputable def dimMH {b : ℕ} (X : Set (ℕ → Fin b)) : ℝ :=
  sInf (dimHeadRange X)
/-- Strong multihead dimension as the infimum over positive head counts. -/
noncomputable def DimMH {b : ℕ} (X : Set (ℕ → Fin b)) : ℝ :=
  sInf (strongDimHeadRange X)
theorem dimMH_nonneg {b : ℕ} (X : Set (ℕ → Fin b)) :
    0 ≤ dimMH X := by
  apply Real.sInf_nonneg
  rintro d ⟨h, _hh, rfl⟩
  exact dimH_nonneg X
theorem DimMH_nonneg {b : ℕ} (X : Set (ℕ → Fin b)) :
    0 ≤ DimMH X := by
  apply Real.sInf_nonneg
  rintro d ⟨h, _hh, rfl⟩
  exact DimH_nonneg X
theorem dimMH_le_dimH {b h : ℕ} (X : Set (ℕ → Fin b))
    (hh : 0 < h) : dimMH X ≤ dimH h X :=
  csInf_le (dimHeadRange_bddBelow X) ⟨h, hh, rfl⟩
theorem DimMH_le_DimH {b h : ℕ} (X : Set (ℕ → Fin b))
    (hh : 0 < h) : DimMH X ≤ DimH h X :=
  csInf_le (strongDimHeadRange_bddBelow X) ⟨h, hh, rfl⟩
theorem dimMH_mono {b : ℕ} (hb : 2 ≤ b)
    {X Y : Set (ℕ → Fin b)} (hXY : X ⊆ Y) :
    dimMH X ≤ dimMH Y := by
  apply le_csInf (dimHeadRange_nonempty Y)
  rintro d ⟨h, hh, rfl⟩
  exact (dimMH_le_dimH X hh).trans (dimH_mono hb hh hXY)
theorem DimMH_mono {b : ℕ} (hb : 2 ≤ b)
    {X Y : Set (ℕ → Fin b)} (hXY : X ⊆ Y) :
    DimMH X ≤ DimMH Y := by
  apply le_csInf (strongDimHeadRange_nonempty Y)
  rintro d ⟨h, hh, rfl⟩
  exact (DimMH_le_DimH X hh).trans (DimH_mono hb hh hXY)
theorem dimMH_le_DimMH {b : ℕ} (hb : 2 ≤ b)
    (X : Set (ℕ → Fin b)) : dimMH X ≤ DimMH X := by
  apply le_csInf (strongDimHeadRange_nonempty X)
  rintro d ⟨h, hh, rfl⟩
  exact (dimMH_le_dimH X hh).trans (dimH_le_DimH hb hh X)
/-- Ordinary fixed-head dimension of a singleton stream. -/
noncomputable def dimHSeq {b : ℕ} (h : ℕ) (x : ℕ → Fin b) : ℝ :=
  dimH h {x}
/-- Strong fixed-head dimension of a singleton stream. -/
noncomputable def DimHSeq {b : ℕ} (h : ℕ) (x : ℕ → Fin b) : ℝ :=
  DimH h {x}
/-- Ordinary multihead dimension of one stream. -/
noncomputable def dimMHSeq {b : ℕ} (x : ℕ → Fin b) : ℝ :=
  dimMH {x}
/-- Strong multihead dimension of one stream. -/
noncomputable def DimMHSeq {b : ℕ} (x : ℕ → Fin b) : ℝ :=
  DimMH {x}
@[simp] theorem dimHSeq_eq {b h : ℕ} (x : ℕ → Fin b) :
    dimHSeq h x = dimH h {x} := rfl
@[simp] theorem DimHSeq_eq {b h : ℕ} (x : ℕ → Fin b) :
    DimHSeq h x = DimH h {x} := rfl
@[simp] theorem dimMHSeq_eq {b : ℕ} (x : ℕ → Fin b) :
    dimMHSeq x = dimMH {x} := rfl
@[simp] theorem DimMHSeq_eq {b : ℕ} (x : ℕ → Fin b) :
    DimMHSeq x = DimMH {x} := rfl
private theorem addHead_wordObservation {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (w : List (Fin b)) (a : Fin b) (i : Fin k) :
    G.addHead.wordObservation w a i.succ = G.wordObservation w a i := by
  simp only [MultiheadGambler.wordObservation, G.addHead_position]
private theorem addHead_finiteBetState {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (w : List (Fin b)) :
    G.addHead.finiteBetState w = G.finiteBetState w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [G.addHead.finiteBetState_snoc, G.finiteBetState_snoc, ih]
      change G.nextBet (G.finiteBetState w)
          (fun i => G.addHead.wordObservation w a i.succ) a =
        G.nextBet (G.finiteBetState w)
          (fun i => G.wordObservation w a i) a
      have hv :
          (fun i : Fin k => G.addHead.wordObservation w a i.succ) =
          (fun i : Fin k => G.wordObservation w a i) := by
        funext i
        exact addHead_wordObservation G w a i
      rw [hv]
private theorem addHead_finiteNormalizedCapital {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (w : List (Fin b)) :
    G.addHead.finiteNormalizedCapital w = G.finiteNormalizedCapital w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [G.addHead.finiteNormalizedCapital_snoc,
        G.finiteNormalizedCapital_snoc, ih, addHead_finiteBetState]
      rfl
theorem addHead_gale {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (c0 s : ℝ) (w : List (Fin b)) :
    G.addHead.gale c0 s w = G.gale c0 s w := by
  unfold MultiheadGambler.gale MultiheadGambler.finiteCapital
  rw [addHead_finiteNormalizedCapital]
private theorem success_of_gale_eq {α : Type*} {d d' : List α → ℝ}
    (h : ∀ w, d w = d' w) {x : ℕ → α} (hs : Success d' x) : Success d x := by
  have e : d = d' := funext h
  rw [e]
  exact hs
private theorem strongSuccess_of_gale_eq {α : Type*} {d d' : List α → ℝ}
    (h : ∀ w, d w = d' w) {x : ℕ → α} (hs : StrongSuccess d' x) :
    StrongSuccess d x := by
  have e : d = d' := funext h
  rw [e]
  exact hs
private theorem parameters_moreHeads {b h : ℕ} (hh : 0 < h)
    (X : Set (ℕ → Fin b)) :
    successParameters h X ⊆ successParameters (h + 1) X := by
  cases h with
  | zero => omega
  | succ h =>
      rintro s ⟨_hh, hs, t, q, ht, hq, G, c0, hc0, hSucc⟩
      refine ⟨by omega, hs, t, q, ht, hq, G.addHead, c0, hc0, ?_⟩
      intro x hx
      exact success_of_gale_eq (addHead_gale G c0 s) (hSucc x hx)
private theorem strongParameters_moreHeads {b h : ℕ} (hh : 0 < h)
    (X : Set (ℕ → Fin b)) :
    strongSuccessParameters h X ⊆ strongSuccessParameters (h + 1) X := by
  cases h with
  | zero => omega
  | succ h =>
      rintro s ⟨_hh, hs, t, q, ht, hq, G, c0, hc0, hSucc⟩
      refine ⟨by omega, hs, t, q, ht, hq, G.addHead, c0, hc0, ?_⟩
      intro x hx
      exact strongSuccess_of_gale_eq (addHead_gale G c0 s) (hSucc x hx)
theorem dimH_succ_le {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h)
    (X : Set (ℕ → Fin b)) : dimH (h + 1) X ≤ dimH h X :=
  csInf_le_csInf (parameters_bddBelow X)
    (parameters_nonempty hb hh X) (parameters_moreHeads hh X)
theorem DimH_succ_le {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h)
    (X : Set (ℕ → Fin b)) : DimH (h + 1) X ≤ DimH h X :=
  csInf_le_csInf (strongParameters_bddBelow X)
    (strongParameters_nonempty hb hh X) (strongParameters_moreHeads hh X)
private theorem uniform_wordMass_gale {b : ℕ} (hb : 0 < b)
    (s : ℝ) (w : List (Fin b)) :
    ((LetterDistribution.uniform b hb).wordMass w) ^ (1 - s) =
      (b : ℝ) ^ ((s - 1) * (w.length : ℝ)) := by
  rw [LetterDistribution.uniform_wordMass]
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  rw [Real.inv_rpow (pow_nonneg hb0 _) (1 - s),
    ← Real.rpow_neg (pow_nonneg hb0 _) (1 - s)]
  have he : -(1 - s) = s - 1 := by ring
  rw [he, ← Real.rpow_natCast, ← Real.rpow_mul hb0]
  congr 1
  ring
private def toUniformWeighted {b t q : ℕ} (hb : 2 ≤ b)
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) 0) :
    WeightedGambler (LetterDistribution.uniform b (by omega)) (Fin q) where
  step p a := G.nextBet p Fin.elim0 a
  start := G.startBet
  factor := G.factor
  factor_nonneg := G.factor_nonneg
  fair := by
    intro p
    change (∑ a : Fin b, (b : ℝ)⁻¹ * G.factor p a) = 1
    rw [← Finset.mul_sum, G.factor_fair]
    simp only [Fintype.card_fin]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))
private theorem toUniformWeighted_rational {b t q : ℕ} (hb : 2 ≤ b)
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) 0) :
    (toUniformWeighted hb G).RationalWagers := by
  intro p a
  refine ⟨G.bet p a, ?_⟩
  have hbReal : (b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega : b ≠ 0)
  change (G.bet p a : ℝ) =
    (LetterDistribution.uniform b (by omega)).prob a * G.factor p a
  change (G.bet p a : ℝ) =
    (b : ℝ)⁻¹ * ((Fintype.card (Fin b) : ℝ) * (G.bet p a : ℝ))
  rw [Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ hbReal, one_mul]
private theorem toUniformWeighted_capital {b t q : ℕ} (hb : 2 ≤ b)
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) 0)
    (p : Fin q) (w : List (Fin b)) :
    (toUniformWeighted hb G).capital p w = G.toOneHead.capital p w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
      change G.factor p a *
          (toUniformWeighted hb G).capital (G.nextBet p Fin.elim0 a) w =
        G.factor p a * G.toOneHead.capital (G.nextBet p Fin.elim0 a) w
      rw [ih]
private theorem toUniformWeighted_gale {b t q : ℕ} (hb : 2 ≤ b)
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) 0)
    (c0 s : ℝ) (x : ℕ → Fin b) (n : ℕ) :
    G.gale c0 s (prefixList x n) =
      c0 * (toUniformWeighted hb G).galeValue s
        (toUniformWeighted hb G).start (prefixList x n) := by
  unfold MultiheadGambler.gale MultiheadGambler.finiteCapital
  rw [G.finiteNormalizedCapital_prefix, G.oneHead_normalizedCapital]
  rw [WeightedGambler.galeValue,
    uniform_wordMass_gale (by omega : 0 < b) s (prefixList x n)]
  rw [toUniformWeighted_capital]
  simp only [Fintype.card_fin]
  have hs : (toUniformWeighted hb G).start = G.toOneHead.start := rfl
  rw [hs]
  ring
private noncomputable def uniformWeightedFin {b : ℕ} {Q : Type}
    [Fintype Q] (A : LetterDistribution b) (H : WeightedGambler A Q) :
    WeightedGambler A (Fin (Fintype.card Q)) where
  step p a := (Fintype.equivFin Q)
    (H.step ((Fintype.equivFin Q).symm p) a)
  start := (Fintype.equivFin Q) H.start
  factor p a := H.factor ((Fintype.equivFin Q).symm p) a
  factor_nonneg := by intro p a; exact H.factor_nonneg _ _
  fair := by intro p; exact H.fair _
private theorem uniformWeightedFin_rational {b : ℕ} {Q : Type}
    [Fintype Q] (A : LetterDistribution b) (H : WeightedGambler A Q)
    (hRat : H.RationalWagers) :
    (uniformWeightedFin A H).RationalWagers := by
  intro p a
  exact hRat ((Fintype.equivFin Q).symm p) a
private theorem uniformWeightedFin_capital {b : ℕ} {Q : Type}
    [Fintype Q] (A : LetterDistribution b) (H : WeightedGambler A Q)
    (p : Fin (Fintype.card Q)) (w : List (Fin b)) :
    (uniformWeightedFin A H).capital p w =
      H.capital ((Fintype.equivFin Q).symm p) w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
      change H.factor ((Fintype.equivFin Q).symm p) a *
          (uniformWeightedFin A H).capital
            ((Fintype.equivFin Q)
              (H.step ((Fintype.equivFin Q).symm p) a)) w =
        H.factor ((Fintype.equivFin Q).symm p) a *
          H.capital (H.step ((Fintype.equivFin Q).symm p) a) w
      rw [ih]
      simp
private theorem uniformWeightedFin_gale {b : ℕ} {Q : Type}
    [Fintype Q] (A : LetterDistribution b) (H : WeightedGambler A Q)
    (s : ℝ) (x : ℕ → Fin b) (n : ℕ) :
    (uniformWeightedFin A H).galeValue s
      (uniformWeightedFin A H).start (prefixList x n) =
        H.galeValue s H.start (prefixList x n) := by
  unfold WeightedGambler.galeValue
  rw [uniformWeightedFin_capital]
  simp [uniformWeightedFin]
private theorem existsOneHead_fromWeighted {b q : ℕ} (hb : 2 ≤ b)
    (H : WeightedGambler (LetterDistribution.uniform b (by omega)) (Fin q))
    (hRat : H.RationalWagers) :
    ∃ G : MultiheadGambler (Fin b) (Fin 1) (Fin q) 0,
      ∀ s x n, G.gale 1 s (prefixList x n) =
        H.galeValue s H.start (prefixList x n) := by
  have hbpos : 0 < b := by omega
  have hfull : (LetterDistribution.uniform b hbpos).FullSupport := by
    intro _
    change 0 < (b : ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast hbpos)
  obtain ⟨β, hβ, hβsum, hβfactor⟩ :=
    hRat.exists_betting_distribution hfull
  let G : MultiheadGambler (Fin b) (Fin 1) (Fin q) 0 :=
    { alphabet_card := by simpa only [Fintype.card_fin] using hb
      nextPosition := id
      nextBet p _ a := H.step p a
      move _ i := Fin.elim0 i
      bet := β
      bet_nonneg := hβ
      bet_sum := hβsum
      startPosition := 0
      startBet := H.start
      initialCapital := 1
      initialCapital_nonneg := zero_le_one }
  have hf (p : Fin q) (a : Fin b) :
      G.factor p a = H.factor p a := by
    have hbet : G.bet p a = β p a := rfl
    change (Fintype.card (Fin b) : ℝ) * (G.bet p a : ℝ) = H.factor p a
    rw [hbet, Fintype.card_fin, hβfactor]
    change (b : ℝ) * (β p a : ℝ) =
      (β p a : ℝ) / (b : ℝ)⁻¹
    rw [div_eq_mul_inv, inv_inv, mul_comm]
  have hcapital (p : Fin q) (w : List (Fin b)) :
      G.toOneHead.capital p w = H.capital p w := by
    induction w generalizing p with
    | nil => rfl
    | cons a w ih =>
        change G.factor p a * G.toOneHead.capital (H.step p a) w =
          H.factor p a * H.capital (H.step p a) w
        rw [hf p a, ih]
  refine ⟨G, ?_⟩
  intro s x n
  unfold MultiheadGambler.gale MultiheadGambler.finiteCapital
  rw [G.finiteNormalizedCapital_prefix, G.oneHead_normalizedCapital]
  rw [WeightedGambler.galeValue, uniform_wordMass_gale hbpos s (prefixList x n)]
  rw [hcapital, Fintype.card_fin, one_mul]
  rfl
private theorem existsOneHead_fromFiniteState {b : ℕ} (hb : 2 ≤ b)
    {Q : Type} [Finite Q]
    (H : WeightedGambler (LetterDistribution.uniform b (by omega)) Q)
    (hRat : H.RationalWagers) :
    ∃ q : ℕ, 0 < q ∧
      ∃ G : MultiheadGambler (Fin b) (Fin 1) (Fin q) 0,
        ∀ s x n, G.gale 1 s (prefixList x n) =
          H.galeValue s H.start (prefixList x n) := by
  let := Fintype.ofFinite Q
  let A : LetterDistribution b := LetterDistribution.uniform b (by omega)
  have : Nonempty Q := ⟨H.start⟩
  have hq : 0 < Fintype.card Q := Fintype.card_pos
  obtain ⟨G, hG⟩ := existsOneHead_fromWeighted hb
    (uniformWeightedFin A H) (uniformWeightedFin_rational A H hRat)
  refine ⟨Fintype.card Q, hq, G, ?_⟩
  intro s x n
  exact (hG s x n).trans (uniformWeightedFin_gale A H s x n)
theorem oneHead_parameters_iff_finiteState {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (s : ℝ) :
    s ∈ successParameters 1 {x} ↔
      s ∈ finiteStateSuccessExponents
        (LetterDistribution.uniform b (by omega)) x := by
  constructor
  · rintro ⟨_hh, hs, t, q, _ht, _hq, G, c0, hc0, hSucc⟩
    have hx : Success (G.gale c0 s) x := hSucc x (by simp)
    have hc0pos : 0 < c0 := by
      rcases eq_or_lt_of_le hc0 with hz | hp
      · subst c0
        exact False.elim ((zeroCapital_not_success G s x) hx)
      · exact hp
    have hxUnit : Success (G.gale 1 s) x := by
      exact (success_initial_scale_iff G c0 1 s hc0pos x).mp
        (by simpa only [mul_one] using hx)
    refine ⟨hs, Fin q, inferInstance, toUniformWeighted hb G,
      toUniformWeighted_rational hb G, ?_⟩
    intro M N
    obtain ⟨n, hn, hnM⟩ :=
      (success_iff_limsupInfinite (G.gale 1 s) x).mp hxUnit (M + 1) N
    have heq : G.gale 1 s (prefixList x n) =
        (toUniformWeighted hb G).galeValue s
          (toUniformWeighted hb G).start (prefixList x n) := by
      simpa only [one_mul] using toUniformWeighted_gale hb G 1 s x n
    refine ⟨n, hn, ?_⟩
    rw [← heq]
    linarith
  · rintro ⟨hs, Q, hQ, H, hRat, hSucc⟩
    let : Fintype Q := hQ
    obtain ⟨q, hq, G, hEq⟩ := existsOneHead_fromFiniteState hb H hRat
    refine ⟨by omega, hs, 1, q, by decide, hq, G, 1, zero_le_one, ?_⟩
    intro y hy
    have hxy : y = x := by simpa using hy
    subst y
    intro M
    obtain ⟨n, _hn, hval⟩ := hSucc M 0
    refine ⟨n, ?_⟩
    rw [hEq s x n]
    exact le_of_lt hval
theorem oneHead_strongParameters_iff_finiteState {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (s : ℝ) :
    s ∈ strongSuccessParameters 1 {x} ↔
      s ∈ finiteStateStrongSuccessExponents
        (LetterDistribution.uniform b (by omega)) x := by
  constructor
  · rintro ⟨_hh, hs, t, q, _ht, _hq, G, c0, hc0, hSucc⟩
    have hx : StrongSuccess (G.gale c0 s) x := hSucc x (by simp)
    have hc0pos : 0 < c0 := by
      rcases eq_or_lt_of_le hc0 with hz | hp
      · subst c0
        exact False.elim
          ((zeroCapital_not_success G s x)
            (strongSuccess_implies_success _ _ hx))
      · exact hp
    have hxUnit : StrongSuccess (G.gale 1 s) x := by
      exact (strongSuccess_initial_scale_iff G c0 1 s hc0pos x).mp
        (by simpa only [mul_one] using hx)
    refine ⟨hs, Fin q, inferInstance, toUniformWeighted hb G,
      toUniformWeighted_rational hb G, ?_⟩
    have heq :
        (fun n : ℕ => (toUniformWeighted hb G).galeValue s
          (toUniformWeighted hb G).start (prefixList x n)) =
        (fun n : ℕ => G.gale 1 s (prefixList x n)) := by
      funext n
      symm
      simpa only [one_mul] using toUniformWeighted_gale hb G 1 s x n
    change Tendsto
      (fun n : ℕ => (toUniformWeighted hb G).galeValue s
        (toUniformWeighted hb G).start (prefixList x n)) atTop atTop
    rw [heq]
    exact hxUnit
  · rintro ⟨hs, Q, hQ, H, hRat, hSucc⟩
    let : Fintype Q := hQ
    obtain ⟨q, hq, G, hEq⟩ := existsOneHead_fromFiniteState hb H hRat
    refine ⟨by omega, hs, 1, q, by decide, hq, G, 1, zero_le_one, ?_⟩
    intro y hy
    have hxy : y = x := by simpa using hy
    subst y
    change Tendsto (fun n : ℕ => G.gale 1 s (prefixList x n)) atTop atTop
    have heq :
        (fun n : ℕ => G.gale 1 s (prefixList x n)) =
        (fun n : ℕ => H.galeValue s H.start (prefixList x n)) := by
      funext n
      exact hEq s x n
    rw [heq]
    exact hSucc
theorem dimH_one_eq_finiteStateDimension {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) :
    dimH 1 {x} =
      finiteStateDimension (LetterDistribution.uniform b (by omega)) x := by
  unfold dimH finiteStateDimension
  congr 1
  ext s
  exact oneHead_parameters_iff_finiteState hb x s
theorem DimH_one_eq_finiteStateStrongDimension {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) :
    DimH 1 {x} =
      finiteStateStrongDimension
        (LetterDistribution.uniform b (by omega)) x := by
  unfold DimH finiteStateStrongDimension
  congr 1
  ext s
  exact oneHead_strongParameters_iff_finiteState hb x s
theorem zeroParameters_empty {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h) :
    (0 : ℝ) ∈ successParameters h (∅ : Set (ℕ → Fin b)) ∧
      (0 : ℝ) ∈ strongSuccessParameters h (∅ : Set (ℕ → Fin b)) := by
  constructor
  · refine ⟨hh, le_rfl, 1, 1, by decide, by decide,
      uniformGambler hb (h - 1), 0, le_rfl, ?_⟩
    intro x hx
    exact False.elim (Set.notMem_empty x hx)
  · refine ⟨hh, le_rfl, 1, 1, by decide, by decide,
      uniformGambler hb (h - 1), 0, le_rfl, ?_⟩
    intro x hx
    exact False.elim (Set.notMem_empty x hx)
theorem dimH_empty {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h) :
    dimH h (∅ : Set (ℕ → Fin b)) = 0 :=
  le_antisymm (dimH_le_of_mem (zeroParameters_empty hb hh).1)
    (dimH_nonneg _)
theorem DimH_empty {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h) :
    DimH h (∅ : Set (ℕ → Fin b)) = 0 :=
  le_antisymm (DimH_le_of_mem (zeroParameters_empty hb hh).2)
    (DimH_nonneg _)
theorem dimMH_le_one {b : ℕ} (hb : 2 ≤ b)
    (X : Set (ℕ → Fin b)) : dimMH X ≤ 1 :=
  (dimMH_le_dimH X (by omega : 0 < 1)).trans
    (dimH_le_one hb (by omega : 0 < 1) X)
theorem DimMH_le_one {b : ℕ} (hb : 2 ≤ b)
    (X : Set (ℕ → Fin b)) : DimMH X ≤ 1 :=
  (DimMH_le_DimH X (by omega : 0 < 1)).trans
    (DimH_le_one hb (by omega : 0 < 1) X)
end Multihead
end Agafonov
