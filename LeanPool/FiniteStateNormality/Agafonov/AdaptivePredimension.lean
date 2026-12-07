/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.AdaptiveMultihead

/-!
# Predimensions for adaptive multi-head gamblers

The adaptive counterpart of `MultiheadPredimension`: the set of parameters s
for which a single finite-state adaptive gambler with h heads (h - 1 trailing
heads whose movement depends on the input) has an s-gale that succeeds (or
strongly succeeds) on every member of a set X of sequences, and the
infimum `adim` (and `Adim` for strong success) of that set. Basic structure:
monotone in the set, upward closed in the parameter, all parameters above one
are present (the uniform gambler), hence the dimensions lie in [0, 1].
-/

@[expose] public section



namespace Agafonov
namespace Multihead

open Filter AdaptiveMultiheadGambler

/-- Parameters s such that one adaptive h-head gambler on a state set
`Fin q` has an s-gale succeeding on every member of `X`. -/
def adaptiveSuccessParameters {b : ℕ} (h : ℕ) (X : Set (ℕ → Fin b)) : Set ℝ :=
  {s | 0 < h ∧ 0 ≤ s ∧
    ∃ q : ℕ, 0 < q ∧
      ∃ G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h - 1),
        ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ x ∈ X, Success (G.gale c₀ s) x}

/-- The same with strong success. -/
def adaptiveStrongSuccessParameters {b : ℕ} (h : ℕ)
    (X : Set (ℕ → Fin b)) : Set ℝ :=
  {s | 0 < h ∧ 0 ≤ s ∧
    ∃ q : ℕ, 0 < q ∧
      ∃ G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h - 1),
        ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ x ∈ X, StrongSuccess (G.gale c₀ s) x}

/-- The adaptive h-head finite-state predimension of a set. -/
noncomputable def adim {b : ℕ} (h : ℕ) (X : Set (ℕ → Fin b)) : ℝ :=
  sInf (adaptiveSuccessParameters h X)

/-- The adaptive strong predimension of a set. -/
noncomputable def Adim {b : ℕ} (h : ℕ) (X : Set (ℕ → Fin b)) : ℝ :=
  sInf (adaptiveStrongSuccessParameters h X)

theorem adaptiveStrongParameters_subset {b h : ℕ} (X : Set (ℕ → Fin b)) :
    adaptiveStrongSuccessParameters h X ⊆ adaptiveSuccessParameters h X := by
  rintro s ⟨hh, hs, q, hq, G, c₀, hc, hS⟩
  exact ⟨hh, hs, q, hq, G, c₀, hc,
    fun x hx => strongSuccess_implies_success _ _ (hS x hx)⟩

theorem adaptiveParameters_antitone {b h : ℕ} {X Y : Set (ℕ → Fin b)}
    (hXY : X ⊆ Y) :
    adaptiveSuccessParameters h Y ⊆ adaptiveSuccessParameters h X := by
  rintro s ⟨hh, hs, q, hq, G, c₀, hc, hS⟩
  exact ⟨hh, hs, q, hq, G, c₀, hc, fun x hx => hS x (hXY hx)⟩

theorem adaptiveStrongParameters_antitone {b h : ℕ} {X Y : Set (ℕ → Fin b)}
    (hXY : X ⊆ Y) :
    adaptiveStrongSuccessParameters h Y ⊆ adaptiveStrongSuccessParameters h X := by
  rintro s ⟨hh, hs, q, hq, G, c₀, hc, hS⟩
  exact ⟨hh, hs, q, hq, G, c₀, hc, fun x hx => hS x (hXY hx)⟩

/-- Larger parameters give larger gales. -/
theorem gale_mono {α : Type*} {Q : Type*} {k : ℕ} [Fintype α] [Fintype Q]
    (G : AdaptiveMultiheadGambler α Q k) {c₀ : ℝ} (hc : 0 ≤ c₀)
    {s t : ℝ} (hst : s ≤ t) (w : List α) :
    G.gale c₀ s w ≤ G.gale c₀ t w := by
  have hA : (1 : ℝ) ≤ Fintype.card α := by
    have := G.alphabet_card
    exact_mod_cast (by omega : 1 ≤ Fintype.card α)
  unfold AdaptiveMultiheadGambler.gale
  apply mul_le_mul_of_nonneg_right _ (G.finiteCapital_nonneg hc w)
  apply Real.rpow_le_rpow_of_exponent_le hA
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem adaptiveParameters_upward {b h : ℕ} (X : Set (ℕ → Fin b))
    {s t : ℝ} (hst : s ≤ t) :
    s ∈ adaptiveSuccessParameters h X → t ∈ adaptiveSuccessParameters h X := by
  rintro ⟨hh, hs, q, hq, G, c₀, hc, hS⟩
  refine ⟨hh, le_trans hs hst, q, hq, G, c₀, hc, fun x hx B => ?_⟩
  obtain ⟨n, hn⟩ := hS x hx B
  exact ⟨n, hn.trans (gale_mono G hc hst _)⟩

theorem adaptiveStrongParameters_upward {b h : ℕ} (X : Set (ℕ → Fin b))
    {s t : ℝ} (hst : s ≤ t) :
    s ∈ adaptiveStrongSuccessParameters h X →
      t ∈ adaptiveStrongSuccessParameters h X := by
  rintro ⟨hh, hs, q, hq, G, c₀, hc, hS⟩
  refine ⟨hh, le_trans hs hst, q, hq, G, c₀, hc, fun x hx => ?_⟩
  exact tendsto_atTop_mono (fun n => gale_mono G hc hst _) (hS x hx)

/-! ### The uniform adaptive gambler -/

/-- One state, bets uniform, no head ever moves. -/
def uniformAdaptive {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    AdaptiveMultiheadGambler (Fin b) (Fin 1) k where
  alphabet_card := by simpa using hb
  start := 0
  step q _ _ := (q, fun _ => false)
  bet _ _ := (b : ℚ)⁻¹
  bet_nonneg _ _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  bet_sum _ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

theorem uniformAdaptive_factor {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (q : Fin 1)
    (a : Fin b) : (uniformAdaptive hb k).factor q a = 1 := by
  unfold AdaptiveMultiheadGambler.factor
  change (Fintype.card (Fin b) : ℝ) * (((b : ℚ)⁻¹ : ℚ) : ℝ) = 1
  rw [Fintype.card_fin, Rat.cast_inv, Rat.cast_natCast]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

theorem uniformAdaptive_capital {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (w : List (Fin b)) :
    (uniformAdaptive hb k).finiteNormalizedCapital w = 1 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [AdaptiveMultiheadGambler.finiteNormalizedCapital_snoc, ih,
      uniformAdaptive_factor, one_mul]

theorem uniformAdaptive_strongSuccess {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (s : ℝ) (hs : 1 < s) (x : ℕ → Fin b) :
    StrongSuccess ((uniformAdaptive hb k).gale 1 s) x := by
  have hbReal : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hbase : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  have hr : 1 < (b : ℝ) ^ (s - 1) :=
    Real.one_lt_rpow hbReal (sub_pos.mpr hs)
  have hlim : Tendsto (fun n : ℕ => ((b : ℝ) ^ (s - 1)) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  have heq : (fun n : ℕ => (uniformAdaptive hb k).gale 1 s (prefixList x n)) =
      (fun n : ℕ => ((b : ℝ) ^ (s - 1)) ^ n) := by
    funext n
    unfold AdaptiveMultiheadGambler.gale AdaptiveMultiheadGambler.finiteCapital
    rw [uniformAdaptive_capital, prefix_length]
    simp only [mul_one, Fintype.card_fin]
    exact Real.rpow_mul_natCast hbase (s - 1) n
  change Tendsto (fun n => (uniformAdaptive hb k).gale 1 s (prefixList x n)) atTop atTop
  rw [heq]
  exact hlim

theorem adaptiveStrongParameters_above_one {b : ℕ} (hb : 2 ≤ b) {h : ℕ}
    (hh : 0 < h) (X : Set (ℕ → Fin b)) {s : ℝ} (hs : 1 < s) :
    s ∈ adaptiveStrongSuccessParameters h X :=
  ⟨hh, by linarith, 1, one_pos, uniformAdaptive hb (h - 1), 1, zero_le_one,
    fun x _ => uniformAdaptive_strongSuccess hb (h - 1) s hs x⟩

theorem adaptiveParameters_above_one {b : ℕ} (hb : 2 ≤ b) {h : ℕ}
    (hh : 0 < h) (X : Set (ℕ → Fin b)) {s : ℝ} (hs : 1 < s) :
    s ∈ adaptiveSuccessParameters h X :=
  adaptiveStrongParameters_subset X (adaptiveStrongParameters_above_one hb hh X hs)

/-! ### The dimensions -/

theorem adim_nonneg {b h : ℕ} (X : Set (ℕ → Fin b)) : 0 ≤ adim h X :=
  Real.sInf_nonneg (fun _ hs => hs.2.1)

theorem Adim_nonneg {b h : ℕ} (X : Set (ℕ → Fin b)) : 0 ≤ Adim h X :=
  Real.sInf_nonneg (fun _ hs => hs.2.1)

theorem adim_le_of_mem {b h : ℕ} {X : Set (ℕ → Fin b)} {s : ℝ}
    (hs : s ∈ adaptiveSuccessParameters h X) : adim h X ≤ s :=
  csInf_le ⟨0, fun _ hs => hs.2.1⟩ hs

theorem Adim_le_of_mem {b h : ℕ} {X : Set (ℕ → Fin b)} {s : ℝ}
    (hs : s ∈ adaptiveStrongSuccessParameters h X) : Adim h X ≤ s :=
  csInf_le ⟨0, fun _ hs => hs.2.1⟩ hs

theorem adim_le_one {b : ℕ} (hb : 2 ≤ b) {h : ℕ} (hh : 0 < h)
    (X : Set (ℕ → Fin b)) : adim h X ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact adim_le_of_mem (adaptiveParameters_above_one hb hh X (by linarith))

theorem Adim_le_one {b : ℕ} (hb : 2 ≤ b) {h : ℕ} (hh : 0 < h)
    (X : Set (ℕ → Fin b)) : Adim h X ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact Adim_le_of_mem (adaptiveStrongParameters_above_one hb hh X (by linarith))

theorem adim_mono {b : ℕ} (hb : 2 ≤ b) {h : ℕ} (hh : 0 < h)
    {X Y : Set (ℕ → Fin b)} (hXY : X ⊆ Y) : adim h X ≤ adim h Y :=
  csInf_le_csInf ⟨0, fun _ hs => hs.2.1⟩
    ⟨2, adaptiveParameters_above_one hb hh Y (by norm_num)⟩
    (adaptiveParameters_antitone hXY)

theorem adim_le_Adim {b : ℕ} (hb : 2 ≤ b) {h : ℕ} (hh : 0 < h)
    (X : Set (ℕ → Fin b)) : adim h X ≤ Adim h X :=
  csInf_le_csInf ⟨0, fun _ hs => hs.2.1⟩
    ⟨2, adaptiveStrongParameters_above_one hb hh X (by norm_num)⟩
    (adaptiveStrongParameters_subset X)

end Multihead
end Agafonov
