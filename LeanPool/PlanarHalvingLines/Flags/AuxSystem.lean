/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Basic

/-! # An auxiliary weighted flag system -/

@[expose] public section

namespace Halving.Flags

open Finset

section Cut

variable (σ θ : ℕ → ℝ) (a b c : ℕ)

lemma cut_key (hac : a ≤ c) (hcb : c ≤ b)
    (hmono : ∀ α β, a ≤ α → α < β → β ≤ b → σ α < σ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α, a ≤ α → α ≤ b → α ≠ c → |θ α - θ c| + 1 ≤ K * |σ α - σ c| := by
  refine ⟨∑ α ∈ Finset.Icc a b, (|θ α - θ c| + 1) / |σ α - σ c|,
    Finset.sum_nonneg (fun i _ => by positivity), fun α h1 h2 h3 => ?_⟩
  have hne : σ α - σ c ≠ 0 := by
    rcases lt_or_gt_of_ne h3 with h | h
    · have := hmono α c h1 h hcb; linarith
    · have := hmono c α hac h h2; linarith
  have hpos : 0 < |σ α - σ c| := abs_pos.mpr hne
  have hterm : (|θ α - θ c| + 1) / |σ α - σ c| ≤
      ∑ α ∈ Finset.Icc a b, (|θ α - θ c| + 1) / |σ α - σ c| :=
    Finset.single_le_sum (f := fun α => (|θ α - θ c| + 1) / |σ α - σ c|)
      (fun i _ => by positivity) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  calc |θ α - θ c| + 1 = (|θ α - θ c| + 1) / |σ α - σ c| * |σ α - σ c| := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hterm hpos.le

lemma cut_before_of (hac : a ≤ c) (hcb : c ≤ b)
    (hmono : ∀ α β, a ≤ α → α < β → β ≤ b → σ α < σ β) {K : ℝ}
    (hK : ∀ α, a ≤ α → α ≤ b → α ≠ c → |θ α - θ c| + 1 ≤ K * |σ α - σ c|) (X : ℝ) (hX : K ≤ -X) :
    ∀ α, a ≤ α → α ≤ b →
      (α ≤ c → θ α < σ α * X - (σ c * X - θ c - 1 / 2)) ∧
      (c < α → σ α * X - (σ c * X - θ c - 1 / 2) < θ α) := by
  intro α h1 h2
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rcases eq_or_lt_of_le hc with rfl | hlt
    · linarith
    · have hs : σ α < σ c := hmono α c h1 hlt hcb
      have h := hK α h1 h2 (ne_of_lt hlt)
      rw [abs_of_neg (by linarith : σ α - σ c < 0)] at h
      have := le_abs_self (θ α - θ c)
      have h' := mul_le_mul_of_nonneg_right hX (by linarith : (0:ℝ) ≤ -(σ α - σ c))
      nlinarith
  · have hs : σ c < σ α := hmono c α hac hc h2
    have h := hK α h1 h2 (ne_of_gt hc)
    rw [abs_of_pos (by linarith : 0 < σ α - σ c)] at h
    have := neg_abs_le (θ α - θ c)
    have h' := mul_le_mul_of_nonneg_right hX (by linarith : (0:ℝ) ≤ σ α - σ c)
    nlinarith

lemma cut_after_of (hac : a ≤ c) (hcb : c ≤ b)
    (hmono : ∀ α β, a ≤ α → α < β → β ≤ b → σ α < σ β) {K : ℝ}
    (hK : ∀ α, a ≤ α → α ≤ b → α ≠ c → |θ α - θ c| + 1 ≤ K * |σ α - σ c|) (X : ℝ) (hX : K ≤ X) :
    ∀ α, a ≤ α → α ≤ b →
      (α ≤ c → σ α * X - (σ c * X - θ c + 1 / 2) < θ α) ∧
      (c < α → θ α < σ α * X - (σ c * X - θ c + 1 / 2)) := by
  intro α h1 h2
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rcases eq_or_lt_of_le hc with rfl | hlt
    · linarith
    · have hs : σ α < σ c := hmono α c h1 hlt hcb
      have h := hK α h1 h2 (ne_of_lt hlt)
      rw [abs_of_neg (by linarith : σ α - σ c < 0)] at h
      have := neg_abs_le (θ α - θ c)
      have h' := mul_le_mul_of_nonneg_right hX (by linarith : (0:ℝ) ≤ -(σ α - σ c))
      nlinarith
  · have hs : σ c < σ α := hmono c α hac hc h2
    have h := hK α h1 h2 (ne_of_gt hc)
    rw [abs_of_pos (by linarith : 0 < σ α - σ c)] at h
    have := le_abs_self (θ α - θ c)
    have h' := mul_le_mul_of_nonneg_right hX (by linarith : (0:ℝ) ≤ σ α - σ c)
    nlinarith

end Cut

theorem blockAct_self {κ : Type*} [Fintype κ] (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a : ℕ) :
    blockAct x y σ θ a a = 0 := by
  classical
  unfold blockAct
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨j, hj, j', hj', h1, h2⟩
  rw [Finset.mem_Icc] at hj hj'
  have : j = j' := by omega
  exact h2 (this ▸ h1)

theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    [DecidablePred P] :
    (univ.filter P).card = (univ.filter (fun a => P (Sum.inl a))).card +
      (univ.filter (fun b => P (Sum.inr b))).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type]

namespace StepSys

variable {N : ℕ} (S : StepSys N)

theorem mem_exSteps {K : Set ℝ} {j : ℕ} : j ∈ S.exSteps K ↔ S.IsEx j ∧ S.exSlope j ∈ K := by
  classical
  unfold exSteps IsEx
  simp [and_assoc]

theorem exSteps_mono {K K' : Set ℝ} (h : K ⊆ K') : S.exSteps K ⊆ S.exSteps K' := by
  intro j hj
  rw [mem_exSteps] at hj ⊢
  exact ⟨hj.1, h hj.2⟩

theorem mem_crossSteps {K : Set ℝ} {U : Finset (Fin N)} {j : ℕ} :
    j ∈ S.crossSteps K U ↔ j ∈ S.exSteps K ∧ (S.out j ∈ U ↔ S.inn j ∉ U) := by
  classical
  unfold crossSteps; simp

theorem mem_active {K : Set ℝ} {i : Fin N} :
    i ∈ S.active K ↔ ∃ j ∈ S.exSteps K, i = S.out j ∨ i = S.inn j := by
  classical
  unfold active; simp

theorem active_eq_empty {K : Set ℝ} (h : S.exSteps K = ∅) : S.active K = ∅ := by
  ext i; simp [mem_active, h]

theorem crossSteps_eq_empty {K : Set ℝ} (U : Finset (Fin N)) (h : S.exSteps K = ∅) :
    S.crossSteps K U = ∅ := by
  ext j; simp [mem_crossSteps, h]

/-- The lo given by `(S.exSteps K).min' h`. -/
noncomputable def lo (K : Set ℝ) (h : (S.exSteps K).Nonempty) : ℕ := (S.exSteps K).min' h

/-- The hi given by `(S.exSteps K).max' h + 1`. -/
noncomputable def hi (K : Set ℝ) (h : (S.exSteps K).Nonempty) : ℕ := (S.exSteps K).max' h + 1

variable {S}

theorem lo_le {K : Set ℝ} {h : (S.exSteps K).Nonempty} {j : ℕ} (hj : j ∈ S.exSteps K) :
    S.lo K h ≤ j := Finset.min'_le _ _ hj

theorem lt_hi {K : Set ℝ} {h : (S.exSteps K).Nonempty} {j : ℕ} (hj : j ∈ S.exSteps K) :
    j < S.hi K h := Nat.lt_succ_of_le (Finset.le_max' _ _ hj)

theorem hi_le_T {K : Set ℝ} (h : (S.exSteps K).Nonempty) : S.hi K h ≤ S.T := by
  have := ((S.mem_exSteps).mp (Finset.max'_mem _ h)).1.1
  unfold hi; omega

theorem lo_lt_hi {K : Set ℝ} (h : (S.exSteps K).Nonempty) : S.lo K h < S.hi K h :=
  lt_hi (Finset.min'_mem _ h)

theorem lo_le_lo {K K' : Set ℝ} (hKK : K ⊆ K') (h : (S.exSteps K).Nonempty)
    (h' : (S.exSteps K').Nonempty) : S.lo K' h' ≤ S.lo K h :=
  lo_le (S.exSteps_mono hKK (Finset.min'_mem _ h))

theorem hi_le_hi {K K' : Set ℝ} (hKK : K ⊆ K') (h : (S.exSteps K).Nonempty)
    (h' : (S.exSteps K').Nonempty) : S.hi K h ≤ S.hi K' h' :=
  lt_hi (S.exSteps_mono hKK (Finset.max'_mem _ h))

theorem mem_exSteps_of_block {K : Set ℝ} (hK : K.OrdConnected) (h : (S.exSteps K).Nonempty)
    {j : ℕ} (h1 : S.lo K h ≤ j) (h2 : j < S.hi K h) (hx : S.IsEx j) : j ∈ S.exSteps K := by
  have hm1 := (S.mem_exSteps).mp (Finset.min'_mem _ h)
  have hm2 := (S.mem_exSteps).mp (Finset.max'_mem _ h)
  rw [S.mem_exSteps]
  refine ⟨hx, hK.out hm1.2 hm2.2 ⟨?_, ?_⟩⟩
  · exact (S.exSlope_le_iff hm1.1 hx).mpr h1
  · exact (S.exSlope_le_iff hx hm2.1).mpr (by unfold hi at h2; omega)

theorem σ_mono_block {K : Set ℝ} (h : (S.exSteps K).Nonempty) :
    ∀ α β, S.lo K h ≤ α → α < β → β ≤ S.hi K h → S.σ α < S.σ β :=
  fun _ _ _ hαβ hβ => S.σ_lt_σ hαβ (hβ.trans (hi_le_T h))

theorem changes_iff {K : Set ℝ} (hK : K.OrdConnected) (h : (S.exSteps K).Nonempty) (i : Fin N) :
    (∃ α ∈ Finset.Icc (S.lo K h) (S.hi K h), ∃ α' ∈ Finset.Icc (S.lo K h) (S.hi K h),
      i ∈ S.M α ∧ i ∉ S.M α') ↔ i ∈ S.active K := by
  have hT := hi_le_T h
  rw [S.mem_active]
  constructor
  · rintro ⟨α, hα, α', hα', h1, h2⟩
    rw [Finset.mem_Icc] at hα hα'
    rcases le_or_gt α α' with hle | hlt
    · obtain ⟨j, hj1, hj2, hx, he⟩ := S.exists_exit hle (by omega) h1 h2
      exact ⟨j, mem_exSteps_of_block hK h (by omega) (by omega) hx, Or.inl he⟩
    · obtain ⟨j, hj1, hj2, hx, he⟩ := S.exists_entry hlt.le (by omega) h2 h1
      exact ⟨j, mem_exSteps_of_block hK h (by omega) (by omega) hx, Or.inr he⟩
  · rintro ⟨j, hj, he | he⟩
    · have hx := ((S.mem_exSteps).mp hj).1
      have := lo_le (h := h) hj; have := lt_hi (h := h) hj
      exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, j + 1,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, he ▸ (S.ex_facts hx).1, he ▸ (S.ex_facts hx).2.1⟩
    · have hx := ((S.mem_exSteps).mp hj).1
      have := lo_le (h := h) hj; have := lt_hi (h := h) hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, j,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, he ▸ (S.ex_facts hx).2.2.2,
        he ▸ (S.ex_facts hx).2.2.1⟩

variable (S)

/-- The aux point given by `{i // i ∈ U} ⊕ {j // j ∈ S.crossSteps I U}`. -/
abbrev AuxPt (U : Finset (Fin N)) (I : Set ℝ) : Type :=
  {i // i ∈ U} ⊕ {j // j ∈ S.crossSteps I U}

/-- The uniform condition on aux spec used in the step sys argument. -/
def AuxSpec (U : Finset (Fin N)) (I : Set ℝ) (a b : ℕ) (L : ℕ → ℝ × ℝ) : Prop :=
  ∀ j ∈ S.crossSteps I U, ∀ α, a ≤ α → α ≤ b →
    (S.θ α < S.σ α * (L j).1 - (L j).2 ↔ (S.inn j ∈ U ↔ α ≤ j)) ∧
      S.σ α * (L j).1 - (L j).2 ≠ S.θ α

theorem exists_auxSpec (U : Finset (Fin N)) {I : Set ℝ} (h : (S.exSteps I).Nonempty) :
    ∃ L : ℕ → ℝ × ℝ, S.AuxSpec U I (S.lo I h) (S.hi I h) L ∧
      (∀ j ∈ S.crossSteps I U, ∀ i, |S.x i| < |(L j).1|) ∧
      (∀ j ∈ S.crossSteps I U, ∀ j' ∈ S.crossSteps I U, (L j).1 = (L j').1 → j = j') := by
  classical
  have hmono := σ_mono_block (S := S) h
  have hK : ∀ j, ∃ K : ℝ, 0 ≤ K ∧ (j ∈ S.crossSteps I U → ∀ α, S.lo I h ≤ α → α ≤ S.hi I h →
      α ≠ j → |S.θ α - S.θ j| + 1 ≤ K * |S.σ α - S.σ j|) := by
    intro j
    by_cases hj : j ∈ S.crossSteps I U
    · have hjE := ((S.mem_crossSteps).mp hj).1
      obtain ⟨K, hK0, hK⟩ := cut_key S.σ S.θ (S.lo I h) (S.hi I h) j (lo_le hjE)
          (lt_hi hjE).le hmono
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' hj⟩
  choose K hK0 hK using hK
  set R : ℝ := ∑ i, |S.x i| + ∑ j ∈ S.crossSteps I U, K j with hR
  have hRx : ∀ i, |S.x i| ≤ R := fun i => by
    have h1 : |S.x i| ≤ ∑ i, |S.x i| :=
      Finset.single_le_sum (f := fun i => |S.x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j ∈ S.crossSteps I U, K j := Finset.sum_nonneg fun j _ => hK0 j
    linarith
  have hRK : ∀ j ∈ S.crossSteps I U, K j ≤ R := fun j hj => by
    have h1 : K j ≤ ∑ j ∈ S.crossSteps I U, K j :=
      Finset.single_le_sum (f := K) (fun j _ => hK0 j) hj
    have h2 : 0 ≤ ∑ i, |S.x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  let X : ℕ → ℝ := fun j => if S.inn j ∈ U then -(R + j + 1) else R + j + 1
  let L : ℕ → ℝ × ℝ := fun j => if S.inn j ∈ U then (X j, S.σ j * X j - S.θ j - 1 / 2)
    else (X j, S.σ j * X j - S.θ j + 1 / 2)
  have habsX : ∀ j, |X j| = R + j + 1 := fun j => by
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hRx ⟨0, by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · exfalso
        obtain ⟨j, hj⟩ := h
        have := ((S.mem_exSteps).mp hj).1
        have hM := (S.ex_facts this).1
        exact absurd (S.out j).isLt (by omega)
      · exact hN⟩)
    simp only [X]; split_ifs
    · rw [abs_neg, abs_of_pos (by positivity)]
    · rw [abs_of_pos (by positivity)]
  refine ⟨L, ?_, ?_, ?_⟩
  · intro j hj α ha hb
    have hjE := ((S.mem_crossSteps).mp hj).1
    have h1 := lo_le (h := h) hjE
    have h2 := lt_hi (h := h) hjE
    by_cases hin : S.inn j ∈ U
    · have hXj : K j ≤ -X j := by simp only [X, hin, ite_true, neg_neg]; linarith [hRK j hj]
      have := cut_before_of S.σ S.θ (S.lo I h) (S.hi I h) j h1 h2.le hmono (hK j hj)
          (X j) hXj α ha hb
      simp only [L, hin, ite_true, true_iff]
      rcases le_or_gt α j with hc | hc
      · exact ⟨iff_of_true (this.1 hc) hc, (this.1 hc).ne'⟩
      · exact ⟨iff_of_false (not_lt.mpr (this.2 hc).le) (by omega), (this.2 hc).ne⟩
    · have hXj : K j ≤ X j := by simp only [X, hin, ite_false]; linarith [hRK j hj]
      have := cut_after_of S.σ S.θ (S.lo I h) (S.hi I h) j h1 h2.le hmono (hK j hj)
          (X j) hXj α ha hb
      simp only [L, hin, ite_false, false_iff]
      rcases le_or_gt α j with hc | hc
      · exact ⟨iff_of_false (not_lt.mpr (this.1 hc).le) (by omega), (this.1 hc).ne⟩
      · exact ⟨iff_of_true (this.2 hc) (by omega), (this.2 hc).ne'⟩
  · intro j _ i
    have : (L j).1 = X j := by simp only [L]; split_ifs <;> rfl
    rw [this, habsX]
    have := hRx i
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  · intro j _ j' _ hjj
    have e1 : (L j).1 = X j := by simp only [L]; split_ifs <;> rfl
    have e2 : (L j').1 = X j' := by simp only [L]; split_ifs <;> rfl
    rw [e1, e2] at hjj
    have := congrArg abs hjj
    rw [habsX, habsX] at this
    exact_mod_cast (by linarith : (j : ℝ) = j')

/-- The aux x given by `Sum.elim (fun i => S.x i.1) (fun j => (L j.1).1)`. -/
def auxX (U : Finset (Fin N)) (I : Set ℝ) (L : ℕ → ℝ × ℝ) : S.AuxPt U I → ℝ :=
  Sum.elim (fun i => S.x i.val) (fun j => (L j.val).1)

/-- The aux y given by `Sum.elim (fun i => S.y i.1) (fun j => (L j.1).2)`. -/
def auxY (U : Finset (Fin N)) (I : Set ℝ) (L : ℕ → ℝ × ℝ) : S.AuxPt U I → ℝ :=
  Sum.elim (fun i => S.y i.val) (fun j => (L j.val).2)

variable {S}

theorem aux_mem_inl {U : Finset (Fin N)} {I : Set ℝ} {L : ℕ → ℝ × ℝ} {α : ℕ}
    (i : {i // i ∈ U}) :
    Sum.inl i ∈ thrSet (S.auxX U I L) (S.auxY U I L) S.σ S.θ α ↔ i.val ∈ S.M α := by
  rw [mem_thrSet, S.mem_M]; rfl

theorem auxX_injective {U : Finset (Fin N)} {I : Set ℝ} {L : ℕ → ℝ × ℝ}
    (h1 : ∀ j ∈ S.crossSteps I U, ∀ i, |S.x i| < |(L j).1|)
    (h2 : ∀ j ∈ S.crossSteps I U, ∀ j' ∈ S.crossSteps I U, (L j).1 = (L j').1 → j = j') :
    Function.Injective (S.auxX U I L) := by
  rintro (i | j) (i' | j') he
  · simp only [auxX, Sum.elim_inl] at he
    exact congrArg Sum.inl (Subtype.ext (S.hx he))
  · simp only [auxX, Sum.elim_inl, Sum.elim_inr] at he
    exact absurd (congrArg abs he) (h1 j'.val j'.property i.val).ne
  · simp only [auxX, Sum.elim_inl, Sum.elim_inr] at he
    exact absurd (congrArg abs he).symm (h1 j.val j.property i'.val).ne
  · simp only [auxX, Sum.elim_inr] at he
    exact congrArg Sum.inr (Subtype.ext (h2 j.val j.property j'.val j'.property he))

theorem aux_mem_inr {U : Finset (Fin N)} {I : Set ℝ} {L : ℕ → ℝ × ℝ} {a b α : ℕ}
    (hL : S.AuxSpec U I a b L) (ha : a ≤ α) (hb : α ≤ b) (j : {j // j ∈ S.crossSteps I U}) :
    Sum.inr j ∈ thrSet (S.auxX U I L) (S.auxY U I L) S.σ S.θ α ↔ (S.inn j.val ∈ U ↔ α ≤ j.val) := by
  rw [mem_thrSet]; exact (hL j.val j.property α ha hb).1

end StepSys

end Halving.Flags
