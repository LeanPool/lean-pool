/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Log
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import LeanPool.PlanarHalvingLines.Core.System

/-! # Dyadic estimates for the fixed-rank variation lemma -/

@[expose] public section

namespace Halving

open Finset

/-- The numerical dyadic mult used in the halving estimate. -/
def DyadicMult {n : ℕ} (v : Fin n → ℝ) (b₁ : ℕ) : Prop :=
  (∀ t, v t ≠ 0) ∧ ∀ (pos : Bool) (i : ℤ),
    (univ.filter fun t => (0 < v t ↔ pos = true) ∧
      (2 : ℝ) ^ i ≤ |v t| ∧ |v t| < (2 : ℝ) ^ (i + 1)).card ≤ b₁

namespace TSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The sum over `t : Fin n` of `if h : t.val + 1 < n then T.dist t ⟨t.val + 1, h⟩ else 0`. -/
noncomputable def adjDistSum (T : TSys ι n) : ℝ :=
  ∑ t : Fin n, if h : t.val + 1 < n then T.dist t ⟨t.val + 1, h⟩ else 0
end TSys
namespace Lemma41Proof

section PartA

lemma two_zpow_pos (j : ℤ) : (0:ℝ) < (2:ℝ) ^ j := zpow_pos (by norm_num) j

lemma two_zpow_lt_iff {a b : ℤ} : (2:ℝ) ^ a < (2:ℝ) ^ b ↔ a < b :=
  zpow_lt_zpow_iff_right₀ (by norm_num)

lemma two_zpow_le_iff {a b : ℤ} : (2:ℝ) ^ a ≤ (2:ℝ) ^ b ↔ a ≤ b :=
  zpow_le_zpow_iff_right₀ (by norm_num)

lemma zpow_log_le {r : ℝ} (hr : 0 < r) : (2:ℝ) ^ (Int.log 2 r) ≤ r := by
  have := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) hr
  exact_mod_cast this

lemma lt_zpow_log_succ (r : ℝ) : r < (2:ℝ) ^ (Int.log 2 r + 1) := by
  have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) r
  exact_mod_cast this

variable (Lb Lc : ℕ → ℤ)

/-- The rk given by `toLex (if a.1 then 2 * (Lc a.2 + i) + 1 else 2 * Lb a.2, a.2)`. -/
def rk (i : ℤ) (a : Bool × ℕ) : ℤ ×ₗ ℕ :=
  toLex (if a.1 then 2 * (Lc a.2 + i) + 1 else 2 * Lb a.2, a.2)

lemma rk_false (i : ℤ) (k : ℕ) : rk Lb Lc i (false, k) = toLex (2 * Lb k, k) := by simp [rk]
lemma rk_true (i : ℤ) (k : ℕ) : rk Lb Lc i (true, k) = toLex (2 * (Lc k + i) + 1, k) := by
  simp [rk]

lemma rk_ff (i : ℤ) (k k' : ℕ) :
    rk Lb Lc i (false, k) < rk Lb Lc i (false, k') ↔ Lb k < Lb k' ∨ (Lb k = Lb k' ∧ k < k') := by
  rw [rk_false, rk_false, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · left; simp only at h; omega
    · right; simp only at h1 h2; exact ⟨by omega, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · left; simp only; omega
    · right; simp only; exact ⟨by omega, h2⟩

lemma rk_tt (i : ℤ) (k k' : ℕ) :
    rk Lb Lc i (true, k) < rk Lb Lc i (true, k') ↔ Lc k < Lc k' ∨ (Lc k = Lc k' ∧ k < k') := by
  rw [rk_true, rk_true, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · left; simp only at h; omega
    · right; simp only at h1 h2; exact ⟨by omega, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · left; simp only; omega
    · right; simp only; exact ⟨by omega, h2⟩

lemma rk_ft (i : ℤ) (k k' : ℕ) :
    rk Lb Lc i (false, k) < rk Lb Lc i (true, k') ↔ Lb k ≤ Lc k' + i := by
  rw [rk_false, rk_true, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · simp only at h; omega
    · simp only at h1; omega
  · intro h; left; simp only; omega

lemma rk_tf (i : ℤ) (k k' : ℕ) :
    rk Lb Lc i (true, k') < rk Lb Lc i (false, k) ↔ Lc k' + i < Lb k := by
  rw [rk_false, rk_true, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · simp only at h; omega
    · simp only at h1; omega
  · intro h; left; simp only; omega

lemma rk_inj (i : ℤ) {a b : Bool × ℕ} (h : rk Lb Lc i a = rk Lb Lc i b) : a = b := by
  rcases a with ⟨_ | _, a2⟩ <;> rcases b with ⟨_ | _, b2⟩ <;>
    simp only [rk_false, rk_true, toLex_inj, Prod.mk.injEq] at h
  · rw [h.2]
  · exfalso; omega
  · exfalso; omega
  · rw [h.2]

/--
The filtered set `1 + (S.filter (fun b => rk Lb Lc i b < rk Lb Lc i a)).card` used by
`Lemma4_1Proof`.
-/
noncomputable def lpos (S : Finset (Bool × ℕ)) (i : ℤ) (a : Bool × ℕ) : ℕ :=
  1 + (S.filter (fun b => rk Lb Lc i b < rk Lb Lc i a)).card

lemma lpos_lt {S : Finset (Bool × ℕ)} {i : ℤ} {a b : Bool × ℕ} (ha : a ∈ S)
    (hab : rk Lb Lc i a < rk Lb Lc i b) : lpos Lb Lc S i a < lpos Lb Lc S i b := by
  unfold lpos
  have hsub : S.filter (fun c => rk Lb Lc i c < rk Lb Lc i a) ⊂
      S.filter (fun c => rk Lb Lc i c < rk Lb Lc i b) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [ha, hab], by simp⟩
    · intro c hc; simp only [mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.trans hab⟩
  have := card_lt_card hsub
  omega

lemma lpos_le_card {S : Finset (Bool × ℕ)} {i : ℤ} {a : Bool × ℕ} (ha : a ∈ S) :
    lpos Lb Lc S i a ≤ S.card := by
  unfold lpos
  have hsub : S.filter (fun c => rk Lb Lc i c < rk Lb Lc i a) ⊂ S := by
    rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨a, ha, by simp⟩
  have := card_lt_card hsub
  omega

lemma lpos_injOn (S : Finset (Bool × ℕ)) (i : ℤ) : Set.InjOn (lpos Lb Lc S i) S := by
  intro a ha b hb h
  by_contra hne
  rcases lt_trichotomy (rk Lb Lc i a) (rk Lb Lc i b) with hlt | heq | hgt
  · exact absurd h (ne_of_lt (lpos_lt Lb Lc ha hlt))
  · exact hne (rk_inj Lb Lc i heq)
  · exact absurd h (ne_of_gt (lpos_lt Lb Lc hb hgt))

lemma sum_quarter_pow_le {K : Finset ℕ} {N : ℕ} (hK : ∀ k ∈ K, N ≤ k) :
    ∑ k ∈ K, (1/4:ℝ) ^ k ≤ (4/3) * (1/4:ℝ) ^ N := by
  have hsub : K ⊆ Ico N (K.sup id + N + 1) := by
    intro k hk; rw [mem_Ico]; refine ⟨hK k hk, ?_⟩
    have : k ≤ K.sup id := le_sup (f := id) hk
    omega
  have hNM : N ≤ K.sup id + N + 1 := by omega
  calc ∑ k ∈ K, (1/4:ℝ) ^ k ≤ ∑ k ∈ Ico N (K.sup id + N + 1), (1/4:ℝ) ^ k :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ((1/4:ℝ) ^ (K.sup id + N + 1) - (1/4) ^ N) / (1/4 - 1) := geom_sum_Ico (by norm_num) hNM
    _ ≤ (4/3) * (1/4:ℝ) ^ N := by
        have : (0:ℝ) ≤ (1/4) ^ (K.sup id + N + 1) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        have e : (4/3:ℝ) * (1/4)^N * (1/4 - 1) = -(1/4)^N := by ring
        linarith

lemma sum_lpos_le (S : Finset (Bool × ℕ)) (i : ℤ) (T : Finset (Bool × ℕ)) (hT : T ⊆ S) (N : ℕ)
    (hN : ∀ a ∈ T, N ≤ lpos Lb Lc S i a) :
    ∑ a ∈ T, (1/4:ℝ) ^ (lpos Lb Lc S i a) ≤ (4/3) * (1/4:ℝ) ^ N := by
  rw [← sum_image (f := fun k => (1/4:ℝ)^k) ((lpos_injOn Lb Lc S i).mono (coe_subset.2 hT))]
  apply sum_quarter_pow_le
  intro k hk; obtain ⟨a, ha, rfl⟩ := mem_image.1 hk; exact hN a ha

/-- The sum over `a ∈ S` of `sg a * (1/4:ℝ) ^ (lpos Lb Lc S i a)`. -/
noncomputable def score (S : Finset (Bool × ℕ)) (sg : Bool × ℕ → ℝ) (i : ℤ) : ℝ :=
  ∑ a ∈ S, sg a * (1/4:ℝ) ^ (lpos Lb Lc S i a)

lemma abs_sum_signed_le (S : Finset (Bool × ℕ)) (i : ℤ) (T : Finset (Bool × ℕ)) (hT : T ⊆ S)
    (sg : Bool × ℕ → ℝ) (hsg : ∀ a, |sg a| ≤ 1) (N : ℕ) (hN : ∀ a ∈ T, N ≤ lpos Lb Lc S i a) :
    |∑ a ∈ T, sg a * (1/4:ℝ) ^ (lpos Lb Lc S i a)| ≤ (4/3) * (1/4:ℝ) ^ N := by
  calc |∑ a ∈ T, sg a * (1/4:ℝ) ^ (lpos Lb Lc S i a)|
      ≤ ∑ a ∈ T, |sg a * (1/4:ℝ) ^ (lpos Lb Lc S i a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ T, (1/4:ℝ) ^ (lpos Lb Lc S i a) := by
        apply sum_le_sum; intro a _
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (1/4) ^ (lpos Lb Lc S i a))]
        have := hsg a
        have : (0:ℝ) < (1/4)^(lpos Lb Lc S i a) := by positivity
        nlinarith
    _ ≤ (4/3) * (1/4:ℝ) ^ N := sum_lpos_le Lb Lc S i T hT N hN

lemma abs_score_le (S : Finset (Bool × ℕ)) (sg : Bool × ℕ → ℝ) (i : ℤ)
    (hsg : ∀ a, |sg a| ≤ 1) : |score Lb Lc S sg i| ≤ 1/3 := by
  have := abs_sum_signed_le Lb Lc S i S subset_rfl sg hsg 1 (fun a _ => by unfold lpos; omega)
  unfold score; norm_num at this ⊢; linarith

lemma sum_split (S : Finset (Bool × ℕ)) (i : ℤ) (a₀ : Bool × ℕ) (ha₀ : a₀ ∈ S)
    (f : Bool × ℕ → ℝ) :
    ∑ a ∈ S, f a = ∑ a ∈ S.filter (fun b => rk Lb Lc i b < rk Lb Lc i a₀), f a + f a₀ +
      ∑ a ∈ S.filter (fun b => rk Lb Lc i a₀ < rk Lb Lc i b), f a := by
  rw [← sum_filter_add_sum_filter_not S (fun b => rk Lb Lc i b < rk Lb Lc i a₀)]
  have : S.filter (fun b => ¬ rk Lb Lc i b < rk Lb Lc i a₀) =
      insert a₀ (S.filter (fun b => rk Lb Lc i a₀ < rk Lb Lc i b)) := by
    ext b; simp only [mem_filter, mem_insert, not_lt]
    constructor
    · rintro ⟨hb, hle⟩
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inr ⟨hb, hlt⟩
      · exact Or.inl (rk_inj Lb Lc i heq.symm)
    · rintro (rfl | ⟨hb, hlt⟩)
      · exact ⟨ha₀, le_rfl⟩
      · exact ⟨hb, hlt.le⟩
  rw [this, sum_insert (by simp)]
  ring

lemma score_gap (SP SQ : Finset (Bool × ℕ)) (sgP sgQ : Bool × ℕ → ℝ) (i : ℤ)
    (hsgP : ∀ a, |sgP a| ≤ 1) (hsgQ : ∀ a, |sgQ a| ≤ 1)
    (aP aQ : Bool × ℕ) (haP : aP ∈ SP) (haQ : aQ ∈ SQ) (hsP : sgP aP = -1) (hsQ : sgQ aQ = 1)
    (hpre : SP.filter (fun b => rk Lb Lc i b < rk Lb Lc i aP) =
      SQ.filter (fun b => rk Lb Lc i b < rk Lb Lc i aQ))
    (hsg : ∀ b ∈ SP.filter (fun b => rk Lb Lc i b < rk Lb Lc i aP), sgP b = sgQ b) :
    (4/3) * (1/4:ℝ) ^ (lpos Lb Lc SP i aP) ≤ score Lb Lc SQ sgQ i - score Lb Lc SP sgP i := by
  have key : ∀ (S : Finset (Bool × ℕ)) (a b : Bool × ℕ), rk Lb Lc i b < rk Lb Lc i a →
      S.filter (fun c => rk Lb Lc i c < rk Lb Lc i b) =
        (S.filter (fun c => rk Lb Lc i c < rk Lb Lc i a)).filter
          (fun c => rk Lb Lc i c < rk Lb Lc i b) := by
    intro S a b hba
    rw [filter_filter]
    apply filter_congr
    intro c _
    exact ⟨fun h => ⟨h.trans hba, h⟩, fun h => h.2⟩
  have hposP : ∀ b ∈ SP.filter (fun b => rk Lb Lc i b < rk Lb Lc i aP),
      lpos Lb Lc SP i b = lpos Lb Lc SQ i b := by
    intro b hb
    have hb' := hb
    rw [hpre] at hb'
    simp only [mem_filter] at hb hb'
    unfold lpos
    rw [key SP aP b hb.2, key SQ aQ b hb'.2, hpre]
  have hNQ : lpos Lb Lc SQ i aQ = lpos Lb Lc SP i aP := by unfold lpos; rw [← hpre]
  unfold score
  rw [sum_split Lb Lc SP i aP haP, sum_split Lb Lc SQ i aQ haQ, ← hpre]
  have hpre_eq : ∑ a ∈ SP.filter (fun b => rk Lb Lc i b < rk Lb Lc i aP),
      sgQ a * (1/4:ℝ) ^ (lpos Lb Lc SQ i a) =
      ∑ a ∈ SP.filter (fun b => rk Lb Lc i b < rk Lb Lc i aP),
        sgP a * (1/4:ℝ) ^ (lpos Lb Lc SP i a) := by
    apply sum_congr rfl; intro b hb; rw [hsg b hb, hposP b hb]
  rw [hpre_eq, hNQ, hsP, hsQ]
  have h1 := abs_sum_signed_le Lb Lc SP i (SP.filter (fun b => rk Lb Lc i aP < rk Lb Lc i b))
    (filter_subset _ _) sgP hsgP (lpos Lb Lc SP i aP + 1)
    (fun x hx => by simp only [mem_filter] at hx; exact lpos_lt Lb Lc haP hx.2)
  have h2 := abs_sum_signed_le Lb Lc SQ i (SQ.filter (fun b => rk Lb Lc i aQ < rk Lb Lc i b))
    (filter_subset _ _) sgQ hsgQ (lpos Lb Lc SQ i aQ + 1)
    (fun x hx => by simp only [mem_filter] at hx; exact lpos_lt Lb Lc haQ hx.2)
  rw [hNQ] at h2
  have e : (1/4:ℝ)^(lpos Lb Lc SP i aP + 1) = (1/4) * (1/4)^(lpos Lb Lc SP i aP) := by ring
  rw [e] at h1 h2
  have h1' := abs_le.1 h1; have h2' := abs_le.1 h2
  linarith

lemma score_congr_i (S : Finset (Bool × ℕ)) (sg : Bool × ℕ → ℝ) {i i' : ℤ}
    (h : ∀ a ∈ S, ∀ b ∈ S, (rk Lb Lc i a < rk Lb Lc i b ↔ rk Lb Lc i' a < rk Lb Lc i' b)) :
    score Lb Lc S sg i = score Lb Lc S sg i' := by
  unfold score; apply sum_congr rfl; intro a ha
  have : lpos Lb Lc S i a = lpos Lb Lc S i' a := by
    unfold lpos; rw [filter_congr (fun b hb => h b hb a ha)]
  rw [this]

lemma rk_lt_iff_of_cross {i i' : ℤ} (S : Finset (Bool × ℕ))
    (h : ∀ j l, (false, j) ∈ S → (true, l) ∈ S → (Lb j ≤ Lc l + i ↔ Lb j ≤ Lc l + i')) :
    ∀ a ∈ S, ∀ b ∈ S, (rk Lb Lc i a < rk Lb Lc i b ↔ rk Lb Lc i' a < rk Lb Lc i' b) := by
  rintro ⟨_ | _, x⟩ ha ⟨_ | _, y⟩ hb
  · rw [rk_ff, rk_ff]
  · rw [rk_ft, rk_ft]; exact h x y ha hb
  · have := h y x hb ha; rw [rk_tf, rk_tf]; omega
  · rw [rk_tt, rk_tt]

/-- The sgv given by `if a.1 then (if 0 < v then sgc a.2 else -sgc a.2) else sgb a.2`. -/
noncomputable def sgv (sgb sgc : ℕ → ℝ) (v : ℝ) (a : Bool × ℕ) : ℝ :=
  if a.1 then (if 0 < v then sgc a.2 else -sgc a.2) else sgb a.2

/-- The gv given by `if v = 0 then 0 else score Lb Lc S (sgv sgb sgc v) (Int.log 2 |v|)`. -/
noncomputable def Gv (S : Finset (Bool × ℕ)) (sgb sgc : ℕ → ℝ) (v : ℝ) : ℝ :=
  if v = 0 then 0 else score Lb Lc S (sgv sgb sgc v) (Int.log 2 |v|)

/-- The numerical dset used in the lemma4 1 proof estimate. -/
noncomputable def Dset (S : Finset (Bool × ℕ)) : Finset ℝ :=
  insert 0 ((S ×ˢ S).image (fun p => (2:ℝ) ^ (Lb p.1.2 - Lc p.2.2)) ∪
    (S ×ˢ S).image (fun p => -(2:ℝ) ^ (Lb p.1.2 - Lc p.2.2)))

lemma card_Dset (S : Finset (Bool × ℕ)) : (Dset Lb Lc S).card ≤ 1 + 2 * S.card ^ 2 := by
  unfold Dset
  have h1 := card_insert_le (0:ℝ) ((S ×ˢ S).image (fun p => (2:ℝ) ^ (Lb p.1.2 - Lc p.2.2)) ∪
    (S ×ˢ S).image (fun p => -(2:ℝ) ^ (Lb p.1.2 - Lc p.2.2)))
  have h2 := card_union_le ((S ×ˢ S).image (fun p => (2:ℝ) ^ (Lb p.1.2 - Lc p.2.2)))
    ((S ×ˢ S).image (fun p => -(2:ℝ) ^ (Lb p.1.2 - Lc p.2.2)))
  have h3 := card_image_le (s := S ×ˢ S) (f := fun p => (2:ℝ) ^ (Lb p.1.2 - Lc p.2.2))
  have h4 := card_image_le (s := S ×ˢ S) (f := fun p => -(2:ℝ) ^ (Lb p.1.2 - Lc p.2.2))
  rw [card_product] at h3 h4
  nlinarith
lemma abs_sgv_le {sgb sgc : ℕ → ℝ} (hsgb : ∀ j, |sgb j| ≤ 1) (hsgc : ∀ j, |sgc j| ≤ 1)
    (v : ℝ) (a : Bool × ℕ) : |sgv sgb sgc v a| ≤ 1 := by
  unfold sgv; split_ifs
  · exact hsgc _
  · rw [abs_neg]; exact hsgc _
  · exact hsgb _

lemma abs_Gv_le (S : Finset (Bool × ℕ)) {sgb sgc : ℕ → ℝ} (hsgb : ∀ j, |sgb j| ≤ 1)
    (hsgc : ∀ j, |sgc j| ≤ 1) (v : ℝ) : |Gv Lb Lc S sgb sgc v| ≤ 1/3 := by
  unfold Gv; split_ifs
  · norm_num
  · exact abs_score_le _ _ _ _ _ (abs_sgv_le hsgb hsgc v)

lemma Gv_eq_of_no_D {S : Finset (Bool × ℕ)} {sgb sgc : ℕ → ℝ} {v v' : ℝ} (hvv : v ≤ v')
    (hD : ∀ d ∈ Dset Lb Lc S, ¬ (v ≤ d ∧ d ≤ v')) :
    Gv Lb Lc S sgb sgc v = Gv Lb Lc S sgb sgc v' := by
  have h0 : ¬ (v ≤ 0 ∧ 0 ≤ v') := hD 0 (mem_insert_self _ _)
  have memP : ∀ j l, (false, j) ∈ S → (true, l) ∈ S → (2:ℝ) ^ (Lb j - Lc l) ∈ Dset Lb Lc S := by
    intro j l hj hl
    unfold Dset; apply mem_insert_of_mem; apply mem_union_left; apply mem_image.2
    exact ⟨((false, j), (true, l)), mem_product.2 ⟨hj, hl⟩, rfl⟩
  have memN : ∀ j l, (false, j) ∈ S → (true, l) ∈ S → -(2:ℝ) ^ (Lb j - Lc l) ∈ Dset Lb Lc S := by
    intro j l hj hl
    unfold Dset; apply mem_insert_of_mem; apply mem_union_right; apply mem_image.2
    exact ⟨((false, j), (true, l)), mem_product.2 ⟨hj, hl⟩, rfl⟩
  rcases lt_or_ge 0 v with hvpos | hvnp
  · have hv'pos : 0 < v' := lt_of_lt_of_le hvpos hvv
    unfold Gv
    rw [ite_eq_right hvpos.ne', ite_eq_right hv'pos.ne']
    have hsg : sgv sgb sgc v = sgv sgb sgc v' := by
      funext a; unfold sgv; simp [hvpos, hv'pos]
    rw [hsg, abs_of_pos hvpos, abs_of_pos hv'pos]
    apply score_congr_i
    apply rk_lt_iff_of_cross
    intro j l hj hl
    have hii : Int.log 2 v ≤ Int.log 2 v' := Int.log_mono_right hvpos hvv
    constructor
    · intro h; omega
    · intro h
      by_contra hn
      apply hD _ (memP j l hj hl)
      constructor
      · have := lt_zpow_log_succ v
        have hle : (2:ℝ)^(Int.log 2 v + 1) ≤ 2^(Lb j - Lc l) := two_zpow_le_iff.2 (by omega)
        linarith
      · have := zpow_log_le hv'pos
        have hle : (2:ℝ)^(Lb j - Lc l) ≤ 2^(Int.log 2 v') := two_zpow_le_iff.2 (by omega)
        linarith
  · have hv'neg : v' < 0 := by
      by_contra h; push Not at h; exact h0 ⟨hvnp, h⟩
    have hvneg : v < 0 := lt_of_le_of_lt hvv hv'neg
    unfold Gv
    rw [ite_eq_right hvneg.ne, ite_eq_right hv'neg.ne]
    have hsg : sgv sgb sgc v = sgv sgb sgc v' := by
      funext a; unfold sgv; simp [not_lt.2 hvneg.le, not_lt.2 hv'neg.le]
    rw [hsg, abs_of_neg hvneg, abs_of_neg hv'neg]
    apply score_congr_i
    apply rk_lt_iff_of_cross
    intro j l hj hl
    have hii : Int.log 2 (-v') ≤ Int.log 2 (-v) := Int.log_mono_right (by linarith) (by linarith)
    constructor
    · intro h
      by_contra hn
      apply hD _ (memN j l hj hl)
      constructor
      · have := zpow_log_le (r := -v) (by linarith)
        have hle : (2:ℝ)^(Lb j - Lc l) ≤ 2^(Int.log 2 (-v)) := two_zpow_le_iff.2 (by omega)
        linarith
      · have := lt_zpow_log_succ (-v')
        have hle : (2:ℝ)^(Int.log 2 (-v') + 1) ≤ 2^(Lb j - Lc l) := two_zpow_le_iff.2 (by omega)
        linarith
    · intro h; omega

/-- The osc w given by `if x ≠ z ∧ ∃ d ∈ D, min x z ≤ d ∧ d ≤ max x z then 2/3 else 0`. -/
noncomputable def oscW (D : Finset ℝ) (x z : ℝ) : ℝ :=
  if x ≠ z ∧ ∃ d ∈ D, min x z ≤ d ∧ d ≤ max x z then 2/3 else 0

lemma Gv_osc (S : Finset (Bool × ℕ)) {sgb sgc : ℕ → ℝ} (hsgb : ∀ j, |sgb j| ≤ 1)
    (hsgc : ∀ j, |sgc j| ≤ 1) {x y z : ℝ} (hy : (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x)) :
    |Gv Lb Lc S sgb sgc y - Gv Lb Lc S sgb sgc x| ≤ oscW (Dset Lb Lc S) x z ∧
      |Gv Lb Lc S sgb sgc y - Gv Lb Lc S sgb sgc z| ≤ oscW (Dset Lb Lc S) x z := by
  have hb := abs_Gv_le Lb Lc S hsgb hsgc
  unfold oscW
  split_ifs with hc
  · constructor
    · have := hb y; have := hb x
      rw [abs_le] at *; constructor <;> linarith
    · have := hb y; have := hb z
      rw [abs_le] at *; constructor <;> linarith
  · push Not at hc
    by_cases hxz : x = z
    · subst hxz
      have : y = x := by rcases hy with h | h <;> linarith [h.1, h.2]
      subst this; simp
    · have hno := hc hxz
      have hconst : ∀ p q, min x z ≤ p → p ≤ q → q ≤ max x z →
          Gv Lb Lc S sgb sgc p = Gv Lb Lc S sgb sgc q := by
        intro p q hp hpq hq
        apply Gv_eq_of_no_D Lb Lc hpq
        intro d hd ⟨h1, h2⟩
        exact absurd (hno d hd (le_trans hp h1)) (not_lt.2 (le_trans h2 hq))
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := hconst x y (min_le_left _ _) h1 (le_trans h2 (le_max_right _ _))
        have e2 := hconst y z (le_trans (min_le_left _ _) h1) h2 (le_max_right _ _)
        exact ⟨by rw [← e1]; simp, by rw [e2]; simp⟩
      · have e1 := hconst z y (min_le_right _ _) h1 (le_trans h2 (le_max_left _ _))
        have e2 := hconst y x (le_trans (min_le_right _ _) h1) h2 (le_max_left _ _)
        exact ⟨by rw [e2]; simp, by rw [← e1]; simp⟩

lemma card_hit_le_two (n : ℕ) (w : ℕ → ℝ)
    (hw : (∀ t t', t ≤ t' → t' < n → w t ≤ w t') ∨ (∀ t t', t ≤ t' → t' < n → w t' ≤ w t))
    (d : ℝ) :
    ((range (n-1)).filter (fun t => w t ≠ w (t+1) ∧
      min (w t) (w (t+1)) ≤ d ∧ d ≤ max (w t) (w (t+1)))).card ≤ 2 := by
  set F := (range (n-1)).filter (fun t => w t ≠ w (t+1) ∧
      min (w t) (w (t+1)) ≤ d ∧ d ≤ max (w t) (w (t+1)))
  have hsplit := card_filter_add_card_filter_not (s := F) (fun t => w t = d)
  have hA : (F.filter (fun t => w t = d)).card ≤ 1 := by
    rw [card_le_one]
    have aux : ∀ a b, a ∈ F.filter (fun t => w t = d) → b ∈ F.filter (fun t => w t = d) →
        a < b → False := by
      intro a b ha hb hab
      simp only [F, mem_filter, mem_range] at ha hb
      have hb1 : b < n := by omega
      rcases hw with hm | hm
      · have h1 := hm a (a+1) (by omega) (by omega)
        have h2 := hm (a+1) b (by omega) hb1
        exact ha.1.2.1 (le_antisymm h1 (by linarith [ha.2, hb.2]))
      · have h1 := hm a (a+1) (by omega) (by omega)
        have h2 := hm (a+1) b (by omega) hb1
        exact ha.1.2.1 (le_antisymm (by linarith [ha.2, hb.2]) h1)
    intro a ha b hb
    rcases lt_trichotomy a b with h | h | h
    · exact (aux a b ha hb h).elim
    · exact h
    · exact (aux b a hb ha h).elim
  have hB : (F.filter (fun t => ¬ w t = d)).card ≤ 1 := by
    rw [card_le_one]
    have aux : ∀ a b, a ∈ F.filter (fun t => ¬ w t = d) → b ∈ F.filter (fun t => ¬ w t = d) →
        a < b → False := by
      intro a b ha hb hab
      simp only [F, mem_filter, mem_range] at ha hb
      have hb1 : b < n := by omega
      obtain ⟨⟨_, hne_a, hmin_a, hmax_a⟩, hda⟩ := ha
      obtain ⟨⟨_, hne_b, hmin_b, hmax_b⟩, hdb⟩ := hb
      rcases hw with hm | hm
      · have h1 := hm a (a+1) (by omega) (by omega)
        have h2 := hm (a+1) b (by omega) hb1
        have h3 := hm b (b+1) (by omega) (by omega)
        rw [max_eq_right h1] at hmax_a
        rw [min_eq_left h3] at hmin_b
        rw [max_eq_right h3] at hmax_b
        have : w b < d := lt_of_le_of_ne hmin_b hdb
        linarith
      · have h1 := hm a (a+1) (by omega) (by omega)
        have h2 := hm (a+1) b (by omega) hb1
        have h3 := hm b (b+1) (by omega) (by omega)
        rw [min_eq_right h1] at hmin_a
        rw [min_eq_right h3] at hmin_b
        rw [max_eq_left h3] at hmax_b
        have : d < w b := lt_of_le_of_ne hmax_b (Ne.symm hdb)
        linarith
    intro a ha b hb
    rcases lt_trichotomy a b with h | h | h
    · exact (aux a b ha hb h).elim
    · exact h
    · exact (aux b a hb ha h).elim
  omega

lemma sum_oscW_le (n : ℕ) (w : ℕ → ℝ)
    (hw : (∀ t t', t ≤ t' → t' < n → w t ≤ w t') ∨ (∀ t t', t ≤ t' → t' < n → w t' ≤ w t))
    (D : Finset ℝ) :
    ∑ t ∈ range (n-1), oscW D (w t) (w (t+1)) ≤ (4/3) * D.card := by
  have hterm : ∀ t ∈ range (n-1), oscW D (w t) (w (t+1)) ≤
      (2/3) * ∑ d ∈ D, (if w t ≠ w (t+1) ∧ min (w t) (w (t+1)) ≤ d ∧ d ≤ max (w t) (w (t+1))
        then (1:ℝ) else 0) := by
    intro t _
    unfold oscW
    split_ifs with hc
    · obtain ⟨hne, d, hd, h1, h2⟩ := hc
      have : (1:ℝ) ≤ ∑ d ∈ D, (if w t ≠ w (t+1) ∧ min (w t) (w (t+1)) ≤ d ∧
          d ≤ max (w t) (w (t+1)) then (1:ℝ) else 0) := by
        calc (1:ℝ) = (if w t ≠ w (t+1) ∧ min (w t) (w (t+1)) ≤ d ∧
              d ≤ max (w t) (w (t+1)) then (1:ℝ) else 0) := by rw [ite_eq_left ⟨hne, h1, h2⟩]
          _ ≤ _ := single_le_sum (f := fun d => (if w t ≠ w (t+1) ∧ min (w t) (w (t+1)) ≤ d ∧
              d ≤ max (w t) (w (t+1)) then (1:ℝ) else 0)) (fun _ _ => by split_ifs <;> norm_num) hd
      linarith
    · have : (0:ℝ) ≤ ∑ d ∈ D, (if w t ≠ w (t+1) ∧ min (w t) (w (t+1)) ≤ d ∧
          d ≤ max (w t) (w (t+1)) then (1:ℝ) else 0) :=
        sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      linarith
  calc ∑ t ∈ range (n-1), oscW D (w t) (w (t+1))
      ≤ ∑ t ∈ range (n-1), (2/3) * ∑ d ∈ D, (if w t ≠ w (t+1) ∧ min (w t) (w (t+1)) ≤ d ∧
          d ≤ max (w t) (w (t+1)) then (1:ℝ) else 0) := sum_le_sum hterm
    _ = (2/3) * ∑ d ∈ D, ∑ t ∈ range (n-1), (if w t ≠ w (t+1) ∧ min (w t) (w (t+1)) ≤ d ∧
          d ≤ max (w t) (w (t+1)) then (1:ℝ) else 0) := by rw [← mul_sum, sum_comm]
    _ ≤ (2/3) * ∑ d ∈ D, (2:ℝ) := by
        gcongr with d hd
        rw [sum_boole]
        exact_mod_cast card_hit_le_two n w hw d
    _ = (4/3) * D.card := by rw [sum_const, nsmul_eq_mul]; ring

end PartA

section Flags


open Classical in
lemma chain_aux (g : ℤ → ℝ) (hg : ∀ j j', j ≤ j' → g j' ≤ g j) (W : ℝ) (hW : ∀ j, g j ≤ W)
    (r : ℝ) (hr : 0 ≤ r) :
    ∀ J : Finset ℤ, (∀ j ∈ J, g j ≤ r * g (j-1)) → ∀ a ∈ J, (∀ x ∈ J, x ≤ a) →
      g a ≤ r ^ J.card * W := by
  intro J
  induction J using Finset.induction_on_max with
  | empty => intro _ a ha; simp at ha
  | insert b s hlt ih =>
    intro hs a ha hmax
    have hab : a = b := by
      rcases mem_insert.1 ha with h | h
      · exact h
      · exact absurd (hmax b (mem_insert_self _ _)) (not_le.2 (hlt a h))
    subst hab
    have hbs : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    rw [card_insert_of_notMem hbs]
    have h1 := hs a (mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [card_empty, zero_add, pow_one]
      calc g a ≤ r * g (a-1) := h1
        _ ≤ r * W := mul_le_mul_of_nonneg_left (hW _) hr
    · have hm := ih (fun j hj => hs j (mem_insert_of_mem hj)) (s.max' hne) (s.max'_mem hne)
        (fun x hx => s.le_max' x hx)
      have hma : s.max' hne ≤ a - 1 := by have := hlt _ (s.max'_mem hne); omega
      calc g a ≤ r * g (a-1) := h1
        _ ≤ r * g (s.max' hne) := mul_le_mul_of_nonneg_left (hg _ _ hma) hr
        _ ≤ r * (r ^ s.card * W) := mul_le_mul_of_nonneg_left hm hr
        _ = r ^ (s.card + 1) * W := by ring

open Classical in
lemma chain_bound (g : ℤ → ℝ) (hg : ∀ j j', j ≤ j' → g j' ≤ g j) (W : ℝ) (hW : ∀ j, g j ≤ W)
    (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) (J : Finset ℤ) (hJ : J.Nonempty)
    (hJs : ∀ j ∈ J, θ ≤ g (j - 1) ∧ g j ≤ r * g (j - 1)) :
    θ ≤ r ^ (J.card - 1) * W := by
  have ha : J.max' hJ ∈ J := J.max'_mem hJ
  have hcard : J.card = (J.erase (J.max' hJ)).card + 1 := (card_erase_add_one ha).symm
  rcases (J.erase (J.max' hJ)).eq_empty_or_nonempty with hs | hne
  · rw [hcard, hs]; simp only [card_empty, zero_add, Nat.sub_self, pow_zero, one_mul]
    exact (hJs _ ha).1.trans (hW _)
  · have hmJ : (J.erase (J.max' hJ)).max' hne ∈ J := mem_of_mem_erase (max'_mem _ hne)
    have hma : (J.erase (J.max' hJ)).max' hne < J.max' hJ :=
      lt_of_le_of_ne (J.le_max' _ hmJ) (ne_of_mem_erase (max'_mem _ hne))
    have hm := chain_aux g hg W hW r hr (J.erase (J.max' hJ))
      (fun j hj => (hJs j (mem_of_mem_erase hj)).2) _ (max'_mem _ hne)
      (fun x hx => le_max' _ x hx)
    rw [hcard, Nat.add_sub_cancel]
    calc θ ≤ g (J.max' hJ - 1) := (hJs _ ha).1
      _ ≤ g ((J.erase (J.max' hJ)).max' hne) := hg _ _ (by omega)
      _ ≤ _ := hm

open Classical in
lemma card_le_of_chain (g : ℤ → ℝ) (hg : ∀ j j', j ≤ j' → g j' ≤ g j) (W : ℝ)
    (hW : ∀ j, g j ≤ W) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) (K : ℕ) (hW0 : 0 ≤ W)
    (hK : r ^ K * W < θ) (J : Finset ℤ)
    (hJs : ∀ j ∈ J, θ ≤ g (j - 1) ∧ g j ≤ r * g (j - 1)) : J.card ≤ K := by
  by_contra hc
  push Not at hc
  have hJ : J.Nonempty := card_pos.1 (by omega)
  have h1 := chain_bound g hg W hW r hr θ J hJ hJs
  have h2 : r ^ (J.card - 1) ≤ r ^ K := pow_le_pow_of_le_one hr hr1 (by omega)
  have h3 : r ^ (J.card - 1) * W ≤ r ^ K * W := mul_le_mul_of_nonneg_right h2 hW0
  linarith

open Classical in
lemma card_le_of_chain_log (g : ℤ → ℝ) (hg : ∀ j j', j ≤ j' → g j' ≤ g j) (W : ℝ)
    (hW : ∀ j, g j ≤ W) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (θ : ℝ) (hθ : 0 < θ) (hθW : θ ≤ W)
    (J : Finset ℤ) (hJs : ∀ j ∈ J, θ ≤ g (j - 1) ∧ g j ≤ (1 - τ) * g (j - 1)) :
    (J.card : ℝ) ≤ 1 + Real.log (W / θ) / τ := by
  have hW0 : 0 < W := lt_of_lt_of_le hθ hθW
  have hlog0 : 0 ≤ Real.log (W / θ) := Real.log_nonneg (by rw [le_div_iff₀ hθ]; linarith)
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp only [card_empty, Nat.cast_zero]; have := div_nonneg hlog0 hτ0.le; linarith
  have h1 := chain_bound g hg W hW (1 - τ) (by linarith) θ J hJ hJs
  set m := J.card - 1 with hm
  have hJc : (J.card : ℝ) = m + 1 := by
    have : 1 ≤ J.card := card_pos.2 hJ
    rw [hm, Nat.cast_sub this]; push_cast; ring
  have h2 : (1 - τ) ^ m ≤ Real.exp (-τ) ^ m :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-τ)]) m
  rw [← Real.exp_natCast_mul] at h2
  have h3 : θ / W ≤ Real.exp (m * (-τ)) := by
    rw [div_le_iff₀ hW0]; nlinarith
  have h4 : Real.log (θ / W) ≤ m * (-τ) := (Real.log_le_iff_le_exp (div_pos hθ hW0)).2 h3
  have h5 : Real.log (W / θ) = - Real.log (θ / W) := by
    rw [← Real.log_inv, inv_div]
  have h6 : (m:ℝ) * τ ≤ Real.log (W / θ) := by linarith
  have h7 : (m:ℝ) ≤ Real.log (W / θ) / τ := by rw [le_div_iff₀ hτ0]; linarith
  linarith

section tree


variable {ι : Type*}

open Classical in
/-- The btw given by `min a b ≤ u ∧ u < max a b`. -/
def Btw (a b u : ℝ) : Prop := min a b ≤ u ∧ u < max a b

open Classical in
lemma btw_iff {a b u : ℝ} : Btw a b u ↔ (a ≤ u ∧ u < b) ∨ (b ≤ u ∧ u < a) := by
  unfold Btw
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · exact Or.inl
    · rintro (hu | hu)
      · exact hu
      · exfalso; linarith [hu.1, hu.2]
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · exact Or.inr
    · rintro (hu | hu)
      · exfalso; linarith [hu.1, hu.2]
      · exact hu

open Classical in
lemma btw_symm {a b u : ℝ} : Btw a b u ↔ Btw b a u := by
  unfold Btw; rw [min_comm, max_comm]

open Classical in
lemma not_btw_self (a u : ℝ) : ¬ Btw a a u := by
  rw [btw_iff]; rintro (h | h) <;> linarith [h.1, h.2]

open Classical in
lemma btw_tri {a b c u : ℝ} (h : Btw a c u) : Btw a b u ∨ Btw b c u := by
  rw [btw_iff] at h; rw [btw_iff, btw_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hb : b ≤ u
    · exact Or.inr (Or.inl ⟨hb, h2⟩)
    · push Not at hb; exact Or.inl (Or.inl ⟨h1, hb⟩)
  · by_cases hb : b ≤ u
    · exact Or.inl (Or.inr ⟨hb, h2⟩)
    · push Not at hb; exact Or.inr (Or.inr ⟨h1, hb⟩)

variable (μ : ι → ℝ) (H : Finset ι) (p : ι → ℝ)

open Classical in
/-- The vals given by `H.image p`. -/
noncomputable def Vals : Finset ℝ := H.image p

open Classical in
/--
The filtered set `(Vals H p).filter (fun u => ∃ w ∈ Vals H p, u < w)` used by
`Lemma4_1Proof`.
-/
noncomputable def Cuts : Finset ℝ := (Vals H p).filter (fun u => ∃ w ∈ Vals H p, u < w)

open Classical in
/--
The filtered set `if h : ((Vals H p).filter (fun w => u < w)).Nonempty then ((Vals H
p).filter (fun w => u < w)).min' h else u` used by `Lemma4_1Proof`.
-/
noncomputable def nxt (u : ℝ) : ℝ :=
  if h : ((Vals H p).filter (fun w => u < w)).Nonempty then
    ((Vals H p).filter (fun w => u < w)).min' h else u

open Classical in
/-- The gap given by `nxt H p u - u`. -/
noncomputable def gap (u : ℝ) : ℝ := nxt H p u - u

open Classical in
lemma nxt_spec {u : ℝ} (hu : u ∈ Cuts H p) :
    nxt H p u ∈ Vals H p ∧ u < nxt H p u ∧ ∀ w ∈ Vals H p, u < w → nxt H p u ≤ w := by
  have hne : ((Vals H p).filter (fun w => u < w)).Nonempty := by
    obtain ⟨-, w, hw, huw⟩ := mem_filter.1 hu
    exact ⟨w, mem_filter.2 ⟨hw, huw⟩⟩
  have hmem := min'_mem _ hne
  rw [nxt, dite_eq_left hne]
  exact ⟨(mem_filter.1 hmem).1, (mem_filter.1 hmem).2,
    fun w hw huw => min'_le _ _ (mem_filter.2 ⟨hw, huw⟩)⟩

open Classical in
lemma gap_pos {u : ℝ} (hu : u ∈ Cuts H p) : 0 < gap H p u := by
  have := (nxt_spec H p hu).2.1; unfold gap; linarith

open Classical in
lemma mem_vals {R : ι} (hR : R ∈ H) : p R ∈ Vals H p := mem_image_of_mem p hR

open Classical in
lemma mem_cuts {R Q : ι} (hR : R ∈ H) (hQ : Q ∈ H) (h : p R < p Q) : p R ∈ Cuts H p :=
  mem_filter.2 ⟨mem_vals H p hR, p Q, mem_vals H p hQ, h⟩

open Classical in
/-- The bef given by `gap H p u' < gap H p u ∨ (gap H p u = gap H p u' ∧ u < u')`. -/
def Bef (u u' : ℝ) : Prop := gap H p u' < gap H p u ∨ (gap H p u = gap H p u' ∧ u < u')

open Classical in
lemma bef_irrefl (u : ℝ) : ¬ Bef H p u u := by
  unfold Bef; rintro (h | h)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h.2

open Classical in
lemma bef_trans {u u' u'' : ℝ} (h1 : Bef H p u u') (h2 : Bef H p u' u'') : Bef H p u u'' := by
  unfold Bef at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right; exact ⟨h1.trans h2, h1'.trans h2'⟩

open Classical in
lemma bef_total {u u' : ℝ} (h : u ≠ u') : Bef H p u u' ∨ Bef H p u' u := by
  unfold Bef
  rcases lt_trichotomy (gap H p u) (gap H p u') with hg | hg | hg
  · right; left; exact hg
  · rcases lt_or_gt_of_ne h with hu | hu
    · left; right; exact ⟨hg, hu⟩
    · right; right; exact ⟨hg.symm, hu⟩
  · left; left; exact hg

open Classical in
/-- The filtered set `((Cuts H p).filter (fun u' => Bef H p u' u)).card` used by `Lemma4_1Proof`. -/
noncomputable def rank (u : ℝ) : ℕ := ((Cuts H p).filter (fun u' => Bef H p u' u)).card

open Classical in
lemma rank_lt_of_bef {u u' : ℝ} (hu : u ∈ Cuts H p) (h : Bef H p u u') :
    rank H p u < rank H p u' := by
  unfold rank
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, mem_filter.2 ⟨hu, h⟩, fun h' => bef_irrefl H p u (mem_filter.1 h').2⟩
  · intro w hw
    rw [mem_filter] at hw ⊢
    exact ⟨hw.1, bef_trans H p hw.2 h⟩

open Classical in
lemma rank_inj {u u' : ℝ} (hu : u ∈ Cuts H p) (hu' : u' ∈ Cuts H p)
    (h : rank H p u = rank H p u') : u = u' := by
  by_contra hne
  rcases bef_total H p hne with h1 | h1
  · exact absurd h (ne_of_lt (rank_lt_of_bef H p hu h1))
  · exact absurd h (ne_of_gt (rank_lt_of_bef H p hu' h1))

open Classical in
lemma gap_anti_rank {u u' : ℝ} (hu' : u' ∈ Cuts H p)
    (h : rank H p u ≤ rank H p u') : gap H p u' ≤ gap H p u := by
  by_cases he : u = u'
  · rw [he]
  rcases bef_total H p he with h1 | h1
  · rcases h1 with h1 | h1
    · exact h1.le
    · exact h1.1.symm.le
  · exact absurd h (not_le.2 (rank_lt_of_bef H p hu' h1))

open Classical in
lemma rank_lt_card {u : ℝ} (hu : u ∈ Cuts H p) : rank H p u < H.card := by
  have h1 : rank H p u < (Cuts H p).card := by
    unfold rank
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨u, hu, fun h' => bef_irrefl H p u (mem_filter.1 h').2⟩
  have h2 : (Cuts H p).card ≤ H.card := (card_filter_le _ _).trans card_image_le
  omega

open Classical in
/--
The filtered set `H.filter (fun R' => ∀ u ∈ Cuts H p, Btw (p R) (p R') u → k ≤ rank H p u)`
used by `Lemma4_1Proof`.
-/
noncomputable def clu (R : ι) (k : ℕ) : Finset ι :=
  H.filter (fun R' => ∀ u ∈ Cuts H p, Btw (p R) (p R') u → k ≤ rank H p u)

open Classical in
lemma clu_anti (R : ι) {k k' : ℕ} (h : k ≤ k') : clu H p R k' ⊆ clu H p R k := by
  intro R' hR'
  rw [clu, mem_filter] at hR' ⊢
  exact ⟨hR'.1, fun u hu hb => h.trans (hR'.2 u hu hb)⟩

open Classical in
lemma mem_clu_self {R : ι} (hR : R ∈ H) (k : ℕ) : R ∈ clu H p R k := by
  rw [clu, mem_filter]; exact ⟨hR, fun u _ hb => absurd hb (not_btw_self _ _)⟩

open Classical in
lemma clu_eq {P Q : ι} {k : ℕ} (h : ∀ u ∈ Cuts H p, Btw (p P) (p Q) u → k ≤ rank H p u) :
    clu H p P k = clu H p Q k := by
  ext R
  simp only [clu, mem_filter]
  constructor
  · rintro ⟨hR, hP⟩
    refine ⟨hR, fun u hu hb => ?_⟩
    rcases btw_tri (b := p P) hb with h1 | h1
    · exact h u hu (btw_symm.1 h1)
    · exact hP u hu h1
  · rintro ⟨hR, hQ⟩
    refine ⟨hR, fun u hu hb => ?_⟩
    rcases btw_tri (b := p Q) hb with h1 | h1
    · exact h u hu h1
    · exact hQ u hu h1

open Classical in
lemma clu_disj {P Q : ι} {u : ℝ} (hu : u ∈ Cuts H p) (hb : Btw (p P) (p Q) u) :
    Disjoint (clu H p P (rank H p u + 1)) (clu H p Q (rank H p u + 1)) := by
  rw [disjoint_left]
  intro R hR1 hR2
  rw [clu, mem_filter] at hR1 hR2
  rcases btw_tri (b := p R) hb with h | h
  · have := hR1.2 u hu h; omega
  · have := hR2.2 u hu (btw_symm.1 h); omega

open Classical in
lemma span_le_sum : ∀ (N : ℕ) (a z : ℝ), a ∈ Vals H p → z ∈ Vals H p → a ≤ z →
    ((Vals H p).filter (fun w => a ≤ w ∧ w < z)).card ≤ N →
    z - a ≤ ∑ u ∈ (Cuts H p).filter (fun u => a ≤ u ∧ u < z), gap H p u := by
  intro N
  induction N with
  | zero =>
    intro a z ha hz haz hc
    have : a = z := by
      by_contra hne
      have hlt : a < z := lt_of_le_of_ne haz hne
      have hm : a ∈ (Vals H p).filter (fun w => a ≤ w ∧ w < z) := mem_filter.2 ⟨ha, le_rfl, hlt⟩
      have := card_pos.2 ⟨a, hm⟩
      omega
    subst this
    simp only [sub_self]
    exact sum_nonneg (fun u hu => (gap_pos H p (mem_filter.1 hu).1).le)
  | succ N ih =>
    intro a z ha hz haz hc
    rcases haz.lt_or_eq with hlt | heq
    · have haC : a ∈ Cuts H p := mem_filter.2 ⟨ha, z, hz, hlt⟩
      obtain ⟨hn1, hn2, hn3⟩ := nxt_spec H p haC
      have hnz : nxt H p a ≤ z := hn3 z hz hlt
      have hc' : ((Vals H p).filter (fun w => nxt H p a ≤ w ∧ w < z)).card ≤ N := by
        have hsub : (Vals H p).filter (fun w => nxt H p a ≤ w ∧ w < z) ⊂
            (Vals H p).filter (fun w => a ≤ w ∧ w < z) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨a, mem_filter.2 ⟨ha, le_rfl, hlt⟩, fun h => ?_⟩
            have := (mem_filter.1 h).2.1; linarith
          · intro w hw; rw [mem_filter] at hw ⊢; exact ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩
        have := card_lt_card hsub; omega
      have hih := ih (nxt H p a) z hn1 hz hnz hc'
      have hna : a ∉ (Cuts H p).filter (fun u => nxt H p a ≤ u ∧ u < z) := fun h => by
        have := (mem_filter.1 h).2.1; linarith
      have hsub : insert a ((Cuts H p).filter (fun u => nxt H p a ≤ u ∧ u < z)) ⊆
          (Cuts H p).filter (fun u => a ≤ u ∧ u < z) := by
        intro w hw
        rw [mem_insert] at hw
        rcases hw with rfl | hw
        · exact mem_filter.2 ⟨haC, le_rfl, hlt⟩
        · rw [mem_filter] at hw ⊢; exact ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩
      have hsplit := sum_le_sum_of_subset_of_nonneg (f := gap H p) hsub
        (fun u hu _ => (gap_pos H p (mem_filter.1 hu).1).le)
      rw [sum_insert hna] at hsplit
      have hg : gap H p a = nxt H p a - a := rfl
      linarith
    · subst heq; simp only [sub_self]
      exact sum_nonneg (fun u hu => (gap_pos H p (mem_filter.1 hu).1).le)

open Classical in
lemma sep_cut {P Q : ι} (hP : P ∈ H) (hQ : Q ∈ H) (hpq : p P < p Q) :
    ∃ u ∈ Cuts H p, p P ≤ u ∧ u < p Q ∧
      (∀ u' ∈ Cuts H p, Btw (p P) (p Q) u' → rank H p u ≤ rank H p u') ∧
      p Q - p P ≤ H.card * gap H p u ∧ gap H p u ≤ p Q - p P := by
  set C := (Cuts H p).filter (fun u => Btw (p P) (p Q) u) with hC
  have hPC : p P ∈ C := mem_filter.2 ⟨mem_cuts H p hP hQ hpq, btw_iff.2 (Or.inl ⟨le_rfl, hpq⟩)⟩
  obtain ⟨u, hu, hmin⟩ := C.exists_min_image (rank H p) ⟨_, hPC⟩
  rw [mem_filter] at hu
  have hb := btw_iff.1 hu.2
  have hb' : p P ≤ u ∧ u < p Q := by
    rcases hb with hb | hb
    · exact hb
    · exfalso; linarith [hb.1, hb.2]
  have hmin' : ∀ u' ∈ Cuts H p, Btw (p P) (p Q) u' → rank H p u ≤ rank H p u' :=
    fun u' hu' hb'' => hmin u' (mem_filter.2 ⟨hu', hb''⟩)
  refine ⟨u, hu.1, hb'.1, hb'.2, hmin', ?_, ?_⟩
  · have hspan := span_le_sum H p _ (p P) (p Q) (mem_vals H p hP) (mem_vals H p hQ) hpq.le le_rfl
    set D := (Cuts H p).filter (fun u => p P ≤ u ∧ u < p Q) with hD
    have hle : ∀ u' ∈ D, gap H p u' ≤ gap H p u := by
      intro u' hu'
      rw [mem_filter] at hu'
      exact gap_anti_rank H p hu'.1 (hmin' u' hu'.1 (btw_iff.2 (Or.inl hu'.2)))
    have hDc : (D.card : ℝ) ≤ H.card := by
      have : D.card ≤ H.card := (card_filter_le _ _).trans
          ((card_filter_le _ _).trans card_image_le)
      exact_mod_cast this
    calc p Q - p P ≤ ∑ u' ∈ D, gap H p u' := hspan
      _ ≤ ∑ u' ∈ D, gap H p u := sum_le_sum hle
      _ = D.card * gap H p u := by rw [sum_const, nsmul_eq_mul]
      _ ≤ H.card * gap H p u := mul_le_mul_of_nonneg_right hDc (gap_pos H p hu.1).le
  · have := (nxt_spec H p hu.1).2.2 (p Q) (mem_vals H p hQ) hb'.2
    unfold gap; linarith [hb'.1]
open Classical in
/-- The lsg t given by `if ∃ u ∈ Cuts H p, rank H p u = k ∧ p R ≤ u then -1 else 1`. -/
noncomputable def lsgT (R : ι) (k : ℕ) : ℝ :=
  if ∃ u ∈ Cuts H p, rank H p u = k ∧ p R ≤ u then -1 else 1

open Classical in
lemma abs_lsgT_le (R : ι) (k : ℕ) : |lsgT H p R k| ≤ 1 := by
  unfold lsgT; split_ifs <;> norm_num

open Classical in
/--
The lev t given by `if h : ∃ u ∈ Cuts H p, rank H p u = k then -Int.log 2 (gap H p h.choose)
else 0`.
-/
noncomputable def levT (k : ℕ) : ℤ :=
  if h : ∃ u ∈ Cuts H p, rank H p u = k then -Int.log 2 (gap H p h.choose) else 0

open Classical in
lemma levT_eq {u : ℝ} (hu : u ∈ Cuts H p) : levT H p (rank H p u) = -Int.log 2 (gap H p u) := by
  have h : ∃ u' ∈ Cuts H p, rank H p u' = rank H p u := ⟨u, hu, rfl⟩
  unfold levT
  rw [dite_eq_left h]
  have := rank_inj H p h.choose_spec.1 hu h.choose_spec.2
  rw [this]

open Classical in
lemma levT_mono {k k' : ℕ} (hk : ∃ u ∈ Cuts H p, rank H p u = k)
    (hk' : ∃ u ∈ Cuts H p, rank H p u = k') (h : k ≤ k') : levT H p k ≤ levT H p k' := by
  obtain ⟨u, hu, rfl⟩ := hk
  obtain ⟨u', hu', rfl⟩ := hk'
  rw [levT_eq H p hu, levT_eq H p hu']
  have := Int.log_mono_right (b := 2) (gap_pos H p hu') (gap_anti_rank H p hu' h)
  omega

open Classical in
/-- The numerical sep at used in the lemma4 1 proof estimate. -/
def SepAt (P Q : ι) (r : ℕ) : Prop :=
  (∀ k ≤ r, clu H p P k = clu H p Q k) ∧ Disjoint (clu H p P (r+1)) (clu H p Q (r+1)) ∧
    (∃ u ∈ Cuts H p, rank H p u = r) ∧ lsgT H p P r = -1 ∧ lsgT H p Q r = 1 ∧
    ∀ k < r, lsgT H p P k = lsgT H p Q k

open Classical in
theorem sepAt_of_lt {P Q : ι} (hP : P ∈ H) (hQ : Q ∈ H) (hpq : p P < p Q) :
    ∃ u ∈ Cuts H p, SepAt H p P Q (rank H p u) ∧
      p Q - p P ≤ H.card * gap H p u ∧ gap H p u ≤ p Q - p P := by
  obtain ⟨u, hu, h1, h2, hmin, hg1, hg2⟩ := sep_cut H p hP hQ hpq
  have hb : Btw (p P) (p Q) u := btw_iff.2 (Or.inl ⟨h1, h2⟩)
  refine ⟨u, hu, ⟨fun k hk => clu_eq H p (fun u' hu' hb' => hk.trans (hmin u' hu' hb')),
    clu_disj H p hu hb, ⟨u, hu, rfl⟩, ?_, ?_, ?_⟩, hg1, hg2⟩
  · unfold lsgT; rw [ite_eq_left ⟨u, hu, rfl, h1⟩]
  · unfold lsgT; rw [ite_eq_right]
    rintro ⟨u', hu', hr, hle⟩
    have := rank_inj H p hu' hu hr
    subst this; linarith
  · intro k hk
    have e : (∃ u' ∈ Cuts H p, rank H p u' = k ∧ p P ≤ u') ↔
        (∃ u' ∈ Cuts H p, rank H p u' = k ∧ p Q ≤ u') := by
      constructor
      · rintro ⟨u', hu', hr, hle⟩
        refine ⟨u', hu', hr, ?_⟩
        by_contra hlt; push Not at hlt
        have := hmin u' hu' (btw_iff.2 (Or.inl ⟨hle, hlt⟩))
        omega
      · rintro ⟨u', hu', hr, hle⟩
        exact ⟨u', hu', hr, by linarith⟩
    unfold lsgT
    by_cases hc : ∃ u' ∈ Cuts H p, rank H p u' = k ∧ p P ≤ u'
    · rw [ite_eq_left hc, ite_eq_left (e.1 hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (e.2 h))]

open Classical in
/-- The sum over `R' ∈ clu H p R k` of `μ R'`. -/
noncomputable def gm (R : ι) (k : ℕ) : ℝ := ∑ R' ∈ clu H p R k, μ R'

open Classical in
lemma gm_anti (hμ : ∀ i, 0 ≤ μ i) (R : ι) {k k' : ℕ} (h : k ≤ k') :
    gm μ H p R k' ≤ gm μ H p R k :=
  sum_le_sum_of_subset_of_nonneg (clu_anti H p R h) (fun i _ _ => hμ i)

open Classical in
variable [Fintype ι] in
open Classical in
lemma gm_le (hμ : ∀ i, 0 ≤ μ i) (R : ι) (k : ℕ) : gm μ H p R k ≤ ∑ i, μ i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hμ i)

open Classical in
lemma le_gm (hμ : ∀ i, 0 ≤ μ i) {R : ι} (hR : R ∈ H) (k : ℕ) : μ R ≤ gm μ H p R k :=
  single_le_sum (f := μ) (fun i _ => hμ i) (mem_clu_self H p hR k)

open Classical in
lemma gm_nonneg (hμ : ∀ i, 0 ≤ μ i) (R : ι) (k : ℕ) : 0 ≤ gm μ H p R k :=
  sum_nonneg (fun i _ => hμ i)

open Classical in
lemma gm_split (hμ : ∀ i, 0 ≤ μ i) {P Q : ι} {r : ℕ} (h0 : clu H p P r = clu H p Q r)
    (hd : Disjoint (clu H p P (r + 1)) (clu H p Q (r + 1))) :
    gm μ H p P (r+1) + gm μ H p Q (r+1) ≤ gm μ H p P r := by
  unfold gm
  rw [← sum_union hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ i)
  intro R hR
  rcases mem_union.1 hR with hR | hR
  · exact clu_anti H p P (Nat.le_succ r) hR
  · rw [h0]; exact clu_anti H p Q (Nat.le_succ r) hR

open Classical in
lemma cut_of_drop (hμ : ∀ i, 0 ≤ μ i) {R : ι} {k : ℕ} (h : gm μ H p R (k + 1) < gm μ H p R k) :
    ∃ u ∈ Cuts H p, rank H p u = k := by
  have hne : ¬ clu H p R k ⊆ clu H p R (k+1) := by
    intro hsub
    have := sum_le_sum_of_subset_of_nonneg (f := μ) hsub (fun i _ _ => hμ i)
    unfold gm at h; linarith
  rw [not_subset] at hne
  obtain ⟨R', h1, h2⟩ := hne
  rw [clu, mem_filter] at h1 h2
  push Not at h2
  obtain ⟨u, hu, hb, hlt⟩ := h2 h1.1
  exact ⟨u, hu, le_antisymm (by omega) (h1.2 u hu hb)⟩

open Classical in
/-- The weight t given by `gm μ H p R (k+1) ≤ (1 - τ) * gm μ H p R k`. -/
def sigT (τ : ℝ) (R : ι) (k : ℕ) : Prop := gm μ H p R (k+1) ≤ (1 - τ) * gm μ H p R k

open Classical in
/-- The dig t given by `gm μ H p R (k+1) < τ * gm μ H p R k`. -/
def digT (τ : ℝ) (R : ι) (k : ℕ) : Prop := gm μ H p R (k+1) < τ * gm μ H p R k

open Classical in
lemma sigT_of_digT (hμ : ∀ i, 0 ≤ μ i) {τ : ℝ} (hτ : τ ≤ 1 / 2) {R : ι} {k : ℕ}
    (h : digT μ H p τ R k) : sigT μ H p τ R k := by
  unfold digT at h; unfold sigT
  have := gm_nonneg μ H p hμ R k
  nlinarith

open Classical in
lemma cut_of_sigT (hμ : ∀ i, 0 ≤ μ i) {τ : ℝ} (hτ : 0 < τ) {R : ι} (hR : R ∈ H) (hRμ : 0 < μ R)
    {k : ℕ} (h : sigT μ H p τ R k) : ∃ u ∈ Cuts H p, rank H p u = k := by
  apply cut_of_drop μ H p hμ (R := R)
  have := le_gm μ H p hμ hR k
  unfold sigT at h
  nlinarith

open Classical in
lemma sigT_congr {P Q : ι} {k : ℕ} (τ : ℝ) (h0 : clu H p P k = clu H p Q k)
    (h1 : clu H p P (k + 1) = clu H p Q (k + 1)) :
    (sigT μ H p τ P k ↔ sigT μ H p τ Q k) ∧ (digT μ H p τ P k ↔ digT μ H p τ Q k) := by
  unfold sigT digT gm; rw [h0, h1]; exact ⟨Iff.rfl, Iff.rfl⟩

open Classical in
variable [Fintype ι] in
open Classical in
lemma card_digT_le (hμ : ∀ i, 0 ≤ μ i) {τ θ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (K : ℕ)
    (hK : τ ^ K * (∑ i, μ i) < θ) {R : ι} (hR : R ∈ H) (hθR : θ ≤ μ R) (J : Finset ℕ)
    (hJ : ∀ k ∈ J, digT μ H p τ R k) : J.card ≤ K := by
  have h := card_le_of_chain (fun j : ℤ => gm μ H p R j.toNat)
    (fun j j' h => gm_anti μ H p hμ R (Int.toNat_le_toNat h)) _
    (fun j => gm_le μ H p hμ R _) τ hτ0 hτ1 θ K (sum_nonneg fun i _ => hμ i) hK
    (J.image (fun k : ℕ => (k:ℤ) + 1)) (by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
      have e1 : ((k:ℤ) + 1 - 1).toNat = k := by omega
      have e2 : ((k:ℤ) + 1).toNat = k + 1 := by omega
      simp only [e1, e2]
      exact ⟨hθR.trans (le_gm μ H p hμ hR k), (hJ k hk).le⟩)
  rwa [card_image_of_injective _ (fun a b h => by simpa using h)] at h

open Classical in
variable [Fintype ι] in
open Classical in
lemma card_sigT_le (hμ : ∀ i, 0 ≤ μ i) {τ θ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hθ : 0 < θ)
    (hθW : θ ≤ ∑ i, μ i) {R : ι} (hR : R ∈ H) (hθR : θ ≤ μ R) (J : Finset ℕ)
    (hJ : ∀ k ∈ J, sigT μ H p τ R k) :
    (J.card : ℝ) ≤ 1 + Real.log ((∑ i, μ i) / θ) / τ := by
  have h := card_le_of_chain_log (fun j : ℤ => gm μ H p R j.toNat)
    (fun j j' h => gm_anti μ H p hμ R (Int.toNat_le_toNat h)) _
    (fun j => gm_le μ H p hμ R _) τ hτ0 hτ1 θ hθ hθW
    (J.image (fun k : ℕ => (k:ℤ) + 1)) (by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
      have e1 : ((k:ℤ) + 1 - 1).toNat = k := by omega
      have e2 : ((k:ℤ) + 1).toNat = k + 1 := by omega
      simp only [e1, e2]
      exact ⟨hθR.trans (le_gm μ H p hμ hR k), hJ k hk⟩)
  rwa [card_image_of_injective _ (fun a b h => by simpa using h)] at h

end tree

open Classical in
lemma key_close {db dc gb gc vv : ℝ} {m : ℕ} (hm : 0 < m) (hv : 0 < vv)
    (hdc : dc = vv * db) (hgb1 : db ≤ m * gb) (hgb2 : gb ≤ db) (hgc1 : dc ≤ m * gc)
    (hgc2 : gc ≤ dc) (hgb : 0 < gb) (hgc : 0 < gc) :
    |(-Int.log 2 gb) - (-Int.log 2 gc + Int.log 2 vv)| ≤ (Nat.log 2 m : ℤ) + 2 := by
  set A : ℕ := Nat.log 2 m + 1 with hA
  have hmA : (m:ℝ) < (2:ℝ)^(A:ℤ) := by
    have : m < 2 ^ A := Nat.lt_pow_succ_log_self (by norm_num) m
    rw [zpow_natCast]; exact_mod_cast this
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hb1 := zpow_log_le hgb
  have hb2 := lt_zpow_log_succ gb
  have hc1 := zpow_log_le hgc
  have hc2 := lt_zpow_log_succ gc
  have hi1 := zpow_log_le hv
  have hi2 := lt_zpow_log_succ vv
  have e1 : (2:ℝ)^(Int.log 2 vv + Int.log 2 gb) < (2:ℝ)^((A:ℤ) + (Int.log 2 gc + 1)) := by
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]
    calc (2:ℝ)^(Int.log 2 vv) * 2^(Int.log 2 gb) ≤ vv * gb :=
          mul_le_mul hi1 hb1 (two_zpow_pos _).le hv.le
      _ ≤ vv * db := mul_le_mul_of_nonneg_left hgb2 hv.le
      _ = dc := hdc.symm
      _ ≤ m * gc := hgc1
      _ < 2^(A:ℤ) * 2^(Int.log 2 gc + 1) := mul_lt_mul'' hmA hc2 hm0.le hgc.le
  have e2 : (2:ℝ)^(Int.log 2 gc) <
      (2:ℝ)^((Int.log 2 vv + 1) + ((A:ℤ) + (Int.log 2 gb + 1))) := by
    rw [zpow_add₀ two_ne_zero (Int.log 2 vv + 1) ((A:ℤ) + (Int.log 2 gb + 1)),
      zpow_add₀ two_ne_zero (A:ℤ) (Int.log 2 gb + 1)]
    calc (2:ℝ)^(Int.log 2 gc) ≤ gc := hc1
      _ ≤ dc := hgc2
      _ = vv * db := hdc
      _ ≤ vv * (m * gb) := mul_le_mul_of_nonneg_left hgb1 hv.le
      _ < 2^(Int.log 2 vv + 1) * (2^(A:ℤ) * 2^(Int.log 2 gb + 1)) :=
          mul_lt_mul'' hi2 (mul_lt_mul'' hmA hb2 hm0.le hgb.le) hv.le (by positivity)
  have f1 := two_zpow_lt_iff.1 e1
  have f2 := two_zpow_lt_iff.1 e2
  rw [abs_le]; constructor <;> omega

end Flags

section Chains


section tsys

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n)

open Classical in
/-- The s n given by `if h : t < n then T.s ⟨t, h⟩ else 0`. -/
noncomputable def sN (t : ℕ) : ℝ := if h : t < n then T.s ⟨t, h⟩ else 0
open Classical in
/-- The a n given by `if h : t < n then T.a ⟨t, h⟩ else 0`. -/
noncomputable def aN (t : ℕ) : ℝ := if h : t < n then T.a ⟨t, h⟩ else 0
open Classical in
/-- The kn given by `if h : t < n then T.markedSet ⟨t, h⟩ else ∅`. -/
noncomputable def KN (t : ℕ) : Finset ι := if h : t < n then T.markedSet ⟨t, h⟩ else ∅
open Classical in
/-- The ln given by `(KN T) t \ (KN T) (t+1)`. -/
noncomputable def LN (t : ℕ) : Finset ι := (KN T) t \ (KN T) (t+1)
open Classical in
/-- The gn given by `(KN T) (t+1) \ (KN T) t`. -/
noncomputable def GN (t : ℕ) : Finset ι := (KN T) (t+1) \ (KN T) t
open Classical in
/-- The dn given by `T.mass ((LN T) t)`. -/
noncomputable def DN (t : ℕ) : ℝ := T.mass ((LN T) t)
open Classical in
/-- The em given by `if P ∈ (LN T) t ∧ Q ∈ (GN T) t then T.μ P * T.μ Q / (DN T) t else 0`. -/
noncomputable def em (t : ℕ) (P Q : ι) : ℝ :=
  if P ∈ (LN T) t ∧ Q ∈ (GN T) t then T.μ P * T.μ Q / (DN T) t else 0
open Classical in
/-- The sstar given by `(T.y Q - T.y P) / (T.x Q - T.x P)`. -/
noncomputable def sstar (P Q : ι) : ℝ := (T.y Q - T.y P) / (T.x Q - T.x P)

variable {T}

open Classical in
omit [DecidableEq ι] in
lemma mem_KN {t : ℕ} (ht : t < n) (P : ι) :
    P ∈ (KN T) t ↔ (aN T) t < (sN T) t * T.x P - T.y P := by
  simp [KN, aN, sN, ht, TSys.markedSet, TSys.Mk]

open Classical in
omit [Fintype ι] [DecidableEq ι] in
lemma sN_lt (hv : T.Valid) {t t' : ℕ} (htt : t < t') (ht' : t' < n) : (sN T) t < (sN T) t' := by
  have ht : t < n := lt_trans htt ht'
  simp only [sN, dite_eq_left ht, dite_eq_left ht']
  exact hv.hs (Fin.mk_lt_mk.2 htt)

open Classical in
omit [Fintype ι] [DecidableEq ι] in
lemma sN_le (hv : T.Valid) {t t' : ℕ} (htt : t ≤ t') (ht' : t' < n) : (sN T) t ≤ (sN T) t' := by
  rcases htt.lt_or_eq with h | h
  · exact (sN_lt hv h ht').le
  · rw [h]

open Classical in
lemma edge_geom (hv : T.Valid) {t : ℕ} (ht : t + 1 < n) {P Q : ι} (hP : P ∈ (LN T) t)
    (hQ : Q ∈ (GN T) t) :
    T.x P < T.x Q ∧ (sN T) t < (sstar T) P Q ∧ (sstar T) P Q < (sN T) (t+1) := by
  simp only [LN, GN, mem_sdiff] at hP hQ
  have ht0 : t < n := by omega
  rw [mem_KN ht0] at hP hQ
  rw [mem_KN ht] at hP hQ
  have hs := sN_lt hv (Nat.lt_succ_self t) ht
  obtain ⟨hP1, hP2⟩ := hP
  obtain ⟨hQ1, hQ2⟩ := hQ
  push Not at hP2 hQ2
  have hx : T.x P < T.x Q := by
    by_contra hc; push Not at hc
    nlinarith
  have hdx : 0 < T.x Q - T.x P := by linarith
  refine ⟨hx, ?_, ?_⟩
  · unfold sstar; rw [lt_div_iff₀ hdx]; linarith
  · unfold sstar; rw [div_lt_iff₀ hdx]; linarith

open Classical in
omit [Fintype ι] [DecidableEq ι] in
lemma mass_nonneg (hv : T.Valid) (U : Finset ι) : 0 ≤ T.mass U :=
  sum_nonneg (fun i _ => hv.hμ i)

open Classical in
lemma mass_LG (hr : T.FixedRank) {t : ℕ} (ht : t + 1 < n) : (DN T) t = T.mass ((GN T) t) := by
  have h0 : t < n := by omega
  have hK : T.mass ((KN T) t) = T.mass ((KN T) (t+1)) := by
    simp only [KN, dite_eq_left h0, dite_eq_left ht]; exact hr _ _
  have e1 := sum_inter_add_sum_sdiff ((KN T) t) ((KN T) (t+1)) T.μ
  have e2 := sum_inter_add_sum_sdiff ((KN T) (t+1)) ((KN T) t) T.μ
  rw [inter_comm] at e2
  unfold DN LN GN TSys.mass at *
  linarith

open Classical in
lemma DN_nonneg (hv : T.Valid) (t : ℕ) : 0 ≤ (DN T) t := mass_nonneg hv _

open Classical in
lemma em_nonneg (hv : T.Valid) (t : ℕ) (P Q : ι) : 0 ≤ (em T) t P Q := by
  unfold em; split_ifs
  · exact div_nonneg (mul_nonneg (hv.hμ P) (hv.hμ Q)) (DN_nonneg hv t)
  · exact le_rfl

open Classical in
omit [Fintype ι] [DecidableEq ι] in
lemma le_mass_of_mem (hv : T.Valid) {U : Finset ι} {P : ι} (h : P ∈ U) : T.μ P ≤ T.mass U :=
  single_le_sum (fun i _ => hv.hμ i) h

open Classical in
lemma em_sum_Q (hv : T.Valid) (hr : T.FixedRank) {t : ℕ} (ht : t + 1 < n) (P : ι) :
    ∑ Q, (em T) t P Q = if P ∈ (LN T) t then T.μ P else 0 := by
  by_cases hP : P ∈ (LN T) t
  · rw [ite_eq_left hP]
    have e : ∀ Q, (em T) t P Q = if Q ∈ (GN T) t then T.μ P * T.μ Q / (DN T) t else 0 := by
      intro Q; unfold em; simp [hP]
    simp only [e]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div, ← mul_sum]
    have hG : ∑ Q ∈ (GN T) t, T.μ Q = (DN T) t := (mass_LG hr ht).symm
    rw [hG]
    by_cases hD : (DN T) t = 0
    · have : T.μ P ≤ (DN T) t := le_mass_of_mem hv hP
      have : T.μ P = 0 := le_antisymm (by linarith) (hv.hμ P)
      rw [hD, this]; simp
    · field_simp
  · rw [ite_eq_right hP]
    apply sum_eq_zero; intro Q _; unfold em; simp [hP]

open Classical in
lemma em_sum_P (hv : T.Valid) (hr : T.FixedRank) {t : ℕ} (ht : t + 1 < n) (Q : ι) :
    ∑ P, (em T) t P Q = if Q ∈ (GN T) t then T.μ Q else 0 := by
  by_cases hQ : Q ∈ (GN T) t
  · rw [ite_eq_left hQ]
    have e : ∀ P, (em T) t P Q = if P ∈ (LN T) t then T.μ P * T.μ Q / (DN T) t else 0 := by
      intro P; unfold em; simp [hQ]
    simp only [e]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div, ← sum_mul]
    have hL : ∑ P ∈ (LN T) t, T.μ P = (DN T) t := rfl
    rw [hL]
    by_cases hD : (DN T) t = 0
    · have : T.μ Q ≤ (DN T) t := by rw [mass_LG hr ht]; exact le_mass_of_mem hv hQ
      have : T.μ Q = 0 := le_antisymm (by linarith) (hv.hμ Q)
      rw [hD, this]; simp
    · field_simp
  · rw [ite_eq_right hQ]
    apply sum_eq_zero; intro P _; unfold em; simp [hQ]

open Classical in
lemma em_total (hv : T.Valid) (hr : T.FixedRank) {t : ℕ} (ht : t + 1 < n) :
    ∑ P, ∑ Q, (em T) t P Q = (DN T) t := by
  simp only [em_sum_Q hv hr ht]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]; rfl

open Classical in
lemma adjDistSum_eq : T.adjDistSum = ∑ t ∈ range (n-1), (DN T) t := by
  unfold TSys.adjDistSum
  have e : ∀ t : Fin n, (if h : t.val + 1 < n then T.dist t ⟨t.val + 1, h⟩ else 0) =
      (fun t : ℕ => if t + 1 < n then (DN T) t else 0) t.val := by
    intro t
    by_cases h : t.val + 1 < n
    · simp only [dite_eq_left h, ite_eq_left h]
      unfold DN LN KN TSys.dist
      rw [dite_eq_left t.isLt, dite_eq_left h]
    · simp only [dite_eq_right h, ite_eq_right h]
  rw [Fintype.sum_congr _ _ e, Fin.sum_univ_eq_sum_range (fun t : ℕ => if t +
      1 < n then (DN T) t else 0) n]
  rcases n with _ | m
  · simp
  · rw [sum_range_succ]
    simp only [show ¬ (m + 1 < m + 1) from lt_irrefl _, ite_false, add_zero,
      Nat.add_sub_cancel]
    apply sum_congr rfl; intro t ht
    rw [mem_range] at ht
    rw [ite_eq_left (by omega)]

open Classical in
lemma DN_le_mass (hv : T.Valid) (t : ℕ) : (DN T) t ≤ T.mass univ :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hv.hμ i)

open Classical in
lemma potential (hv : T.Valid) (hr : T.FixedRank) (f : ι → ℝ → ℝ) (hf : ∀ R s, |f R s| ≤ 1 / 3)
    (ω : ι → ℕ → ℝ)
    (hω : ∀ R t, t + 1 < n → ∀ s, sN T t ≤ s → s ≤ sN T (t + 1) →
      |f R s - f R (sN T t)| ≤ ω R t ∧ |f R s - f R (sN T (t + 1))| ≤ ω R t) :
    ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (f Q (sstar T P Q) - f P (sstar T P Q)) ≤
      (2/3) * T.mass univ + ∑ R, T.μ R * ∑ t ∈ range (n-1), ω R t := by
  set Φ : ℕ → ℝ := fun t => ∑ R, if R ∈ KN T t then T.μ R * f R (sN T t) else 0 with hΦ
  have hstep : ∀ t ∈ range (n-1),
      ∑ P, ∑ Q, em T t P Q * (f Q (sstar T P Q) - f P (sstar T P Q)) ≤
      Φ (t+1) - Φ t + ∑ R, T.μ R * ω R t := by
    intro t ht
    rw [mem_range] at ht
    have ht1 : t + 1 < n := by omega
    have hpt : ∀ P Q, em T t P Q * (f Q (sstar T P Q) - f P (sstar T P Q)) ≤
        em T t P Q * (f Q (sN T (t+1)) + ω Q t) + em T t P Q * (ω P t - f P (sN T t)) := by
      intro P Q
      by_cases hPQ : P ∈ LN T t ∧ Q ∈ GN T t
      · obtain ⟨_, h1, h2⟩ := edge_geom hv ht1 hPQ.1 hPQ.2
        have hQ := (hω Q t ht1 (sstar T P Q) h1.le h2.le).2
        have hP := (hω P t ht1 (sstar T P Q) h1.le h2.le).1
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (em_nonneg hv t P Q)
        rw [abs_le] at hQ hP
        linarith [hQ.2, hP.1]
      · have : em T t P Q = 0 := by unfold em; rw [ite_eq_right hPQ]
        rw [this]; simp
    calc ∑ P, ∑ Q, em T t P Q * (f Q (sstar T P Q) - f P (sstar T P Q))
        ≤ ∑ P, ∑ Q, (em T t P Q * (f Q (sN T (t+1)) + ω Q t) +
            em T t P Q * (ω P t - f P (sN T t))) :=
          sum_le_sum (fun P _ => sum_le_sum (fun Q _ => hpt P Q))
      _ = ∑ Q, (if Q ∈ GN T t then T.μ Q else 0) * (f Q (sN T (t+1)) + ω Q t) +
          ∑ P, (if P ∈ LN T t then T.μ P else 0) * (ω P t - f P (sN T t)) := by
          have e1 : ∑ P, ∑ Q, (em T t P Q * (f Q (sN T (t+1)) + ω Q t) +
              em T t P Q * (ω P t - f P (sN T t))) =
              ∑ P, ∑ Q, em T t P Q * (f Q (sN T (t+1)) + ω Q t) +
              ∑ P, ∑ Q, em T t P Q * (ω P t - f P (sN T t)) := by
            rw [← sum_add_distrib]; apply sum_congr rfl; intro P _; rw [sum_add_distrib]
          rw [e1]
          congr 1
          · rw [sum_comm]; apply sum_congr rfl; intro Q _; rw [← sum_mul, em_sum_P hv hr ht1]
          · apply sum_congr rfl; intro P _; rw [← sum_mul, em_sum_Q hv hr ht1]
      _ ≤ Φ (t+1) - Φ t + ∑ R, T.μ R * ω R t := by
          rw [hΦ]; dsimp only
          rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
          apply sum_le_sum; intro R _
          have hωR := hω R t ht1 (sN T (t+1)) (sN_le hv (by omega) ht1) le_rfl
          have hω0 : 0 ≤ ω R t := le_trans (abs_nonneg _)
            (hω R t ht1 (sN T t) le_rfl (sN_le hv (by omega) ht1)).1
          have hμ := hv.hμ R
          have hd := hωR.1
          rw [abs_le] at hd
          simp only [GN, LN, mem_sdiff]
          by_cases h1 : R ∈ KN T t <;> by_cases h2 : R ∈ KN T (t+1) <;> simp only [h1, h2,
            and_true, not_true, not_false_eq_true, and_false, ite_true, ite_false,
            zero_mul, zero_add, add_zero, sub_zero, zero_sub]
          · nlinarith [mul_nonneg hμ (show 0 ≤ f R (sN T (t+1)) - f R (sN T t) + ω R t by linarith)]
          · nlinarith
          · nlinarith
          · nlinarith [mul_nonneg hμ hω0]
  have hΦb : ∀ t, |Φ t| ≤ (1/3) * T.mass univ := by
    intro t
    calc |Φ t| ≤ ∑ R, |if R ∈ KN T t then T.μ R * f R (sN T t) else 0| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ R, (1/3) * T.μ R := by
          apply sum_le_sum; intro R _
          split_ifs
          · rw [abs_mul, abs_of_nonneg (hv.hμ R)]; nlinarith [hf R (sN T t), hv.hμ R]
          · simp only [abs_zero]; nlinarith [hv.hμ R]
      _ = (1/3) * T.mass univ := by rw [← mul_sum]; rfl
  calc _ ≤ ∑ t ∈ range (n-1), (Φ (t+1) - Φ t + ∑ R, T.μ R * ω R t) := sum_le_sum hstep
    _ = (Φ (n-1) - Φ 0) + ∑ R, T.μ R * ∑ t ∈ range (n-1), ω R t := by
        rw [sum_add_distrib, sum_range_sub, sum_comm]
        congr 1; apply sum_congr rfl; intro R _; rw [mul_sum]
    _ ≤ _ := by
        have h1 := hΦb (n-1); have h2 := hΦb 0
        rw [abs_le] at h1 h2; linarith

end tsys

section part

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {T : TSys ι n}

open Classical in
lemma part_le (hv : T.Valid) (hr : T.FixedRank) {t : ℕ} (ht : t + 1 < n) (R : ι)
    (X : ι → ι → Prop) [∀ P Q, Decidable (X P Q)] :
    ∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧ X P Q then 1 else 0) ≤ T.μ R := by
  have h1 : ∀ P Q, em T t P Q * (if (P = R ∨ Q = R) ∧ X P Q then 1 else 0) ≤
      em T t P Q * (if P = R then 1 else 0) + em T t P Q * (if Q = R then 1 else 0) := by
    intro P Q
    have hle : (if (P = R ∨ Q = R) ∧ X P Q then (1:ℝ) else 0) ≤
        (if P = R then 1 else 0) + (if Q = R then 1 else 0) := by
      split_ifs <;> norm_num
      tauto
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hle (em_nonneg hv t P Q)
  have e1 : ∑ P, ∑ Q, em T t P Q * (if P = R then 1 else 0) = ∑ Q, em T t R Q := by
    rw [sum_comm]; apply sum_congr rfl; intro Q _; simp [mul_ite]
  have e2 : ∑ P, ∑ Q, em T t P Q * (if Q = R then 1 else 0) = ∑ P, em T t P R := by
    apply sum_congr rfl; intro P _; simp [mul_ite]
  calc ∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧ X P Q then 1 else 0)
      ≤ ∑ P, ∑ Q, (em T t P Q * (if P = R then 1 else 0) +
          em T t P Q * (if Q = R then 1 else 0)) :=
        sum_le_sum (fun P _ => sum_le_sum (fun Q _ => h1 P Q))
    _ = ∑ Q, em T t R Q + ∑ P, em T t P R := by
        rw [← e1, ← e2, ← sum_add_distrib]; apply sum_congr rfl; intro P _; rw [sum_add_distrib]
    _ = (if R ∈ LN T t then T.μ R else 0) + (if R ∈ GN T t then T.μ R else 0) := by
        rw [em_sum_Q hv hr ht, em_sum_P hv hr ht]
    _ ≤ T.μ R := by
        have hμ := hv.hμ R
        by_cases hL : R ∈ LN T t
        · have hG : R ∉ GN T t := by
            simp only [LN, GN, mem_sdiff] at hL ⊢; exact fun h => h.2 hL.1
          simp [hL, hG]
        · by_cases hG : R ∈ GN T t <;> simp [hL, hG, hμ]

open Classical in
lemma sum_zero_of_meets {t : ℕ} (Y : ι → ι → Prop) [∀ P Q, Decidable (Y P Q)]
    (Z : Prop)
    (h : ∀ P Q, P ∈ LN T t → Q ∈ GN T t → Y P Q → Z) (hZ : ¬ Z) :
    ∑ P, ∑ Q, em T t P Q * (if Y P Q then 1 else 0) = 0 := by
  apply sum_eq_zero; intro P _; apply sum_eq_zero; intro Q _
  by_cases hPQ : P ∈ LN T t ∧ Q ∈ GN T t
  · have : ¬ Y P Q := fun hy => hZ (h P Q hPQ.1 hPQ.2 hy)
    simp [this]
  · have : em T t P Q = 0 := by unfold em; rw [ite_eq_right hPQ]
    simp [this]

open Classical in
lemma light_bound (hv : T.Valid) (hr : T.FixedRank) (H : Finset ι) :
    ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (if P ∉ H ∨ Q ∉ H then 1 else 0) ≤
      (n:ℝ) * ∑ R ∈ univ \ H, T.μ R := by
  have hstep : ∀ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (if P ∉ H ∨ Q ∉ H then 1 else 0) ≤
      ∑ R ∈ univ \ H, T.μ R := by
    intro t ht
    rw [mem_range] at ht
    have ht1 : t + 1 < n := by omega
    have hpart : ∀ R, ∑ P, ∑ Q, em T t P Q * (if P = R ∨ Q = R then 1 else 0) ≤ T.μ R := by
      intro R
      have := part_le hv hr ht1 R (fun _ _ => True)
      simpa only [and_true] using this
    calc ∑ P, ∑ Q, em T t P Q * (if P ∉ H ∨ Q ∉ H then 1 else 0)
        ≤ ∑ P, ∑ Q, ∑ R ∈ univ \ H, em T t P Q * (if P = R ∨ Q = R then 1 else 0) := by
          apply sum_le_sum; intro P _; apply sum_le_sum; intro Q _
          rw [← mul_sum]
          apply mul_le_mul_of_nonneg_left _ (em_nonneg hv t P Q)
          have hnn : ∀ R ∈ univ \ H, (0:ℝ) ≤ (if P = R ∨ Q = R then 1 else 0) :=
            fun _ _ => by split_ifs <;> norm_num
          by_cases h : P ∉ H ∨ Q ∉ H
          · rw [ite_eq_left h]
            rcases h with h | h
            · calc (1:ℝ) = (if P = P ∨ Q = P then 1 else 0) := by simp
                _ ≤ ∑ R ∈ univ \ H, (if P = R ∨ Q = R then (1:ℝ) else 0) :=
                  single_le_sum (f := fun R => if P = R ∨ Q = R then (1:ℝ) else 0) hnn
                    (by simp [h])
            · calc (1:ℝ) = (if P = Q ∨ Q = Q then 1 else 0) := by simp
                _ ≤ ∑ R ∈ univ \ H, (if P = R ∨ Q = R then (1:ℝ) else 0) :=
                  single_le_sum (f := fun R => if P = R ∨ Q = R then (1:ℝ) else 0) hnn
                    (by simp [h])
          · rw [ite_eq_right h]; exact sum_nonneg hnn
      _ = ∑ P, ∑ R ∈ univ \ H, ∑ Q, em T t P Q * (if P = R ∨ Q = R then 1 else 0) :=
          sum_congr rfl (fun P _ => sum_comm)
      _ = ∑ R ∈ univ \ H, ∑ P, ∑ Q, em T t P Q * (if P = R ∨ Q = R then 1 else 0) := sum_comm
      _ ≤ ∑ R ∈ univ \ H, T.μ R := sum_le_sum (fun R _ => hpart R)
  have h0 : 0 ≤ ∑ R ∈ univ \ H, T.μ R := sum_nonneg (fun R _ => hv.hμ R)
  calc _ ≤ ∑ t ∈ range (n-1), ∑ R ∈ univ \ H, T.μ R := sum_le_sum hstep
    _ = ((n - 1 : ℕ) : ℝ) * ∑ R ∈ univ \ H, T.μ R := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ n * ∑ R ∈ univ \ H, T.μ R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) h0

end part

end Chains

section Forks


variable {ι : Type*}

variable (μ : ι → ℝ) (H : Finset ι) (b c : ι → ℝ) (τ : ℝ) (N : ℕ)

open Classical in
/-- The lset data in the lemma4 1 proof construction. -/
noncomputable def lset (R : ι) : Finset (Bool × ℕ) :=
  if R ∈ H then ((univ : Finset Bool) ×ˢ range N).filter
    (fun a => if a.1 then digT μ H c τ R a.2 else digT μ H b τ R a.2) else ∅

open Classical in
lemma mem_lset_f (R : ι) (k : ℕ) :
    (false, k) ∈ lset μ H b c τ N R ↔ R ∈ H ∧ k < N ∧ digT μ H b τ R k := by
  unfold lset; split_ifs with hR <;> simp [hR]

open Classical in
lemma mem_lset_t (R : ι) (k : ℕ) :
    (true, k) ∈ lset μ H b c τ N R ↔ R ∈ H ∧ k < N ∧ digT μ H c τ R k := by
  unfold lset; split_ifs with hR <;> simp [hR]

open Classical in
/-- The gr given by `Gv (levT H b) (levT H c) (lset μ H b c τ N R) (lsgT H b R) (lsgT H c R) v`. -/
noncomputable def GR (R : ι) (v : ℝ) : ℝ :=
  Gv (levT H b) (levT H c) (lset μ H b c τ N R) (lsgT H b R) (lsgT H c R) v

open Classical in
lemma abs_GR_le (R : ι) (v : ℝ) : |GR μ H b c τ N R v| ≤ 1/3 :=
  abs_Gv_le _ _ _ (abs_lsgT_le H b R) (abs_lsgT_le H c R) v

open Classical in
variable [Fintype ι] in
open Classical in
lemma card_lset_le (hμ : ∀ i, 0 ≤ μ i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (θ : ℝ) (K : ℕ)
    (hK : τ ^ K * (∑ i, μ i) < θ) (hθH : ∀ R ∈ H, θ ≤ μ R) (R : ι) :
    (lset μ H b c τ N R).card ≤ 2 * K := by
  by_cases hR : R ∈ H
  swap
  · unfold lset; rw [ite_eq_right hR]; simp
  have hsplit := card_filter_add_card_filter_not (s := lset μ H b c τ N R) (fun a => a.1 = false)
  have h1 : ((lset μ H b c τ N R).filter (fun a => a.1 = false)).card ≤ K := by
    have hinj : Set.InjOn Prod.snd
        (((lset μ H b c τ N R).filter (fun a => a.1 = false)) : Set (Bool × ℕ)) := by
      intro a ha a' ha' h
      simp only [coe_filter, Set.mem_ofPred_eq] at ha ha'
      exact Prod.ext (ha.2.trans ha'.2.symm) h
    rw [← card_image_of_injOn hinj]
    apply card_digT_le μ H b hμ hτ0 hτ1 K hK hR (hθH R hR)
    intro k hk
    obtain ⟨⟨a1, a2⟩, ha, hk'⟩ := mem_image.1 hk
    simp only at hk'
    subst hk'
    rw [mem_filter] at ha
    obtain ⟨ha1, ha2⟩ := ha
    simp only at ha2
    subst ha2
    exact ((mem_lset_f μ H b c τ N R _).1 ha1).2.2
  have h2 : ((lset μ H b c τ N R).filter (fun a => ¬ a.1 = false)).card ≤ K := by
    have hinj : Set.InjOn Prod.snd
        (((lset μ H b c τ N R).filter (fun a => ¬ a.1 = false)) : Set (Bool × ℕ)) := by
      intro a ha a' ha' h
      simp only [coe_filter, Set.mem_ofPred_eq, Bool.not_eq_false] at ha ha'
      exact Prod.ext (ha.2.trans ha'.2.symm) h
    rw [← card_image_of_injOn hinj]
    apply card_digT_le μ H c hμ hτ0 hτ1 K hK hR (hθH R hR)
    intro k hk
    obtain ⟨⟨a1, a2⟩, ha, hk'⟩ := mem_image.1 hk
    simp only at hk'
    subst hk'
    rw [mem_filter] at ha
    obtain ⟨ha1, ha2⟩ := ha
    simp only [Bool.not_eq_false] at ha2
    subst ha2
    exact ((mem_lset_t μ H b c τ N R _).1 ha1).2.2
  omega

open Classical in
lemma gap_finish (P Q : ι) (vs : ℝ) (hvs : vs ≠ 0) (rb rc : ℕ)
    (hcb : ∀ k < rb, ((false, k) ∈ lset μ H b c τ N P ↔ (false, k) ∈ lset μ H b c τ N Q) ∧
      lsgT H b P k = lsgT H b Q k)
    (hcc : ∀ k < rc, ((true, k) ∈ lset μ H b c τ N P ↔ (true, k) ∈ lset μ H b c τ N Q) ∧
      lsgT H c P k = lsgT H c Q k)
    (aP aQ : Bool × ℕ) (haP : aP ∈ lset μ H b c τ N P) (haQ : aQ ∈ lset μ H b c τ N Q)
    (hsP : sgv (lsgT H b P) (lsgT H c P) vs aP = -1)
    (hsQ : sgv (lsgT H b Q) (lsgT H c Q) vs aQ = 1)
    (hiP : ∀ a ∈ lset μ H b c τ N P, (rk (levT H b) (levT H c) (Int.log 2 |vs|) a <
      rk (levT H b) (levT H c) (Int.log 2 |vs|) aP ↔
        ((a.1 = false ∧ a.2 < rb) ∨ (a.1 = true ∧ a.2 < rc))))
    (hiQ : ∀ a ∈ lset μ H b c τ N Q, (rk (levT H b) (levT H c) (Int.log 2 |vs|) a <
      rk (levT H b) (levT H c) (Int.log 2 |vs|) aQ ↔
        ((a.1 = false ∧ a.2 < rb) ∨ (a.1 = true ∧ a.2 < rc)))) :
    (4/3) * (1/4:ℝ) ^ (lset μ H b c τ N P).card ≤
      GR μ H b c τ N Q vs - GR μ H b c τ N P vs := by
  set Lb := levT H b
  set Lc := levT H c
  set i := Int.log 2 |vs|
  set SP := lset μ H b c τ N P
  set SQ := lset μ H b c τ N Q
  have cmem : ∀ a : Bool × ℕ, ((a.1 = false ∧ a.2 < rb) ∨ (a.1 = true ∧ a.2 < rc)) →
      (a ∈ SP ↔ a ∈ SQ) := by
    rintro ⟨_ | _, x⟩ h
    · simp only [true_and, Bool.false_eq_true, false_and, or_false] at h
      exact (hcb x h).1
    · simp only [Bool.true_eq_false, false_and, true_and, false_or] at h
      exact (hcc x h).1
  have csg : ∀ a : Bool × ℕ, ((a.1 = false ∧ a.2 < rb) ∨ (a.1 = true ∧ a.2 < rc)) →
      sgv (lsgT H b P) (lsgT H c P) vs a = sgv (lsgT H b Q) (lsgT H c Q) vs a := by
    rintro ⟨_ | _, x⟩ h
    · simp only [true_and, Bool.false_eq_true, false_and, or_false] at h
      simp only [sgv, Bool.false_eq_true, ite_false, (hcb x h).2]
    · simp only [Bool.true_eq_false, false_and, true_and, false_or] at h
      simp only [sgv, ite_true, (hcc x h).2]
  have hpre : SP.filter (fun a => rk Lb Lc i a < rk Lb Lc i aP) =
      SQ.filter (fun a => rk Lb Lc i a < rk Lb Lc i aQ) := by
    ext a
    simp only [mem_filter]
    constructor
    · rintro ⟨ha, hr⟩
      have hbl := (hiP a ha).1 hr
      have haQ' := (cmem a hbl).1 ha
      exact ⟨haQ', (hiQ a haQ').2 hbl⟩
    · rintro ⟨ha, hr⟩
      have hbl := (hiQ a ha).1 hr
      have haP' := (cmem a hbl).2 ha
      exact ⟨haP', (hiP a haP').2 hbl⟩
  have hsg : ∀ a ∈ SP.filter (fun a => rk Lb Lc i a < rk Lb Lc i aP),
      sgv (lsgT H b P) (lsgT H c P) vs a = sgv (lsgT H b Q) (lsgT H c Q) vs a := by
    intro a ha
    rw [mem_filter] at ha
    exact csg a ((hiP a ha.1).1 ha.2)
  have hgap := score_gap Lb Lc SP SQ (sgv (lsgT H b P) (lsgT H c P) vs)
    (sgv (lsgT H b Q) (lsgT H c Q) vs) i
    (abs_sgv_le (abs_lsgT_le H b P) (abs_lsgT_le H c P) vs)
    (abs_sgv_le (abs_lsgT_le H b Q) (abs_lsgT_le H c Q) vs)
    aP aQ haP haQ hsP hsQ hpre hsg
  have hle : (1/4:ℝ) ^ SP.card ≤ (1/4:ℝ) ^ (lpos Lb Lc SP i aP) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (lpos_le_card Lb Lc haP)
  unfold GR Gv
  rw [ite_eq_right hvs, ite_eq_right hvs]
  linarith

open Classical in
lemma lex_mono_iff {L : ℕ → ℤ} {k k' : ℕ} (hmono : k ≤ k' → L k ≤ L k')
    (hmono' : k' ≤ k → L k' ≤ L k) : (L k < L k' ∨ (L k = L k' ∧ k < k')) ↔ k < k' := by
  constructor
  · rintro (h | ⟨_, h2⟩)
    · by_contra hc; push Not at hc; have := hmono' hc; omega
    · exact h2
  · intro h
    rcases (hmono h.le).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h⟩

open Classical in
theorem good_gap (hμ : ∀ i, 0 ≤ μ i) (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 2) (hN : H.card ≤ N)
    (P Q : ι) (hP : P ∈ H) (hQ : Q ∈ H) (hPμ : 0 < μ P) (hQμ : 0 < μ Q)
    (vs : ℝ) (hvs : vs ≠ 0) (Dw : ℤ) (rb rc : ℕ) (hsb : SepAt H b P Q rb)
    (hsc : if 0 < vs then SepAt H c P Q rc else SepAt H c Q P rc)
    (hkey : |levT H b rb - (levT H c rc + Int.log 2 |vs|)| ≤ Dw)
    (hnb : ∀ R, (R = P ∨ R = Q) → ∀ k k', sigT μ H b τ R k → sigT μ H c τ R k' →
      |levT H b k - (levT H c k' + Int.log 2 |vs|)| ≤ Dw → False) :
    (4/3) * (1/4:ℝ) ^ (lset μ H b c τ N P).card ≤
      GR μ H b c τ N Q vs - GR μ H b c τ N P vs := by
  have hcd : (∀ k ≤ rc, clu H c P k = clu H c Q k) ∧
      Disjoint (clu H c P (rc+1)) (clu H c Q (rc+1)) ∧ (∃ u ∈ Cuts H c, rank H c u = rc) ∧
      (if 0 < vs then lsgT H c P rc else -lsgT H c P rc) = -1 ∧
      (if 0 < vs then lsgT H c Q rc else -lsgT H c Q rc) = 1 ∧
      ∀ k < rc, lsgT H c P k = lsgT H c Q k := by
    by_cases hv : 0 < vs
    · rw [ite_eq_left hv] at hsc
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsc
      simp only [ite_eq_left hv]
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · rw [ite_eq_right hv] at hsc
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsc
      simp only [ite_eq_right hv]
      refine ⟨fun k hk => (h1 k hk).symm, h2.symm, h3, by rw [h5], by rw [h4]; norm_num,
        fun k hk => (h6 k hk).symm⟩
  obtain ⟨hclub, hdisjb, hcutb, hsPb, hsQb, hcomb⟩ := hsb
  obtain ⟨hcluc, hdisjc, hcutc, hsPc, hsQc, hcomc⟩ := hcd
  have hGb := gm_split μ H b hμ (hclub rb le_rfl) hdisjb
  have hGc := gm_split μ H c hμ (hcluc rc le_rfl) hdisjc
  have eb : gm μ H b Q rb = gm μ H b P rb := by unfold gm; rw [hclub rb le_rfl]
  have ec : gm μ H c Q rc = gm μ H c P rc := by unfold gm; rw [hcluc rc le_rfl]
  have g1 := gm_nonneg μ H b hμ P (rb+1)
  have g2 := gm_nonneg μ H b hμ Q (rb+1)
  have g3 := gm_nonneg μ H c hμ P (rc+1)
  have g4 := gm_nonneg μ H c hμ Q (rc+1)
  have g5 := gm_nonneg μ H b hμ P rb
  have g6 := gm_nonneg μ H c hμ P rc
  have comb : ∀ k < rb, ((false, k) ∈ lset μ H b c τ N P ↔ (false, k) ∈ lset μ H b c τ N Q) ∧
      lsgT H b P k = lsgT H b Q k := by
    intro k hk
    have hd := (sigT_congr μ H b τ (hclub k hk.le) (hclub (k+1) hk)).2
    rw [mem_lset_f, mem_lset_f]
    exact ⟨⟨fun h => ⟨hQ, h.2.1, hd.1 h.2.2⟩, fun h => ⟨hP, h.2.1, hd.2 h.2.2⟩⟩, hcomb k hk⟩
  have comc : ∀ k < rc, ((true, k) ∈ lset μ H b c τ N P ↔ (true, k) ∈ lset μ H b c τ N Q) ∧
      lsgT H c P k = lsgT H c Q k := by
    intro k hk
    have hd := (sigT_congr μ H c τ (hcluc k hk.le) (hcluc (k+1) hk)).2
    rw [mem_lset_t, mem_lset_t]
    exact ⟨⟨fun h => ⟨hQ, h.2.1, hd.1 h.2.2⟩, fun h => ⟨hP, h.2.1, hd.2 h.2.2⟩⟩, hcomc k hk⟩
  have sigb : ∀ R k, (false, k) ∈ lset μ H b c τ N R → sigT μ H b τ R k := fun R k h =>
    sigT_of_digT μ H b hμ hτ ((mem_lset_f μ H b c τ N R k).1 h).2.2
  have sigc : ∀ R k, (true, k) ∈ lset μ H b c τ N R → sigT μ H c τ R k := fun R k h =>
    sigT_of_digT μ H c hμ hτ ((mem_lset_t μ H b c τ N R k).1 h).2.2
  have cutP : ∀ (p : ι → ℝ) k, sigT μ H p τ P k → ∃ u ∈ Cuts H p, rank H p u = k :=
    fun p k h => cut_of_sigT μ H p hμ hτ0 hP hPμ h
  have cutQ : ∀ (p : ι → ℝ) k, sigT μ H p τ Q k → ∃ u ∈ Cuts H p, rank H p u = k :=
    fun p k h => cut_of_sigT μ H p hμ hτ0 hQ hQμ h
  have rkN : ∀ (p : ι → ℝ) k, (∃ u ∈ Cuts H p, rank H p u = k) → k < N := by
    rintro p k ⟨u, hu, rfl⟩; exact (rank_lt_card H p hu).trans_le hN
  have ffb : ∀ k k', (∃ u ∈ Cuts H b, rank H b u = k) → (∃ u ∈ Cuts H b, rank H b u = k') →
      (rk (levT H b) (levT H c) (Int.log 2 |vs|) (false,
          k) < rk (levT H b) (levT H c) (Int.log 2 |vs|) (false, k') ↔ k < k') := by
    intro k k' hk hk'
    rw [rk_ff]
    exact lex_mono_iff (levT_mono H b hk hk') (levT_mono H b hk' hk)
  have ttc : ∀ k k', (∃ u ∈ Cuts H c, rank H c u = k) → (∃ u ∈ Cuts H c, rank H c u = k') →
      (rk (levT H b) (levT H c) (Int.log 2 |vs|) (true,
          k) < rk (levT H b) (levT H c) (Int.log 2 |vs|) (true, k') ↔ k < k') := by
    intro k k' hk hk'
    rw [rk_tt]
    exact lex_mono_iff (levT_mono H c hk hk') (levT_mono H c hk' hk)
  have monob : ∀ k k', (∃ u ∈ Cuts H b, rank H b u = k) → (∃ u ∈ Cuts H b, rank H b u = k') →
      k ≤ k' → (levT H b) k ≤ (levT H b) k' := fun k k' hk hk' h => levT_mono H b hk hk' h
  have monoc : ∀ k k', (∃ u ∈ Cuts H c, rank H c u = k) → (∃ u ∈ Cuts H c, rank H c u = k') →
      k ≤ k' → (levT H c) k ≤ (levT H c) k' := fun k k' hk hk' h => levT_mono H c hk hk' h
  rw [abs_le] at hkey
  by_cases hPb : sigT μ H b τ P rb
  · have hnPc : ¬ sigT μ H c τ P rc := fun h => hnb P (Or.inl rfl) rb rc hPb h (abs_le.2 hkey)
    have hQc : sigT μ H c τ Q rc := by
      by_contra hQc
      unfold sigT at hnPc hQc; push Not at hnPc hQc
      rw [ec] at hQc
      nlinarith
    have hnQb : ¬ sigT μ H b τ Q rb := fun h => hnb Q (Or.inr rfl) rb rc h hQc (abs_le.2 hkey)
    have hdPb : digT μ H b τ P rb := by
      unfold sigT at hnQb; push Not at hnQb; rw [eb] at hnQb
      unfold digT; nlinarith
    have hdQc : digT μ H c τ Q rc := by
      unfold sigT at hnPc; push Not at hnPc
      unfold digT; rw [ec]; nlinarith
    have haP : (false, rb) ∈ lset μ H b c τ N P :=
      (mem_lset_f μ H b c τ N P rb).2 ⟨hP, rkN b rb hcutb, hdPb⟩
    have haQ : (true, rc) ∈ lset μ H b c τ N Q :=
      (mem_lset_t μ H b c τ N Q rc).2 ⟨hQ, rkN c rc hcutc, hdQc⟩
    apply gap_finish μ H b c τ N P Q vs hvs rb rc comb comc (false, rb) (true, rc) haP haQ
    · simp only [sgv, Bool.false_eq_true, ite_false]; exact hsPb
    · simp only [sgv, ite_true]; exact hsQc
    · rintro ⟨_ | _, k⟩ ha
      · have hck := cutP b k (sigb P k ha)
        rw [ffb k rb hck hcutb]; simp
      · have hsk := sigc P k ha
        have hck := cutP c k hsk
        rw [rk_tf]
        simp only [Bool.true_eq_false, false_and, true_and, false_or]
        constructor
        · intro h
          by_contra hk; push Not at hk
          rcases hk.lt_or_eq with hlt | heq
          · have hm := monoc rc k hcutc hck hlt.le
            exact hnb P (Or.inl rfl) rb k hPb hsk (abs_le.2 ⟨by omega, by omega⟩)
          · exact hnPc (by rw [heq]; exact hsk)
        · intro h
          by_contra hn; push Not at hn
          have hm := monoc k rc hck hcutc h.le
          exact hnb P (Or.inl rfl) rb k hPb hsk (abs_le.2 ⟨by omega, by omega⟩)
    · rintro ⟨_ | _, k⟩ ha
      · have hsk := sigb Q k ha
        have hck := cutQ b k hsk
        rw [rk_ft]
        simp only [true_and, Bool.false_eq_true, false_and, or_false]
        constructor
        · intro h
          by_contra hk; push Not at hk
          rcases hk.lt_or_eq with hlt | heq
          · have hm := monob rb k hcutb hck hlt.le
            exact hnb Q (Or.inr rfl) k rc hsk hQc (abs_le.2 ⟨by omega, by omega⟩)
          · exact hnQb (by rw [heq]; exact hsk)
        · intro h
          by_contra hn; push Not at hn
          have hm := monob k rb hck hcutb h.le
          exact hnb Q (Or.inr rfl) k rc hsk hQc (abs_le.2 ⟨by omega, by omega⟩)
      · have hck := cutQ c k (sigc Q k ha)
        rw [ttc k rc hck hcutc]; simp
  · have hQb : sigT μ H b τ Q rb := by
      by_contra hQb
      unfold sigT at hPb hQb; push Not at hPb hQb
      rw [eb] at hQb
      nlinarith
    have hnQc : ¬ sigT μ H c τ Q rc := fun h => hnb Q (Or.inr rfl) rb rc hQb h (abs_le.2 hkey)
    have hPc : sigT μ H c τ P rc := by
      by_contra hPc
      unfold sigT at hPc hnQc; push Not at hPc hnQc
      rw [ec] at hnQc
      nlinarith
    have hdQb : digT μ H b τ Q rb := by
      unfold sigT at hPb; push Not at hPb
      unfold digT; rw [eb]; nlinarith
    have hdPc : digT μ H c τ P rc := by
      unfold sigT at hnQc; push Not at hnQc; rw [ec] at hnQc
      unfold digT; nlinarith
    have haP : (true, rc) ∈ lset μ H b c τ N P :=
      (mem_lset_t μ H b c τ N P rc).2 ⟨hP, rkN c rc hcutc, hdPc⟩
    have haQ : (false, rb) ∈ lset μ H b c τ N Q :=
      (mem_lset_f μ H b c τ N Q rb).2 ⟨hQ, rkN b rb hcutb, hdQb⟩
    apply gap_finish μ H b c τ N P Q vs hvs rb rc comb comc (true, rc) (false, rb) haP haQ
    · simp only [sgv, ite_true]; exact hsPc
    · simp only [sgv, Bool.false_eq_true, ite_false]; exact hsQb
    · rintro ⟨_ | _, k⟩ ha
      · have hsk := sigb P k ha
        have hck := cutP b k hsk
        rw [rk_ft]
        simp only [true_and, Bool.false_eq_true, false_and, or_false]
        constructor
        · intro h
          by_contra hk; push Not at hk
          rcases hk.lt_or_eq with hlt | heq
          · have hm := monob rb k hcutb hck hlt.le
            exact hnb P (Or.inl rfl) k rc hsk hPc (abs_le.2 ⟨by omega, by omega⟩)
          · exact hPb (by rw [heq]; exact hsk)
        · intro h
          by_contra hn; push Not at hn
          have hm := monob k rb hck hcutb h.le
          exact hnb P (Or.inl rfl) k rc hsk hPc (abs_le.2 ⟨by omega, by omega⟩)
      · have hck := cutP c k (sigc P k ha)
        rw [ttc k rc hck hcutc]; simp
    · rintro ⟨_ | _, k⟩ ha
      · have hck := cutQ b k (sigb Q k ha)
        rw [ffb k rb hck hcutb]; simp
      · have hsk := sigc Q k ha
        have hck := cutQ c k hsk
        rw [rk_tf]
        simp only [Bool.true_eq_false, false_and, true_and, false_or]
        constructor
        · intro h
          by_contra hk; push Not at hk
          rcases hk.lt_or_eq with hlt | heq
          · have hm := monoc rc k hcutc hck hlt.le
            exact hnb Q (Or.inr rfl) rb k hQb hsk (abs_le.2 ⟨by omega, by omega⟩)
          · exact hnQc (by rw [heq]; exact hsk)
        · intro h
          by_contra hn; push Not at hn
          have hm := monoc k rc hck hcutc h.le
          exact hnb Q (Or.inr rfl) rb k hQb hsk (abs_le.2 ⟨by omega, by omega⟩)

open Classical in
theorem sep_both {P Q : ι} (hP : P ∈ H) (hQ : Q ∈ H) (hb : b P < b Q) {vs : ℝ} (hvs : vs ≠ 0)
    (hbc : c Q - c P = vs * (b Q - b P)) :
    ∃ rb rc, SepAt H b P Q rb ∧ (if 0 < vs then SepAt H c P Q rc else SepAt H c Q P rc) ∧
      |levT H b rb - (levT H c rc + Int.log 2 |vs|)| ≤ (Nat.log 2 H.card : ℤ) + 2 := by
  obtain ⟨ub, hub, hsb, hgb1, hgb2⟩ := sepAt_of_lt H b hP hQ hb
  have hm : 0 < H.card := card_pos.2 ⟨P, hP⟩
  have hdb : 0 < b Q - b P := by linarith
  have hvabs : 0 < |vs| := abs_pos.2 hvs
  have hdc : |c Q - c P| = |vs| * (b Q - b P) := by rw [hbc, abs_mul, abs_of_pos hdb]
  have hgb := gap_pos H b hub
  by_cases hv : 0 < vs
  · have hc : c P < c Q := by nlinarith
    obtain ⟨uc, huc, hsc, hgc1, hgc2⟩ := sepAt_of_lt H c hP hQ hc
    have hgc := gap_pos H c huc
    refine ⟨rank H b ub, rank H c uc, hsb, by rw [ite_eq_left hv]; exact hsc, ?_⟩
    rw [levT_eq H b hub, levT_eq H c huc]
    have hdc' : |c Q - c P| = c Q - c P := abs_of_pos (by linarith)
    exact key_close hm hvabs hdc hgb1 hgb2 (by rw [hdc']; exact hgc1) (by rw [hdc']; exact hgc2)
      hgb hgc
  · have hv' : vs < 0 := lt_of_le_of_ne (not_lt.1 hv) hvs
    have hc : c Q < c P := by nlinarith
    obtain ⟨uc, huc, hsc, hgc1, hgc2⟩ := sepAt_of_lt H c hQ hP hc
    have hgc := gap_pos H c huc
    refine ⟨rank H b ub, rank H c uc, hsb, by rw [ite_eq_right hv]; exact hsc, ?_⟩
    rw [levT_eq H b hub, levT_eq H c huc]
    have hdc' : |c Q - c P| = c P - c Q := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    exact key_close hm hvabs hdc hgb1 hgb2 (by rw [hdc']; exact hgc1) (by rw [hdc']; exact hgc2)
      hgb hgc

end Forks

section Segments


open Classical in
/-- The cgap given by `(4/3) * (1/4:ℝ) ^ (6 * K)`. -/
noncomputable def cgap (K : ℕ) : ℝ := (4/3) * (1/4:ℝ) ^ (6 * K)
open Classical in
/-- The b0 given by `2/3 + (4/3) * (1 + 2 * (6 * (K:ℝ)) ^ 2)`. -/
noncomputable def B0 (K : ℕ) : ℝ := 2/3 + (4/3) * (1 + 2 * (6 * (K:ℝ)) ^ 2)
open Classical in
/-- The ccore given by `(1 / cgap K) * (B0 K + K0 + 6 + KB)`. -/
noncomputable def Ccore (K : ℕ) (KB K0 : ℝ) : ℝ := (1 / cgap K) * (B0 K + K0 + 6 + KB)

open Classical in
lemma cgap_pos (K : ℕ) : 0 < cgap K := by unfold cgap; positivity

open Classical in
lemma cgap_le (K : ℕ) (hK : 1 ≤ K) : cgap K ≤ 1/3 := by
  unfold cgap
  have : (1/4:ℝ) ^ (6 * K) ≤ (1/4) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at this ⊢
  linarith

open Classical in
lemma B0_nonneg (K : ℕ) : 0 ≤ B0 K := by unfold B0; positivity

section core

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

open Classical in
omit [DecidableEq ι] in
lemma triple_lin (g0 g1 g2 g3 : ℕ → ι → ι → ℝ) (c : ℝ) (s : Finset ℕ) :
    ∑ t ∈ s, ∑ P, ∑ Q, (c * g0 t P Q - (g1 t P Q + g2 t P Q + g3 t P Q)) =
      c * (∑ t ∈ s, ∑ P, ∑ Q, g0 t P Q) - (∑ t ∈ s, ∑ P, ∑ Q, g1 t P Q +
        ∑ t ∈ s, ∑ P, ∑ Q, g2 t P Q + ∑ t ∈ s, ∑ P, ∑ Q, g3 t P Q) := by
  simp only [sum_sub_distrib, sum_add_distrib, mul_sum]

open Classical in
private theorem core_potential_bound (T : TSys ι n) (hv : T.Valid) (hr : T.FixedRank)
    (K : ℕ) (b c : ι → ℝ) (v : ι → ℝ → ℝ) (H : Finset ι) (τ : ℝ) (N : ℕ)
    (hmono : ∀ R, Monotone (v R) ∨ Antitone (v R))
    (hcard : ∀ R, (lset T.μ H b c τ N R).card ≤ 6 * K) :
    ∑ t ∈ range (n-1), ∑ P, ∑ Q,
      em T t P Q * (GR T.μ H b c τ N Q (v Q (sstar T P Q)) -
        GR T.μ H b c τ N P (v P (sstar T P Q))) ≤ B0 K * T.mass univ := by
  set W := T.mass univ
  have hWsum : (∑ i, T.μ i) = W := rfl
  set f : ι → ℝ → ℝ := fun R s => GR T.μ H b c τ N R (v R s)
  have hcardD : ∀ R, (((Dset (levT H b) (levT H c) (lset T.μ H b c τ N R)).card : ℕ) : ℝ) ≤
      1 + 2 * (6 * (K:ℝ)) ^ 2 := by
    intro R
    have h1 := card_Dset (levT H b) (levT H c) (lset T.μ H b c τ N R)
    have h2 := hcard R
    have h3 : (Dset (levT H b) (levT H c) (lset T.μ H b c τ N R)).card ≤ 1 + 2 * (6 * K) ^ 2 :=
      h1.trans (by gcongr)
    exact_mod_cast h3
  have h := potential hv hr f (fun R s => abs_GR_le T.μ H b c τ N R _)
    (fun R t => oscW (Dset (levT H b) (levT H c) (lset T.μ H b c τ N R))
      (v R (sN T t)) (v R (sN T (t+1))))
    (by
      intro R t ht s hs1 hs2
      have hy : (v R (sN T t) ≤ v R s ∧ v R s ≤ v R (sN T (t+1))) ∨
          (v R (sN T (t+1)) ≤ v R s ∧ v R s ≤ v R (sN T t)) := by
        rcases hmono R with hm | hm
        · exact Or.inl ⟨hm hs1, hm hs2⟩
        · exact Or.inr ⟨hm hs2, hm hs1⟩
      exact Gv_osc (levT H b) (levT H c) (lset T.μ H b c τ N R) (abs_lsgT_le H b R)
        (abs_lsgT_le H c R) hy)
  have hosc : ∀ R, ∑ t ∈ range (n-1),
      oscW (Dset (levT H b) (levT H c) (lset T.μ H b c τ N R)) (v R (sN T t))
        (v R (sN T (t+1))) ≤ (4/3) * (1 + 2 * (6 * (K:ℝ)) ^ 2) := by
    intro R
    have hw : (∀ t t', t ≤ t' → t' < n → v R (sN T t) ≤ v R (sN T t')) ∨
        (∀ t t', t ≤ t' → t' < n → v R (sN T t') ≤ v R (sN T t)) := by
      rcases hmono R with hm | hm
      · exact Or.inl (fun t t' h1 h2 => hm (sN_le hv h1 h2))
      · exact Or.inr (fun t t' h1 h2 => hm (sN_le hv h1 h2))
    have hs := sum_oscW_le n (fun t => v R (sN T t)) hw
      (Dset (levT H b) (levT H c) (lset T.μ H b c τ N R))
    have h2 := hcardD R
    linarith only [hs, h2]
  calc _ ≤ _ := h
    _ ≤ (2/3) * W + ∑ R, T.μ R * ((4/3) * (1 + 2 * (6 * (K:ℝ)) ^ 2)) := by
        have hs : ∑ R, T.μ R * ∑ t ∈ range (n-1), oscW (Dset (levT H b) (levT H c)
            (lset T.μ H b c τ N R)) (v R (sN T t)) (v R (sN T (t+1))) ≤
            ∑ R, T.μ R * ((4/3) * (1 + 2 * (6 * (K:ℝ)) ^ 2)) :=
          sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left (hosc R) (hv.hμ R))
        linarith only [hs]
    _ = B0 K * W := by
        unfold B0; rw [← sum_mul, hWsum]; ring

open Classical in
private theorem core_light_bound (T : TSys ι n) (hv : T.Valid) (hr : T.FixedRank)
    (hW : 0 < T.mass univ) (hnr : (2 : ℝ) ≤ n)
    (hsupp : (univ.filter (fun i => T.μ i ≠ 0)).card ≤ 2 * n + 1) :
    let θ := 2 * T.mass univ / (n:ℝ)^3
    let H := univ.filter (fun R => θ ≤ T.μ R)
    ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (if P ∉ H ∨ Q ∉ H then 1 else 0) ≤
      6 * T.mass univ := by
  dsimp only
  set W := T.mass univ
  have hnpos : (0:ℝ) < n := by linarith only [hnr]
  set θ := 2 * W / (n:ℝ)^3 with hθ
  have hθpos : 0 < θ := by positivity
  set H := univ.filter (fun R => θ ≤ T.μ R)
  have h1 := light_bound hv hr H
  have h2 : ∑ R ∈ univ \ H, T.μ R ≤ ((2 * n + 1 : ℕ) : ℝ) * θ := by
    calc ∑ R ∈ univ \ H, T.μ R ≤ ∑ R ∈ univ \ H, (if T.μ R ≠ 0 then θ else 0) := by
          apply sum_le_sum; intro R hR
          have hRH : R ∉ H := (mem_sdiff.1 hR).2
          have hlt : T.μ R < θ := by
            by_contra hc; push Not at hc; exact hRH (mem_filter.2 ⟨mem_univ _, hc⟩)
          split_ifs with h
          · exact hlt.le
          · push Not at h; rw [h]
      _ ≤ ∑ R, (if T.μ R ≠ 0 then θ else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun _ _ _ => by split_ifs <;> linarith only [hθpos])
      _ = ((univ.filter (fun i => T.μ i ≠ 0)).card : ℝ) * θ := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ((2 * n + 1 : ℕ) : ℝ) * θ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsupp) hθpos.le
  have h3 : (n:ℝ) * (((2 * n + 1 : ℕ) : ℝ) * θ) ≤ 6 * W := by
    have e : (n:ℝ) * (((2 * n + 1 : ℕ) : ℝ) * θ) = (4 * n + 2) * W / (n:ℝ)^2 := by
      rw [hθ]; push_cast; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have hW0 := hW.le
    have hq : (4 * (n:ℝ) + 2) ≤ 6 * (n:ℝ)^2 := by
      nlinarith only [hnr, sq_nonneg ((n:ℝ) - 2)]
    nlinarith only [mul_le_mul_of_nonneg_right hq hW0]
  have h4 : (n:ℝ) * ∑ R ∈ univ \ H, T.μ R ≤ (n:ℝ) * (((2 * n + 1 : ℕ) : ℝ) * θ) :=
    mul_le_mul_of_nonneg_left h2 hnpos.le
  exact h1.trans (h4.trans h3)

open Classical in
private theorem edge_indicator_bound
    {ι : Type}
    [Fintype ι]
    [DecidableEq ι]
    {n : ℕ}
    (T : TSys ι n)
    (hv : T.Valid)
    (K : ℕ)
    (b c : ι → ℝ)
    (v : ι → ℝ → ℝ)
    (hvv : ∀ (t : ℕ), t + 1 < n → ∀ P ∈ LN T t, ∀ Q ∈ GN T t, v P (sstar T P Q) = v Q (sstar T P Q))
    (hbc : ∀ (t : ℕ), t + 1 < n → ∀ P ∈ LN T t, ∀ Q ∈ GN T t, c Q - c P = v P (sstar T P Q) *
        (b Q - b P))
    (τ : ℝ)
    (hτpos : 0 < τ)
    (hτhalf : τ ≤ 1 / 2)
    (H : Finset ι)
    (hHpos : ∀ R ∈ H, 0 < T.μ R)
    (N : ℕ)
    (hHN : #H ≤ N)
    (Dw : ℕ)
    (hDw : Dw = Nat.log 2 #H + 2)
    (f : ι → ℝ → ℝ)
    (hf : f = fun R s ↦ GR T.μ H b c τ N R (v R s))
    (hcard : ∀ (R : ι), #(lset T.μ H b c τ N R) ≤ 6 * K)
    (Sb : ι → Finset ℕ)
    (hSb : Sb = fun R ↦ filter (sigT T.μ H b τ R) (range N))
    (Sc : ι → Finset ℕ)
    (hSc : Sc = fun R ↦ filter (sigT T.μ H c τ R) (range N))
    (tup : ι → Finset ((ℕ × ℕ) × ℤ))
    (htup : tup = fun R ↦ (Sb R ×ˢ Sc R) ×ˢ Icc (-↑Dw) ↑Dw)
    (X : Finset ((_ : ι) × (ℕ × ℕ) × ℤ))
    (hX : X = H.sigma tup)
    (ind : (_ : ι) × (ℕ × ℕ) × ℤ → ℕ → ι → ι → ℝ :=
    fun x _ P Q ↦
    if
    (P = x.fst ∨ Q = x.fst) ∧
    b P < b Q ∧
    v P (sstar T P Q) ≠ 0 ∧
    Int.log 2 |v P (sstar T P Q)| = levT H b x.snd.1.1 - levT H c x.snd.1.2 + x.snd.2 then
    1
    else 0)
    (hind : ind = fun x _ P Q ↦
    if
    (P = x.fst ∨ Q = x.fst) ∧
    b P < b Q ∧
    v P (sstar T P Q) ≠ 0 ∧
    Int.log 2 |v P (sstar T P Q)| = levT H b x.snd.1.1 - levT H c x.snd.1.2 + x.snd.2 then
    1
    else 0)
    (I0 : ℕ → ι → ι → ℝ)
    (hI0 : I0 = fun _ P Q ↦ if b P < b Q ∧ v P (sstar T P Q) ≠ 0 then 0 else 1)
    (Il : ℕ → ι → ι → ℝ)
    (hIl : Il = fun _ P Q ↦ if P ∉ H ∨ Q ∉ H then 1 else 0)
    (Ib : ℕ → ι → ι → ℝ)
    (hIb : Ib = fun t P Q ↦ ∑ x ∈ X, ind x t P Q)
    (hind0 : ∀ (x : (_ : ι) × (ℕ × ℕ) × ℤ) (t : ℕ) (P Q : ι), 0 ≤ ind x t P Q)
    (hIb0 : ∀ (t : ℕ) (P Q : ι), 0 ≤ Ib t P Q)
    (hI00 : ∀ (t : ℕ) (P Q : ι), 0 ≤ I0 t P Q)
    (hIl0 : ∀ (t : ℕ) (P Q : ι), 0 ≤ Il t P Q)
    (hcg : cgap K ≤ 1 / 3) :
    ∀ t ∈ range (n - 1),
      ∀ (P Q : ι),
        cgap K * em T t P Q - (em T t P Q * I0 t P Q + em T t P Q * Il t P Q +
            em T t P Q * Ib t P Q) ≤
          em T t P Q * (f Q (sstar T P Q) - f P (sstar T P Q)) := by
  intro t ht P Q
  rw [mem_range] at ht
  have ht1 : t + 1 < n := by omega
  by_cases hPQ : P ∈ LN T t ∧ Q ∈ GN T t
  swap
  · have : em T t P Q = 0 := by unfold em; rw [ite_eq_right hPQ]
    rw [this]; simp
  have hem := em_nonneg hv t P Q
  have hfQ := abs_GR_le T.μ H b c τ N Q (v Q (sstar T P Q))
  have hfP := abs_GR_le T.μ H b c τ N P (v P (sstar T P Q))
  have hfb : -(2/3) ≤ f Q (sstar T P Q) - f P (sstar T P Q) := by
    simp only [hf]; rw [abs_le] at hfQ hfP; linarith only [hfQ.1, hfP.2]
  have key : (1 ≤ I0 t P Q + Il t P Q + Ib t P Q) ∨
      (cgap K ≤ f Q (sstar T P Q) - f P (sstar T P Q)) := by
    have hI00' := hI00 t P Q; have hIl0' := hIl0 t P Q; have hIb0' := hIb0 t P Q
    by_cases h0 : b P < b Q ∧ v P (sstar T P Q) ≠ 0
    swap
    · left
      have h : I0 t P Q = 1 := by simp only [hI0]; rw [ite_eq_right h0]
      linarith only [h, hIl0', hIb0']
    by_cases hl : P ∉ H ∨ Q ∉ H
    · left
      have h : Il t P Q = 1 := by simp only [hIl]; rw [ite_eq_left hl]
      linarith only [h, hI00', hIb0']
    push Not at hl
    obtain ⟨hPH, hQH⟩ := hl
    have hbc' := hbc t ht1 P hPQ.1 Q hPQ.2
    obtain ⟨rb, rc, hsb, hsc, hkey⟩ := sep_both H b c hPH hQH h0.1 h0.2 hbc'
    by_cases hbd : ∃ R, (R = P ∨ R = Q) ∧ ∃ k ∈ range N, ∃ k' ∈ range N,
        sigT T.μ H b τ R k ∧ sigT T.μ H c τ R k' ∧
        |levT H b k - (levT H c k' + Int.log 2 |v P (sstar T P Q)|)| ≤ (Dw : ℤ)
    · left
      obtain ⟨R, hR, k, hk, k', hk', hsk, hsk', hd⟩ := hbd
      have hRH : R ∈ H := by rcases hR with rfl | rfl <;> assumption
      rw [abs_le] at hd
      have hxX : (⟨R, ((k, k'), Int.log 2 |v P (sstar T P Q)| - (levT H b k - levT H c k'))⟩ :
          Σ _ : ι, (ℕ × ℕ) × ℤ) ∈ X := by
        rw [hX, mem_sigma]
        refine ⟨hRH, ?_⟩
        simp only [htup, hSb, hSc, mem_product, mem_filter, mem_Icc]
        exact ⟨⟨⟨hk, hsk⟩, ⟨hk', hsk'⟩⟩, by omega, by omega⟩
      have h1 : ind ⟨R, ((k, k'), Int.log 2 |v P (sstar T P Q)| -
          (levT H b k - levT H c k'))⟩ t P Q = 1 := by
        simp only [hind]
        rw [ite_eq_left]
        refine ⟨?_, h0.1, h0.2, by ring⟩
        rcases hR with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have h2 : ind ⟨R, ((k, k'), Int.log 2 |v P (sstar T P Q)| -
          (levT H b k - levT H c k'))⟩ t P Q ≤ Ib t P Q := by
        simp only [hIb]
        exact single_le_sum (f := fun x => ind x t P Q) (fun x _ => hind0 x t P Q) hxX
      linarith only [h1, h2, hI00', hIl0']
    · right
      have hnb : ∀ R, (R = P ∨ R = Q) → ∀ k k', sigT T.μ H b τ R k → sigT T.μ H c τ R k' →
          |levT H b k - (levT H c k' + Int.log 2 |v P (sstar T P Q)|)| ≤ (Dw : ℤ) → False := by
        intro R hR k k' h1 h2 h3
        have hRH : R ∈ H := by rcases hR with rfl | rfl <;> assumption
        have hkN : k ∈ range N := by
          obtain ⟨u, hu, rfl⟩ := cut_of_sigT T.μ H b hv.hμ hτpos hRH (hHpos R hRH) h1
          exact mem_range.2 ((rank_lt_card H b hu).trans_le hHN)
        have hk'N : k' ∈ range N := by
          obtain ⟨u, hu, rfl⟩ := cut_of_sigT T.μ H c hv.hμ hτpos hRH (hHpos R hRH) h2
          exact mem_range.2 ((rank_lt_card H c hu).trans_le hHN)
        exact hbd ⟨R, hR, k, hkN, k', hk'N, h1, h2, h3⟩
      have hkey' : |levT H b rb - (levT H c rc + Int.log 2 |v P (sstar T P Q)|)| ≤
          (Dw : ℤ) := by
        have : ((Dw : ℕ) : ℤ) = (Nat.log 2 H.card : ℤ) + 2 := by rw [hDw]; push_cast; ring
        rw [this]; exact hkey
      have hg := good_gap T.μ H b c τ N hv.hμ hτpos hτhalf hHN P Q hPH hQH (hHpos P hPH)
        (hHpos Q hQH) (v P (sstar T P Q)) h0.2 (Dw : ℤ) rb rc hsb hsc hkey' hnb
      have hpow : (1/4:ℝ) ^ (6 * K) ≤ (1/4) ^ (lset T.μ H b c τ N P).card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (hcard P)
      have hfQ' : f Q (sstar T P Q) = GR T.μ H b c τ N Q (v P (sstar T P Q)) := by
        simp only [hf]; rw [hvv t ht1 P hPQ.1 Q hPQ.2]
      rw [hfQ']
      unfold cgap
      simp only [hf]
      linarith only [hg, hpow]
  rcases key with h | h
  · have hdiff : cgap K - (I0 t P Q + Il t P Q + Ib t P Q) ≤
        f Q (sstar T P Q) - f P (sstar T P Q) := by linarith only [h, hcg, hfb]
    linarith only [mul_le_mul_of_nonneg_left hdiff hem]
  · have hsum0 : 0 ≤ em T t P Q * I0 t P Q + em T t P Q * Il t P Q + em T t P Q * Ib t P Q :=
      add_nonneg (add_nonneg (mul_nonneg hem (hI00 t P Q)) (mul_nonneg hem (hIl0 t P Q)))
        (mul_nonneg hem (hIb0 t P Q))
    linarith only [mul_le_mul_of_nonneg_left h hem, hsum0]

open Classical in
private theorem dyadic_indicator_sum_bound
    {ι : Type}
    [Fintype ι]
    [DecidableEq ι]
    {n : ℕ}
    (T : TSys ι n)
    (b c : ι → ℝ)
    (v : ι → ℝ → ℝ)
    (ρ : ι → ℝ)
    (KB : ℝ)
    (hdyadicRange : ∀ (R : ι) (k : ℤ),
    (∑ t ∈ range (n - 1),
    ∑ P,
    ∑ Q,
    em T t P Q *
    if (P = R ∨ Q = R) ∧ b P < b Q ∧ v P (sstar T P Q) ≠ 0 ∧ Int.log 2 |v P (sstar T P Q)| =
        k then 1
    else 0) ≤
    ρ R)
    (W : ℝ)
    (hρ : ∑ R, ρ R ≤ KB * W)
    (τ : ℝ)
    (H : Finset ι)
    (Dw : ℕ)
    (S : ℝ)
    (hS1 : 1 ≤ S)
    (hsig : ∀ (p : ι → ℝ), ∀ R ∈ H, ∀ (J : Finset ℕ), (∀ k ∈ J, sigT T.μ H p τ R k) → ↑(#J) ≤ S)
    (N : ℕ) (Sb : ι → Finset ℕ)
    (Sc : ι → Finset ℕ)
    (tup : ι → Finset ((ℕ × ℕ) × ℤ))
    (hSb : Sb = fun R ↦ (range N).filter (sigT T.μ H b τ R))
    (hSc : Sc = fun R ↦ (range N).filter (sigT T.μ H c τ R))
    (htup : tup = fun R ↦ (Sb R ×ˢ Sc R) ×ˢ Icc (-(Dw : ℤ)) (Dw : ℤ))
    (X : Finset (Σ _ : ι, (ℕ × ℕ) × ℤ))
    (hX : X = H.sigma tup)
    (ind : (Σ _ : ι, (ℕ × ℕ) × ℤ) → ℕ → ι → ι → ℝ)
    (hind : ind = fun x _ P Q ↦
    if
    (P = x.fst ∨ Q = x.fst) ∧
    b P < b Q ∧
    v P (sstar T P Q) ≠ 0 ∧
    Int.log 2 |v P (sstar T P Q)| = levT H b x.snd.1.1 - levT H c x.snd.1.2 + x.snd.2 then
    1
    else 0)
    (Ib : ℕ → ι → ι → ℝ)
    (hIb : Ib = fun t P Q ↦ ∑ x ∈ X, ind x t P Q)
    (hρ0 : ∀ (R : ι), 0 ≤ ρ R) :
    ∑ t ∈ range (n - 1), ∑ P, ∑ Q, em T t P Q * Ib t P Q ≤ S ^ 2 * (2 * ↑Dw + 1) * (KB * W) := by
  calc ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * Ib t P Q
      = ∑ t ∈ range (n-1), ∑ P, ∑ Q, ∑ x ∈ X, em T t P Q * ind x t P Q := by
        simp only [hIb, mul_sum]
    _ = ∑ t ∈ range (n-1), ∑ P, ∑ x ∈ X, ∑ Q, em T t P Q * ind x t P Q := by
        apply sum_congr rfl; intro t _; apply sum_congr rfl; intro P _; exact sum_comm
    _ = ∑ t ∈ range (n-1), ∑ x ∈ X, ∑ P, ∑ Q, em T t P Q * ind x t P Q := by
        apply sum_congr rfl; intro t _; exact sum_comm
    _ = ∑ x ∈ X, ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * ind x t P Q := sum_comm
    _ ≤ ∑ x ∈ X, ρ x.1 :=
        sum_le_sum (fun x _ => by
          rw [hind]
          exact hdyadicRange x.1 (levT H b x.2.1.1 - levT H c x.2.1.2 + x.2.2))
    _ = ∑ R ∈ H, ((tup R).card : ℝ) * ρ R := by
        rw [hX, sum_sigma]; apply sum_congr rfl; intro R _; dsimp only
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ R ∈ H, (S ^ 2 * (2 * Dw + 1)) * ρ R := by
        apply sum_le_sum; intro R hR
        apply mul_le_mul_of_nonneg_right _ (hρ0 R)
        have h1 := hsig b R hR (Sb R) (fun j hj => (mem_filter.mp (hSb ▸ hj)).2)
        have h2 := hsig c R hR (Sc R) (fun j hj => (mem_filter.mp (hSc ▸ hj)).2)
        have h3 : ((Icc (-(Dw : ℤ)) Dw).card : ℝ) = 2 * Dw + 1 := by
          rw [Int.card_Icc]
          have : ((Dw : ℤ) + 1 - -(Dw : ℤ)).toNat = 2 * Dw + 1 := by omega
          rw [this]; push_cast; ring
        simp only [htup, card_product]
        push_cast
        rw [h3]
        have h4 : (0:ℝ) ≤ (Sb R).card := Nat.cast_nonneg _
        have h5 : (0:ℝ) ≤ (Sc R).card := Nat.cast_nonneg _
        have h6 : ((Sb R).card : ℝ) * (Sc R).card ≤ S * S :=
            mul_le_mul h1 h2 h5 (zero_le_one.trans hS1)
        have h7 : (0:ℝ) ≤ 2 * Dw + 1 := by positivity
        simpa only [pow_two] using mul_le_mul_of_nonneg_right h6 h7
    _ ≤ ∑ R, (S ^ 2 * (2 * Dw + 1)) * ρ R :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun R _ _ => mul_nonneg (by positivity) (hρ0 R))
    _ = S ^ 2 * (2 * Dw + 1) * ∑ R, ρ R := by rw [mul_sum]
    _ ≤ S ^ 2 * (2 * Dw + 1) * (KB * W) :=
        mul_le_mul_of_nonneg_left hρ (by positivity)

open Classical in
theorem core (T : TSys ι n) (hv : T.Valid) (hr : T.FixedRank) (hW : 0 < T.mass univ)
    (K : ℕ) (hK : 1 ≤ K) (hn : 2 ^ K ≤ n)
    (hsupp : (univ.filter (fun i => T.μ i ≠ 0)).card ≤ 2 * n + 1)
    (b c : ι → ℝ) (v : ι → ℝ → ℝ) (hmono : ∀ R, Monotone (v R) ∨ Antitone (v R))
    (hvv : ∀ t, t + 1 < n → ∀ P ∈ LN T t, ∀ Q ∈ GN T t, v P (sstar T P Q) = v Q (sstar T P Q))
    (hbc : ∀ t, t + 1 < n → ∀ P ∈ LN T t, ∀ Q ∈ GN T t,
      c Q - c P = v P (sstar T P Q) * (b Q - b P))
    (ρ : ι → ℝ) (KB K0 : ℝ) (hKB : 0 ≤ KB) (hK0 : 0 ≤ K0) (hρ : ∑ R, ρ R ≤ KB * T.mass univ)
    (hdyadicRange : ∀ R (k : ℤ), ∑ t ∈ range (n - 1), ∑ P, ∑ Q, em T t P Q *
      (if (P = R ∨ Q = R) ∧ b P < b Q ∧ v P (sstar T P Q) ≠ 0 ∧
        Int.log 2 |v P (sstar T P Q)| = k then 1 else 0) ≤ ρ R)
    (hbad0 : ∑ t ∈ range (n - 1), ∑ P, ∑ Q, em T t P Q *
      (if b P < b Q ∧ v P (sstar T P Q) ≠ 0 then 0 else 1) ≤ K0 * T.mass univ) :
    T.adjDistSum ≤ Ccore K KB K0 * (1 + 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n) ^ 2 *
      (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1) * T.mass univ := by
  set W := T.mass univ with hWdef
  have hWsum : (∑ i, T.μ i) = W := rfl
  have hn2 : 2 ≤ n := le_trans (by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^K := Nat.pow_le_pow_right (by norm_num) hK) hn
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0:ℝ) < n := by linarith
  set ρn := (n:ℝ) ^ ((K:ℝ)⁻¹) with hρn
  have hKne : K ≠ 0 := by omega
  have hρn2 : 2 ≤ ρn := by
    have h1 : ((2:ℝ)^K) ^ ((K:ℝ)⁻¹) = 2 := Real.pow_rpow_inv_natCast (by norm_num) hKne
    have h2 : ((2:ℝ)^K) ^ ((K:ℝ)⁻¹) ≤ ρn :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by positivity)
    linarith
  have hρnK : ρn ^ K = n := Real.rpow_inv_natCast_pow hnpos.le hKne
  set τ := ρn⁻¹ with hτ
  have hτpos : 0 < τ := inv_pos.2 (by linarith)
  have hτhalf : τ ≤ 1/2 := by
    rw [hτ, inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have hτ1 : τ ≤ 1 := by linarith
  have hτK : τ ^ (3 * K) = ((n:ℝ) ^ 3)⁻¹ := by
    rw [pow_mul', hτ, inv_pow, hρnK, inv_pow]
  have hn3 : (0:ℝ) < (n:ℝ)^3 := by positivity
  have hn8 : (8:ℝ) ≤ (n:ℝ)^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hnr 3
    norm_num at this; linarith
  set θ := 2 * W / (n:ℝ)^3 with hθ
  have hθpos : 0 < θ := by positivity
  have hθW : θ ≤ W := by
    rw [hθ, div_le_iff₀ hn3]; nlinarith
  have hτKW : τ ^ (3 * K) * (∑ i, T.μ i) < θ := by
    rw [hτK, hWsum, hθ, inv_mul_eq_div]
    exact div_lt_div_of_pos_right (by linarith) hn3
  set H : Finset ι := univ.filter (fun R => θ ≤ T.μ R) with hH
  have hHθ : ∀ R ∈ H, θ ≤ T.μ R := fun R hR => (mem_filter.1 hR).2
  have hHpos : ∀ R ∈ H, 0 < T.μ R := fun R hR => lt_of_lt_of_le hθpos (hHθ R hR)
  have hHcard : H.card ≤ 2 * n + 1 := by
    refine le_trans (card_le_card ?_) hsupp
    intro R hR
    have := hHpos R hR
    rw [mem_filter]; exact ⟨mem_univ _, this.ne'⟩
  set N := Fintype.card ι with hNdef
  have hHN : H.card ≤ N := card_le_univ H
  set Dw : ℕ := Nat.log 2 H.card + 2 with hDw
  have hDwle : (Dw : ℝ) ≤ (Nat.log 2 (2 * n + 1) : ℝ) + 2 := by
    have h1 : Nat.log 2 H.card ≤ Nat.log 2 (2 * n + 1) := Nat.log_mono_right hHcard
    have h2 : Dw ≤ Nat.log 2 (2 * n + 1) + 2 := by omega
    exact_mod_cast h2
  set S := 1 + 3 * ρn * Real.log n with hS
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hS1 : 1 ≤ S := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 3 * ρn) hlogn; linarith
  have hsig : ∀ (p : ι → ℝ) (R : ι), R ∈ H → ∀ (J : Finset ℕ),
      (∀ k ∈ J, sigT T.μ H p τ R k) → (J.card : ℝ) ≤ S := by
    intro p R hR J hJ
    have h := card_sigT_le T.μ H p hv.hμ hτpos hτ1 hθpos (by rw [hWsum]; exact hθW) hR
      (hHθ R hR) J hJ
    have e : (∑ i, T.μ i) / θ = (n:ℝ)^3 / 2 := by
      rw [hWsum, hθ]; field_simp
    rw [e] at h
    have hl0 : Real.log ((n:ℝ)^3) = 3 * Real.log n := by rw [Real.log_pow]; norm_num
    have hl : Real.log ((n:ℝ)^3 / 2) ≤ 3 * Real.log n := by
      rw [← hl0]; exact Real.log_le_log (by positivity) (by linarith)
    have e2 : Real.log ((n:ℝ)^3 / 2) / τ = ρn * Real.log ((n:ℝ)^3 / 2) := by
      rw [hτ, div_inv_eq_mul, mul_comm]
    rw [e2] at h
    have h3 : ρn * Real.log ((n:ℝ)^3 / 2) ≤ ρn * (3 * Real.log n) :=
      mul_le_mul_of_nonneg_left hl (by linarith only [hρn2])
    have h4 : ρn * (3 * Real.log n) = 3 * ρn * Real.log n := by ring
    linarith only [hS, h, h3, h4]
  set f : ι → ℝ → ℝ := fun R s => GR T.μ H b c τ N R (v R s) with hf
  set E := ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q with hEdef
  have hE : T.adjDistSum = E := by
    rw [adjDistSum_eq]; apply sum_congr rfl; intro t ht
    rw [mem_range] at ht
    rw [em_total hv hr (by omega)]
  have hE0 : 0 ≤ E := sum_nonneg (fun t _ => sum_nonneg (fun P _ =>
    sum_nonneg (fun Q _ => em_nonneg hv t P Q)))
  have hcard : ∀ R, (lset T.μ H b c τ N R).card ≤ 6 * K := by
    intro R
    have h := card_lset_le T.μ H b c τ N hv.hμ hτpos.le hτ1 θ (3 * K) hτKW hHθ R
    omega
  have hpot : ∑ t ∈ range (n-1), ∑ P, ∑ Q,
      em T t P Q * (f Q (sstar T P Q) - f P (sstar T P Q)) ≤ B0 K * W :=
    core_potential_bound T hv hr K b c v H τ N hmono hcard
  set Sb : ι → Finset ℕ := fun R => (range N).filter (sigT T.μ H b τ R) with hSb
  set Sc : ι → Finset ℕ := fun R => (range N).filter (sigT T.μ H c τ R) with hSc
  set tup : ι → Finset ((ℕ × ℕ) × ℤ) := fun R =>
    (Sb R ×ˢ Sc R) ×ˢ Icc (-(Dw : ℤ)) Dw with htup
  set X := H.sigma tup with hX
  set ind : (Σ _ : ι, (ℕ × ℕ) × ℤ) → ℕ → ι → ι → ℝ := fun x t P Q =>
    if (P = x.1 ∨ Q = x.1) ∧ b P < b Q ∧ v P (sstar T P Q) ≠ 0 ∧
      Int.log 2 |v P (sstar T P Q)| = levT H b x.2.1.1 - levT H c x.2.1.2 + x.2.2 then 1 else 0
    with hind
  set I0 : ℕ → ι → ι → ℝ := fun t P Q =>
    if b P < b Q ∧ v P (sstar T P Q) ≠ 0 then 0 else 1 with hI0
  set Il : ℕ → ι → ι → ℝ := fun t P Q => if P ∉ H ∨ Q ∉ H then 1 else 0 with hIl
  set Ib : ℕ → ι → ι → ℝ := fun t P Q => ∑ x ∈ X, ind x t P Q with hIb
  have hind0 : ∀ x t P Q, 0 ≤ ind x t P Q := by
    intro x t P Q; simp only [hind]; split_ifs <;> norm_num
  have hIb0 : ∀ t P Q, 0 ≤ Ib t P Q := fun t P Q => sum_nonneg (fun x _ => hind0 x t P Q)
  have hI00 : ∀ t P Q, 0 ≤ I0 t P Q := by intro t P Q; simp only [hI0]; split_ifs <;> norm_num
  have hIl0 : ∀ t P Q, 0 ≤ Il t P Q := by intro t P Q; simp only [hIl]; split_ifs <;> norm_num
  have hcg := cgap_le K hK
  have hcg0 := cgap_pos K
  have hedge : ∀ t ∈ range (n-1), ∀ P Q,
      cgap K * em T t P Q - (em T t P Q * I0 t P Q + em T t P Q * Il t P Q +
        em T t P Q * Ib t P Q) ≤ em T t P Q * (f Q (sstar T P Q) - f P (sstar T P Q)) := by
    exact edge_indicator_bound T hv K b c v hvv hbc τ hτpos hτhalf H hHpos N hHN Dw hDw f hf
      hcard Sb hSb Sc hSc tup htup X hX ind hind I0 hI0 Il hIl Ib hIb hind0 hIb0 hI00 hIl0 hcg
  have hsum : ∑ t ∈ range (n-1), ∑ P, ∑ Q, (cgap K * em T t P Q -
      (em T t P Q * I0 t P Q + em T t P Q * Il t P Q + em T t P Q * Ib t P Q)) ≤
      ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (f Q (sstar T P Q) - f P (sstar T P Q)) :=
    sum_le_sum (fun t ht => sum_le_sum (fun P _ => sum_le_sum (fun Q _ => hedge t ht P Q)))
  have hsplit : ∑ t ∈ range (n-1), ∑ P, ∑ Q, (cgap K * em T t P Q -
      (em T t P Q * I0 t P Q + em T t P Q * Il t P Q + em T t P Q * Ib t P Q)) =
      cgap K * E - (∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * I0 t P Q +
        ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * Il t P Q +
        ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * Ib t P Q) :=
    triple_lin (em T) (fun t P Q => em T t P Q * I0 t P Q) (fun t P Q => em T t P Q * Il t P Q)
      (fun t P Q => em T t P Q * Ib t P Q) (cgap K) (range (n-1))
  rw [hsplit] at hsum
  have hA0 : ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * I0 t P Q ≤ K0 * W := hbad0
  have hAl : ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * Il t P Q ≤ 6 * W :=
    core_light_bound T hv hr hW hnr hsupp
  have hρ0 : ∀ R, 0 ≤ ρ R := by
    intro R
    refine le_trans ?_ (hdyadicRange R 0)
    exact sum_nonneg (fun t _ => sum_nonneg (fun P _ => sum_nonneg (fun Q _ =>
      mul_nonneg (em_nonneg hv t P Q) (by split_ifs <;> norm_num))))
  have hAb : ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * Ib t P Q ≤
      S ^ 2 * (2 * Dw + 1) * (KB * W) := by
    exact dyadic_indicator_sum_bound T b c v ρ KB hdyadicRange W hρ τ H Dw S hS1 hsig N Sb Sc tup
      hSb hSc htup X hX ind rfl Ib hIb hρ0
  rw [hE]
  have hfinal : cgap K * E ≤ B0 K * W + K0 * W + 6 * W + S ^ 2 * (2 * Dw + 1) * (KB * W) := by
    linarith only [hsum, hpot, hA0, hAl, hAb]
  have hB0 := B0_nonneg K
  have hS2 : 1 ≤ S ^ 2 := by nlinarith only [hS1, sq_nonneg (S - 1)]
  have hDl : (2 * (Dw : ℝ) + 1) ≤ 2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1 :=
      by linarith only [hDwle]
  have hD1 : (1:ℝ) ≤ 2 * Dw + 1 := by
    linarith only [(Nat.cast_nonneg Dw : (0:ℝ) ≤ Dw)]
  have hF : S ^ 2 * (2 * (Dw : ℝ) + 1) ≤
      S ^ 2 * (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1) :=
    mul_le_mul_of_nonneg_left hDl (by positivity)
  have hF1 : 1 ≤ S ^ 2 * (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1) := by
    have hprod : 1 ≤ S ^ 2 * (2 * (Dw : ℝ) + 1) := by
      simpa only [one_mul] using mul_le_mul hS2 hD1 zero_le_one (zero_le_one.trans hS2)
    exact hprod.trans hF
  have hE2 : cgap K * E ≤
      (B0 K + K0 + 6 + KB) * (S ^ 2 * (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1)) * W := by
    have hW0 := hW.le
    have h1 : S ^ 2 * (2 * Dw + 1) * (KB * W) ≤
        (S ^ 2 * (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1)) * (KB * W) :=
      mul_le_mul_of_nonneg_right hF (by positivity)
    have h2 : (B0 K + K0 + 6) * W ≤
        (B0 K + K0 + 6) * (S ^ 2 * (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1)) * W := by
      have h0 : 0 ≤ (B0 K + K0 + 6) * W := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right hF1 h0]
    nlinarith only [hfinal, h1, h2]
  unfold Ccore
  calc E = (1 / cgap K) * (cgap K * E) := by field_simp
    _ ≤ (1 / cgap K) * ((B0 K + K0 + 6 + KB) *
          (S ^ 2 * (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1)) * W) :=
        mul_le_mul_of_nonneg_left hE2 (by positivity)
    _ = 1 / cgap K * (B0 K + K0 + 6 + KB) * S ^ 2 *
          (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1) * W := by ring

end core

end Segments

section Rectangles


open Classical in
/--
The mono on functions of type `(∀ t t', t ≤ t' → t' < n → w t ≤ w t') ∨ (∀ t t', t ≤ t' → t'
< n → w t' ≤ w t)`.
-/
def MonoOn (n : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ t t', t ≤ t' → t' < n → w t ≤ w t') ∨ (∀ t t', t ≤ t' → t' < n → w t' ≤ w t)

open Classical in
/-- The sbetween given by `(x < z ∧ z < y) ∨ (y < z ∧ z < x)`. -/
def sbetween (x y z : ℝ) : Prop := (x < z ∧ z < y) ∨ (y < z ∧ z < x)

open Classical in
lemma between_lemma {n : ℕ} {w : ℕ → ℝ} (hw : MonoOn n w) {B : Set ℝ} (hB : B.OrdConnected)
    {t t' : ℕ} (htt : t < t') (ht' : t' + 1 < n) {z z' : ℝ} (hz : z ∈ B) (hz' : z' ∈ B)
    (hbz : sbetween (w t) (w (t + 1)) z)
    (hbz' : sbetween (w t') (w (t' + 1)) z') :
    w (t+1) ∈ B ∧ w t' ∈ B := by
  rcases hw with hm | hm
  · have h1 := hm t (t+1) (by omega) (by omega)
    have h2 := hm (t+1) t' (by omega) (by omega)
    have h3 := hm t' (t'+1) (by omega) (by omega)
    have hz1 : z < w (t+1) := by rcases hbz with h | h <;> [exact h.2; linarith [h.1, h.2]]
    have hz2 : w t' < z' := by rcases hbz' with h | h <;> [exact h.1; linarith [h.1, h.2]]
    constructor
    · exact hB.out hz hz' ⟨hz1.le, by linarith⟩
    · exact hB.out hz hz' ⟨by linarith, hz2.le⟩
  · have h1 := hm t (t+1) (by omega) (by omega)
    have h2 := hm (t+1) t' (by omega) (by omega)
    have h3 := hm t' (t'+1) (by omega) (by omega)
    have hz1 : w (t+1) < z := by rcases hbz with h | h <;> [linarith [h.1, h.2]; exact h.1]
    have hz2 : z' < w t' := by rcases hbz' with h | h <;> [linarith [h.1, h.2]; exact h.2]
    constructor
    · exact hB.out hz' hz ⟨by linarith, hz1.le⟩
    · exact hB.out hz' hz ⟨hz2.le, by linarith⟩

open Classical in
lemma card_cross_out_le {n : ℕ} {w : ℕ → ℝ} (hw : MonoOn n w) {B : Set ℝ} (hB : B.OrdConnected) :
    ((range (n-1)).filter (fun t => w t ∉ B ∧ ∃ z ∈ B, sbetween (w t) (w (t+1)) z)).card ≤ 1 := by
  rw [card_le_one]
  have aux : ∀ a b, a ∈ (range (n-1)).filter (fun t => w t ∉ B ∧ ∃ z ∈ B,
      sbetween (w t) (w (t+1)) z) →
      b ∈ (range (n-1)).filter (fun t => w t ∉ B ∧ ∃ z ∈ B, sbetween (w t) (w (t+1)) z) →
      a < b → False := by
    intro a b ha hb hab
    simp only [mem_filter, mem_range] at ha hb
    obtain ⟨z, hz, hbz⟩ := ha.2.2
    obtain ⟨z', hz', hbz'⟩ := hb.2.2
    exact hb.2.1 (between_lemma hw hB hab (by omega) hz hz' hbz hbz').2
  intro a ha b hb
  rcases lt_trichotomy a b with h | h | h
  · exact (aux a b ha hb h).elim
  · exact h
  · exact (aux b a hb ha h).elim

open Classical in
lemma card_cross_out_le' {n : ℕ} {w : ℕ → ℝ} (hw : MonoOn n w) {B : Set ℝ} (hB : B.OrdConnected) :
    ((range (n-1)).filter (fun t => w (t+1) ∉ B ∧ ∃ z ∈ B, sbetween (w t) (w (t+1)) z)).card ≤
        1 := by
  rw [card_le_one]
  have aux : ∀ a b, a ∈ (range (n-1)).filter
        (fun t => w (t+1) ∉ B ∧ ∃ z ∈ B, sbetween (w t) (w (t+1)) z) →
      b ∈ (range (n-1)).filter (fun t => w (t+1) ∉ B ∧ ∃ z ∈ B, sbetween (w t) (w (t+1)) z) →
      a < b → False := by
    intro a b ha hb hab
    simp only [mem_filter, mem_range] at ha hb
    obtain ⟨z, hz, hbz⟩ := ha.2.2
    obtain ⟨z', hz', hbz'⟩ := hb.2.2
    exact ha.2.1 (between_lemma hw hB hab (by omega) hz hz' hbz hbz').1
  intro a ha b hb
  rcases lt_trichotomy a b with h | h | h
  · exact (aux a b ha hb h).elim
  · exact h
  · exact (aux b a hb ha h).elim

open Classical in
lemma card_shift_le {n : ℕ} (p : ℕ → Prop) :
    ((range (n-1)).filter (fun t => p (t+1))).card ≤ ((range n).filter p).card := by
  apply card_le_card_of_injOn (fun t => t + 1)
  · intro t ht
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ht ⊢
    exact ⟨by omega, ht.2⟩
  · intro a _ b _ h; simpa using h

open Classical in
lemma card_range_le_fin {n : ℕ} (p : ℕ → Prop) :
    ((range n).filter p).card ≤ (univ.filter (fun t : Fin n => p t.val)).card := by
  have hsub : (range n).filter p ⊆ (univ.filter (fun t : Fin n => p t.val)).image Fin.val := by
    intro t ht
    simp only [mem_filter, mem_range] at ht
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
  exact (card_le_card hsub).trans card_image_le

open Classical in
lemma sum_convex_tele (S : Finset ℕ) (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    (g : ℕ → ℝ) (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1) :
    ∑ t ∈ S, (g t - g (t+1)) ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hSe : S = Ico (S.min' hne) (S.max' hne + 1) := by
    ext c
    simp only [mem_Ico]
    constructor
    · intro hc; exact ⟨S.min'_le c hc, Nat.lt_succ_of_le (S.le_max' c hc)⟩
    · intro hc
      exact hS _ (S.min'_mem hne) _ (S.max'_mem hne) c hc.1 (Nat.lt_succ_iff.1 hc.2)
  rw [hSe, sum_Ico_eq_sum_range]
  have := sum_range_sub' (fun i => g (S.min' hne + i)) (S.max' hne + 1 - S.min' hne)
  have e : ∀ i, g (S.min' hne + i) - g (S.min' hne + i + 1) =
      g (S.min' hne + i) - g (S.min' hne + (i + 1)) := by intro i; rw [add_assoc]
  simp only [e]
  rw [this]
  linarith [hg1 (S.min' hne + 0), hg0 (S.min' hne + (S.max' hne + 1 - S.min' hne))]

open Classical in
/-- The in b given by `(0 < u ↔ pos = true) ∧ (2:ℝ) ^ k ≤ |u| ∧ |u| < (2:ℝ) ^ (k + 1)`. -/
def inB (u : ℝ) (pos : Bool) (k : ℤ) : Prop :=
  (0 < u ↔ pos = true) ∧ (2:ℝ) ^ k ≤ |u| ∧ |u| < (2:ℝ) ^ (k + 1)

open Classical in
lemma inB_ordConnected (pos : Bool) (k : ℤ) : ({u | inB u pos k} : Set ℝ).OrdConnected := by
  constructor
  intro x hx y hy z hz
  simp only [Set.mem_ofPred_eq, inB] at hx hy ⊢
  obtain ⟨hz1, hz2⟩ := hz
  have hk := two_zpow_pos k
  cases pos with
  | true =>
    simp only [iff_true] at hx hy ⊢
    have hzpos : 0 < z := lt_of_lt_of_le hx.1 hz1
    rw [abs_of_pos hx.1] at hx; rw [abs_of_pos hy.1] at hy; rw [abs_of_pos hzpos]
    exact ⟨hzpos, by linarith [hx.2.1], by linarith [hy.2.2]⟩
  | false =>
    simp only [Bool.false_eq_true, iff_false, not_lt] at hx hy ⊢
    have hxne : x ≠ 0 := fun h => by rw [h, abs_zero] at hx; linarith [hx.2.1]
    have hyne : y ≠ 0 := fun h => by rw [h, abs_zero] at hy; linarith [hy.2.1]
    have hxn : x < 0 := lt_of_le_of_ne hx.1 hxne
    have hyn : y < 0 := lt_of_le_of_ne hy.1 hyne
    have hzn : z < 0 := lt_of_le_of_lt hz2 hyn
    rw [abs_of_neg hxn] at hx; rw [abs_of_neg hyn] at hy; rw [abs_of_neg hzn]
    exact ⟨hzn.le, by linarith [hy.2.1], by linarith [hx.2.2]⟩

open Classical in
lemma inB_of_log {u : ℝ} (hu : u ≠ 0) : inB u (decide (0 < u)) (Int.log 2 |u|) := by
  refine ⟨by simp, zpow_log_le (abs_pos.2 hu), lt_zpow_log_succ _⟩

open Classical in
lemma card_inB_fin {n : ℕ} (u : Fin n → ℝ) (b₁ : ℕ) (hb : DyadicMult u b₁) (pos : Bool) (k : ℤ) :
    (univ.filter (fun t : Fin n => inB (u t) pos k)).card ≤ b₁ := by
  have := hb.2 pos k
  convert this using 2
  exact filter_congr (fun t _ => Iff.rfl)

end Rectangles

section Covariance


section perturb

variable {ι : Type} {n : ℕ}

open Classical in
variable [Fintype ι] in
omit [Fintype ι] in
open Classical in
lemma exists_perturb [Finite ι] (T : TSys ι n) (x₀ : ℝ) (u : Fin n → ℝ) (hu : ∀ t, u t ≠ 0) :
    ∃ x₁, (∀ R, T.x R ≠ x₁) ∧ ∀ t, |T.s t * (x₁ - x₀)| ≤ |u t| / 2 := by
  let := Fintype.ofFinite ι
  set η₀ := (∑ t, (2 * (|T.s t| + 1)) / |u t| + 1)⁻¹ with hη₀
  have hsum0 : 0 ≤ ∑ t, (2 * (|T.s t| + 1)) / |u t| :=
    sum_nonneg (fun t _ => div_nonneg (by positivity) (abs_nonneg _))
  have hη₀pos : 0 < η₀ := inv_pos.2 (by linarith)
  have hη₀t : ∀ t, η₀ * (|T.s t| + 1) ≤ |u t| / 2 := by
    intro t
    have hut : 0 < |u t| := abs_pos.2 (hu t)
    have h1 : (2 * (|T.s t| + 1)) / |u t| ≤ ∑ t, (2 * (|T.s t| + 1)) / |u t| + 1 := by
      have := single_le_sum (f := fun t => (2 * (|T.s t| + 1)) / |u t|)
        (fun t _ => div_nonneg (by positivity) (abs_nonneg _)) (mem_univ t)
      linarith
    have h2 : (2 * (|T.s t| + 1)) / |u t| * η₀ ≤ 1 := by
      calc (2 * (|T.s t| + 1)) / |u t| * η₀ ≤ (∑ t, (2 * (|T.s t| + 1)) / |u t| + 1) * η₀ :=
            mul_le_mul_of_nonneg_right h1 hη₀pos.le
        _ = 1 := by rw [hη₀]; field_simp
    rw [div_mul_eq_mul_div, div_le_one hut] at h2
    linarith
  obtain ⟨η, hη, hηnot⟩ := (Set.Ioo_infinite hη₀pos).exists_notMem_finset
    (univ.image (fun R => T.x R - x₀))
  refine ⟨x₀ + η, ?_, ?_⟩
  · intro R h
    apply hηnot
    simp only [mem_image, mem_univ, true_and]
    exact ⟨R, by rw [h]; ring⟩
  · intro t
    have hη' : |η| ≤ η₀ := by rw [abs_of_pos hη.1]; exact hη.2.le
    calc |T.s t * (x₀ + η - x₀)| = |T.s t| * |η| := by rw [add_sub_cancel_left, abs_mul]
      _ ≤ (|T.s t| + 1) * η₀ := mul_le_mul (by linarith) hη' (abs_nonneg _) (by positivity)
      _ ≤ |u t| / 2 := by linarith [hη₀t t]

open Classical in
lemma card_inB_perturb (u u' : Fin n → ℝ) (b₁ : ℕ) (hu : DyadicMult u b₁)
    (h : ∀ t, |u' t - u t| ≤ |u t| / 2) (pos : Bool) (k : ℤ) :
    (univ.filter (fun t : Fin n => inB (u' t) pos k)).card ≤ 3 * b₁ := by
  have hsub : univ.filter (fun t : Fin n => inB (u' t) pos k) ⊆
      (univ.filter (fun t : Fin n => inB (u t) pos (k-1)) ∪
        univ.filter (fun t : Fin n => inB (u t) pos k)) ∪
        univ.filter (fun t : Fin n => inB (u t) pos (k+1)) := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and, mem_union] at ht ⊢
    have hu0 := hu.1 t
    have hut : 0 < |u t| := abs_pos.2 hu0
    have ht' := h t
    have hsign : (0 < u' t ↔ 0 < u t) := by
      rcases lt_or_gt_of_ne hu0 with hneg | hpos
      · rw [abs_of_neg hneg] at ht'
        have := (abs_le.1 ht').2
        constructor <;> intro hh <;> linarith
      · rw [abs_of_pos hpos] at ht'
        have := (abs_le.1 ht').1
        constructor <;> intro hh <;> linarith
    have hlow : |u t| / 2 ≤ |u' t| := by
      have := abs_sub_abs_le_abs_sub (u t) (u' t)
      rw [abs_sub_comm] at this; linarith
    have hhigh : |u' t| ≤ 3 * |u t| / 2 := by
      have := abs_sub_abs_le_abs_sub (u' t) (u t); linarith
    obtain ⟨hs, h1, h2⟩ := ht
    set m := Int.log 2 |u t| with hm
    have hm1 := zpow_log_le hut
    have hm2 := lt_zpow_log_succ |u t|
    rw [← hm] at hm1 hm2
    have hk1 : m ≤ k + 1 := by
      have : (2:ℝ) ^ m < (2:ℝ) ^ (k+2) := by
        have e : (2:ℝ) ^ (k+2) = 2 * (2:ℝ) ^ (k+1) := by
          rw [show k + 2 = (k+1) + 1 by ring, zpow_add_one₀ two_ne_zero]; ring
        rw [e]; linarith
      have := two_zpow_lt_iff.1 this; omega
    have hk2 : k - 1 ≤ m := by
      have : (2:ℝ) ^ (k-1) < (2:ℝ) ^ (m+1) := by
        have e : (2:ℝ) ^ k = 2 * (2:ℝ) ^ (k-1) := by
          rw [show k = (k-1) + 1 by ring, zpow_add_one₀ two_ne_zero]; ring_nf
        have : (2:ℝ) ^ (k-1) * 3 < 2 * |u t| * 2 := by nlinarith
        nlinarith
      have := two_zpow_lt_iff.1 this; omega
    have hinb : inB (u t) pos m := ⟨hsign.symm.trans hs, hm1, hm2⟩
    rcases (show m = k - 1 ∨ m = k ∨ m = k + 1 by omega) with e | e | e
    · rw [e] at hinb; exact Or.inl (Or.inl hinb)
    · rw [e] at hinb; exact Or.inl (Or.inr hinb)
    · rw [e] at hinb; exact Or.inr hinb
  have c1 := card_inB_fin u b₁ hu pos (k-1)
  have c2 := card_inB_fin u b₁ hu pos k
  have c3 := card_inB_fin u b₁ hu pos (k+1)
  have d1 := card_le_card hsub
  have d2 := card_union_le (univ.filter (fun t : Fin n => inB (u t) pos (k-1)) ∪
        univ.filter (fun t : Fin n => inB (u t) pos k))
        (univ.filter (fun t : Fin n => inB (u t) pos (k+1)))
  have d3 := card_union_le (univ.filter (fun t : Fin n => inB (u t) pos (k-1)))
        (univ.filter (fun t : Fin n => inB (u t) pos k))
  omega

open Classical in
lemma dyadicMult_two_zpow_mul {v : Fin n → ℝ} {b₁ : ℕ} (hv : DyadicMult v b₁) (j : ℤ) :
    DyadicMult (fun t => (2:ℝ) ^ j * v t) b₁ := by
  have h2 := two_zpow_pos j
  refine ⟨fun t => mul_ne_zero h2.ne' (hv.1 t), fun pos i => ?_⟩
  refine le_trans (le_of_eq ?_) (hv.2 pos (i - j))
  congr 1
  apply filter_congr
  intro t _
  have e1 : (2:ℝ) ^ i = 2 ^ j * 2 ^ (i - j) := by
    rw [← zpow_add₀ two_ne_zero]; congr 1; ring
  have e2 : (2:ℝ) ^ (i + 1) = 2 ^ j * 2 ^ (i - j + 1) := by
    rw [← zpow_add₀ two_ne_zero]; congr 1; ring
  have hs : (0 < (2:ℝ) ^ j * v t ↔ 0 < v t) := by
    constructor
    · intro h
      by_contra h'
      push Not at h'
      nlinarith
    · intro h; exact mul_pos h2 h
  dsimp only
  rw [abs_mul, abs_of_pos h2, e1, e2, hs]
  constructor
  · rintro ⟨h1, h3, h4⟩
    exact ⟨h1, le_of_mul_le_mul_left h3 h2, lt_of_mul_lt_mul_left h4 h2.le⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨h1, mul_le_mul_of_nonneg_left h3 h2.le, mul_lt_mul_of_pos_left h4 h2⟩

open Classical in
lemma dyadicMult_of_slope (T : TSys ι n) (s₀ : ℝ) (b₁ : ℕ)
    (hB : DyadicMult (fun t => T.s t - s₀) b₁) :
    ∃ x₀ y₀ : ℝ, DyadicMult (fun t => T.a t - T.s t * x₀ + y₀) (3 * b₁) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ t, 2 * |T.a t| / |T.s t - s₀|)
    (by norm_num : (1:ℝ) < 2)
  have hRpos : (0:ℝ) < (2:ℝ) ^ (m:ℤ) := two_zpow_pos m
  have hRm : (2:ℝ) ^ (m:ℤ) = (2:ℝ) ^ m := zpow_natCast 2 m
  have hBu : DyadicMult (fun t => (2:ℝ) ^ (m:ℤ) * (T.s t - s₀)) b₁ :=
    dyadicMult_two_zpow_mul hB m
  have hclose : ∀ t, |(T.a t - T.s t * (-(2:ℝ) ^ (m:ℤ)) + (-(2:ℝ) ^ (m:ℤ) * s₀)) -
      (2:ℝ) ^ (m:ℤ) * (T.s t - s₀)| ≤ |(2:ℝ) ^ (m:ℤ) * (T.s t - s₀)| / 2 := by
    intro t
    have hst : 0 < |T.s t - s₀| := abs_pos.2 (hB.1 t)
    have e : T.a t - T.s t * (-(2:ℝ) ^ (m:ℤ)) + (-(2:ℝ) ^ (m:ℤ) * s₀) -
        (2:ℝ) ^ (m:ℤ) * (T.s t - s₀) = T.a t := by ring
    rw [e, abs_mul, abs_of_pos hRpos]
    have h1 : 2 * |T.a t| / |T.s t - s₀| ≤ ∑ t, 2 * |T.a t| / |T.s t - s₀| :=
      single_le_sum (f := fun t => 2 * |T.a t| / |T.s t - s₀|) (fun t _ => by positivity)
        (mem_univ t)
    have h2 : 2 * |T.a t| / |T.s t - s₀| ≤ (2:ℝ) ^ (m:ℤ) := by rw [hRm]; linarith
    rw [div_le_iff₀ hst] at h2
    linarith
  refine ⟨-(2:ℝ) ^ (m:ℤ), -(2:ℝ) ^ (m:ℤ) * s₀, fun t h0 => ?_, fun pos k => ?_⟩
  · have h := hclose t
    have h0' : T.a t - T.s t * (-(2:ℝ) ^ (m:ℤ)) + (-(2:ℝ) ^ (m:ℤ) * s₀) = 0 := h0
    rw [h0', zero_sub, abs_neg] at h
    have : 0 < |(2:ℝ) ^ (m:ℤ) * (T.s t - s₀)| := abs_pos.2 (hBu.1 t)
    linarith
  · have h := card_inB_perturb _
      (fun t => T.a t - T.s t * (-(2:ℝ) ^ (m:ℤ)) + (-(2:ℝ) ^ (m:ℤ) * s₀)) b₁ hBu hclose pos k
    convert h using 2
    exact filter_congr (fun t _ => Iff.rfl)

end perturb

section case2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {T : TSys ι n}

open Classical in
omit [Fintype ι] [DecidableEq ι] in
lemma sN_monoOn (hv : T.Valid) (g : ℝ → ℝ) (hg : Monotone g ∨ Antitone g) :
    MonoOn n (fun t => g (sN T t)) := by
  rcases hg with hm | hm
  · exact Or.inl (fun t t' h1 h2 => hm (sN_le hv h1 h2))
  · exact Or.inr (fun t t' h1 h2 => hm (sN_le hv h1 h2))

open Classical in
/-- The v2 given by `s * (T.x R - x₁) - (T.y R - y₀)`. -/
def v2 (T : TSys ι n) (x₁ y₀ : ℝ) (R : ι) (s : ℝ) : ℝ := s * (T.x R - x₁) - (T.y R - y₀)
open Classical in
/-- The b2 given by `-1 / (T.x R - x₁)`. -/
noncomputable def b2 (T : TSys ι n) (x₁ : ℝ) (R : ι) : ℝ := -1 / (T.x R - x₁)
open Classical in
/-- The c2 given by `(T.y R - y₀) / (T.x R - x₁)`. -/
noncomputable def c2 (T : TSys ι n) (x₁ y₀ : ℝ) (R : ι) : ℝ := (T.y R - y₀) / (T.x R - x₁)
open Classical in
/-- The u n2 given by `aN T t - sN T t * x₁ + y₀`. -/
noncomputable def uN2 (T : TSys ι n) (x₁ y₀ : ℝ) (t : ℕ) : ℝ := aN T t - sN T t * x₁ + y₀
open Classical in
/-- The cr given by `T.x P - x₁ < 0 ∧ 0 < T.x Q - x₁`. -/
def cr (T : TSys ι n) (x₁ : ℝ) (P Q : ι) : Prop := T.x P - x₁ < 0 ∧ 0 < T.x Q - x₁

open Classical in
omit [DecidableEq ι] in
lemma mem_KN2 (x₁ y₀ : ℝ) {t : ℕ} (ht : t < n) (P : ι) :
    P ∈ KN T t ↔ uN2 T x₁ y₀ t < v2 T x₁ y₀ P (sN T t) := by
  rw [mem_KN ht]; unfold uN2 v2; constructor <;> intro h <;> linarith

open Classical in
omit [Fintype ι] [DecidableEq ι] in
lemma v2_mono (x₁ y₀ : ℝ) (R : ι) (h : 0 < T.x R - x₁) : StrictMono (v2 T x₁ y₀ R) := by
  intro a b hab; unfold v2; nlinarith

open Classical in
omit [Fintype ι] [DecidableEq ι] in
lemma v2_anti (x₁ y₀ : ℝ) (R : ι) (h : T.x R - x₁ < 0) : StrictAnti (v2 T x₁ y₀ R) := by
  intro a b hab; unfold v2; nlinarith

open Classical in
omit [Fintype ι] [DecidableEq ι] in
lemma v2_monoOr (x₁ y₀ : ℝ) (hX : ∀ R, T.x R ≠ x₁) (R : ι) :
    Monotone (v2 T x₁ y₀ R) ∨ Antitone (v2 T x₁ y₀ R) := by
  rcases lt_or_gt_of_ne (sub_ne_zero.2 (hX R)) with h | h
  · exact Or.inr (v2_anti x₁ y₀ R h).antitone
  · exact Or.inl (v2_mono x₁ y₀ R h).monotone

open Classical in
omit [Fintype ι] [DecidableEq ι] in
lemma v2_between (x₁ y₀ : ℝ) (hX : ∀ R, T.x R ≠ x₁) (R : ι) {t : ℕ}
    {s : ℝ} (h1 : sN T t < s) (h2 : s < sN T (t + 1)) :
    sbetween (v2 T x₁ y₀ R (sN T t)) (v2 T x₁ y₀ R (sN T (t+1))) (v2 T x₁ y₀ R s) := by
  rcases lt_or_gt_of_ne (sub_ne_zero.2 (hX R)) with h | h
  · exact Or.inr ⟨v2_anti x₁ y₀ R h h2, v2_anti x₁ y₀ R h h1⟩
  · exact Or.inl ⟨v2_mono x₁ y₀ R h h1, v2_mono x₁ y₀ R h h2⟩

open Classical in
lemma hvv2 (hv : T.Valid) (x₁ y₀ : ℝ) {t : ℕ} (ht : t + 1 < n) {P Q : ι} (hP : P ∈ LN T t)
    (hQ : Q ∈ GN T t) : v2 T x₁ y₀ P (sstar T P Q) = v2 T x₁ y₀ Q (sstar T P Q) := by
  obtain ⟨hx, -, -⟩ := edge_geom hv ht hP hQ
  have hdx : T.x Q - T.x P ≠ 0 := by linarith
  unfold v2 sstar
  field_simp
  ring

open Classical in
lemma hbc2 (hv : T.Valid) (x₁ y₀ : ℝ) (hX : ∀ R, T.x R ≠ x₁) {t : ℕ} (ht : t + 1 < n) {P Q : ι}
    (hP : P ∈ LN T t) (hQ : Q ∈ GN T t) :
    c2 T x₁ y₀ Q - c2 T x₁ y₀ P = v2 T x₁ y₀ P (sstar T P Q) * (b2 T x₁ Q - b2 T x₁ P) := by
  obtain ⟨hx, -, -⟩ := edge_geom hv ht hP hQ
  have hdx : T.x Q - T.x P ≠ 0 := by linarith
  have hXP : T.x P - x₁ ≠ 0 := sub_ne_zero.2 (hX P)
  have hXQ : T.x Q - x₁ ≠ 0 := sub_ne_zero.2 (hX Q)
  unfold c2 v2 b2 sstar
  field_simp
  ring

open Classical in
omit [Fintype ι] [DecidableEq ι] in
lemma cand_iff2 (x₁ : ℝ) (hX : ∀ R, T.x R ≠ x₁) {P Q : ι} (hx : T.x P < T.x Q) :
    b2 T x₁ P < b2 T x₁ Q ↔ ¬ cr T x₁ P Q := by
  have hXP : T.x P - x₁ ≠ 0 := sub_ne_zero.2 (hX P)
  have hXQ : T.x Q - x₁ ≠ 0 := sub_ne_zero.2 (hX Q)
  unfold b2 cr
  constructor
  · rintro h ⟨h1, h2⟩
    have e1 : -1 / (T.x P - x₁) > 0 := div_pos_of_neg_of_neg (by norm_num) h1
    have e2 : -1 / (T.x Q - x₁) < 0 := div_neg_of_neg_of_pos (by norm_num) h2
    linarith
  · intro h
    push Not at h
    rcases lt_or_gt_of_ne hXP with hP | hP
    · have hQ : T.x Q - x₁ < 0 := by
        rcases lt_or_gt_of_ne hXQ with hQ | hQ
        · exact hQ
        · exact absurd hQ (not_lt.2 (h hP))
      have hpq : 0 < (T.x P - x₁) * (T.x Q - x₁) := mul_pos_of_neg_of_neg hP hQ
      have e : -1 / (T.x P - x₁) - -1 / (T.x Q - x₁) =
          ((T.x P - x₁) - (T.x Q - x₁)) / ((T.x P - x₁) * (T.x Q - x₁)) := by
        field_simp; ring
      have : ((T.x P - x₁) - (T.x Q - x₁)) / ((T.x P - x₁) * (T.x Q - x₁)) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hpq
      linarith
    · have hQ : 0 < T.x Q - x₁ := by linarith
      rw [div_lt_div_iff₀ hP hQ]; linarith

open Classical in
lemma cross_total (hv : T.Valid) (hr : T.FixedRank) (x₁ : ℝ) (hX : ∀ R, T.x R ≠ x₁) :
    ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (if cr T x₁ P Q then 1 else 0) ≤ T.mass univ := by
  set pm : ℕ → ℝ := fun t => ∑ R, if R ∈ KN T t ∧ 0 < T.x R - x₁ then T.μ R else 0 with hpm
  have hstep : ∀ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (if cr T x₁ P Q then 1 else 0) =
      pm (t+1) - pm t := by
    intro t ht
    rw [mem_range] at ht
    have ht1 : t + 1 < n := by omega
    have hpt : ∀ P Q, em T t P Q * (if cr T x₁ P Q then 1 else 0) =
        em T t P Q * (if 0 < T.x Q - x₁ then 1 else 0) -
          em T t P Q * (if 0 < T.x P - x₁ then 1 else 0) := by
      intro P Q
      by_cases hPQ : P ∈ LN T t ∧ Q ∈ GN T t
      · obtain ⟨hx, -, -⟩ := edge_geom hv ht1 hPQ.1 hPQ.2
        have hXP : T.x P - x₁ ≠ 0 := sub_ne_zero.2 (hX P)
        unfold cr
        rcases lt_or_gt_of_ne hXP with h | h
        · have : ¬ (0 < T.x P - x₁) := not_lt.2 h.le
          by_cases hQ : 0 < T.x Q - x₁ <;> simp [h, hQ, this]
        · have hQ : 0 < T.x Q - x₁ := by linarith
          have : ¬ (T.x P - x₁ < 0) := not_lt.2 h.le
          simp [h, hQ, this]
      · have : em T t P Q = 0 := by unfold em; rw [ite_eq_right hPQ]
        simp [this]
    simp only [hpt, sum_sub_distrib]
    have e1 : ∑ P, ∑ Q, em T t P Q * (if 0 < T.x Q - x₁ then 1 else 0) =
        ∑ Q, (if Q ∈ GN T t then T.μ Q else 0) * (if 0 < T.x Q - x₁ then 1 else 0) := by
      rw [sum_comm]; apply sum_congr rfl; intro Q _; rw [← sum_mul, em_sum_P hv hr ht1]
    have e2 : ∑ P, ∑ Q, em T t P Q * (if 0 < T.x P - x₁ then 1 else 0) =
        ∑ P, (if P ∈ LN T t then T.μ P else 0) * (if 0 < T.x P - x₁ then 1 else 0) := by
      apply sum_congr rfl; intro P _
      rw [← sum_mul, em_sum_Q hv hr ht1]
    rw [e1, e2, hpm]; dsimp only
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro R _
    simp only [GN, LN, mem_sdiff]
    by_cases h1 : R ∈ KN T t <;> by_cases h2 : R ∈ KN T (t+1) <;>
      by_cases h3 : 0 < T.x R - x₁ <;> simp [h1, h2, h3]
  rw [sum_congr rfl hstep, sum_range_sub (fun t => pm t)]
  have hb : ∀ t, 0 ≤ pm t ∧ pm t ≤ T.mass univ := by
    intro t
    constructor
    · exact sum_nonneg (fun R _ => by split_ifs <;> [exact hv.hμ R; exact le_rfl])
    · apply sum_le_sum; intro R _; split_ifs <;> [exact le_rfl; exact hv.hμ R]
  linarith [(hb (n-1)).2, (hb 0).1]

open Classical in
lemma zero_total (hv : T.Valid) (hr : T.FixedRank) (x₁ y₀ : ℝ) (hX : ∀ R, T.x R ≠ x₁) :
    ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q *
      (if v2 T x₁ y₀ P (sstar T P Q) = 0 then 1 else 0) ≤ T.mass univ := by
  rw [sum_comm]
  have hP : ∀ P, ∑ t ∈ range (n-1), ∑ Q, em T t P Q *
      (if v2 T x₁ y₀ P (sstar T P Q) = 0 then 1 else 0) ≤ T.μ P := by
    intro P
    have hw : MonoOn n (fun t => v2 T x₁ y₀ P (sN T t)) := sN_monoOn hv _ (v2_monoOr x₁ y₀ hX P)
    have hc := card_cross_out_le hw (Set.ordConnected_singleton (a := (0:ℝ)))
    have hstep : ∀ t ∈ range (n-1), ∑ Q, em T t P Q *
        (if v2 T x₁ y₀ P (sstar T P Q) = 0 then 1 else 0) ≤
        T.μ P * (if v2 T x₁ y₀ P (sN T t) ∉ ({0} : Set ℝ) ∧ ∃ z ∈ ({0} : Set ℝ),
          sbetween (v2 T x₁ y₀ P (sN T t)) (v2 T x₁ y₀ P (sN T (t+1))) z then 1 else 0) := by
      intro t ht
      rw [mem_range] at ht
      have ht1 : t + 1 < n := by omega
      by_cases hm : v2 T x₁ y₀ P (sN T t) ∉ ({0} : Set ℝ) ∧ ∃ z ∈ ({0} : Set ℝ),
          sbetween (v2 T x₁ y₀ P (sN T t)) (v2 T x₁ y₀ P (sN T (t+1))) z
      · rw [ite_eq_left hm, mul_one]
        calc _ ≤ ∑ Q, em T t P Q := by
              apply sum_le_sum; intro Q _
              have := em_nonneg hv t P Q
              split_ifs <;> linarith
          _ = (if P ∈ LN T t then T.μ P else 0) := em_sum_Q hv hr ht1 P
          _ ≤ T.μ P := by split_ifs <;> [exact le_rfl; exact hv.hμ P]
      · rw [ite_eq_right hm, mul_zero]
        apply le_of_eq; apply sum_eq_zero; intro Q _
        by_cases hPQ : P ∈ LN T t ∧ Q ∈ GN T t
        · have hz : ¬ v2 T x₁ y₀ P (sstar T P Q) = 0 := by
            intro hz
            obtain ⟨_, h1, h2⟩ := edge_geom hv ht1 hPQ.1 hPQ.2
            have hb := v2_between x₁ y₀ hX P h1 h2
            apply hm
            refine ⟨?_, 0, rfl, by rw [hz] at hb; exact hb⟩
            intro h0
            rw [Set.mem_singleton_iff] at h0
            rw [h0, hz] at hb
            rcases hb with h | h <;> linarith [h.1, h.2]
          simp [hz]
        · have : em T t P Q = 0 := by unfold em; rw [ite_eq_right hPQ]
          simp [this]
    calc _ ≤ ∑ t ∈ range (n-1), T.μ P * (if v2 T x₁ y₀ P (sN T t) ∉ ({0} : Set ℝ) ∧
          ∃ z ∈ ({0} : Set ℝ), sbetween (v2 T x₁ y₀ P (sN T t)) (v2 T x₁ y₀ P (sN T (t+1))) z
            then 1 else 0) := sum_le_sum hstep
      _ = T.μ P * ((range (n-1)).filter (fun t => v2 T x₁ y₀ P (sN T t) ∉ ({0} : Set ℝ) ∧
          ∃ z ∈ ({0} : Set ℝ), sbetween (v2 T x₁ y₀ P (sN T t))
            (v2 T x₁ y₀ P (sN T (t+1))) z)).card := by rw [← mul_sum, sum_boole]
      _ ≤ T.μ P * 1 := by
          apply mul_le_mul_of_nonneg_left _ (hv.hμ P); exact_mod_cast hc
      _ = T.μ P := mul_one _
  exact sum_le_sum (fun P _ => hP P)

end case2

end Covariance

section MutualInfo


section dyadicRange2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {T : TSys ι n}

open Classical in
/-- The sum over `P` of `∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧ cr T x₁ P Q then 1 else 0)`. -/
noncomputable def crossAt (T : TSys ι n) (x₁ : ℝ) (t : ℕ) (R : ι) : ℝ :=
  ∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧ cr T x₁ P Q then 1 else 0)

open Classical in
lemma crossAt_nonneg (hv : T.Valid) (x₁ : ℝ) (t : ℕ) (R : ι) : 0 ≤ crossAt T x₁ t R :=
  sum_nonneg (fun P _ => sum_nonneg (fun Q _ =>
    mul_nonneg (em_nonneg hv t P Q) (by split_ifs <;> norm_num)))

open Classical in
lemma LG_disj {t : ℕ} {R : ι} (hL : R ∈ LN T t) (hG : R ∈ GN T t) : False := by
  simp only [LN, GN, mem_sdiff] at hL hG; exact hG.2 hL.1

open Classical in
lemma run_tele (Run : Finset ℕ) (hRun : ∀ a ∈ Run, ∀ b ∈ Run, ∀ c, a ≤ c → c ≤ b → c ∈ Run)
    (R : ι) :
    ((Run.filter (fun t => R ∈ LN T t)).card : ℝ) ≤ (Run.filter (fun t => R ∈ GN T t)).card + 1 ∧
    ((Run.filter (fun t => R ∈ GN T t)).card : ℝ) ≤ (Run.filter (fun t => R ∈ LN T t)).card +
        1 := by
  set g : ℕ → ℝ := fun t => if R ∈ KN T t then 1 else 0 with hg
  have e1 : ∀ t, ((if R ∈ LN T t then (1:ℝ) else 0) - (if R ∈ GN T t then 1 else 0)) =
      g t - g (t+1) := by
    intro t; simp only [LN, GN, mem_sdiff, hg]
    by_cases h1 : R ∈ KN T t <;> by_cases h2 : R ∈ KN T (t+1) <;> simp [h1, h2]
  have e2 : ∀ t, ((if R ∈ GN T t then (1:ℝ) else 0) - (if R ∈ LN T t then 1 else 0)) =
      (1 - g t) - (1 - g (t+1)) := by
    intro t; simp only [LN, GN, mem_sdiff, hg]
    by_cases h1 : R ∈ KN T t <;> by_cases h2 : R ∈ KN T (t+1) <;> simp [h1, h2]
  have hg0 : ∀ t, 0 ≤ g t := fun t => by simp only [hg]; split_ifs <;> norm_num
  have hg1 : ∀ t, g t ≤ 1 := fun t => by simp only [hg]; split_ifs <;> norm_num
  have t1 := sum_convex_tele Run hRun g hg0 hg1
  have t2 := sum_convex_tele Run hRun (fun t => 1 - g t) (fun t => by linarith [hg1 t])
    (fun t => by linarith [hg0 t])
  rw [← sum_congr rfl (fun t _ => e1 t), sum_sub_distrib, sum_boole, sum_boole] at t1
  rw [← sum_congr rfl (fun t _ => e2 t), sum_sub_distrib, sum_boole, sum_boole] at t2
  constructor <;> linarith

open Classical in
private lemma dyadicRange2_leaving
    (hv : T.Valid) (hr : T.FixedRank) (x₁ y₀ : ℝ) (hX : ∀ R, T.x R ≠ x₁) (R : ι)
    (B : Set ℝ) (hB : B.OrdConnected) {t : ℕ} (ht1 : t + 1 < n)
    (hprevious : v2 T x₁ y₀ R (sN T t) ∈ B)
    (hnext : v2 T x₁ y₀ R (sN T (t + 1)) ∈ B)
    (houtside : ¬ (uN2 T x₁ y₀ t ∈ B ∨ uN2 T x₁ y₀ (t + 1) ∈ B))
    (hneg : T.x R - x₁ < 0) (hRL : R ∈ LN T t) :
    (∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
      v2 T x₁ y₀ P (sstar T P Q) ∈ B then 1 else 0)) = 0 ∧ T.μ R ≤ crossAt T x₁ t R := by
  let w : ℕ → ℝ := fun t => v2 T x₁ y₀ R (sN T t)
  have hRL' := hRL
  simp only [LN, mem_sdiff] at hRL'
  rw [mem_KN2 (t := t) x₁ y₀ (by omega)] at hRL'
  rw [mem_KN2 (t := t+1) x₁ y₀ ht1] at hRL'
  have hwle : w (t+1) ≤ w t := (v2_anti x₁ y₀ R hneg).antitone (sN_le hv (by omega) ht1)
  have hu : w t ≤ uN2 T x₁ y₀ (t+1) := by
    by_contra h; push Not at h
    exact houtside (Or.inr (hB.out hnext hprevious ⟨not_lt.1 hRL'.2, h.le⟩))
  have noG : ∀ Q, T.x Q - x₁ < 0 → Q ∉ GN T t := by
    intro Q hQ hQG
    simp only [GN, mem_sdiff] at hQG
    rw [mem_KN2 (t := t) x₁ y₀ (by omega)] at hQG
    rw [mem_KN2 (t := t+1) x₁ y₀ ht1] at hQG
    have := (v2_anti x₁ y₀ Q hQ).antitone (sN_le hv (show t ≤ t+1 by omega) ht1)
    have h2 := not_lt.1 hQG.2
    have h3 := hRL'.1
    linarith [hQG.1]
  have crossG : ∀ Q, Q ∈ GN T t → cr T x₁ R Q := fun Q hQ =>
    ⟨hneg, lt_of_le_of_ne (not_lt.1 (fun h => noG Q h hQ)) (sub_ne_zero.2 (hX Q)).symm⟩
  constructor
  · apply sum_eq_zero; intro P _; apply sum_eq_zero; intro Q _
    by_cases hPQ : P ∈ LN T t ∧ Q ∈ GN T t
    · have hx := (edge_geom hv ht1 hPQ.1 hPQ.2).1
      have : ¬ ((P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
          v2 T x₁ y₀ P (sstar T P Q) ∈ B) := by
        rintro ⟨hPR | hQR, hb, -⟩
        · subst hPR; exact (cand_iff2 x₁ hX hx).1 hb (crossG Q hPQ.2)
        · subst hQR; exact LG_disj hRL hPQ.2
      simp [this]
    · have : em T t P Q = 0 := by unfold em; rw [ite_eq_right hPQ]
      simp [this]
  · have e := em_sum_Q hv hr ht1 R
    rw [ite_eq_left hRL] at e
    unfold crossAt
    calc T.μ R = ∑ Q, em T t R Q := e.symm
      _ = ∑ Q, em T t R Q * (if (R = R ∨ Q = R) ∧ cr T x₁ R Q then 1 else 0) := by
          apply sum_congr rfl; intro Q _
          by_cases hQG : Q ∈ GN T t
          · rw [ite_eq_left ⟨Or.inl rfl, crossG Q hQG⟩, mul_one]
          · have : em T t R Q = 0 := by unfold em; rw [ite_eq_right (fun h => hQG h.2)]
            rw [this, zero_mul]
      _ ≤ ∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧ cr T x₁ P Q then 1 else 0) :=
          single_le_sum (f := fun P => ∑ Q, em T t P Q *
            (if (P = R ∨ Q = R) ∧ cr T x₁ P Q then 1 else 0))
            (fun P _ => sum_nonneg (fun Q _ => mul_nonneg (em_nonneg hv t P Q)
              (by split_ifs <;> norm_num))) (mem_univ R)

open Classical in
private lemma dyadicRange2_entering
    (hv : T.Valid) (hr : T.FixedRank) (x₁ y₀ : ℝ) (hX : ∀ R, T.x R ≠ x₁) (R : ι)
    (B : Set ℝ) (hB : B.OrdConnected) {t : ℕ} (ht1 : t + 1 < n)
    (hprevious : v2 T x₁ y₀ R (sN T t) ∈ B)
    (hnext : v2 T x₁ y₀ R (sN T (t + 1)) ∈ B)
    (houtside : ¬ (uN2 T x₁ y₀ t ∈ B ∨ uN2 T x₁ y₀ (t + 1) ∈ B))
    (hpos : 0 < T.x R - x₁) (hRG : R ∈ GN T t) :
    (∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
      v2 T x₁ y₀ P (sstar T P Q) ∈ B then 1 else 0)) = 0 ∧ T.μ R ≤ crossAt T x₁ t R := by
  let w : ℕ → ℝ := fun t => v2 T x₁ y₀ R (sN T t)
  have hRG' := hRG
  simp only [GN, mem_sdiff] at hRG'
  rw [mem_KN2 (t := t) x₁ y₀ (by omega)] at hRG'
  rw [mem_KN2 (t := t+1) x₁ y₀ ht1] at hRG'
  have hwle : w t ≤ w (t+1) := (v2_mono x₁ y₀ R hpos).monotone (sN_le hv (by omega) ht1)
  have hu : w (t+1) ≤ uN2 T x₁ y₀ t := by
    by_contra h; push Not at h
    exact houtside (Or.inl (hB.out hprevious hnext ⟨not_lt.1 hRG'.2, h.le⟩))
  have noL : ∀ P, 0 < T.x P - x₁ → P ∉ LN T t := by
    intro P hP hPL
    simp only [LN, mem_sdiff] at hPL
    rw [mem_KN2 (t := t) x₁ y₀ (by omega)] at hPL
    rw [mem_KN2 (t := t+1) x₁ y₀ ht1] at hPL
    have := (v2_mono x₁ y₀ P hP).monotone (sN_le hv (show t ≤ t+1 by omega) ht1)
    have h2 := hRG'.1
    exact hPL.2 (by linarith [hPL.1])
  have crossL : ∀ P, P ∈ LN T t → cr T x₁ P R := fun P hP =>
    ⟨lt_of_le_of_ne (not_lt.1 (fun h => noL P h hP)) (sub_ne_zero.2 (hX P)), hpos⟩
  constructor
  · apply sum_eq_zero; intro P _; apply sum_eq_zero; intro Q _
    by_cases hPQ : P ∈ LN T t ∧ Q ∈ GN T t
    · have hx := (edge_geom hv ht1 hPQ.1 hPQ.2).1
      have : ¬ ((P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
          v2 T x₁ y₀ P (sstar T P Q) ∈ B) := by
        rintro ⟨hPR | hQR, hb, -⟩
        · subst hPR; exact LG_disj hPQ.1 hRG
        · subst hQR; exact (cand_iff2 x₁ hX hx).1 hb (crossL P hPQ.1)
      simp [this]
    · have : em T t P Q = 0 := by unfold em; rw [ite_eq_right hPQ]
      simp [this]
  · have e := em_sum_P hv hr ht1 R
    rw [ite_eq_left hRG] at e
    unfold crossAt
    calc T.μ R = ∑ P, em T t P R := e.symm
      _ ≤ ∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧ cr T x₁ P Q then 1 else 0) := by
          apply sum_le_sum; intro P _
          have hterm : em T t P R =
              em T t P R * (if (P = R ∨ R = R) ∧ cr T x₁ P R then 1 else 0) := by
            by_cases hPL : P ∈ LN T t
            · rw [ite_eq_left ⟨Or.inr rfl, crossL P hPL⟩, mul_one]
            · have : em T t P R = 0 := by unfold em; rw [ite_eq_right (fun h => hPL h.1)]
              rw [this, zero_mul]
          rw [hterm]
          exact single_le_sum (f := fun Q => em T t P Q *
            (if (P = R ∨ Q = R) ∧ cr T x₁ P Q then 1 else 0))
            (fun Q _ => mul_nonneg (em_nonneg hv t P Q) (by split_ifs <;> norm_num))
            (mem_univ R)

private lemma sum_le_card_mul_add {α : Type*} {U A B C : Finset α}
    {ν : α → ℝ} {M : ℝ} (hA : A ⊆ U) (hB : B ⊆ U) (hC : C ⊆ U)
    (hM : 0 ≤ M) (hν : ∀ t, 0 ≤ ν t) (hbound : ∀ t ∈ U, ν t ≤ M)
    (hcover : ∀ t ∈ U, ν t = 0 ∨ t ∈ A ∨ t ∈ B ∨ t ∈ C) :
    ∑ t ∈ U, ν t ≤ M * A.card + M * B.card + ∑ t ∈ C, ν t := by
  classical
  have hpoint t (ht : t ∈ U) :
      ν t ≤ (if t ∈ A then M else 0) + (if t ∈ B then M else 0) +
        (if t ∈ C then ν t else 0) := by
    have h₁ : 0 ≤ (if t ∈ A then M else 0) := by split_ifs <;> positivity
    have h₂ : 0 ≤ (if t ∈ B then M else 0) := by split_ifs <;> positivity
    have h₃ : 0 ≤ (if t ∈ C then ν t else 0) := by
      split_ifs <;> first | exact hν t | exact le_rfl
    rcases hcover t ht with hzero | htA | htB | htC
    · linarith only [hzero, h₁, h₂, h₃]
    · rw [ite_eq_left htA]
      linarith only [hbound t ht, h₂, h₃]
    · rw [ite_eq_left htB]
      linarith only [hbound t ht, h₁, h₃]
    · rw [ite_eq_left htC]
      linarith only [h₁, h₂]
  refine (sum_le_sum hpoint).trans_eq ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, sum_ite_mem,
    inter_eq_right.2 hA, inter_eq_right.2 hB, inter_eq_right.2 hC, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

open Classical in
lemma dyadicRange2 (hv : T.Valid) (hr : T.FixedRank) (x₁ y₀ : ℝ) (hX : ∀ R, T.x R ≠ x₁) (R : ι)
    (B : Set ℝ) (hB : B.OrdConnected) (b' : ℕ)
    (hcnt : ((range n).filter (fun t => uN2 T x₁ y₀ t ∈ B)).card ≤ b') :
    ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
      v2 T x₁ y₀ P (sstar T P Q) ∈ B then 1 else 0) ≤
      (4 * b' + 3) * T.μ R + ∑ t ∈ range (n-1), crossAt T x₁ t R := by
  set w : ℕ → ℝ := fun t => v2 T x₁ y₀ R (sN T t) with hw_def
  have hw : MonoOn n w := sN_monoOn hv _ (v2_monoOr x₁ y₀ hX R)
  set ν : ℕ → ℝ := fun t => ∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧
    b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ∈ B then 1 else 0) with hν
  have hμ := hv.hμ R
  have hνle : ∀ t ∈ range (n-1), ν t ≤ T.μ R := by
    intro t ht; rw [mem_range] at ht
    exact part_le hv hr (by omega) R _
  have hν0 : ∀ t, 0 ≤ ν t := fun t => sum_nonneg (fun P _ => sum_nonneg (fun Q _ =>
    mul_nonneg (em_nonneg hv t P Q) (by split_ifs <;> norm_num)))
  have hνbet : ∀ t ∈ range (n-1), ¬ (∃ z ∈ B, sbetween (w t) (w (t+1)) z) → ν t = 0 := by
    intro t ht hno
    rw [mem_range] at ht
    have ht1 : t + 1 < n := by omega
    apply sum_zero_of_meets _ _ _ hno
    intro P Q hP hQ hY
    obtain ⟨_, h1, h2⟩ := edge_geom hv ht1 hP hQ
    refine ⟨v2 T x₁ y₀ R (sstar T P Q), ?_, v2_between x₁ y₀ hX R h1 h2⟩
    rcases hY.1 with h | h
    · rw [← h]; exact hY.2.2
    · rw [← h, ← hvv2 hv x₁ y₀ ht1 hP hQ]; exact hY.2.2
  have hB0 : ∀ t ∈ range (n-1), R ∉ LN T t → R ∉ GN T t → ν t = 0 := by
    intro t ht hL hG
    apply sum_eq_zero; intro P _; apply sum_eq_zero; intro Q _
    by_cases hPQ : P ∈ LN T t ∧ Q ∈ GN T t
    · have : ¬ ((P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ∈ B) := by
        rintro ⟨hPR | hQR, -⟩
        · exact hL (hPR ▸ hPQ.1)
        · exact hG (hQR ▸ hPQ.2)
      simp [this]
    · have : em T t P Q = 0 := by unfold em; rw [ite_eq_right hPQ]
      simp [this]
  set Run := (range (n-1)).filter (fun t => w t ∈ B ∧ w (t+1) ∈ B) with hRun
  set T1 := (range (n-1)).filter (fun t => ¬ (w t ∈ B ∧ w (t+1) ∈ B) ∧
    ∃ z ∈ B, sbetween (w t) (w (t+1)) z) with hT1def
  set T2 := Run.filter (fun t => uN2 T x₁ y₀ t ∈ B ∨ uN2 T x₁ y₀ (t+1) ∈ B) with hT2def
  set T3 := Run.filter (fun t => ¬ (uN2 T x₁ y₀ t ∈ B ∨ uN2 T x₁ y₀ (t+1) ∈ B)) with hT3def
  have hT1 : T1.card ≤ 2 := by
    have hsub : T1 ⊆ (range (n-1)).filter (fun t => w t ∉ B ∧ ∃ z ∈ B, sbetween (w t) (w (t+1)) z) ∪
        (range (n-1)).filter (fun t => w (t+1) ∉ B ∧ ∃ z ∈ B, sbetween (w t) (w (t+1)) z) := by
      intro t ht; simp only [hT1def, mem_filter, mem_union] at ht ⊢
      by_cases h : w t ∈ B
      · right; exact ⟨ht.1, fun h' => ht.2.1 ⟨h, h'⟩, ht.2.2⟩
      · left; exact ⟨ht.1, h, ht.2.2⟩
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_cross_out_le hw hB
    have h3 := card_cross_out_le' hw hB
    omega
  have hT2 : T2.card ≤ 2 * b' := by
    have hsub : T2 ⊆ (range (n-1)).filter (fun t => uN2 T x₁ y₀ t ∈ B) ∪
        (range (n-1)).filter (fun t => uN2 T x₁ y₀ (t+1) ∈ B) := by
      intro t ht; simp only [hT2def, hRun, mem_filter, mem_union] at ht ⊢
      rcases ht.2 with h | h
      · left; exact ⟨ht.1.1, h⟩
      · right; exact ⟨ht.1.1, h⟩
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ((range (n-1)).filter (fun t => uN2 T x₁ y₀ t ∈ B)).card ≤ b' :=
      le_trans (card_le_card (filter_subset_filter _ (range_subset_range.2 (Nat.sub_le n 1)))) hcnt
    have h3 := le_trans (card_shift_le (fun t => uN2 T x₁ y₀ t ∈ B)) hcnt
    omega
  have hRunconv : ∀ a ∈ Run, ∀ b ∈ Run, ∀ c, a ≤ c → c ≤ b → c ∈ Run := by
    intro a ha b hb c hac hcb
    simp only [hRun, mem_filter, mem_range] at ha hb ⊢
    refine ⟨by omega, ?_, ?_⟩
    · rcases hw with hm | hm
      · exact hB.out ha.2.1 hb.2.1 ⟨hm a c hac (by omega), hm c b hcb (by omega)⟩
      · exact hB.out hb.2.1 ha.2.1 ⟨hm c b hcb (by omega), hm a c hac (by omega)⟩
    · rcases hw with hm | hm
      · exact hB.out ha.2.2 hb.2.2 ⟨hm (a+1) (c+1) (by omega) (by omega),
          hm (c+1) (b+1) (by omega) (by omega)⟩
      · exact hB.out hb.2.2 ha.2.2 ⟨hm (c+1) (b+1) (by omega) (by omega),
          hm (a+1) (c+1) (by omega) (by omega)⟩
  have hRsub : Run ⊆ range (n-1) := filter_subset _ _
  have hsplit : ∑ t ∈ range (n-1), ν t ≤ T.μ R * T1.card + T.μ R * T2.card + ∑ t ∈ T3, ν t := by
    apply sum_le_card_mul_add (filter_subset _ _) ((filter_subset _ _).trans hRsub)
      ((filter_subset _ _).trans hRsub) hμ hν0 hνle
    intro t ht
    by_cases hrun : w t ∈ B ∧ w (t + 1) ∈ B
    · by_cases hu : uN2 T x₁ y₀ t ∈ B ∨ uN2 T x₁ y₀ (t + 1) ∈ B
      · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨ht, hrun⟩, hu⟩)))
      · exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨ht, hrun⟩, hu⟩)))
    · by_cases hz : ∃ z ∈ B, sbetween (w t) (w (t + 1)) z
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨ht, hrun, hz⟩))
      · exact Or.inl (hνbet t ht hz)
  have hcr0 : ∀ S : Finset ℕ, S ⊆ range (n-1) →
      ∑ t ∈ S, crossAt T x₁ t R ≤ ∑ t ∈ range (n-1), crossAt T x₁ t R :=
    fun S hS => sum_le_sum_of_subset_of_nonneg hS (fun t _ _ => crossAt_nonneg hv x₁ t R)
  have hT1r : (T1.card : ℝ) ≤ 2 := by exact_mod_cast hT1
  have hT2r : (T2.card : ℝ) ≤ 2 * b' := by exact_mod_cast hT2
  rcases lt_or_gt_of_ne (sub_ne_zero.2 (hX R)) with hneg | hpos
  · have hA : ∀ t ∈ T3, R ∈ LN T t → ν t = 0 ∧ T.μ R ≤ crossAt T x₁ t R := by
      intro t ht hRL
      simp only [hT3def, hRun, mem_filter, mem_range] at ht
      exact dyadicRange2_leaving hv hr x₁ y₀ hX R B hB (by omega)
        ht.1.2.1 ht.1.2.2 ht.2 hneg hRL
    have hT3b : ∑ t ∈ T3, ν t ≤ T.μ R * (T3.filter (fun t => R ∈ GN T t)).card := by
      calc ∑ t ∈ T3, ν t ≤ ∑ t ∈ T3, (if R ∈ GN T t then T.μ R else 0) := by
            apply sum_le_sum; intro t ht
            have htr : t ∈ range (n-1) := hRsub (filter_subset _ _ ht)
            by_cases hG : R ∈ GN T t
            · rw [ite_eq_left hG]; exact hνle t htr
            · rw [ite_eq_right hG]
              by_cases hL : R ∈ LN T t
              · rw [(hA t ht hL).1]
              · rw [hB0 t htr hL hG]
        _ = T.μ R * (T3.filter (fun t => R ∈ GN T t)).card := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    have htele := (run_tele (T := T) Run hRunconv R).2
    have hsubG : T3.filter (fun t => R ∈ GN T t) ⊆ Run.filter (fun t => R ∈ GN T t) :=
      filter_subset_filter _ (filter_subset _ _)
    have hsubL : Run.filter (fun t => R ∈ LN T t) ⊆ T2 ∪ T3.filter (fun t => R ∈ LN T t) := by
      intro t ht
      simp only [mem_filter, mem_union, hT2def, hT3def] at ht ⊢
      by_cases hu : uN2 T x₁ y₀ t ∈ B ∨ uN2 T x₁ y₀ (t+1) ∈ B
      · exact Or.inl ⟨ht.1, hu⟩
      · exact Or.inr ⟨⟨ht.1, hu⟩, ht.2⟩
    have c1 : ((T3.filter (fun t => R ∈ GN T t)).card : ℝ) ≤
        (Run.filter (fun t => R ∈ GN T t)).card := by exact_mod_cast card_le_card hsubG
    have c2 : ((Run.filter (fun t => R ∈ LN T t)).card : ℝ) ≤
        T2.card + (T3.filter (fun t => R ∈ LN T t)).card := by
      exact_mod_cast (card_le_card hsubL).trans (card_union_le _ _)
    have c3 : T.μ R * (T3.filter (fun t => R ∈ LN T t)).card ≤
        ∑ t ∈ range (n-1), crossAt T x₁ t R := by
      calc T.μ R * (T3.filter (fun t => R ∈ LN T t)).card =
            ∑ t ∈ T3.filter (fun t => R ∈ LN T t), T.μ R := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ t ∈ T3.filter (fun t => R ∈ LN T t), crossAt T x₁ t R := by
            apply sum_le_sum; intro t ht
            rw [mem_filter] at ht; exact (hA t ht.1 ht.2).2
        _ ≤ _ := hcr0 _ ((filter_subset _ _).trans ((filter_subset _ _).trans hRsub))
    have hb' : (0:ℝ) ≤ b' := Nat.cast_nonneg _
    calc ∑ t ∈ range (n-1), ν t ≤ T.μ R * T1.card + T.μ R * T2.card + ∑ t ∈ T3, ν t := hsplit
      _ ≤ (4 * b' + 3) * T.μ R + ∑ t ∈ range (n-1), crossAt T x₁ t R := by
          nlinarith [mul_le_mul_of_nonneg_left hT1r hμ, mul_le_mul_of_nonneg_left hT2r hμ,
            mul_le_mul_of_nonneg_left c1 hμ, mul_le_mul_of_nonneg_left c2 hμ,
            mul_le_mul_of_nonneg_left htele hμ]
  · have hA : ∀ t ∈ T3, R ∈ GN T t → ν t = 0 ∧ T.μ R ≤ crossAt T x₁ t R := by
      intro t ht hRG
      simp only [hT3def, hRun, mem_filter, mem_range] at ht
      exact dyadicRange2_entering hv hr x₁ y₀ hX R B hB (by omega)
        ht.1.2.1 ht.1.2.2 ht.2 hpos hRG
    have hT3b : ∑ t ∈ T3, ν t ≤ T.μ R * (T3.filter (fun t => R ∈ LN T t)).card := by
      calc ∑ t ∈ T3, ν t ≤ ∑ t ∈ T3, (if R ∈ LN T t then T.μ R else 0) := by
            apply sum_le_sum; intro t ht
            have htr : t ∈ range (n-1) := hRsub (filter_subset _ _ ht)
            by_cases hL : R ∈ LN T t
            · rw [ite_eq_left hL]; exact hνle t htr
            · rw [ite_eq_right hL]
              by_cases hG : R ∈ GN T t
              · rw [(hA t ht hG).1]
              · rw [hB0 t htr hL hG]
        _ = T.μ R * (T3.filter (fun t => R ∈ LN T t)).card := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    have htele := (run_tele (T := T) Run hRunconv R).1
    have hsubL : T3.filter (fun t => R ∈ LN T t) ⊆ Run.filter (fun t => R ∈ LN T t) :=
      filter_subset_filter _ (filter_subset _ _)
    have hsubG : Run.filter (fun t => R ∈ GN T t) ⊆ T2 ∪ T3.filter (fun t => R ∈ GN T t) := by
      intro t ht
      simp only [mem_filter, mem_union, hT2def, hT3def] at ht ⊢
      by_cases hu : uN2 T x₁ y₀ t ∈ B ∨ uN2 T x₁ y₀ (t+1) ∈ B
      · exact Or.inl ⟨ht.1, hu⟩
      · exact Or.inr ⟨⟨ht.1, hu⟩, ht.2⟩
    have c1 : ((T3.filter (fun t => R ∈ LN T t)).card : ℝ) ≤
        (Run.filter (fun t => R ∈ LN T t)).card := by exact_mod_cast card_le_card hsubL
    have c2 : ((Run.filter (fun t => R ∈ GN T t)).card : ℝ) ≤
        T2.card + (T3.filter (fun t => R ∈ GN T t)).card := by
      exact_mod_cast (card_le_card hsubG).trans (card_union_le _ _)
    have c3 : T.μ R * (T3.filter (fun t => R ∈ GN T t)).card ≤
        ∑ t ∈ range (n-1), crossAt T x₁ t R := by
      calc T.μ R * (T3.filter (fun t => R ∈ GN T t)).card =
            ∑ t ∈ T3.filter (fun t => R ∈ GN T t), T.μ R := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ t ∈ T3.filter (fun t => R ∈ GN T t), crossAt T x₁ t R := by
            apply sum_le_sum; intro t ht
            rw [mem_filter] at ht; exact (hA t ht.1 ht.2).2
        _ ≤ _ := hcr0 _ ((filter_subset _ _).trans ((filter_subset _ _).trans hRsub))
    have hb' : (0:ℝ) ≤ b' := Nat.cast_nonneg _
    calc ∑ t ∈ range (n-1), ν t ≤ T.μ R * T1.card + T.μ R * T2.card + ∑ t ∈ T3, ν t := hsplit
      _ ≤ (4 * b' + 3) * T.μ R + ∑ t ∈ range (n-1), crossAt T x₁ t R := by
          nlinarith [mul_le_mul_of_nonneg_left hT1r hμ, mul_le_mul_of_nonneg_left hT2r hμ,
            mul_le_mul_of_nonneg_left c1 hμ, mul_le_mul_of_nonneg_left c2 hμ,
            mul_le_mul_of_nonneg_left htele hμ]

end dyadicRange2

end MutualInfo

section Likelihood


section case2final

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {T : TSys ι n}

open Classical in
lemma sum_pair_le (P Q : ι) (C : Prop) :
    ∑ R, (if (P = R ∨ Q = R) ∧ C then (1:ℝ) else 0) ≤ 2 * (if C then 1 else 0) := by
  by_cases hC : C
  · simp only [hC, and_true, ite_true, mul_one]
    rw [sum_boole]
    have hsub : univ.filter (fun R => P = R ∨ Q = R) ⊆ {P, Q} := by
      intro R hR; simp only [mem_filter, mem_univ, true_and] at hR
      simp only [mem_insert, mem_singleton]
      rcases hR with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have h1 := card_le_card hsub
    have h2 : ({P, Q} : Finset ι).card ≤ 2 := by
      calc ({P, Q} : Finset ι).card ≤ ({Q} : Finset ι).card + 1 := card_insert_le _ _
        _ = 2 := by rw [card_singleton]
    have : (univ.filter (fun R => P = R ∨ Q = R)).card ≤ 2 := h1.trans h2
    exact_mod_cast this
  · simp [hC]

open Classical in
theorem case2_bound (hv : T.Valid) (hr : T.FixedRank) (hW : 0 < T.mass univ) (K : ℕ)
    (hK : 1 ≤ K) (hn : 2 ^ K ≤ n) (hsupp : (univ.filter (fun i => T.μ i ≠ 0)).card ≤ 2 * n + 1)
    (x₀ y₀ : ℝ) (b₁ : ℕ)
    (hB : DyadicMult (fun t => T.a t - T.s t * x₀ + y₀) b₁) :
    T.adjDistSum ≤ Ccore K (2 * (4 * (3 * (b₁:ℝ)) + 3) + 4) 2 *
      (1 + 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n) ^ 2 *
      (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1) * T.mass univ := by
  obtain ⟨x₁, hX, hpert⟩ := exists_perturb T x₀ (fun t => T.a t - T.s t * x₀ + y₀) hB.1
  have hcntB : ∀ (pos : Bool) (k : ℤ), ((range n).filter
      (fun t => uN2 T x₁ y₀ t ∈ {u | inB u pos k})).card ≤ 3 * b₁ := by
    intro pos k
    refine le_trans (card_range_le_fin _) ?_
    have h := card_inB_perturb (fun t => T.a t - T.s t * x₀ + y₀)
      (fun t => T.a t - T.s t * x₁ + y₀) b₁ hB (by
        intro t
        have e : T.a t - T.s t * x₁ + y₀ - (T.a t - T.s t * x₀ + y₀) = -(T.s t * (x₁ - x₀)) := by
          ring
        rw [e, abs_neg]; exact hpert t) pos k
    refine le_trans (le_of_eq ?_) h
    congr 1; apply filter_congr; intro t _
    simp [uN2, aN, sN, t.isLt]
  set W := T.mass univ with hWdef
  set CR : ι → ℝ := fun R => ∑ t ∈ range (n-1), crossAt T x₁ t R with hCR
  have hCRsum : ∑ R, CR R ≤ 2 * W := by
    have hct := cross_total hv hr x₁ hX
    calc ∑ R, CR R = ∑ t ∈ range (n-1), ∑ R, crossAt T x₁ t R := by rw [hCR]; exact sum_comm
      _ ≤ ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (2 * (if cr T x₁ P Q then 1 else 0)) := by
          apply sum_le_sum; intro t _
          unfold crossAt
          rw [sum_comm]
          apply sum_le_sum; intro P _
          rw [sum_comm]
          apply sum_le_sum; intro Q _
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_pair_le P Q _) (em_nonneg hv t P Q)
      _ = 2 * ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (if cr T x₁ P Q then 1 else 0) := by
          rw [mul_sum]; apply sum_congr rfl; intro t _
          rw [mul_sum]; apply sum_congr rfl; intro P _
          rw [mul_sum]; apply sum_congr rfl; intro Q _
          ring
      _ ≤ 2 * W := by linarith
  have hdyadicRange : ∀ R (k : ℤ), ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q *
      (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ≠ 0 ∧
        Int.log 2 |v2 T x₁ y₀ P (sstar T P Q)| = k then 1 else 0) ≤
      2 * ((4 * (3 * (b₁:ℝ)) + 3) * T.μ R + CR R) := by
    intro R k
    have h1 := dyadicRange2 hv hr x₁ y₀ hX R {u | inB u true k} (inB_ordConnected true k) (3 * b₁)
      (hcntB true k)
    have h2 := dyadicRange2 hv hr x₁ y₀ hX R {u | inB u false k} (inB_ordConnected false k) (3 * b₁)
      (hcntB false k)
    have hpt : ∀ t P Q, em T t P Q *
        (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ≠ 0 ∧
          Int.log 2 |v2 T x₁ y₀ P (sstar T P Q)| = k then 1 else 0) ≤
        em T t P Q * (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
          v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u true k} then 1 else 0) +
        em T t P Q * (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
          v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u false k} then 1 else 0) := by
      intro t P Q
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (em_nonneg hv t P Q)
      by_cases hc : (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ≠ 0 ∧
          Int.log 2 |v2 T x₁ y₀ P (sstar T P Q)| = k
      · rw [ite_eq_left hc]
        have hb := inB_of_log hc.2.2.1
        rw [hc.2.2.2] at hb
        cases hd : decide (0 < v2 T x₁ y₀ P (sstar T P Q))
        · rw [hd] at hb
          have hcf : (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
              v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u false k} := ⟨hc.1, hc.2.1, hb⟩
          rw [ite_eq_left hcf]
          have : (0:ℝ) ≤ (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
              v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u true k} then 1 else 0) := by
            split_ifs <;> norm_num
          linarith
        · rw [hd] at hb
          have hct : (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
              v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u true k} := ⟨hc.1, hc.2.1, hb⟩
          rw [ite_eq_left hct]
          have : (0:ℝ) ≤ (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
              v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u false k} then 1 else 0) := by
            split_ifs <;> norm_num
          linarith
      · rw [ite_eq_right hc]
        have : (0:ℝ) ≤ (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
            v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u true k} then 1 else 0) := by
          split_ifs <;> norm_num
        have : (0:ℝ) ≤ (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
            v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u false k} then 1 else 0) := by
          split_ifs <;> norm_num
        linarith
    calc _ ≤ ∑ t ∈ range (n-1), ∑ P, ∑ Q, (em T t P Q * (if (P = R ∨ Q = R) ∧
          b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u true k} then 1 else 0) +
        em T t P Q * (if (P = R ∨ Q = R) ∧ b2 T x₁ P < b2 T x₁ Q ∧
          v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u false k} then 1 else 0)) :=
          sum_le_sum (fun t _ => sum_le_sum (fun P _ => sum_le_sum (fun Q _ => hpt t P Q)))
      _ = ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧
          b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u true k} then 1 else 0) +
          ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (if (P = R ∨ Q = R) ∧
          b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ∈ {u | inB u false k} then 1 else 0)
              := by
          simp only [sum_add_distrib]
      _ ≤ 2 * ((4 * (3 * (b₁:ℝ)) + 3) * T.μ R + CR R) := by
          push_cast at h1 h2
          linarith
  have hbad0 : ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q *
      (if b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ≠ 0 then 0 else 1) ≤ 2 * W := by
    have h1 := cross_total hv hr x₁ hX
    have h2 := zero_total hv hr x₁ y₀ hX
    have hpt : ∀ t ∈ range (n-1), ∀ P Q, em T t P Q *
        (if b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ≠ 0 then 0 else 1) ≤
        em T t P Q * (if cr T x₁ P Q then 1 else 0) +
          em T t P Q * (if v2 T x₁ y₀ P (sstar T P Q) = 0 then 1 else 0) := by
      intro t ht P Q
      rw [mem_range] at ht
      by_cases hPQ : P ∈ LN T t ∧ Q ∈ GN T t
      · have hx := (edge_geom hv (by omega) hPQ.1 hPQ.2).1
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (em_nonneg hv t P Q)
        by_cases hc : b2 T x₁ P < b2 T x₁ Q ∧ v2 T x₁ y₀ P (sstar T P Q) ≠ 0
        · rw [ite_eq_left hc]; split_ifs <;> norm_num
        · rw [ite_eq_right hc]
          by_cases hb : b2 T x₁ P < b2 T x₁ Q
          · have hz : v2 T x₁ y₀ P (sstar T P Q) = 0 := by
              by_contra hz; exact hc ⟨hb, hz⟩
            rw [ite_eq_left hz]; split_ifs <;> norm_num
          · have hcr : cr T x₁ P Q := by
              by_contra hcr; exact hb ((cand_iff2 x₁ hX hx).2 hcr)
            rw [ite_eq_left hcr]; split_ifs <;> norm_num
      · have : em T t P Q = 0 := by unfold em; rw [ite_eq_right hPQ]
        simp [this]
    calc _ ≤ ∑ t ∈ range (n-1), ∑ P, ∑ Q, (em T t P Q * (if cr T x₁ P Q then 1 else 0) +
          em T t P Q * (if v2 T x₁ y₀ P (sstar T P Q) = 0 then 1 else 0)) :=
          sum_le_sum (fun t ht => sum_le_sum (fun P _ => sum_le_sum (fun Q _ => hpt t ht P Q)))
      _ = ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q * (if cr T x₁ P Q then 1 else 0) +
          ∑ t ∈ range (n-1), ∑ P, ∑ Q, em T t P Q *
            (if v2 T x₁ y₀ P (sstar T P Q) = 0 then 1 else 0) := by
          simp only [sum_add_distrib]
      _ ≤ 2 * W := by linarith
  have hρ : ∑ R, 2 * ((4 * (3 * (b₁:ℝ)) + 3) * T.μ R + CR R) ≤
      (2 * (4 * (3 * (b₁:ℝ)) + 3) + 4) * W := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    have : (∑ i, T.μ i) = W := rfl
    rw [this]
    linarith
  exact core T hv hr hW K hK hn hsupp (b2 T x₁) (c2 T x₁ y₀) (v2 T x₁ y₀) (v2_monoOr x₁ y₀ hX)
    (fun t ht P hP Q hQ => hvv2 hv x₁ y₀ ht hP hQ)
    (fun t ht P hP Q hQ => hbc2 hv x₁ y₀ hX ht hP hQ)
    (fun R => 2 * ((4 * (3 * (b₁:ℝ)) + 3) * T.μ R + CR R)) _ 2 (by positivity) (by norm_num)
    hρ hdyadicRange hbad0

end case2final

end Likelihood

section PartR

theorem reduce_weights {ι : Type*} [Fintype ι] (m : ℕ) (sets : Fin m → Finset ι)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hW : 0 < ∑ i, μ i) :
    ∃ μ' : ι → ℝ, (∀ i, 0 ≤ μ' i) ∧ (∀ k, ∑ i ∈ sets k, μ' i = ∑ i ∈ sets k, μ i) ∧
      ∑ i, μ' i = ∑ i, μ i ∧ (univ.filter (fun i => μ' i ≠ 0)).card ≤ m + 1 := by
  classical
  set W := ∑ i, μ i with hWdef
  set v : ι → (Fin m → ℝ) := fun i k => if i ∈ sets k then 1 else 0 with hv
  set t := univ.filter (fun i => 0 < μ i) with ht
  set s : Set (Fin m → ℝ) := v '' {i | 0 < μ i} with hs
  have htW : ∑ i ∈ t, μ i = W := by
    rw [ht, sum_filter]; apply sum_congr rfl; intro i _
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.mp h) (hμ i)).symm
  have hx : t.centerMass μ v ∈ convexHull ℝ s :=
    t.centerMass_mem_convexHull (fun i _ => hμ i) (by rw [htW]; exact hW)
      (fun i hi => ⟨i, (mem_filter.mp hi).2, rfl⟩)
  obtain ⟨κ, hκ, z, w, hzs, hai, hwpos, hw1, hwx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hz : ∀ j, ∃ i, 0 < μ i ∧ v i = z j := by
    intro j
    obtain ⟨i, hi, he⟩ := hzs ⟨j, rfl⟩
    exact ⟨i, hi, he⟩
  choose p hp using hz
  refine ⟨fun i => W * ∑ j, (if p j = i then w j else 0), ?_, ?_, ?_, ?_⟩
  · intro i
    apply mul_nonneg hW.le
    exact sum_nonneg fun j _ => by
      split_ifs
      · exact (hwpos j).le
      · exact le_rfl
  · intro k
    have hxk : (t.centerMass μ v) k = W⁻¹ * ∑ i ∈ sets k, μ i := by
      simp only [Finset.centerMass, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [htW]
      congr 1
      calc ∑ i ∈ t, μ i * v i k = ∑ i ∈ t, (if i ∈ sets k then μ i else 0) := by
            apply sum_congr rfl; intro i _; simp [hv]
        _ = ∑ i, (if i ∈ sets k then μ i else 0) := by
            apply sum_subset (subset_univ _)
            intro i _ hi
            have h0 : μ i = 0 := le_antisymm (not_lt.mp (fun h => hi (mem_filter.mpr ⟨mem_univ i,
                h⟩))) (hμ i)
            simp [h0]
        _ = ∑ i ∈ sets k, μ i := by
            rw [← sum_filter]; congr 1; ext i; simp
    have hwk : (∑ j, w j • z j) k = ∑ j, w j * (if p j ∈ sets k then 1 else 0) := by
      rw [Finset.sum_apply]
      apply sum_congr rfl; intro j _
      rw [Pi.smul_apply, smul_eq_mul, ← (hp j).2]
    rw [hwx, hxk] at hwk
    have e : ∑ i ∈ sets k, W * ∑ j, (if p j = i then w j else 0) =
        W * ∑ j, w j * (if p j ∈ sets k then 1 else 0) := by
      rw [← mul_sum]; congr 1
      rw [sum_comm]; apply sum_congr rfl; intro j _
      rw [mul_ite, mul_one, mul_zero, sum_ite_eq]
    rw [e, ← hwk]
    field_simp
  · rw [← mul_sum, sum_comm]
    have : ∑ j, ∑ i, (if p j = i then w j else 0) = ∑ j, w j := by
      apply sum_congr rfl; intro j _; rw [sum_ite_eq]; simp
    rw [this, hw1, mul_one]
  · have hsub : univ.filter (fun i => W * ∑ j, (if p j =
      i then w j else 0) ≠ 0) ⊆ univ.image p := by
      intro i hi
      rw [mem_filter] at hi
      rw [mem_image]
      by_contra hne
      push Not at hne
      apply hi.2
      rw [sum_eq_zero (fun j _ => ite_eq_right (hne j (mem_univ j))), mul_zero]
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_univ]
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ m := by
      have := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
      simpa using this
    omega

section reduce

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The with mass given by `{ T with μ := μ' }`. -/
def withMass (T : TSys ι n) (μ' : ι → ℝ) : TSys ι n := { T with μ := μ' }

theorem reduce_tsys (T : TSys ι n) (hv : T.Valid) (hr : T.FixedRank) (hW : 0 < T.mass univ) :
    ∃ μ' : ι → ℝ, (withMass T μ').Valid ∧ (withMass T μ').FixedRank ∧
      (withMass T μ').adjDistSum = T.adjDistSum ∧ (withMass T μ').mass univ = T.mass univ ∧
      (univ.filter (fun i => μ' i ≠ 0)).card ≤ 2 * n + 1 := by
  classical
  set sets : Fin (2 * n) → Finset ι := fun k =>
    if h : k.val < n then T.markedSet ⟨k.val, h⟩ else LN T (k.val - n) with hsets
  obtain ⟨μ', h0, hk, htot, hcard⟩ := reduce_weights (2 * n) sets T.μ hv.hμ hW
  have hmk : ∀ t : Fin n, ∑ i ∈ T.markedSet t, μ' i = ∑ i ∈ T.markedSet t, T.μ i := by
    intro t
    have := hk ⟨t.val, by omega⟩
    simp only [hsets, dite_eq_left t.isLt] at this
    exact this
  have hlost : ∀ t, t < n → ∑ i ∈ LN T t, μ' i = ∑ i ∈ LN T t, T.μ i := by
    intro t ht
    have := hk ⟨t + n, by omega⟩
    simp only [hsets, dite_eq_right (show ¬ (t + n < n) by omega), show t + n - n = t by
        omega] at this
    exact this
  refine ⟨μ', ⟨hv.hx, hv.hs, h0⟩, ?_, ?_, htot, hcard⟩
  · intro t t'
    change ∑ i ∈ T.markedSet t, μ' i = ∑ i ∈ T.markedSet t', μ' i
    rw [hmk, hmk]; exact hr t t'
  · rw [adjDistSum_eq, adjDistSum_eq]
    apply sum_congr rfl; intro t ht
    change ∑ i ∈ LN T t, μ' i = ∑ i ∈ LN T t, T.μ i
    exact hlost t (by have := mem_range.mp ht; omega)

end reduce

end PartR

section PartK


open Classical in
lemma final_numeric {ξ : ℝ} (hξ : 0 < ξ) {K : ℕ} (hKξ : ((K : ℝ))⁻¹ ≤ ξ / 8)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 + 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n) ^ 2 * (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1) ≤
      (1 + 24 / ξ) ^ 2 * (13 + 16 / ξ) * (n:ℝ) ^ ξ := by
  have hN1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hN0 : (0:ℝ) < (n:ℝ) := by linarith
  have hlogN : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hN1
  have h1 : (n:ℝ) ^ ((K:ℝ)⁻¹) ≤ (n:ℝ) ^ (ξ/8) := Real.rpow_le_rpow_of_exponent_le hN1 hKξ
  have hlog8 : Real.log (n:ℝ) ≤ (8/ξ) * (n:ℝ) ^ (ξ/8) := by
    have := Real.log_le_rpow_div hN0.le (show 0 < ξ/8 by positivity)
    calc Real.log (n:ℝ) ≤ (n:ℝ) ^ (ξ/8) / (ξ/8) := this
      _ = (8/ξ) * (n:ℝ) ^ (ξ/8) := by field_simp
  have hlog4 : Real.log (n:ℝ) ≤ (4/ξ) * (n:ℝ) ^ (ξ/4) := by
    have := Real.log_le_rpow_div hN0.le (show 0 < ξ/4 by positivity)
    calc Real.log (n:ℝ) ≤ (n:ℝ) ^ (ξ/4) / (ξ/4) := this
      _ = (4/ξ) * (n:ℝ) ^ (ξ/4) := by field_simp
  have hA : (n:ℝ) ^ (ξ/8) * (n:ℝ) ^ (ξ/8) = (n:ℝ) ^ (ξ/4) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hP1 : (1:ℝ) ≤ (n:ℝ) ^ (ξ/4) := Real.one_le_rpow hN1 (by positivity)
  have h3 : 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n ≤ (24/ξ) * (n:ℝ) ^ (ξ/4) := by
    have e1 : (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n ≤ (n:ℝ)^(ξ/8) * ((8/ξ) * (n:ℝ)^(ξ/8)) :=
      mul_le_mul h1 hlog8 hlogN (Real.rpow_nonneg hN0.le _)
    have e2 : (n:ℝ)^(ξ/8) * ((8/ξ) * (n:ℝ)^(ξ/8)) = (8/ξ) * (n:ℝ)^(ξ/4) := by
      rw [← hA]; ring
    have e0 : 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n = 3 * ((n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n) := by ring
    have e3 : 3 * ((8/ξ) * (n:ℝ)^(ξ/4)) = (24/ξ) * (n:ℝ)^(ξ/4) := by ring
    linarith [e0, e1, e2, e3]
  have hAn : 0 ≤ 1 + 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n :=
    add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hN0.le _)) hlogN)
  have hA1 : 1 + 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n ≤ (1 + 24/ξ) * (n:ℝ)^(ξ/4) := by
    linarith [h3, hP1]
  have hA2 : (1 + 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n) ^ 2 ≤ ((1 + 24/ξ) * (n:ℝ)^(ξ/4)) ^ 2 :=
    pow_le_pow_left₀ hAn hA1 2
  have hL : ((Nat.log 2 (2*n+1) : ℕ) : ℝ) ≤ 2 + 2 * Real.log (n:ℝ) := by
    have h2 : 2 ^ Nat.log 2 (2*n+1) ≤ 2*n+1 := Nat.pow_log_le_self 2 (by omega)
    have h3 : (2:ℝ) ^ Nat.log 2 (2*n+1) ≤ 4 * (n:ℝ) := by
      have : ((2 ^ Nat.log 2 (2*n+1) : ℕ) : ℝ) ≤ ((2*n+1 : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      linarith
    have h4 : ((Nat.log 2 (2*n+1) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (4 * (n:ℝ)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h3
    have h5 : Real.log (4 * (n:ℝ)) = 2 * Real.log 2 + Real.log (n:ℝ) := by
      rw [Real.log_mul (by norm_num) hN0.ne']
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
      rw [this]
    have hl2 : (1:ℝ)/2 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    by_contra h
    push Not at h
    nlinarith [mul_pos (by linarith : (0:ℝ) < ((Nat.log 2 (2*n+1) : ℕ) : ℝ) - 2)
      (by linarith : (0:ℝ) < Real.log 2 - 1/2)]
  have hB : 2 * (((Nat.log 2 (2*n+1) : ℕ) : ℝ) + 2) + 1 ≤ (13 + 16/ξ) * (n:ℝ)^(ξ/4) := by
    have e : 4 * ((4/ξ) * (n:ℝ)^(ξ/4)) = (16/ξ) * (n:ℝ)^(ξ/4) := by ring
    linarith [hL, hlog4, hP1, e]
  have hP3 : ((n:ℝ)^(ξ/4))^3 ≤ (n:ℝ)^ξ := by
    have e : ((n:ℝ)^(ξ/4))^3 = (n:ℝ)^(ξ/4*3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  calc (1 + 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n) ^ 2 * (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1)
      ≤ ((1 + 24/ξ) * (n:ℝ)^(ξ/4)) ^ 2 * ((13 + 16/ξ) * (n:ℝ)^(ξ/4)) :=
        mul_le_mul hA2 hB (by positivity) (sq_nonneg _)
    _ = (1 + 24/ξ)^2 * (13 + 16/ξ) * ((n:ℝ)^(ξ/4))^3 := by ring
    _ ≤ (1 + 24/ξ)^2 * (13 + 16/ξ) * (n:ℝ)^ξ :=
        mul_le_mul_of_nonneg_left hP3 (by positivity)

open Classical in
theorem lemma4_1_height {ξ : ℝ} (hξ : 0 < ξ) (b₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n),
      T.Valid → T.FixedRank → ∀ x₀ y₀ : ℝ,
      DyadicMult (fun t => T.a t - T.s t * x₀ + y₀) b₁ →
      T.adjDistSum ≤ C * (n : ℝ) ^ ξ * T.mass univ := by
  set K : ℕ := ⌈8 / ξ⌉₊ + 1 with hKdef
  have hK : 1 ≤ K := by omega
  have hKpos : (0:ℝ) < K := by exact_mod_cast hK
  have hKξ : ((K:ℝ))⁻¹ ≤ ξ / 8 := by
    have h1 : 8 / ξ ≤ (⌈8/ξ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (8/ξ : ℝ) ≤ K := by rw [hKdef]; push_cast; linarith
    rw [inv_le_comm₀ hKpos (by positivity), inv_div]; exact h2
  have hA0 : 0 ≤ Ccore K (2 * (4 * (3 * (b₁:ℝ)) + 3) + 4) 2 := by
    unfold Ccore
    have := cgap_pos K
    have := B0_nonneg K
    positivity
  set A := Ccore K (2 * (4 * (3 * (b₁:ℝ)) + 3) + 4) 2 with hA
  set Cn := (1 + 24 / ξ) ^ 2 * (13 + 16 / ξ) with hCn
  have hCn0 : 0 < Cn := by positivity
  refine ⟨max (2 ^ K) (A * Cn), lt_max_of_lt_left (by positivity), ?_⟩
  intro ι _ _ n T hv hr x₀ y₀ hB
  have hW0 : 0 ≤ T.mass univ := mass_nonneg hv univ
  have hadj : T.adjDistSum ≤ ((n - 1 : ℕ) : ℝ) * T.mass univ := by
    rw [adjDistSum_eq]
    calc ∑ t ∈ range (n-1), DN T t ≤ ∑ t ∈ range (n-1), T.mass univ :=
          sum_le_sum (fun t _ => DN_le_mass hv t)
      _ = ((n - 1 : ℕ) : ℝ) * T.mass univ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hCmax : (2:ℝ) ^ K ≤ max (2 ^ K) (A * Cn) := le_max_left _ _
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have : T.adjDistSum ≤ 0 := by simpa using hadj
    rw [Nat.cast_zero, Real.zero_rpow hξ.ne', mul_zero, zero_mul]; exact this
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hnpos
  have hnξ : 1 ≤ (n:ℝ) ^ ξ := Real.one_le_rpow hn1 hξ.le
  by_cases hnK : 2 ^ K ≤ n
  · rcases hW0.lt_or_eq with hWpos | hWzero
    · obtain ⟨μ', hv', hr', hadj', hmass', hsupp'⟩ := reduce_tsys T hv hr hWpos
      have hWpos' : 0 < (withMass T μ').mass univ := by rw [hmass']; exact hWpos
      set F := (1 + 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n) ^ 2 *
        (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1) with hF
      have hF0 : 0 ≤ F := by
        have : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
        positivity
      have hnum : F ≤ Cn * (n:ℝ) ^ ξ := final_numeric hξ hKξ hnpos
      have hbound : (withMass T μ').adjDistSum ≤ A * F * (withMass T μ').mass univ := by
        calc (withMass T μ').adjDistSum
            ≤ A * (1 + 3 * (n:ℝ) ^ ((K:ℝ)⁻¹) * Real.log n) ^ 2 *
              (2 * ((Nat.log 2 (2 * n + 1) : ℝ) + 2) + 1) * (withMass T μ').mass univ :=
              case2_bound hv' hr' hWpos' K hK hnK hsupp' x₀ y₀ b₁ hB
          _ = A * F * (withMass T μ').mass univ := by rw [hF]; ring
      rw [hadj', hmass'] at hbound
      calc T.adjDistSum ≤ A * F * T.mass univ := hbound
        _ ≤ A * (Cn * (n:ℝ) ^ ξ) * T.mass univ := by
            apply mul_le_mul_of_nonneg_right _ hW0
            exact mul_le_mul_of_nonneg_left hnum hA0
        _ = (A * Cn) * (n:ℝ) ^ ξ * T.mass univ := by ring
        _ ≤ max (2 ^ K) (A * Cn) * (n:ℝ) ^ ξ * T.mass univ := by
            apply mul_le_mul_of_nonneg_right _ hW0
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    · rw [← hWzero] at hadj ⊢
      simpa using hadj
  · push Not at hnK
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ K := by
      have : n - 1 ≤ 2 ^ K := by omega
      exact_mod_cast this
    calc T.adjDistSum ≤ ((n - 1 : ℕ) : ℝ) * T.mass univ := hadj
      _ ≤ 2 ^ K * T.mass univ := mul_le_mul_of_nonneg_right h1 hW0
      _ ≤ max (2 ^ K) (A * Cn) * (n:ℝ) ^ ξ * T.mass univ := by
          apply mul_le_mul_of_nonneg_right _ hW0
          calc (2:ℝ) ^ K = 2 ^ K * 1 := (mul_one _).symm
            _ ≤ max (2 ^ K) (A * Cn) * (n:ℝ) ^ ξ :=
                mul_le_mul hCmax hnξ (by norm_num) (le_trans (by positivity) hCmax)

open Classical in
theorem lemma4_1_main {ξ : ℝ} (hξ : 0 < ξ) (b₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n),
      T.Valid → T.FixedRank → ∀ s₀ x₀ y₀ : ℝ,
      (DyadicMult (fun t => T.s t - s₀) b₁ ∨ DyadicMult (fun t => T.a t - T.s t * x₀ + y₀) b₁) →
      T.adjDistSum ≤ C * (n : ℝ) ^ ξ * T.mass univ := by
  obtain ⟨C, hC, h⟩ := lemma4_1_height hξ (3 * b₁)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ n T hv hr s₀ x₀ y₀ hB
  rcases hB with h1 | h2
  · obtain ⟨x₀', y₀', h1'⟩ := dyadicMult_of_slope T s₀ b₁ h1
    exact h T hv hr x₀' y₀' h1'
  · exact h T hv hr x₀ y₀ ⟨h2.1, fun pos i => (h2.2 pos i).trans (by omega)⟩

end PartK

end Lemma41Proof

theorem lemma4_1_sparse_main {ξ : ℝ} (hξ : 0 < ξ) (b₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n),
      T.Valid → T.FixedRank → ∀ s₀ x₀ y₀ : ℝ,
      (DyadicMult (fun t => T.s t - s₀) b₁ ∨ DyadicMult (fun t => T.a t - T.s t * x₀ + y₀) b₁) →
      T.adjDistSum ≤ C * (n : ℝ) ^ ξ * T.mass univ :=
  Lemma41Proof.lemma4_1_main hξ b₁

end Halving
