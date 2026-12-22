/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Chains.Lemma6_2Abstract
public import LeanPool.PlanarHalvingLines.Core.Power
public import LeanPool.PlanarHalvingLines.Core.Lemma4_1

/-! # The bridge from weighted chains to Lemma 6.2 -/

@[expose] public section

namespace Halving
namespace Lemma62

open Finset Real

/-- The uniform condition on hyp eq2 1 used in the lemma6 2 argument. -/
def Hyp_eq2_1 (p : ℝ) : Prop :=
  ∀ {q : ℝ}, p < q →
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n),
      T.Valid → T.Rat → T.FixedRank → ∀ {l : ℕ} (I : SIntervals n l) {t₀ t₁ : Fin n},
      TSys.Inside I t₀ t₁ →
      ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ q ≤ Cq * T.act t₀ t₁ ^ q

/-- The uniform condition on hyp lemma2 2 used in the lemma6 2 argument. -/
def Hyp_lemma2_2 (p : ℝ) : Prop :=
  ∀ {q : ℝ}, p < q →
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n),
      T.Valid → T.Rat → T.FixedRank → ∀ {l : ℕ} (I : SIntervals n l) {t₀ t₁ : Fin n},
      t₀ ≤ t₁ → TSys.Inside I t₀ t₁ → ∀ u : ℝ, (∀ j, T.act (I.t₀ j) (I.t₁ j) ≤ u) →
      ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ q ≤
        Cq * T.act t₀ t₁ * max (T.dist t₀ t₁) u ^ (q - 1)

/-- The uniform condition on hyp lemma4 1 used in the lemma6 2 argument. -/
def Hyp_lemma4_1 : Prop :=
  ∀ {ξ : ℝ}, 0 < ξ → ∀ (b₁ : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n),
      T.Valid → T.FixedRank → ∀ s₀ x₀ y₀ : ℝ,
      (DyadicMult (fun t => T.s t - s₀) b₁ ∨ DyadicMult (fun t => T.a t - T.s t * x₀ + y₀) b₁) →
      T.adjDistSum ≤ C * (n : ℝ) ^ ξ * T.mass univ

theorem dyadicMult_of_approx {m : ℕ} (v w : Fin m → ℝ) (hw : ∀ t, w t ≠ 0)
    (hinj : Function.Injective (fun t => dyadicRange (w t)))
    (happ : ∀ t, |v t - w t| ≤ |w t| / 2) : DyadicMult v 3 := by
  have hwpos : ∀ t, 0 < |w t| := fun t => abs_pos.2 (hw t)
  have hsign : ∀ t, (0 < v t ↔ 0 < w t) := by
    intro t
    have h := happ t
    rw [abs_le] at h
    rcases lt_or_gt_of_ne (hw t) with h1 | h1
    · rw [abs_of_neg h1] at h
      constructor
      · intro h2; linarith [h.2]
      · intro h2; linarith
    · rw [abs_of_pos h1] at h
      constructor
      · intro _; exact h1
      · intro _; linarith [h.1]
  have habs : ∀ t, |w t| / 2 ≤ |v t| ∧ |v t| ≤ 3 * |w t| / 2 := by
    intro t
    have h := happ t
    have h1 := abs_sub_abs_le_abs_sub (w t) (v t)
    have h2 := abs_sub_abs_le_abs_sub (v t) (w t)
    rw [abs_sub_comm] at h1
    constructor <;> linarith
  refine ⟨fun t h => ?_, fun pos i => ?_⟩
  · have := (habs t).1
    rw [h, abs_zero] at this
    linarith [hwpos t]
  · have h2i : (0 : ℝ) < (2 : ℝ) ^ i := zpow_pos (by norm_num) i
    calc (univ.filter fun t => (0 < v t ↔ pos = true) ∧
            (2 : ℝ) ^ i ≤ |v t| ∧ |v t| < (2 : ℝ) ^ (i + 1)).card
        ≤ ({(pos, i - 1), (pos, i), (pos, i + 1)} : Finset (Bool × ℤ)).card := by
          apply card_le_card_of_injOn (fun t => dyadicRange (w t))
          · intro t ht
            simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ht
            obtain ⟨hs, hlo, hhi⟩ := ht
            have hwt := hwpos t
            have hlog1 : i - 1 ≤ Int.log 2 |w t| := by
              rw [← Int.zpow_le_iff_le_log (by norm_num) hwt]
              push_cast
              rw [zpow_sub_one₀ (by norm_num)]
              have := (habs t).2
              nlinarith
            have hlog2 : Int.log 2 |w t| < i + 2 := by
              rw [← Int.lt_zpow_iff_log_lt (by norm_num) hwt]
              push_cast
              rw [show i + 2 = (i + 1) + 1 by ring, zpow_add_one₀ (by norm_num)]
              have := (habs t).1
              nlinarith
            have hd : decide (0 < w t) = pos := by
              have h := (hsign t).symm.trans hs
              cases pos <;> simp_all
            simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
              dyadicRange, Prod.mk.injEq, hd, true_and]
            omega
          · exact fun t _ t' _ h => hinj h
      _ ≤ 3 := card_le_three

theorem lemma6_2_bridge (p : ℝ) (hp : 1 < p) (h4 : Hyp_eq2_1 p) (h5 : Hyp_lemma2_2 p)
    (h3 : Hyp_lemma4_1) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c3 : ℝ, 0 < c3 ∧
    ∀ q : ℝ, p < q → q ≤ p + 1 → ∀ C10 : ℝ, ∃ K : ℝ, ∀ u0 : ℝ, 0 ≤ u0 →
    ∀ (n : ℕ) (pr r a b' : Fin n → ℝ) (rI : ℝ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
      (ν : Φ → ℝ) (cell : Φ → Fin n) (z : Φ → ℝ) (F : Finset Φ)
      (κ : Type) [Fintype κ] [DecidableEq κ] (N : ℕ) (T : TSys κ N) (st : Φ → Fin N)
      (sJ0 sJ1 : Fin n → Fin N) (x0 y0 : ℝ),
    (∀ J, 0 ≤ pr J) → ∑ J, pr J = 1 →
    (∀ J, pr J = ∑ f ∈ univ.filter (fun f => cell f = J), ν f) → (∀ f, 0 ≤ ν f) →
    0 < rI → (∀ J, 0 < pr J → 0 < r J) →
    (∀ J, 0 ≤ b' J) → (∀ J, a J ≤ r J) → (∀ J, r J ≤ a J + b' J) → ∑ J, b' J ≤ rI →
    ∑ J, r J ^ q ≤ C10 * rI ^ q →
    α ≤ ∑ f ∈ F, ν f → (∀ f ∈ F, z f ≠ 0) →
    (∀ D : Bool × ℤ, ∑ f ∈ F.filter (fun f => dyadicRange (z f) = D), ν f ≤ (2:ℝ) ^ (-u0)) →
    ∑ J ∈ univ.filter (fun J => (2:ℝ) ^ (-(c2 * u0)) < pr J), pr J ≤ α / 4 →
    T.Valid → T.Rat → T.FixedRank → T.mass univ ≤ rI →
    (∀ f f', cell f < cell f' → st f < st f') →
    (∀ J, sJ0 J ≤ sJ1 J) → (∀ J J', J < J' → sJ1 J ≤ sJ0 J') →
    (∀ J, a J = T.act (sJ0 J) (sJ1 J)) →
    (∀ f J, cell f < J → st f ≤ sJ0 J) → (∀ f J, J < cell f → sJ1 J ≤ st f) →
    (∀ f ∈ F, |T.a (st f) - T.s (st f) * x0 + y0 - z f| ≤ |z f| / 2) →
    (1 / q) * ∑ J, pr J * (-logb 2 (pr J)) + c3 * u0 - K ≤
      ∑ J, pr J * logb 2 (rI / r J) := by
  obtain ⟨c2, hc2, hrest⟩ := lemma6_2_abstract p hp
  refine ⟨c2, hc2, fun α hα hα1 => ?_⟩
  obtain ⟨c3, hc3, hrest⟩ := hrest α hα hα1
  refine ⟨c3, hc3, fun q hpq hq1 C10 => ?_⟩
  obtain ⟨C4, hC4, hT4⟩ := h4 hpq
  obtain ⟨C5, hC5, hT5⟩ := h5 hpq
  set C3 : ℝ → ℝ := fun ξ => if h : 0 < ξ then Classical.choose (h3 h 3) else 0 with hC3def
  obtain ⟨K, hK⟩ := hrest q hpq hq1 C10 C4 C5 C3
  refine ⟨K, ?_⟩
  intro u0 hu0 n pr r a b' rI Φ _ _ ν cell z G κ _ _ N T st sJ0 sJ1 x0 y0 hpr0 hpr1 hprν hν
    hrI hrpos hb0 har hrab hbsum h10 hG hz hdyadicRange h14 hTv hTr hTf hTm hst hsJ hsJJ ha hcl
        hcr hzapp
  have hq0 : 0 < q := by linarith
  have hact0 : ∀ t t', 0 ≤ T.act t t' := fun t t' => T.act_nonneg hTv t t'
  have hdist0 : ∀ t t', 0 ≤ T.dist t t' := fun t t' => sum_nonneg fun i _ => hTv.hμ i
  have hactle : ∀ t t', T.act t t' ≤ rI := fun t t' =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hTv.hμ i)).trans hTm
  have hstm : ∀ {k : ℕ} (f : Fin (k + 1) → Φ), StrictMono (cell ∘ f) → StrictMono (st ∘ f) :=
    fun f hf i i' h => hst _ _ (hf h)
  refine hK u0 hu0 n pr r a b' rI Φ ν cell z G (fun f f' => T.act (st f) (st f'))
    (fun f f' => T.dist (st f) (st f')) hpr0 hpr1 hprν hν hrI hrpos
    (fun J => by rw [ha J]; exact hact0 _ _) hb0 har hrab hbsum (fun f f' => hact0 _ _)
    (fun f f' => hdist0 _ _) h10 hG hz hdyadicRange h14 ?_ ?_ ?_
  · intro k f hf
    have hs := hstm f hf
    let I : SIntervals N k :=
      { t₀ := fun i => st (f i.castSucc)
        t₁ := fun i => st (f i.succ)
        le := fun i => (hs Fin.castSucc_lt_succ).le
        disj := fun i i' h => hs.monotone (Fin.succ_le_castSucc_iff.2 h) }
    have hin : TSys.Inside I (st (f 0)) (st (f (Fin.last k))) :=
      fun j => ⟨hs.monotone (Fin.zero_le _), hs.monotone (Fin.le_last _)⟩
    have h := hT4 T hTv hTr hTf I hin
    have h1 : T.act (st (f 0)) (st (f (Fin.last k))) ^ q ≤ rI ^ q :=
      rpow_le_rpow (hact0 _ _) (hactle _ _) hq0.le
    calc ∑ i : Fin k, T.act (st (f i.castSucc)) (st (f i.succ)) ^ q
        = ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ q := rfl
      _ ≤ C4 * T.act (st (f 0)) (st (f (Fin.last k))) ^ q := h
      _ ≤ C4 * rI ^ q := mul_le_mul_of_nonneg_left h1 hC4.le
  · intro f f' S u hu hS
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · rw [hSe, sum_empty]
      exact mul_nonneg (mul_nonneg hC5.le (hact0 _ _))
        (rpow_nonneg (le_trans hu (le_max_right _ _)) _)
    obtain ⟨J0, hJ0⟩ := hSne
    have hff' : st f ≤ st f' := (hst _ _ ((hS J0 hJ0).1.trans (hS J0 hJ0).2.1)).le
    set e := S.orderEmbOfFin rfl with hedef
    have hmem : ∀ j, e j ∈ S := fun j => S.orderEmbOfFin_mem rfl j
    let I : SIntervals N S.card :=
      { t₀ := fun j => sJ0 (e j)
        t₁ := fun j => sJ1 (e j)
        le := fun j => hsJ _
        disj := fun j j' h => hsJJ _ _ (e.strictMono h) }
    have hin : TSys.Inside I (st f) (st f') :=
      fun j => ⟨hcl f (e j) (hS _ (hmem j)).1, hcr f' (e j) (hS _ (hmem j)).2.1⟩
    have hu' : ∀ j, T.act (I.t₀ j) (I.t₁ j) ≤ u := fun j => by
      change T.act (sJ0 (e j)) (sJ1 (e j)) ≤ u
      rw [← ha]
      exact (hS _ (hmem j)).2.2
    have h := hT5 T hTv hTr hTf I hff' hin u hu'
    have hsum : ∑ J ∈ S, a J ^ q = ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ q := by
      conv_lhs => rw [← map_orderEmbOfFin_univ S rfl, sum_map]
      refine sum_congr rfl fun j _ => ?_
      change a (e j) ^ q = T.act (sJ0 (e j)) (sJ1 (e j)) ^ q
      rw [ha]
    rw [hsum]
    exact h
  · intro ξ hξ k f hf hfG hinj
    have hs := hstm f hf
    have hC := Classical.choose_spec (h3 hξ 3)
    have hC3ξ : C3 ξ = Classical.choose (h3 hξ 3) := by
      simp only [hC3def, dite_eq_left hξ]
    rw [hC3ξ]
    let T' : TSys κ (k + 1) :=
      { x := T.x
        y := T.y
        μ := T.μ
        s := fun i => T.s (st (f i))
        a := fun i => T.a (st (f i)) }
    have hT'v : T'.Valid := ⟨hTv.hx, fun i i' h => hTv.hs (hs h), hTv.hμ⟩
    have hT'f : T'.FixedRank := fun i i' => hTf (st (f i)) (st (f i'))
    have hdyadicRange' : DyadicMult (fun t => T'.a t - T'.s t * x0 + y0) 3 :=
      dyadicMult_of_approx _ (fun t => z (f t)) (fun t => hz _ (hfG t)) hinj
        (fun t => hzapp _ (hfG t))
    have h := hC.2 T' hT'v hT'f 0 x0 y0 (Or.inr hdyadicRange')
    have hadj : T'.adjDistSum = ∑ i : Fin k, T.dist (st (f i.castSucc)) (st (f i.succ)) := by
      unfold TSys.adjDistSum
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last k : Fin (k + 1)) : ℕ) + 1 < k + 1 := by simp
      rw [dite_eq_right hlast, add_zero]
      refine sum_congr rfl fun i _ => ?_
      have hi : ((i.castSucc : Fin (k + 1)) : ℕ) + 1 < k + 1 := by simp
      rw [dite_eq_left hi]
      have hsucc : (⟨(i.castSucc : ℕ) + 1, hi⟩ : Fin (k + 1)) = i.succ := Fin.ext (by simp)
      rw [hsucc]
      rfl
    have hmass : T'.mass univ = T.mass univ := rfl
    rw [hadj, hmass] at h
    push_cast at h
    have h1 : Classical.choose (h3 hξ 3) * ((k : ℝ) + 1) ^ ξ * T.mass univ ≤
        Classical.choose (h3 hξ 3) * ((k : ℝ) + 1) ^ ξ * rI :=
      mul_le_mul_of_nonneg_left hTm
        (mul_nonneg hC.1.le (rpow_nonneg (by positivity) _))
    linarith

end Lemma62
end Halving
