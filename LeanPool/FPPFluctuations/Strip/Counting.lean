/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import Mathlib.Data.Set.Card
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! # Counting contacts in a rectangle of controlled size -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Strip

private theorem int_interval_card_le (l u : ℝ) (hlu : l ≤ u) :
    ((Finset.Icc ⌈l⌉ ⌊u⌋).card : ℝ) ≤ u - l + 1 := by
  by_cases h : ⌈l⌉ ≤ ⌊u⌋ + 1
  · have hc : ((Finset.Icc ⌈l⌉ ⌊u⌋).card : ℝ) = (⌊u⌋ : ℝ) + 1 - (⌈l⌉ : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le _ _ h
    rw [hc]
    linarith only [Int.le_ceil l, Int.floor_le u]
  · have he : Finset.Icc ⌈l⌉ ⌊u⌋ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
      exact h (hl.trans (hu.trans (by omega)))
    simp only [he, Finset.card_empty, Nat.cast_zero]
    linarith only [hlu]

private theorem contact_dist_le {m M : ℝ} (Fr : Frame m M) {h c : ℝ} {p : ℤ × ℤ}
    (hp : Fr.IsContact h c p) :
    m * dist (pt 0 Fr.a) (label p) ≤ M * Fr.n + (1 + 2 * M) * h := by
  have ha := pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.a
  have hA : m * dist (pt 0 Fr.a) (label p) ≤ Fr.A (label p) :=
    mul_dist_le_stripDist Fr.bounds ha hp.1
  have hv : 0 ≤ Fr.V (label p) :=
    (mul_nonneg Fr.bounds.pos.le (sub_nonneg.mpr hp.1.2)).trans
      (toTerminal_bounds Fr.bounds hp.1).1
  have hFa : Fr.Fa ≤ M * Fr.n := by
    change toTerminal M Fr.σ Fr.n (pt 0 Fr.a) ≤ M * Fr.n
    simpa only [show Pt.lon (pt 0 Fr.a) = 0 from rfl, sub_zero] using
      (toTerminal_bounds Fr.bounds ha).2
  linarith only [hA, hv, hFa, Fr.A_add_V_le_of_isContact hp]

/-- The deterministic half of the crude bound (l.120): for each `c` the contacts are finite and
at most `C (1 + n + h)²`; the constant depends only on `m, M`. -/
theorem crude_contacts (m M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ Fr : Frame m M, ∀ h c : ℝ, 1 ≤ h →
    (Fr.contacts h c).Finite ∧ ((Fr.contacts h c).ncard : ℝ) ≤ C * (1 + Fr.n + h) ^ 2 := by
  by_cases hBounds : 0 < m ∧ 0 < M
  swap
  · refine ⟨1, zero_lt_one, fun Fr => ?_⟩
    exact (hBounds ⟨Fr.bounds.pos, Fr.bounds.upper_pos⟩).elim
  obtain ⟨hm, hM⟩ := hBounds
  let K := (M + (1 + 2 * M)) / m
  have hK : 0 ≤ K := div_nonneg (by linarith only [hM]) hm.le
  refine ⟨2 * K + 1, by linarith only [hK], ?_⟩
  intro Fr h c hh
  let L := 1 + Fr.n + h
  let R := K * L
  have hn := Fr.one_le_n
  have hn₀ : 0 ≤ Fr.n := zero_le_one.trans hn
  have hL : 1 ≤ L := by
    dsimp [L]
    linarith only [hn, hh]
  have hR : 0 ≤ R := mul_nonneg hK (zero_le_one.trans hL)
  let I := Finset.Icc ⌈(0 : ℝ)⌉ ⌊Fr.n⌋
  let J := Finset.Icc ⌈Fr.a - R⌉ ⌊Fr.a + R⌋
  have hsub : Fr.contacts h c ⊆ (↑(I ×ˢ J) : Set (ℤ × ℤ)) := by
    intro p hp
    change Fr.IsContact h c p at hp
    have h1 : 0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ Fr.n := hp.1
    have h2 : |(p.2 : ℝ) - Fr.a| ≤ dist (pt 0 Fr.a) (label p) := by
      rw [dist_comm]
      simpa only [label, pt, Pt.tr, Pt.mk, WithLp.toLp_snd, PiLp.single_apply,
        eq_self_iff_true, ite_true] using
        Proofs.Labels.abs_tr_sub_le_dist (label p) (pt 0 Fr.a) (0 : Fin 1)
    have hdist : dist (pt 0 Fr.a) (label p) ≤ R := by
      dsimp only [R, K]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hm).mpr
      calc
        _ ≤ M * Fr.n + (1 + 2 * M) * h := by
          simpa only [mul_comm m] using contact_dist_le Fr hp
        _ ≤ M * L + (1 + 2 * M) * L :=
          add_le_add (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith only [hh]) hM.le)
            (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith only [hn])
              (by linarith only [hM]))
        _ = (M + (1 + 2 * M)) * L := (add_mul _ _ _).symm
    obtain ⟨hl, hu⟩ := abs_le.mp (h2.trans hdist)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr h1.1, Int.le_floor.mpr h1.2⟩,
      Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith only [hl]),
        Int.le_floor.mpr (by linarith only [hu])⟩⟩
  have hfinite := (I ×ˢ J).finite_toSet
  refine ⟨hfinite.subset hsub, ?_⟩
  have hcard : (Fr.contacts h c).ncard ≤ (I ×ˢ J).card := by
    simpa only [ncard_coe_finset] using ncard_le_ncard hsub hfinite
  have hI : (I.card : ℝ) ≤ L := by
    have hi := int_interval_card_le 0 Fr.n hn₀
    dsimp [I, L]
    linarith only [hi, hh]
  have hJ : (J.card : ℝ) ≤ (2 * K + 1) * L := by
    have hj := int_interval_card_le (Fr.a - R) (Fr.a + R) (by linarith only [hR])
    dsimp [J] at hj ⊢
    calc
      _ ≤ 2 * R + 1 := by linarith only [hj]
      _ ≤ (2 * K + 1) * L := by dsimp [R]; nlinarith only [hL]
  calc
    ((Fr.contacts h c).ncard : ℝ) ≤ ((I ×ˢ J).card : ℝ) := Nat.cast_le.mpr hcard
    _ = (I.card : ℝ) * (J.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ L * ((2 * K + 1) * L) := by
      exact mul_le_mul hI hJ (Nat.cast_nonneg _) (zero_le_one.trans hL)
    _ = (2 * K + 1) * (1 + Fr.n + h) ^ 2 := by change _ = (2 * K + 1) * L ^ 2; ring

end FPPFluctuations.Strip
