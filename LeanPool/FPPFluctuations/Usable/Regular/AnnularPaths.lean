/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Bounded counts of short steps on annular portions of a path. -/

public section

open Set Metric
open scoped BigOperators

namespace FPPFluctuations.Usable

section AnnularPaths

variable {E : Type*} [PseudoMetricSpace E] {z : E} {γ : ℝ → E} {f : ℝ → ℝ}
  {D : E → E → ℝ} {μ c : ℝ}

/-- Stop when the endpoint is within one step. Each earlier step has the
full displacement stipulated by the radius at its start. -/
private theorem exists_annular_steps (hγ : Continuous γ) (hμ : 0 < μ)
    {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d) {step : ℝ → ℝ}
    (hstep : ∀ t ∈ Ico a b, d ≤ step t)
    (hlower : ∀ {s t}, a ≤ s → s ≤ t → t ≤ b →
      μ * dist (γ s) (γ t) ≤ f t - f s) :
    ∃ (n : ℕ) (t : ℕ → ℝ), Monotone t ∧ (∀ i, t i ∈ Icc a b) ∧ t 0 = a ∧ t n = b ∧
      ∀ i < n, t i < b ∧ dist (γ (t i)) (γ (t (i + 1))) ≤ step (t i) ∧
        (i + 1 < n → dist (γ (t i)) (γ (t (i + 1))) = step (t i)) := by
  classical
  have hnext (s : Icc a b) : ∃ t : Icc a b, (s : ℝ) ≤ t ∧
      ((s : ℝ) < b → dist (γ s) (γ t) ≤ step s ∧
        ((t : ℝ) < b → dist (γ s) (γ t) = step s)) := by
    by_cases h : s.val < b ∧ step s < dist (γ s) (γ b)
    · have hcont : Continuous fun t => dist (γ s) (γ t) := continuous_const.dist hγ
      have hs := hd.trans_le (hstep s ⟨s.property.1, h.1⟩)
      obtain ⟨t, ht, heq⟩ := intermediate_value_Icc s.property.2 hcont.continuousOn
        (show step s ∈ Icc (dist (γ s) (γ s)) (dist (γ s) (γ b)) from
          ⟨(dist_self _).trans_le hs.le, h.2.le⟩)
      exact ⟨⟨t, s.property.1.trans ht.1, ht.2⟩, ht.1, fun _ => ⟨heq.le, fun _ => heq⟩⟩
    · exact ⟨⟨b, hab, le_rfl⟩, s.property.2, fun hs =>
        ⟨le_of_not_gt (fun hlt => h ⟨hs, hlt⟩), fun hlt => (lt_irrefl _ hlt).elim⟩⟩
  choose next hmono hnext using hnext
  let seq : ℕ → Icc a b := Nat.rec ⟨a, le_rfl, hab⟩ fun _ s => next s
  let t (i : ℕ) : ℝ := (seq i).val
  have htmono : Monotone t := monotone_nat_of_le_succ fun i => hmono (seq i)
  have ht (i : ℕ) : t i ∈ Icc a b := (seq i).property
  have hstep' (i : ℕ) (hi : t i < b) :=
    hnext (seq i) hi
  have hex : ∃ i, t i = b := by
    by_contra! h
    have hlt (i : ℕ) : t i < b := lt_of_le_of_ne (ht i).2 (h i)
    have hdiff (i : ℕ) : μ * d ≤ f (t (i + 1)) - f (t i) := by
      have h := hlower (ht i).1 (htmono (Nat.le_succ i)) (ht (i + 1)).2
      rw [(hstep' i (hlt i)).2 (hlt (i + 1))] at h
      exact (mul_le_mul_of_nonneg_left (hstep _ ⟨(ht i).1, hlt i⟩) hμ.le).trans h
    have hlarge (i : ℕ) : (i : ℝ) * (μ * d) ≤ f (t i) - f a := by
      induction i with
      | zero => simp [t, seq]
      | succ i ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        linarith only [ih, hdiff i]
    obtain ⟨i, hi⟩ := exists_nat_gt ((f b - f a) / (μ * d))
    have hi' := (div_lt_iff₀ (mul_pos hμ hd)).mp hi
    have hub := hlower (ht i).1 (ht i).2 le_rfl
    have hnonneg : 0 ≤ μ * dist (γ (t i)) (γ b) := by positivity
    linarith only [hlarge i, hi', hub, hnonneg]
  refine ⟨Nat.find hex, t, htmono, ht, rfl, Nat.find_spec hex, ?_⟩
  intro i hi
  have hlt (q : ℕ) (hq : q < Nat.find hex) : t q < b :=
    lt_of_le_of_ne (ht q).2 (Nat.find_min hex hq)
  exact ⟨hlt i hi, (hstep' i (hlt i hi)).1, fun h => (hstep' i (hlt i hi)).2 (hlt _ h)⟩

private theorem annular_step_count {N n : ℕ} {u : ℕ → ℝ} (hu : Monotone u)
    {J : Finset ℕ} (hJ : J ⊆ Finset.range n) {w : ℝ} (hw : 0 < w)
    (hstep : ∀ i ∈ J, i + 1 < n → w ≤ u (i + 1) - u i)
    (hspan : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → u b - u a ≤ (N : ℝ) * w) :
    J.card ≤ N + 1 := by
  classical
  rcases J.eq_empty_or_nonempty with h | h
  · simp [h]
  let a := J.min' h
  let b := J.max' h
  have ha : a ∈ J := J.min'_mem h
  have hb : b ∈ J := J.max'_mem h
  have hab : a ≤ b := J.min'_le b hb
  have hsub : J.erase b ⊆ Finset.Ico a b := by
    intro i hi
    rw [Finset.mem_Ico]
    exact ⟨J.min'_le i (Finset.mem_of_mem_erase hi), J.lt_max'_of_mem_erase_max' h hi⟩
  have hsum : ((J.erase b).card : ℝ) * w ≤ u b - u a := by
    calc
      _ = ∑ _i ∈ J.erase b, w := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ J.erase b, (u (i + 1) - u i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hlt := (Finset.mem_Ico.mp (hsub hi)).2
        have hbn := Finset.mem_range.mp (hJ hb)
        exact hstep i (Finset.mem_of_mem_erase hi) (by omega)
      _ ≤ ∑ i ∈ Finset.Ico a b, (u (i + 1) - u i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => sub_nonneg.mpr (hu (Nat.le_succ i)))
      _ = _ := Finset.sum_Ico_sub (fun i => u i) hab
  have hcard := (le_of_mul_le_mul_right (hsum.trans (hspan a ha b hb hab)) hw)
  have hcard' : (J.erase b).card ≤ N := by exact_mod_cast hcard
  rw [Finset.card_erase_of_mem hb] at hcard'
  omega

private theorem annular_exterior_le (hγ : Continuous γ)
    (htri : ∀ x y w, D x w ≤ D x y + D y w) (hdiag : ∀ x, D x x = 0)
    (hμ : 0 < μ) (hc : 0 < c)
    (hlower : ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ 1 →
      μ * dist (γ a) (γ b) ≤ f b - f a)
    (N J L : ℕ) (e : ℕ → ℝ) (he : ∀ j ∈ Finset.Icc J L, 0 ≤ e j)
    (hbudget : ∀ (j : ℕ) {a b}, 0 ≤ a → a ≤ b → b ≤ 1 →
      γ a ∈ closedBall z (2 * 2 ^ j) → γ b ∈ closedBall z (2 * 2 ^ j) →
      f b - f a ≤ (N : ℝ) * (μ * (c * 2 ^ j)))
    (hlocal : ∀ j ∈ Finset.Icc J L, ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ 1 →
      γ a ∈ closedBall z (2 * 2 ^ j) → (2 : ℝ) ^ j ≤ dist (γ a) z →
      dist (γ a) (γ b) ≤ c * 2 ^ j → D (γ a) (γ b) ≤ f b - f a + e j)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hout : ∀ t ∈ Ico a b, (2 : ℝ) ^ J ≤ dist (γ t) z)
    (hball : MapsTo γ (Icc a b) (ball z (2 ^ (L + 1)))) :
    D (γ a) (γ b) ≤ f b - f a + ((N + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc J L, e j := by
  classical
  have hband (t : ℝ) (ht : t ∈ Ico a b) : ∃ j ∈ Finset.Icc J L,
      γ t ∈ closedBall z (2 * 2 ^ j) ∧ (2 : ℝ) ^ j ≤ dist (γ t) z := by
    have hrad := hout t ht
    have htop := mem_ball.mp (hball ⟨ht.1, ht.2.le⟩)
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (hone.trans hrad) (by norm_num : (1 : ℝ) < 2)
    have hJj : J ≤ j := by
      by_contra! h
      exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h).trans hrad)) hj'
    have hjL : j ≤ L := by
      by_contra! h
      exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h).trans hj)) htop
    refine ⟨j, Finset.mem_Icc.mpr ⟨hJj, hjL⟩, ?_, hj⟩
    exact mem_closedBall.mpr (by simpa only [pow_succ'] using hj'.le)
  have hall (t : ℝ) : ∃ j : ℕ, t ∈ Ico a b → j ∈ Finset.Icc J L ∧
      γ t ∈ closedBall z (2 * 2 ^ j) ∧ (2 : ℝ) ^ j ≤ dist (γ t) z := by
    by_cases ht : t ∈ Ico a b
    · obtain ⟨j, hj, h⟩ := hband t ht
      exact ⟨j, fun _ => ⟨hj, h⟩⟩
    · exact ⟨J, fun h => (ht h).elim⟩
  choose j hj using hall
  have hstep (t : ℝ) (ht : t ∈ Ico a b) : c ≤ c * (2 : ℝ) ^ j t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hc.le
  obtain ⟨n, t, htmono, ht, hta, htb, hsteps⟩ :=
    exists_annular_steps hγ hμ hab hc hstep (fun hs hst ht => hlower (ha.trans hs) hst (ht.trans
    hb))
  let band (i : ℕ) := j (t i)
  have hti {i : ℕ} (hi : i < n) : t i ∈ Ico a b :=
    ⟨hta ▸ htmono (Nat.zero_le i), (hsteps i hi).1⟩
  have hband' {i : ℕ} (hi : i < n) := hj (t i) (hti hi)
  have hsum (q : ℕ) (hq : q ≤ n) :
      D (γ a) (γ (t q)) ≤ f (t q) - f a + ∑ i ∈ Finset.range q, e (band i) := by
    induction q with
    | zero => simp only [hta, hdiag, sub_self, Finset.range_zero, Finset.sum_empty, add_zero,
    le_refl]
    | succ q ih =>
      have hq' : q < n := hq
      have hcost := hlocal (band q) (hband' hq').1 (ha.trans (hti hq').1)
        (htmono (Nat.le_succ q)) ((htmono hq).trans (htb ▸ hb))
        (hband' hq').2.1 (hband' hq').2.2 (hsteps q hq').2.1
      have h := htri (γ a) (γ (t q)) (γ (t (q + 1)))
      rw [Finset.sum_range_succ]
      linarith only [h, hcost, ih (Nat.le_of_lt hq')]
  have hcount (r : ℕ) : ((Finset.range n).filter (fun i => band i = r)).card ≤ N + 1 := by
    refine annular_step_count (u := f ∘ t) (w := μ * (c * (2 : ℝ) ^ r))
      ?_ (Finset.filter_subset _ _) (by positivity) ?_ ?_
    · apply monotone_nat_of_le_succ
      intro i
      by_cases hi : i < n
      · have h := hlower (ha.trans (hti hi).1) (htmono (Nat.le_succ i))
          ((htmono (show i + 1 ≤ n from hi)).trans (htb ▸ hb))
        have hh : 0 ≤ μ * dist (γ (t i)) (γ (t (i + 1))) := by positivity
        exact sub_nonneg.mp (hh.trans h)
      · have hconst (k : ℕ) (hk : n ≤ k) : t k = b := by
          exact le_antisymm (ht k).2 (htb ▸ htmono hk)
        simp only [Function.comp_apply, hconst i (by omega), hconst (i + 1) (by omega), le_refl]
    · intro i hi hin
      obtain ⟨hi, hir⟩ := Finset.mem_filter.mp hi
      have hi' := Finset.mem_range.mp hi
      have h := hlower (ha.trans (hti hi').1) (htmono (Nat.le_succ i))
        ((htmono hin.le).trans (htb ▸ hb))
      rwa [(hsteps i hi').2.2 hin, show j (t i) = r from hir] at h
    · intro i hi k hk hik
      obtain ⟨hi, hir⟩ := Finset.mem_filter.mp hi
      obtain ⟨hk, hkr⟩ := Finset.mem_filter.mp hk
      have hi' := Finset.mem_range.mp hi
      have hk' := Finset.mem_range.mp hk
      exact hbudget r (ha.trans (hti hi').1) (htmono hik) ((hti hk').2.le.trans hb)
        (hir ▸ (hband' hi').2.1) (hkr ▸ (hband' hk').2.1)
  have hcost := hsum n le_rfl
  rw [htb] at hcost
  refine hcost.trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (g := band) (f := fun i => e (band i))
    (fun i hi => (hband' (Finset.mem_range.mp hi)).1), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  calc
    _ = ∑ _i ∈ (Finset.range n).filter (fun i => band i = r), e r := by
      exact Finset.sum_congr rfl fun i hi => congrArg e (Finset.mem_filter.mp hi).2
    _ = ((Finset.range n).filter (fun i => band i = r)).card * e r := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount r) (he r hr)

/-- Cut the two portions outside the central ball, treating the entire interval
between its first and last visits as one piece. -/
theorem annular_path_le (hγ : Continuous γ)
    (htri : ∀ x y w, D x w ≤ D x y + D y w) (hdiag : ∀ x, D x x = 0)
    (hμ : 0 < μ) (hc : 0 < c)
    (hlower : ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ 1 →
      μ * dist (γ a) (γ b) ≤ f b - f a)
    (N J L : ℕ) (e : ℕ → ℝ) (he : ∀ j ∈ Finset.Icc J L, 0 ≤ e j)
    (hbudget : ∀ (j : ℕ) {a b}, 0 ≤ a → a ≤ b → b ≤ 1 →
      γ a ∈ closedBall z (2 * 2 ^ j) → γ b ∈ closedBall z (2 * 2 ^ j) →
      f b - f a ≤ (N : ℝ) * (μ * (c * 2 ^ j)))
    (hlocal : ∀ j ∈ Finset.Icc J L, ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ 1 →
      γ a ∈ closedBall z (2 * 2 ^ j) → (2 : ℝ) ^ j ≤ dist (γ a) z →
      dist (γ a) (γ b) ≤ c * 2 ^ j → D (γ a) (γ b) ≤ f b - f a + e j)
    (K : ℝ) (hK : 0 ≤ K)
    (hbase : ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ 1 →
      γ a ∈ closedBall z (2 ^ J) → γ b ∈ closedBall z (2 ^ J) →
      D (γ a) (γ b) ≤ f b - f a + K)
    (hball : MapsTo γ (Icc 0 1) (ball z (2 ^ (L + 1)))) :
    D (γ 0) (γ 1) ≤ f 1 - f 0 + (K + 2 * ((N + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc J L, e j) := by
  let S := Icc (0 : ℝ) 1 ∩ γ ⁻¹' closedBall z (2 ^ J)
  let err := ((N + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc J L, e j
  have hexterior {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (hout : ∀ t ∈ Ico a b, (2 : ℝ) ^ J ≤ dist (γ t) z) :
      D (γ a) (γ b) ≤ f b - f a + err :=
    annular_exterior_le hγ htri hdiag hμ hc hlower N J L e he hbudget hlocal
      ha hab hb hout (fun _ hv => hball ⟨ha.trans hv.1, hv.2.trans hb⟩)
  rw [mul_assoc]
  change _ ≤ f 1 - f 0 + (K + 2 * err)
  by_cases hS : S.Nonempty
  · have hcompact : IsCompact S := isCompact_Icc.inter_right (isClosed_closedBall.preimage hγ)
    obtain ⟨s, hs, hsmin⟩ := hcompact.exists_isLeast hS
    obtain ⟨t, ht, htmax⟩ := hcompact.exists_isGreatest hS
    have hst : s ≤ t := hsmin ht
    have hleft := hexterior (a := 0) (b := s) le_rfl hs.1.1 hs.1.2 (fun v hv => by
      by_contra! h
      exact (not_le_of_gt hv.2) (hsmin ⟨⟨hv.1, hv.2.le.trans hs.1.2⟩, mem_closedBall.mpr h.le⟩))
    have hright := hexterior (a := t) (b := 1) ht.1.1 ht.1.2 le_rfl (fun v hv => by
      have hclosed : IsClosed {w : ℝ | (2 : ℝ) ^ J ≤ dist (γ w) z} :=
        isClosed_le continuous_const (hγ.dist continuous_const)
      change v ∈ {w : ℝ | (2 : ℝ) ^ J ≤ dist (γ w) z}
      refine closure_minimal (s := Ioc t 1) ?_ hclosed ?_
      · intro w (hw : w ∈ Ioc t 1)
        change (2 : ℝ) ^ J ≤ dist (γ w) z
        by_contra! h
        exact (not_le_of_gt hw.1)
          (htmax ⟨⟨ht.1.1.trans hw.1.le, hw.2⟩, mem_closedBall.mpr h.le⟩)
      · rw [closure_Ioc (ne_of_lt (hv.1.trans_lt hv.2))]
        exact ⟨hv.1, hv.2.le⟩)
    have hmiddle := hbase hs.1.1 hst ht.1.2 hs.2 ht.2
    have htri₁ := htri (γ 0) (γ s) (γ 1)
    have htri₂ := htri (γ s) (γ t) (γ 1)
    linarith only [hleft, hright, hmiddle, htri₁, htri₂]
  · have h := hexterior le_rfl zero_le_one le_rfl (fun v hv => by
      by_contra! h
      exact hS ⟨v, ⟨hv.1, hv.2.le⟩, mem_closedBall.mpr h.le⟩)
    have herr : 0 ≤ err := mul_nonneg (by positivity) (Finset.sum_nonneg he)
    linarith only [h, hK, herr]

end AnnularPaths

end FPPFluctuations.Usable
