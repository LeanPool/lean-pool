/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# T2  Weighted shift lemma

`weighted_shift` : assume (H_K); let `u : Fin K → ℕ` have positive coordinates, `d ≥ 2`,
`E = {i : d ∤ u_i}`, `cost_d(u_i) = g_i * ⌈2d / ((K+1) g_i)⌉` with `g_i = gcd(u_i, d)`.
If `E ≠ ∅` and `Σ_{i ∈ E} cost_d(u_i) < d` then `u` has the LR property.

Differences from the brief (both make the statement *stronger*, neither changes its meaning):
* it is proved for every `K`, not only `K ≥ 2` (for `K ≤ 1` the hypotheses cannot hold, and the
  counting argument used here never needs the arc to be shorter than the circle: bad shifts are
  mapped to integers in an open real interval of length `2M/(K+1)`, with fibres of size `≤ g`);
* the ceiling is written with natural-number division, `ceilDiv a b = (a + b - 1) / b`, so that the
  cost is computable; `le_mul_ceilDiv` and `mul_ceilDiv_lt` pin it down as `⌈a / b⌉`.

Proof: `t₀` from (H_K) for the coordinates divisible by `d` (at most `K - 1` distinct values, so
`‖t₀ u_i‖ ≥ 1/K > 1/(K+1)`); among the shifts `t₀ + j/d`, `j < d`, at most `cost_d(u_i)` are bad for
`i ∈ E` (`card_le_cost_of_bad`), so one shift is good for all `i ∈ E`; it is good outside `E`
because
`j u_i / d` is then an integer.
-/

@[expose] public section

namespace LonelyRunner

/-- `⌈a / b⌉` for natural numbers (`b > 0`). -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_mul_ceilDiv (a b : ℕ) (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

theorem mul_ceilDiv_lt (a b : ℕ) (hb : 0 < b) : b * ceilDiv a b < a + b := by
  unfold ceilDiv
  have h1 := Nat.mul_div_le (a + b - 1) b
  omega

/-- `cost_d(a) = g * ⌈2d / ((K+1) g)⌉` with `g = gcd(a, d)`. -/
def cost (K d a : ℕ) : ℕ := Nat.gcd a d * ceilDiv (2 * d) ((K + 1) * Nat.gcd a d)

/-- A finite set of integers inside an open real interval of length `L ≤ c` has at most `c`
elements. -/
theorem card_int_in_open_interval (S : Finset ℤ) (x L : ℝ) (c : ℕ) (hL : L ≤ (c : ℝ))
    (h : ∀ m ∈ S, x < (m : ℝ) ∧ (m : ℝ) < x + L) : S.card ≤ c := by
  have hsub : S ⊆ Finset.Ioc ⌊x⌋ (⌊x⌋ + (c : ℤ)) := by
    intro m hm
    obtain ⟨h1, h2⟩ := h m hm
    rw [Finset.mem_Ioc]
    constructor
    · exact Int.floor_lt.mpr h1
    · have h3 : (m : ℝ) < (⌊x⌋ : ℝ) + 1 + (c : ℝ) := by
        have h4 := Int.lt_floor_add_one x
        linarith
      have h5 : m < ⌊x⌋ + 1 + (c : ℤ) := by exact_mod_cast h3
      omega
  calc S.card ≤ (Finset.Ioc ⌊x⌋ (⌊x⌋ + (c : ℤ))).card := Finset.card_le_card hsub
    _ = c := by simp

/-- The integer attached to the shift `j`: `j·a' - round(α + j a / d)·M`. -/
noncomputable def shiftInt (α : ℝ) (d a a' M : ℕ) (j : ℕ) : ℤ :=
  (j : ℤ) * (a' : ℤ) - round (α + (j : ℝ) * (a : ℝ) / (d : ℝ)) * (M : ℤ)

/-- **Counting step.**  If every `j ∈ B` is a bad shift for the coordinate `a`
(`j < d` and `‖α + j a / d‖ < 1/(K+1)`), then `|B| ≤ cost_d(a)`. -/
theorem card_le_cost_of_bad (K d a : ℕ) (hd : 0 < d) (α : ℝ) (B : Finset ℕ)
    (hB : ∀ j ∈ B, j < d ∧ dist1 (α + (j : ℝ) * (a : ℝ) / (d : ℝ)) < 1 / ((K : ℝ) + 1)) :
    B.card ≤ cost K d a := by
  unfold cost
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd a d := ⟨_, rfl⟩
  rw [← hg]
  obtain ⟨M, hM⟩ : ∃ M, M = d / g := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = a / g := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ceilDiv (2 * d) ((K + 1) * g) := ⟨_, rfl⟩
  rw [← hc]
  have hgpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_right a hd
  have hgd : g * M = d := by
    rw [hM, hg]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right a d)
  have hga : g * a' = a := by
    rw [ha', hg]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left a d)
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, Nat.mul_zero] at hgd; omega
    · exact h
  have hcop : Nat.Coprime a' M := by
    rw [ha', hM, hg]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hd)
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hMne : (M : ℝ) ≠ 0 := hMr.ne'
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  -- `2M/(K+1) ≤ c`
  have hceil := le_mul_ceilDiv (2 * d) ((K + 1) * g) (Nat.mul_pos (Nat.succ_pos K) hgpos)
  rw [← hc] at hceil
  have h2M : 2 * M ≤ (K + 1) * c := by
    have h' : g * (2 * M) ≤ g * ((K + 1) * c) := by
      calc g * (2 * M) = 2 * (g * M) := by ring
        _ = 2 * d := by rw [hgd]
        _ ≤ (K + 1) * g * c := hceil
        _ = g * ((K + 1) * c) := by ring
    exact Nat.le_of_mul_le_mul_left h' hgpos
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h2M' : 2 * (M : ℝ) ≤ ((K : ℝ) + 1) * (c : ℝ) := by exact_mod_cast h2M
  have hc_le : 2 * (1 / ((K : ℝ) + 1)) * (M : ℝ) ≤ (c : ℝ) := by
    have e : 2 * (1 / ((K : ℝ) + 1)) * (M : ℝ) = 2 * (M : ℝ) / ((K : ℝ) + 1) := by ring
    rw [e, div_le_iff₀ hK1]
    linarith
  -- (F1) the integers attached to bad shifts lie in an open interval of length `2M/(K+1)`
  have hF1 : ∀ j ∈ B,
      -(M : ℝ) * α - 1 / ((K : ℝ) + 1) * (M : ℝ) < (shiftInt α d a a' M j : ℝ) ∧
      (shiftInt α d a a' M j : ℝ) <
        -(M : ℝ) * α - 1 / ((K : ℝ) + 1) * (M : ℝ) + 2 * (1 / ((K : ℝ) + 1)) * (M : ℝ) := by
    intro j hj
    have hlt := (hB j hj).2
    unfold dist1 at hlt
    rw [abs_lt] at hlt
    have hfrac : (j : ℝ) * (a : ℝ) / (d : ℝ) = (j : ℝ) * (a' : ℝ) / (M : ℝ) := by
      rw [← hga, ← hgd]
      push_cast
      rw [div_eq_div_iff (mul_ne_zero hgr hMne) hMne]
      ring
    have e0 : (j : ℝ) * (a' : ℝ) = (j : ℝ) * (a' : ℝ) / (M : ℝ) * (M : ℝ) :=
      (div_eq_iff hMne).mp rfl
    have key : (M : ℝ) * (α + (j : ℝ) * (a : ℝ) / (d : ℝ)
          - (round (α + (j : ℝ) * (a : ℝ) / (d : ℝ)) : ℝ))
        = (M : ℝ) * α + (shiftInt α d a a' M j : ℝ) := by
      unfold shiftInt
      push_cast
      rw [hfrac]
      linear_combination (-1 : ℝ) * e0
    have h1 := mul_lt_mul_of_pos_left hlt.1 hMr
    have h2 := mul_lt_mul_of_pos_left hlt.2 hMr
    rw [key] at h1 h2
    constructor <;> linarith
  -- (F2) equal integers force congruent shifts modulo `M`
  have hF2 : ∀ j j' : ℕ, shiftInt α d a a' M j = shiftInt α d a a' M j' → j % M = j' % M := by
    intro j j' h
    unfold shiftInt at h
    have hdvd : (M : ℤ) ∣ ((j' : ℤ) - (j : ℤ)) * (a' : ℤ) :=
      Dvd.intro (round (α + (j' : ℝ) * (a : ℝ) / (d : ℝ))
          - round (α + (j : ℝ) * (a : ℝ) / (d : ℝ))) (by linear_combination h)
    have hcopZ : IsCoprime (M : ℤ) (a' : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop).symm
    have hdvd' : (M : ℤ) ∣ (j' : ℤ) - (j : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd
    exact Nat.modEq_iff_dvd.mpr hdvd'
  -- the image of `B` under `shiftInt` has at most `c` elements
  have hI : (B.image (shiftInt α d a a' M)).card ≤ c := by
    apply card_int_in_open_interval _ (-(M : ℝ) * α - 1 / ((K : ℝ) + 1) * (M : ℝ))
      (2 * (1 / ((K : ℝ) + 1)) * (M : ℝ)) c hc_le
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact hF1 j hj
  -- `j ↦ (shiftInt j, j / M)` is injective on `B`, with values in `image × range g`
  have hinj : Set.InjOn (fun j : ℕ => (shiftInt α d a a' M j, j / M)) (B : Set ℕ) := by
    intro j _ j' _ h
    have h1 : shiftInt α d a a' M j = shiftInt α d a a' M j' := congrArg Prod.fst h
    have h2 : j / M = j' / M := congrArg Prod.snd h
    have h3 := hF2 j j' h1
    have e1 := Nat.div_add_mod j M
    have e2 := Nat.div_add_mod j' M
    rw [h2, h3] at e1
    exact e1.symm.trans e2
  have hsub : B.image (fun j : ℕ => (shiftInt α d a a' M j, j / M))
      ⊆ (B.image (shiftInt α d a a' M)) ×ˢ Finset.range g := by
    rw [Finset.image_subset_iff]
    intro j hj
    have hlt : j / M < g := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm, hgd]
      exact (hB j hj).1
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem (shiftInt α d a a' M) hj, Finset.mem_range.mpr hlt⟩
  calc B.card = (B.image (fun j : ℕ => (shiftInt α d a a' M j, j / M))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((B.image (shiftInt α d a a' M)) ×ˢ Finset.range g).card := Finset.card_le_card hsub
    _ = (B.image (shiftInt α d a a' M)).card * g := by
        rw [Finset.card_product, Finset.card_range]
    _ ≤ c * g := Nat.mul_le_mul_right g hI
    _ = g * c := Nat.mul_comm c g

/-- The bad shifts for the coordinate `a` at offset `α`. -/
noncomputable def badShifts (K d : ℕ) (α : ℝ) (a : ℕ) : Finset ℕ :=
  (Finset.range d).filter
    (fun j : ℕ => dist1 (α + (j : ℝ) * (a : ℝ) / (d : ℝ)) < 1 / ((K : ℝ) + 1))

theorem mem_badShifts {K d : ℕ} {α : ℝ} {a j : ℕ} :
    j ∈ badShifts K d α a ↔
      j < d ∧ dist1 (α + (j : ℝ) * (a : ℝ) / (d : ℝ)) < 1 / ((K : ℝ) + 1) := by
  unfold badShifts
  rw [Finset.mem_filter, Finset.mem_range]

theorem card_badShifts_le (K d a : ℕ) (hd : 0 < d) (α : ℝ) :
    (badShifts K d α a).card ≤ cost K d a :=
  card_le_cost_of_bad K d a hd α _ (fun _ hj => mem_badShifts.mp hj)

/-- **Weighted shift lemma (T2).** -/
theorem weighted_shift {K : ℕ} (H : HypH K) (u : Fin K → ℕ) (hu : ∀ i, 0 < u i)
    (d : ℕ) (hd : 2 ≤ d) (hE : ∃ i, ¬ d ∣ u i)
    (hcost : ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ u i), cost K d (u i) < d) :
    HasLR u := by
  have hdpos : 0 < d := by omega
  -- Step 1: `t₀` from (H_K) for the coordinates divisible by `d`
  have hlt : (Finset.univ.filter (fun i : Fin K => d ∣ u i)).card < K := by
    obtain ⟨i0, hi0⟩ := hE
    have hss : Finset.univ.filter (fun i : Fin K => d ∣ u i) ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨i0, Finset.mem_univ i0, hi0⟩
    have h1 := Finset.card_lt_card hss
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, ∀ i, d ∣ u i → 1 / ((K : ℝ) + 1) ≤ dist1 (t0 * (u i : ℝ)) := by
    obtain ⟨s, hs⟩ : ∃ s : Finset ℕ,
        s = (Finset.univ.filter (fun i : Fin K => d ∣ u i)).image u := ⟨_, rfl⟩
    have hcard : s.card < K := by
      rw [hs]; exact lt_of_le_of_lt Finset.card_image_le hlt
    have hpos : ∀ a ∈ s, 0 < a := by
      intro a ha
      rw [hs] at ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact hu i
    obtain ⟨t0, ht0⟩ := H s.card hcard s rfl hpos
    refine ⟨t0, fun i hi => ?_⟩
    have hmem : u i ∈ s := by
      rw [hs]
      exact Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have h1 := ht0 (u i) hmem
    have h2 : 1 / ((K : ℝ) + 1) ≤ 1 / ((s.card : ℝ) + 1) := by
      apply one_div_le_one_div_of_le
      · positivity
      · have h3 : (s.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard.le
        linarith
    exact h2.trans h1
  -- Step 2: fewer than `d` shifts are bad for some `i ∈ E`
  have htot : ((Finset.univ.filter (fun i : Fin K => ¬ d ∣ u i)).biUnion
      (fun i => badShifts K d (t0 * (u i : ℝ)) (u i))).card < d := by
    calc ((Finset.univ.filter (fun i : Fin K => ¬ d ∣ u i)).biUnion
          (fun i => badShifts K d (t0 * (u i : ℝ)) (u i))).card
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ d ∣ u i),
            (badShifts K d (t0 * (u i : ℝ)) (u i)).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ d ∣ u i), cost K d (u i) :=
          Finset.sum_le_sum (fun i _ => card_badShifts_le K d (u i) hdpos (t0 * (u i : ℝ)))
      _ < d := hcost
  obtain ⟨j, hjd, hjgood⟩ : ∃ j, j < d ∧
      ∀ i, ¬ d ∣ u i → j ∉ badShifts K d (t0 * (u i : ℝ)) (u i) := by
    by_contra hcon
    push Not at hcon
    have hsub : Finset.range d ⊆ (Finset.univ.filter (fun i : Fin K => ¬ d ∣ u i)).biUnion
        (fun i => badShifts K d (t0 * (u i : ℝ)) (u i)) := by
      intro j hj
      obtain ⟨i, hi, hji⟩ := hcon j (Finset.mem_range.mp hj)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hji⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    omega
  -- Step 3: the shift `t₀ + j/d` works
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  refine ⟨t0 + (j : ℝ) / (d : ℝ), fun i => ?_⟩
  by_cases hi : d ∣ u i
  · obtain ⟨k, hk⟩ := hi
    have e0 : (j : ℝ) = (j : ℝ) / (d : ℝ) * (d : ℝ) := (div_eq_iff hdr).mp rfl
    have e : (t0 + (j : ℝ) / (d : ℝ)) * (u i : ℝ)
        = t0 * (u i : ℝ) + (((j * k : ℕ) : ℤ) : ℝ) := by
      rw [hk]
      push_cast
      linear_combination (-(k : ℝ)) * e0
    rw [e, dist1_add_int]
    exact ht0 i ⟨k, hk⟩
  · have hnb := hjgood i hi
    rw [mem_badShifts] at hnb
    have e : (t0 + (j : ℝ) / (d : ℝ)) * (u i : ℝ)
        = t0 * (u i : ℝ) + (j : ℝ) * (u i : ℝ) / (d : ℝ) := by ring
    rw [e]
    by_contra hlt'
    exact hnb ⟨hjd, not_le.mp hlt'⟩

/-- Instances used by the project. -/
theorem weighted_shift_16 (H : HypH 16) (u : Fin 16 → ℕ) (hu : ∀ i, 0 < u i)
    (d : ℕ) (hd : 2 ≤ d) (hE : ∃ i, ¬ d ∣ u i)
    (hcost : ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ u i), cost 16 d (u i) < d) :
    HasLR u := weighted_shift H u hu d hd hE hcost

theorem weighted_shift_17 (H : HypH 17) (u : Fin 17 → ℕ) (hu : ∀ i, 0 < u i)
    (d : ℕ) (hd : 2 ≤ d) (hE : ∃ i, ¬ d ∣ u i)
    (hcost : ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ u i), cost 17 d (u i) < d) :
    HasLR u := weighted_shift H u hu d hd hE hcost

end LonelyRunner
