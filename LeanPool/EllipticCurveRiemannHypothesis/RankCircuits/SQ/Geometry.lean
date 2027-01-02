/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: cardinality lemma. -/
module

public import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Field
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Setup
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSumMore

/-! # Band, span and remote primes of a setup -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Square

variable {z : Station} (k : Setup z)

open scoped Classical in
/-- The ceiling of `k.T.v / k.W.v`. -/
def m : ℕˢ := ★[x := k.T.v / k.W.v](⌈x⌉₊)

open scoped Classical in
@[trop_trigger hnatCast] theorem m_bounds :
    k.T.v / k.W.v ≤ (k.m : ℝˢ) ∧ (k.m : ℝˢ) ≤ k.T.v / k.W.v + 1 := by
  have h : 0 ≤ k.T.v/k.W.v := by trop
  unfold m
  standardize with h
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one h).le⟩

open scoped Classical in
/-- The product `k.m * k.W.v`. -/
def span : ℝˢ := k.m * k.W.v

open scoped Classical in
@[trop_trigger span] theorem span_bounds :
    k.T.v ≤ k.span ∧ k.span ≤ k.T.v + k.W.v := by
  unfold span
  have : 0 < k.W.v := by trop
  constructor
  · exact (div_le_iff₀ this).mp k.m_bounds.1
  · calc
      _ ≤ (k.T.v / k.W.v + 1) * k.W.v :=
        mul_le_mul_of_nonneg_right k.m_bounds.2 this.le
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ this.ne', one_mul]

open scoped Classical in
/-- The band from `k.R.v` to `k.R.v + k.R.v / k.J.v`. -/
def band : HB :=
  HB.mk k.R.v (k.R.v + k.R.v/k.J.v) (by trop) (by trop)

open scoped Classical in
@[trop_trigger HB.a] theorem band_a : k.band.a = k.R.v := HB.a_mk ..

open scoped Classical in
@[trop_trigger HB.b] theorem band_b : k.band.b = k.R.v+k.R.v/k.J.v := HB.b_mk ..

open scoped Classical in
private theorem hb_bounds (I : HB) :
    1-I.a/I.b ≤ I.ell ∧ I.ell ≤ I.b/I.a - 1 := by
  standardize
  have h := div_pos I.pos' I.pos
  simpa only [Band.ell, inv_div] using
    And.intro (Real.one_sub_inv_le_log_of_pos h) (Real.log_le_sub_one_of_pos h)

open scoped Classical in
@[trop_trigger HB.ell] theorem band_ell :
    1/(2*k.J.v) ≤ k.band.ell ∧ k.band.ell ≤ 1/k.J.v := by
  have h := hb_bounds k.band
  rw [band_a, band_b] at h
  have hJ : 1 ≤ k.J.v := by trop
  have hR : 0 < k.R.v := by trop
  have jp : 0 < k.J.v := by trop
  constructor
  · refine le_trans ?_ h.1
    rw [show 1-k.R.v/(k.R.v+k.R.v/k.J.v) = 1/(k.J.v+1) by field_simp; ring]
    gcongr; cash
  · refine le_trans h.2 (le_of_eq ?_)
    field_simp
    ring

open scoped Classical in
/-- Global slot, short relative width ≍1/J at remote frequency R. -/
def B : Slot := Slot.mk k.band (k.span/k.band.ell) (by trop) (by trop)

open scoped Classical in
theorem B_I : k.B.I = k.band := Slot.I_mk ..

open scoped Classical in
@[trop_trigger Slot.t] theorem B_t : k.B.t = k.span/k.band.ell := Slot.t_mk ..

open scoped Classical in
@[trop_trigger HB.a] theorem B_a : k.B.I.a = k.R.v := by rw [B_I, band_a]

open scoped Classical in
@[trop_trigger HB.b] theorem B_b : k.B.I.b = k.R.v + k.R.v/k.J.v := by rw [B_I, band_b]

open scoped Classical in
@[trop_trigger HB.ell] theorem B_ell : k.B.I.ell = k.band.ell := by rw [B_I]

open scoped Classical in
theorem B_mu : k.B.mu = k.span := by
  unfold Slot.mu Slot.ell
  rw [B_t, B_I, div_mul_cancel₀ _ k.band.ell_pos.ne']

open scoped Classical in
theorem good_B : k.B.Good k.R := by trop

open scoped Classical in
theorem live_B : z.Live k.B := by trop

open scoped Classical in
/-- The prime `p` satisfies `k.R.v ≤ p^2` and `p ≤ k.R.v^2`. -/
@[internal] def Remote (p : HPrime) : Prop :=
  k.R.v ≤ p.num^2 ∧ p.num ≤ k.R.v^2

variable {p : HPrime}

open scoped Classical in
@[trop_trigger Remote] theorem remote_bounds : k.Remote p → k.R.v ≤ p.num^2 ∧ p.num ≤ k.R.v^2 :=
  id

open scoped Classical in
/-- The finite set of primes `p` of the station with `r ≤ p^2` and `p ≤ r^2` for `r = k.R.v`. -/
def remote : HFinset hPrimes :=
  HFinset.filter ★[r := k.R.v]((fun p : Nat.Primes => r ≤ (p.val : ℝ)^2 ∧ p.val ≤ r^2)) z.primes

variable {k}

open scoped Classical in
theorem Remote.has (h : k.Remote p) : z.Has p := k.cover p h.1 h.2

open scoped Classical in
theorem mem_remote : p ∈ k.remote ↔ k.Remote p := by
  have : p ∈ k.remote ↔ z.Has p ∧ k.Remote p := by
    unfold remote
    standardize
    simp only [Finset.mem_filter]
  rw [this, and_iff_right_of_imp Remote.has]

open scoped Classical in
theorem Remote.not_small (h : k.Remote p) : ¬ p.num ≼ 1 := by trop

open scoped Classical in
theorem Remote.unram (h : k.Remote p) : ¬ z.k.Ram p :=
  fun hr => h.not_small (k.ram p hr)

open scoped Classical in
theorem Remote.log (h : k.Remote p) : p.log ≤ 2 * hlog k.R.v := by
  have hp := h.2
  standardize with hp
  have hpos : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hpos hp

variable (k)

open scoped Classical in
private theorem card_bound (s : Finset Nat.Primes) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ p ∈ s, (p.val : ℝ) ≤ x) :
    (s.card : ℝ) ≤ x + 1 := by
  have b : s.card ≤ (Finset.range (⌊x⌋₊+1)).card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (h p hp))))
      Subtype.val_injective.injOn
  rw [Finset.card_range] at b
  have b' : (s.card : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast b
  exact le_trans b' (by gcongr; exact Nat.floor_le hx)

open scoped Classical in
theorem prime_count_bound (s : HFinset hPrimes) {x : ℝˢ} (hx : 0 ≤ x)
    (h : ∀ p ∈ s, HPrime.num p ≤ x) :
    (HFinset.card s : ℝˢ) ≤ x + 1 := by
  standardize with hx h
  exact card_bound _ hx h

open scoped Classical in
theorem remote_card :
    (HFinset.card k.remote : ℝˢ) ≤ k.R.v^2 + 1 := by
  have h : ∀ p ∈ k.remote, HPrime.num p ≤ k.R.v^2 := fun _ hp => (mem_remote.mp hp).2
  exact prime_count_bound _ (sq_nonneg _) h

open scoped Classical in
instance : k.R.Light k.remote := by
  have n : 0 ≤ (HFinset.card k.remote : ℝˢ) := by standardize; positivity
  constructor
  rtrop [k.remote_card]

end OAI.NumberTheory.RankCircuits.SQ.Setup
