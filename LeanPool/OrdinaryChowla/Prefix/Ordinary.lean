/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ascent.Books
public import LeanPool.OrdinaryChowla.Ascent.Interface
public import LeanPool.OrdinaryChowla.Prefix.Words
public import LeanPool.OrdinaryChowla.Rows.Prices
public import LeanPool.OrdinaryChowla.Sample.LastVariance
public import LeanPool.OrdinaryChowla.Sample.Selection
public import LeanPool.OrdinaryChowla.Sample.Suffix
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Recovery on ordinary cutoffs

At each target accuracy choose the initial scale, then the two simultaneous
dictionaries, then a single prime band. The resulting ordinary prediction
has an unweighted sliding dictionary of the required size.
-/

@[expose] public section
noncomputable section

/-! ## Assembling the row records for every prefix

The decoder, the alphabet and the estimate of its cost are all obtained
from a pair of actual block codes. No uniform error in the suffix label
is needed.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
    {J : Type} [Fintype J] [DecidableEq J] {j : J → Bin}
    {Q P K M : ℕ} {U V ε δ B₀ R D t τ : ℝ}
    {A : Finset ℕ} {cut : Cut} {Y : Obs}
    (G : Scale s Q P K) (hw : Sample.SeedWeights A U V ε Q)
    (a : ∀ b, Ascent.Code (G.H b)) (z : ∀ b, Ascent.Code (P * G.H b))

/-- Mean row cost for the prefix family under the prior on labels. -/
def rowCost (cut : Cut) (j : J → Bin) (δ : ℝ) (Y : Obs) : ℝ :=
  ∑ b, prior s b * Row.price cut (G.T b) P j ((G.family (ofWeights hw)).W b)
    (a b) (z b) δ Y

theorem messages [NeZero M]
    (g : Bins.SeparatedBand K P j) (hK : 200 ≤ K) (hlog : log P ≤ K)
    (l : ∀ b, Rows.Setting M P (G.H b) (3 * K).factorial j
      ((G.family (ofWeights hw)).W b) B₀ R δ)
    (hr : Rows.Rate B₀ R δ D t)
    (ha : ∀ b, log (((a b).book.card * (a b).book.card : ℕ) : ℝ) + 18 ≤ t * G.H b * δ)
    (hz : ∀ b, (K : ℝ) ^ 6 * log (z b).book.card ≤ P)
    (hfit : ∀ b, Fit cut (3 * P * (G.T b * 128)) Y τ)
    (hc : Rows.maxWeight P B₀ R * τ ≤ δ) :
    G.Messages hw cut B₀ (G.rowCost hw a z cut j δ Y) Y := by
  let hn : ∀ b, Nonempty (Row.Letter (a b)) := fun b => ⟨Row.pick (a b) 0 0⟩
  let σ (b) := Rows.Alphabet (Row.Letter (z b)) (3 * K).factorial j
  let r : Combine.Records (G.family (ofWeights hw)) B₀ σ := {
    pick := fun b => (l b).record (Row.pick (z b))
    row := fun b => (l b).decode (Row.unpack (a b)) (Row.unpack (z b))
    decodes := fun b => (l b).decodes _ _ (Row.one (a b)) }
  refine ⟨σ, inferInstance, r, fun b => Row.size (z b) hK g hlog (hz b) (l b).separate, ?_⟩
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (StageBins.prior_nonneg s b)
  exact Row.bound (l b) (a b) (z b) (G.time_pos b) (hfit b) hr (ha b) le_rfl hc

theorem messages_eventually [NeZero M]
    (g : Bins.SeparatedBand K P j) (hK : 200 ≤ K) (hlog : log P ≤ K)
    (l : ∀ b, Rows.Setting M P (G.H b) (3 * K).factorial j
      ((G.family (ofWeights hw)).W b) B₀ R δ)
    (hr : Rows.Rate B₀ R δ D t)
    (ha : ∀ b, log (((a b).book.card * (a b).book.card : ℕ) : ℝ) + 18 ≤ t * G.H b * δ)
    (hz : ∀ b, (K : ℝ) ^ 6 * log (z b).book.card ≤ P) :
    ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      G.Messages hw cut B₀ (G.rowCost hw a z cut j δ Y) Y := by
  let w := Rows.maxWeight P B₀ R
  obtain ⟨b⟩ := (inferInstance : Nonempty (Label s))
  have hw₀ : 0 ≤ w := (l b).cap_nonneg
  have hw₁ : 0 < w + 1 := by linarith
  have ht := div_pos hr.small hw₁
  have hlim : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      ∀ b, Fit cut (3 * P * (G.T b * 128)) Y (δ / (w + 1)) :=
    Filter.eventually_all.mpr fun _ => Ascent.eventually_fit cut _ ht
  have hprec : w * (δ / (w + 1)) ≤ δ :=
    (mul_le_mul_of_nonneg_right (show w ≤ w + 1 by linarith) ht.le).trans_eq
      (mul_div_cancel₀ _ hw₁.ne')
  exact hlim.mono fun _ hf => G.messages hw a z g hK hlog l hr ha hz hf hprec

end Scale

end Chowla.Prefix

end

/-! ## The fitted messages obtained from the two ascent dictionaries

All count and decoder bounds are discharged using the deterministic
schedule. The only remaining estimate is the mean of the two risks
with the appropriate weights.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scheduled

variable {Q N : ℕ} {δ ξ ε : ℝ} {cut : Cut}
    {s : Bins.Supply Q} (a : Ready N Q ε) (x : Ascent.Books s cut δ)

/-- Slots of the suffix. -/
abbrev later (s : Bins.Supply Q) := s.segment (h Q) (m Q - h Q)

/-- The candidate cost at one suffix label after averaging all prefixes. -/
def postCost (ξ : ℝ) (Y : Obs) (j : Ascent.Post s) : ℝ :=
  ∑ b, prior (slots s) b * Row.price cut (Ascent.T s b) (Ascent.P s j) (chosen (later s) j)
    (Ascent.old s x.A x.U x.V b) (x.lower b) (x.upper j b) ξ Y

theorem cutoff_band (hQ : Large Q) (s : Bins.Supply Q) (j : Ascent.Post s) :
    cutoff Q ^ 6 ≤ Ascent.P s j :=
  (Nat.pow_le_pow_right (show 0 < cutoff Q from
    (show 0 < 200 by decide).trans_le (cutoff_large hQ.ranges)) (show 6 ≤ 9 by decide)).trans
    (hQ.suffix_band s j).large

theorem suffix_large (hQ : Large Q) (s : Bins.Supply Q) (j : Ascent.Post s) :
    ∀ p ∈ Fixed.S (chosen (later s) j), 3 * cutoff Q < p := by
  intro p hp
  have hk := cutoff_large hQ.ranges
  refine lt_trans ?_ ((hQ.suffix_band s j).lower p hp)
  have h : 3 * cutoff Q < cutoff Q ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact h.trans_le (Nat.pow_le_pow_right (by omega) (by decide))

/-- The fit limit is taken after both code families have been produced. -/
theorem Ready.messages (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hK : 1 / (cutoff Q : ℝ) ≤ ξ)
    (hs : 480 * rho Q (h Q) * radius Q ≤ ξ ^ 3) (j : Ascent.Post s) :
    ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      (scale a.large s (cutoff_band a.large s j)).Messages x.seed cut
        (B Q (x.V / Divisors.mass x.A) (h Q)) (postCost x ξ Y j) Y := by
  let P := Ascent.P s j
  let G := scale a.large s (cutoff_band a.large s j)
  let M := (2 * P).factorial
  have : NeZero M := ⟨(Nat.factorial_pos _).ne'⟩
  have hX := a.large.suffix_max s j
  have hg := a.large.suffix_band s j
  have hc := a.comparison _ _ x.seed.capLo x.seed.capHi (cutoff_band a.large s j) hX
  have l := fun b => a.setting s (cutoff_band a.large s j) hX x.seed b
    (M := M) (dvd_refl _) (chosen (later s) j) ((a.large.suffix_separate s).fixed j)
    hg.d_lower (a.large.suffix_d s j) (suffix_large a.large s j) hg.upper
    (a.large.suffix_cap s j) (a.large.radius_log (Nat.cast_pos.mpr hc.band_pos) hX) hK
  exact G.messages_eventually x.seed x.lower (x.upper j) hg hc.length hc.log l
    (a.large.rate x.seed.capLo hξ hξ')
    (fun b => a.large.pair_cost x.seed.capLo x.seed.capHi hs (x.length b)
      (x.lower b).card_pos (x.lower_cost b))
    (fun b => a.large.upper_cost x.seed.capLo (G.length b) (Nat.floor_le (X_pos ..).le)
      (x.upper j b).card_pos (x.upper_cost j b))

include a in
theorem Ready.select_books (hε : 0 < ε) (hδ : δ ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hK : 1 / (cutoff Q : ℝ) ≤ ξ)
    (hs : 480 * rho Q (h Q) * radius Q ≤ ξ ^ 3)
    (he : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      ∑ j, prior (later s) j * postCost x ξ Y j ≤ ε ^ 2 / 8192) :
    Combine.Candidate cut ε N (ε ^ 2 / 8192) := by
  refine a.select hε s x.seed hδ (prior (later s)) (StageBins.prior_nonneg _)
    (StageBins.prior_sum _) (Ascent.P s) (cutoff_band a.large s) (a.large.suffix_max s) ?_
  have hall := Filter.eventually_all.mpr (a.messages x hξ hξ' hK hs)
  exact (hall.and he).mono fun Y h => ⟨postCost x ξ Y, h.1, h.2⟩

end Scheduled

end Chowla.Prefix

end

/-! ## Pooling on one period for every suffix

The period below is used for integration only. In particular, no residue
from the other suffixes occurs in the stored word at a selected suffix.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scheduled

variable {Q N : ℕ} {δ ξ ε : ℝ} {cut : Cut}
    {s : Bins.Supply Q} (a : Ready N Q ε) (x : Ascent.Books s cut δ)

theorem suffix_coprime (hQ : Large Q) (s : Bins.Supply Q) :
    (3 * cutoff Q).factorial.Coprime (StageBins.q (later s)) := by
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun l _ =>
    Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨j⟩ := (inferInstance : Nonempty (Ascent.Post s))
  let j' : Ascent.Post s := Function.update j i l
  have hmem : p ∈ (chosen (later s) j' i).S := by
    have he : j' i = l := Function.update_self _ _ _
    rw [chosen, he]
    exact hp
  have hn := suffix_large hQ s j' p (mem_biUnion.mpr ⟨i, mem_univ i, hmem⟩)
  exact ((((later s i).bin l).hp p hp).coprime_factorial_of_lt hn).symm

/-- There is a common multiple of the old modulus, all suffix moduli and
all the prime bands. Sharing this multiple does not require the bands
for different suffixes to be disjoint. -/
theorem common_period (s : Bins.Supply Q) :
    ∃ M : ℕ, 0 < M ∧ (3 * cutoff Q).factorial ∣ M ∧ StageBins.q (later s) ∣ M ∧
    ∀ j, ∀ p ∈ primes (Ascent.P s j), p ∣ M := by
  let D := (3 * cutoff Q).factorial * StageBins.q (later s)
  let F := fun j => (2 * Ascent.P s j).factorial
  have hd : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (StageBins.q_pos _)
  refine ⟨D * ∏ j, F j, Nat.mul_pos hd (prod_pos (fun j _ => Nat.factorial_pos _)),
    (dvd_mul_right _ _).trans (dvd_mul_right D _),
    (dvd_mul_left _ _).trans (dvd_mul_right D _), ?_⟩
  intro j p hp
  have hf : p ∣ F j :=
    Nat.dvd_factorial (mem_primes.mp hp).2.pos (mem_primes.mp hp).1.2.le
  exact (hf.trans (dvd_prod_of_mem F (mem_univ _))).trans (dvd_mul_left _ D)

include a x in
theorem Ready.band_ne (j : Ascent.Post s) : (primes (Ascent.P s j)).Nonempty := by
  have hc := a.comparison _ _ x.seed.capLo x.seed.capHi (cutoff_band a.large s j)
    (a.large.suffix_max s j)
  have hk : 0 < cutoff Q := (show 0 < 200 by decide).trans_le hc.length
  exact card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hc.band_card))

include a in
theorem Ready.pool_prefix (hξ : 0 < ξ) (hu : 1 / u Q ≤ ξ ^ 2)
    {Y : Obs} (hy : UnitBound Y) (b : Ascent.Pre s) :
    (∑ j, prior (later s) j * Ascent.err cut (128 * Ascent.T s b) Y
      (Rows.lowerW (chosen (later s) j) (Ascent.old s x.A x.U x.V b) (Ascent.P s j))
      (x.lower b)) ≤
    4 * Ascent.err cut (128 * Ascent.T s b) Y (Ascent.old s x.A x.U x.V b) (x.lower b) +
      12 * ξ := by
  obtain ⟨M, hM, hm, hq, hd⟩ := common_period s
  have : NeZero M := ⟨hM.ne'⟩
  have hc (j) (p) (hp : p ∈ primes (Ascent.P s j)) : (3 * cutoff Q).factorial.Coprime p :=
    ((mem_primes.mp hp).2.coprime_factorial_of_lt
      ((top a.large.ranges (cutoff_band a.large s j)).trans_le (mem_primes.mp hp).1.1)).symm
  have htop := a.large.suffix_variance s hd (a.band_ne x)
  obtain ⟨j⟩ := (inferInstance : Nonempty (Ascent.Post s))
  let G := scale a.large s (cutoff_band a.large s j)
  have ht : 0 < 128 * Ascent.T s b := Nat.mul_pos (by decide) (G.time_pos b)
  have hh : 0 < Ascent.H s b := (G.time_pos b).trans_le (G.time_le b)
  have h := Rows.pooled_lower cut (Ascent.P s) (a.large.suffix_separate s) hm hq
    (suffix_coprime a.large s) (G.W_period (ofWeights x.seed) b)
    ((G.family (ofWeights x.seed)).W_nonneg b) (G.W_mean_le (ofWeights x.seed) hm b)
    hd hc (a.large.suffix_error s) htop hy ht hh (x.lower b)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_iff).mpr ⟨hξ.le, hu⟩) (by norm_num)))

include a x in
theorem Ready.books_candidate {τ : ℝ} (hε : 0 < ε) (hδ : δ ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hK : 1 / (cutoff Q : ℝ) ≤ ξ)
    (hu : 1 / u Q ≤ ξ ^ 2) (hs : 480 * rho Q (h Q) * radius Q ≤ ξ ^ 3) (hτ : 0 < τ)
    (he : 250000 * (128 * (4 * ((e Q δ (h Q)) ^ 2 + τ) + 12 * ξ) +
      128 * ((e Q δ (m Q)) ^ 2 + τ) + ξ) ≤ ε ^ 2 / 8192) :
    Combine.Candidate cut ε N (ε ^ 2 / 8192) := by
  apply a.select_books x hε hδ hξ hξ' hK hs
  filter_upwards [Ascent.eventually_unit cut, x.lower_err τ hτ, x.upper_err τ hτ]
    with Y hy hl hr
  exact (Rows.pooled_prices x Y ξ (a.pool_prefix x hξ hu hy) hl hr).trans he

end Scheduled

end Chowla.Prefix

end

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

theorem common_band (cut : Cut) : Combine.Supply cut := by
  intro ε hε N
  obtain ⟨Q, ξ, δ, τ, a, hξ, hξ', hK, hu, hs, _, hδ, hseed, hτ, he⟩ :=
    Sample.Schedule.select cut N hε
  obtain ⟨s⟩ := Bins.Supply.exists a.large.ranges
  obtain ⟨x⟩ := Ascent.books s cut a.large hseed
  exact a.books_candidate x hε hδ hξ hξ' hK hu hs hτ he

theorem ordinary_recovery (u : Cut) : Law.Recovery u :=
  Combine.recovery (common_band u)

end Chowla.Prefix
