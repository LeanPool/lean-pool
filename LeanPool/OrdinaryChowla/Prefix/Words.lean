/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bins.Last
public import LeanPool.OrdinaryChowla.Combine.RecordSize
public import LeanPool.OrdinaryChowla.Prefix.Construction
public import LeanPool.OrdinaryChowla.Rows.Normalized
public import LeanPool.OrdinaryChowla.Rows.Setting
public import LeanPool.OrdinaryChowla.Sample.Fitting
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reusing the actual block dictionaries in the row decoder

The row alphabet is the upper word and one residue. Both words used
in fitting are drawn from the original dictionaries. The final upper
window is shortened by monotonicity of the unnormalized error.
-/

@[expose] public section
noncomputable section

/-! ## Arithmetic setting for the suffix rows

A single factorial can be used for all complete-period integrals. Only
the smaller prefix modulus is exposed to the row decoder.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)

namespace Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
    (G : Scale s Q P K) (Z : Seed Q)

theorem W_period (a : Label s) :
    Haar.Depends (3 * K).factorial ((G.family Z).W a) :=
  (Z.weight_period.of_dvd G.seed_dvd).mul
    ((Fixed.L_dep (chosen s a)).of_dvd (G.chosen_dvd a))

theorem W_mul {d : ℕ} (hd : (3 * K).factorial.Coprime d) (a : Label s) (n : ℕ) :
    (G.family Z).W a (d * n) = (G.family Z).W a n :=
  congrArg₂ (· * ·) (Z.weight_mul (hd.of_dvd_left G.seed_dvd).symm n)
    ((Fixed.L_flags (chosen s a)).mul (fun _ hr =>
      hd.of_dvd_left ((Fixed.prime_dvd_q _ hr).trans (G.chosen_dvd a))) n)

theorem W_mean_le {M : ℕ} [NeZero M] (hm : (3 * K).factorial ∣ M) (a : Label s) :
    Haar.mean M ((G.family Z).W a) ≤ 1 := by
  have hd := G.seed_dvd.trans hm
  have hq := (G.chosen_dvd a).trans hm
  have h := Haar.mean_mul M hd hq
    (G.seed_coprime.of_dvd_right (StageBins.chosen_q_dvd s a)) Z.weight_period
    (Fixed.L_dep (chosen s a))
  rw [((G.separate.fixed a).L_density hq).integral, mul_one] at h
  exact h.le.trans ((Haar.mean_mono M Z.weight_le).trans_eq (Z.uncut_mean hd))

end Scale

namespace Scheduled

variable {Q P N : ℕ} {A : Finset ℕ} {U V ε δ R₀ ξ : ℝ} {J : Type*} [Fintype J]

/-- The suffix only needs separation and size information. All arithmetic
hypotheses on the old weight follow from the actual construction. -/
theorem Ready.setting (a : Ready N Q ε) (s : Bins.Supply Q)
    (hp : cutoff Q ^ 6 ≤ P) (hX : (P : ℝ) ≤ X Q (n Q))
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s))
    {M : ℕ} [NeZero M] (hM : (2 * P).factorial ∣ M) (j : J → Bin)
    (hs : Fixed.Separate j) (hlo : ∀ c, P ≤ Fixed.d j c)
    (hhi : ∀ c, Fixed.d j c ≤ 3 * P)
    (hl : ∀ p ∈ Fixed.S j, 3 * cutoff Q < p) (hu : ∀ p ∈ Fixed.S j, p < P)
    (hcap : Fixed.cap j ≤ R₀) (hr : 1 + 16 * log P ≤ R₀)
    (hξ : 1 / (cutoff Q : ℝ) ≤ ξ) :
    Rows.Setting M P ((scale a.large s hp).H b) (3 * cutoff Q).factorial j
      (((scale a.large s hp).family (ofWeights hw)).W b)
      (B Q (V / Divisors.mass A) (h Q)) R₀ ξ := by
  let G := scale a.large s hp
  have hc := a.comparison _ _ hw.capLo hw.capHi hp hX
  have ht := G.top
  have hb := G.length b
  have hk := hc.length
  have hK : (200 : ℝ) ≤ cutoff Q := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ cutoff Q := by linarith only [hK]
  have hpk : (cutoff Q : ℝ) ≤ (primes P).card :=
    (le_self_pow₀ hk1 (show (4 : ℕ) ≠ 0 by decide)).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 4)).trans hc.band_card)
  have hpr : (0 : ℝ) < (primes P).card := (zero_lt_one.trans_le hk1).trans_le hpk
  have hbase : (3 * cutoff Q).factorial ∣ M :=
    (Nat.factorial_dvd_factorial (show 3 * cutoff Q ≤ 2 * P by omega)).trans hM
  have hcop (p) (h : p ∈ Fixed.S j) : (3 * cutoff Q).factorial.Coprime p :=
    ((Fixed.prime j h).coprime_factorial_of_lt (hl p h)).symm
  refine ⟨?_, ?_, hs, card_pos.mp (Nat.cast_pos.mp hpr),
    (one_div_le_one_div_of_le (zero_lt_one.trans_le hk1) hpk).trans hξ, ?_, hcap, hlo, hhi,
    ?_, hu, hbase, ?_, ?_, hcop, ?_, G.W_period _ b, (G.family _).W_nonneg b,
    scale_bound a.large s hp hw b, G.W_mean_le _ hbase b, ?_, fun p h => G.W_prime _ h b⟩
  · have hq := a.large.hQ
    rw [(scale_lengths a.large s hp b).2]
    exact (by nlinarith only [hq] : 8 ≤ Q ^ 2).trans
      (Nat.le_mul_of_pos_right _ (Block.step_pos _))
  · change G.H b < P
    omega
  · refine le_trans (add_le_add le_rfl ?_) hr
    rw [div_le_iff₀ hpr]
    linarith only [Sieve.prime_count hc.large_band]
  · intro p h
    exact hb.trans_lt ((show cutoff Q ≤ 3 * cutoff Q by omega).trans_lt (hl p h))
  · exact hs.q_dvd fun p h =>
      (Nat.dvd_factorial (Fixed.prime j h).pos (show p ≤ 2 * P from by
        have := hu p h; omega)).trans hM
  · exact fun p h =>
      (Nat.dvd_factorial (mem_primes.mp h).2.pos (mem_primes.mp h).1.2.le).trans hM
  · exact fun p h => ((mem_primes.mp h).2.coprime_factorial_of_lt
      (ht.trans_le (mem_primes.mp h).1.1)).symm
  · intro c
    exact G.W_mul _ (Nat.Coprime.prod_right fun i _ =>
      hcop _ (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)) b

end Scheduled

end Chowla.Prefix

end

/-! ## Selecting the suffix after the common refinement

The row estimates for different suffixes are allowed to depend on the fit.
Simultaneous refinement at finitely many precisions makes the entire averaged
estimate available before selecting a single prime band.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Scheduled

variable {Q N : ℕ} {A : Finset ℕ} {U V ε δ : ℝ} {cut : Cut}

/-- Extract one common suffix from a weighted mean bound which holds
eventually along the simultaneous refinement filter. -/
theorem Ready.select (a : Ready N Q ε) (hε : 0 < ε)
    (s : Bins.Supply Q) (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε)
    {J : Type*} [Fintype J] (w : J → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1)
    (P : J → ℕ) (hp : ∀ j, cutoff Q ^ 6 ≤ P j) (hX : ∀ j, (P j : ℝ) ≤ X Q (n Q))
    (hr : ∀ᶠ Y in (Ascent.fits cut : Filter Obs), ∃ e : J → ℝ,
      (∀ j, (scale a.large s (hp j)).Messages hw cut (B Q (V / Divisors.mass A) (h Q)) (e j) Y) ∧
      ∑ j, w j * e j ≤ ε ^ 2 / 8192) :
    Combine.Candidate cut ε N (ε ^ 2 / 8192) := by
  let t := ε / ((3 * cutoff Q).factorial : ℝ)
  have hm : (0 : ℝ) < (3 * cutoff Q).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < t := div_pos hε hm
  have hprec : ((3 * cutoff Q).factorial : ℝ) * t ≤ ε := (mul_div_cancel₀ _ hm.ne').le
  have hfit : ∀ᶠ Y in (Ascent.fits cut : Filter Obs), ∀ j, Fit cut (cutoff Q * P j * 32) Y
    (t ^ 2) :=
    Filter.eventually_all.mpr fun j => Ascent.eventually_fit cut _ (pow_pos ht 2)
  obtain ⟨Y, hf, e, hrec, he⟩ := (hfit.and hr).exists
  refine Combine.Candidate.select w e hw₀ h1 ?_ he
  intro j
  obtain ⟨σ, hσ, R, hrecord, herr⟩ := hrec j
  let G := scale a.large s (hp j)
  have htime (b : Label (slots s)) : G.T b * P j * 32 ≤ cutoff Q * P j * 32 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((G.time_le b).trans (G.length b)))
  exact G.candidate hw R a.start_le hδ (a.budget s)
    (a.comparison _ _ hw.capLo hw.capHi (hp j) (hX j)) hrecord (hf j) htime ht.le hprec herr

end Scheduled

end Chowla.Prefix

end

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Row

variable {H T P K M m F : ℕ} {cut : Cut} {Y : Obs}
    {B₀ R δ D t τ : ℝ} {W : ℕ → ℝ}
    {J : Type} [Fintype J] [DecidableEq J] {j : J → Bin}

/-- Word in the finite dictionary. -/
abbrev Letter (a : Ascent.Code H) := ↥a.book

theorem card (a : Ascent.Code H) : Fintype.card (Letter a) = a.book.card :=
  Fintype.card_coe _

/-- Dictionary word read at a specified cutoff and starting point. -/
def pick (a : Ascent.Code H) (X n : ℕ) : Letter a := ⟨_, a.mem X n⟩

/-- Underlying word of a dictionary entry. -/
def unpack (a : Ascent.Code H) (z : Letter a) : Fin H → ℝ := z.val

theorem one (a : Ascent.Code H) (z : Letter a) (i : Fin H) : |unpack a z i| ≤ 1 :=
  a.bound _ z.property _

theorem shorten {l v : ℕ} (h : l ≤ v) (a : Ascent.Code H)
    (hy : UnitBound Y) (hw : Bdd fun _ n => W n) (hn : ∀ n, 0 ≤ W n) :
    Rows.err cut l W a.read (Rows.view H Y) ≤ v * Ascent.err cut v Y W a := by
  rw [← Rows.ascent_err cut v a hy hw]
  exact I_prefix cut h
    (Rows.bdd_distance hw (show Rows.One a.read from a.abs_le) (Rows.one_view hy H))
    (fun X n => Rows.distance_nonneg hn n _ _)

/-- The right-hand side of the normalized estimate for one row. -/
def price (cut : Cut) (T P : ℕ) (j : J → Bin) (W : ℕ → ℝ)
    (a : Ascent.Code H) (z : Ascent.Code (P * H)) (δ : ℝ) (Y : Obs) : ℝ :=
  250000 *
    (128 * Ascent.err cut (128 * T) Y (Rows.lowerW j W P) a +
     128 * Ascent.err cut (128 * (P * T)) Y (Rows.upperW j W) z + δ)

theorem bound [NeZero M]
    (s : Rows.Setting M P H m j W B₀ R δ)
    (a : Ascent.Code H) (z : Ascent.Code (P * H))
    (hT : 0 < T) (hy : Fit cut F Y τ)
    (hr : Rows.Rate B₀ R δ D t)
    (hcost : log ((a.book.card * a.book.card : ℕ) : ℝ) + 18 ≤ t * H * δ)
    (hl : 3 * P * (T * 128) ≤ F) (hc : Rows.maxWeight P B₀ R * τ ≤ δ)
    [Nonempty (Letter a)] :
    Combine.before cut T P H W (s.record (pick z)) (s.decode (unpack a) (unpack z)) Y ≤
      price cut T P j W a z δ Y := by
  have hcost' : log (Fintype.card (Letter a × Letter a)) + 18 ≤ t * H * δ := by
    rw [Fintype.card_prod, card]
    exact hcost
  have hp := s.P_pos
  refine (s.before_rate (one a) (one z) (pick a) (pick z) hT hy hr hcost' hl hc).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl) (by norm_num)
  · change Rows.err cut (T * 128) (Rows.lowerW j W P) a.read (Rows.view H Y) / T ≤ _
    rw [Nat.mul_comm T 128, Rows.ascent_err cut _ a hy.bound s.lower_bdd, Nat.cast_mul]
    push_cast
    field_simp
    exact le_rfl
  · have hlen : T * P * 32 ≤ 128 * (P * T) := by
      rw [Nat.mul_comm P T, Nat.mul_comm 128]
      exact Nat.mul_le_mul_left _ (by decide)
    refine (div_le_div_of_nonneg_right
      (shorten (cut := cut) hlen z hy.bound s.upper_bdd s.upper_nonneg)
      (by positivity : 0 ≤ (T : ℝ) * P)).trans ?_
    push_cast
    field_simp
    exact le_rfl

omit [DecidableEq J] in
theorem size (z : Ascent.Code (P * H)) (hK : 200 ≤ K)
    (g : Bins.SeparatedBand K P j) (hlog : log P ≤ K)
    (hcost : (K : ℝ) ^ 6 * log z.book.card ≤ P) (hs : Fixed.Separate j) :
    (K : ℝ) ^ 5 * log (Fintype.card (Rows.Alphabet (Letter z) (3 * K).factorial j)) ≤ P := by
  unfold Rows.Alphabet
  rw [Fintype.card_prod, card, Fintype.card_fin]
  exact Combine.record_size hK g.large hlog z.card_pos hcost
    (Nat.factorial_pos _) le_rfl hs g.record

end Row

end Chowla.Prefix
