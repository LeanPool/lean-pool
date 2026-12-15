/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieve

/-!
# The bit sieve with the primes up to `31622`: `θ` on `[2·10⁸, 10⁹)`

The same window chain as `PsiSieve.lean`, with one mask per prime `p ≤ 31622` (masks of `66000`
bits), so that `cnt3 n W` counts the primes in `(n, n + W]` for `31622 ≤ n`, `n + W < 31623²`
(`cnt3_spec`).
-/

@[expose] public section

open Finset

namespace TernaryGoldbach.Prelim.SieveTab
open SmallTab
open TernaryGoldbach.Prelim.Small (chkStep chkLow log_lt_of_chk le_log_of_chk)

/-! ### The primes up to `31622` -/

/-- Trial division by `2, …, 177` (`178² > 31622`). -/
def isPrimeSlow3 (n : ℕ) : Bool := 2 ≤ n && (List.range' 2 176).all (fun d => n < d * d || n % d !=
  0)

theorem PS3b0_eq : PS3b0 = (List.range' 0 4000).filter isPrimeSlow3 := by decide +kernel

theorem PS3b1_eq : PS3b1 = (List.range' 4000 4000).filter isPrimeSlow3 := by decide +kernel

theorem PS3b2_eq : PS3b2 = (List.range' 8000 4000).filter isPrimeSlow3 := by decide +kernel

theorem PS3b3_eq : PS3b3 = (List.range' 12000 4000).filter isPrimeSlow3 := by decide +kernel

theorem PS3b4_eq : PS3b4 = (List.range' 16000 4000).filter isPrimeSlow3 := by decide +kernel

theorem PS3b5_eq : PS3b5 = (List.range' 20000 4000).filter isPrimeSlow3 := by decide +kernel

theorem PS3b6_eq : PS3b6 = (List.range' 24000 4000).filter isPrimeSlow3 := by decide +kernel

theorem PS3b7_eq : PS3b7 = (List.range' 28000 3623).filter isPrimeSlow3 := by decide +kernel

theorem PS3_eq : PS3 = (List.range 31623).filter isPrimeSlow3 := by
  have h : List.range 31623 = List.range' 0 4000 ++ List.range' 4000 4000 ++ List.range' 8000 4000
    ++ List.range' 12000 4000 ++ List.range' 16000 4000 ++ List.range' 20000 4000 ++ List.range'
    24000 4000 ++ List.range' 28000 3623 := by
    rw [List.range_eq_range']; decide +kernel
  rw [h]
  simp only [List.filter_append, PS3, PS3b0_eq, PS3b1_eq, PS3b2_eq, PS3b3_eq, PS3b4_eq, PS3b5_eq,
    PS3b6_eq, PS3b7_eq]

theorem isPrimeSlow3_iff {n : ℕ} (hn : n ≤ 31622) : isPrimeSlow3 n = true ↔ n.Prime := by
  unfold isPrimeSlow3
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_minFac]
    refine ⟨h2, ?_⟩
    by_contra hne
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hsq : Nat.minFac n * Nat.minFac n ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) (fun hp => hne (Nat.Prime.minFac_eq hp)); nlinarith
    have hm2 := hmp.two_le
    have hm84 : Nat.minFac n ≤ 177 := by nlinarith
    rcases h (Nat.minFac n) ⟨hm2, by omega⟩ with h1 | h1
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdd : n < d * d
    · exact Or.inl hdd
    · right
      intro h0
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hp).1 hdvd with h | h
      · omega
      · subst h; nlinarith [hp.two_le]

theorem mem_PS3 {p : ℕ} : p ∈ PS3 ↔ p ≤ 31622 ∧ p.Prime := by
  rw [PS3_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, (isPrimeSlow3_iff (by omega)).1 h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, (isPrimeSlow3_iff h1).2 h2⟩

/-- For `31622 < m < 31623²`: `m` is prime iff no `p ∈ PS3` divides it. -/
theorem prime_iff_PS3 {m : ℕ} (h1 : 31622 < m) (h2 : m < 1000014129) : m.Prime ↔ ∀ p ∈ PS3, ¬ p ∣ m
  := by
  constructor
  · intro hm p hp hpm
    have := (mem_PS3.1 hp)
    rcases (Nat.dvd_prime hm).1 hpm with h | h
    · exact this.2.one_lt.ne' h
    · omega
  · intro h
    by_contra hm
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle := Nat.minFac_sq_le_self (show 0 < m by omega) hm
    have hlt : m.minFac < 31623 := by nlinarith
    exact h _ (mem_PS3.2 ⟨by omega, hmf⟩) (Nat.minFac_dvd m)

/-! ### Shifted patterns -/

theorem orP_spec3 (n : ℕ) : ∀ (ps : List (ℕ × ℕ)), (∀ q ∈ ps, 0 < q.1 ∧ q.1 ≤ 31622 ∧
    q.2 = maskP q.1 0 66000) → ∀ i, i + 31622 ≤ 66000 →
    (orP n ps).testBit i = decide (∃ q ∈ ps, q.1 ∣ n + 1 + i) := by
  intro ps
  induction ps with
  | nil => intro _ i _; simp [orP]
  | cons q ps ih =>
    intro hq i hi
    obtain ⟨h0, h1, h2⟩ := hq q (by simp)
    rw [orP_cons, Nat.lor_eq, Nat.testBit_or, Nat.shiftRight_eq', Nat.testBit_shiftRight,
      h2, maskP_spec h0 h0 (by norm_num), ih (fun r hr => hq r (by simp [hr])) i hi]
    have hs : Nat.mod (Nat.add n 1) q.1 + i < 66000 := by
      have hm := Nat.mod_lt (n + 1) h0
      change (n + 1) % q.1 + i < 66000
      omega
    have hdvd : (Nat.mod (Nat.add n 1) q.1 + i) % q.1 = 0 ↔ q.1 ∣ n + 1 + i := by
      change ((n + 1) % q.1 + i) % q.1 = 0 ↔ _
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    by_cases hd : q.1 ∣ n + 1 + i
    · simp [hs, hdvd.2 hd, hd]
    · have : ¬ (Nat.mod (Nat.add n 1) q.1 + i) % q.1 = 0 := fun h => hd (hdvd.1 h)
      simp only [hs, this, and_false, decide_false, Bool.false_or, List.mem_cons, exists_eq_or_imp,
        hd,
        false_or]

theorem mem_pats3 {q : ℕ × ℕ} : q ∈ pats3 ↔ ∃ p ∈ PS3, q = (p, maskP p 0 66000) := by
  simp only [pats3, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

/-! ### Prime counts of windows -/

theorem cnt3_spec {n W : ℕ} (h1 : 31622 ≤ n) (h2 : n + W < 1000014129) (hW : W ≤ 32768) :
    cnt3 n W = ((Ioc n (n + W)).filter Nat.Prime).card := by
  have hq : ∀ q ∈ pats3, 0 < q.1 ∧ q.1 ≤ 31622 ∧ q.2 = maskP q.1 0 66000 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_pats3.1 hq
    exact ⟨(mem_PS3.1 hp).2.pos, (mem_PS3.1 hp).1, rfl⟩
  have hex : ∀ m, (∃ q ∈ pats3, q.1 ∣ m) ↔ ∃ p ∈ PS3, p ∣ m := by
    intro m
    constructor
    · rintro ⟨q, hq', hd⟩
      obtain ⟨p, hp, rfl⟩ := mem_pats3.1 hq'
      exact ⟨p, hp, hd⟩
    · rintro ⟨p, hp, hd⟩
      exact ⟨(p, maskP p 0 66000), mem_pats3.2 ⟨p, hp, rfl⟩, hd⟩
  have hbits : ∀ i, ((2 ^ W - 1) ^^^ (orP n pats3 &&& (2 ^ W - 1))).testBit i =
      decide (i < W ∧ ¬ ∃ p ∈ PS3, p ∣ n + 1 + i) := by
    intro i
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < W
    · rw [orP_spec3 n pats3 hq i (by omega)]
      by_cases he : ∃ p ∈ PS3, p ∣ n + 1 + i
      · have : ∃ q ∈ pats3, q.1 ∣ n + 1 + i := (hex _).2 he
        simp [hi, he, this]
      · have : ¬ ∃ q ∈ pats3, q.1 ∣ n + 1 + i := fun h => he ((hex _).1 h)
        simp [hi, he, this]
    · simp [hi]
  have hlt : (2 ^ W - 1) ^^^ (orP n pats3 &&& (2 ^ W - 1)) < 2 ^ W :=
    Nat.lt_pow_two_of_testBit _ fun i hi => by rw [hbits]; simp; omega
  have hpc : pcL 7 ((2 ^ W - 1) ^^^ (orP n pats3 &&& (2 ^ W - 1))) = nbits W ((2 ^ W - 1) ^^^ (orP n
    pats3 &&& (2 ^ W - 1))) := by
    rw [pcL_spec, show (2 : ℕ) ^ (7 + 8) = W + (32768 - W) by norm_num; omega]
    unfold nbits
    rw [sum_range_add]
    have : ∑ i ∈ range (32768 - W), (if ((2 ^ W - 1) ^^^ (orP n pats3 &&& (2 ^ W - 1))).testBit (W +
      i) then 1 else 0) = 0 :=
      sum_eq_zero fun i _ => by rw [hbits]; simp
    rw [this, add_zero]
  have hcard : ((Ioc n (n + W)).filter Nat.Prime).card =
      ∑ i ∈ range W, (if (n + 1 + i).Prime then 1 else 0) := by
    have intervals : Ioc n (n + W) = Ico (n + 1) (n + W + 1) := by
      ext i
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [card_eq_sum_ones, sum_filter, intervals, sum_Ico_eq_sum_range,
      show n + W + 1 - (n + 1) = W by omega]
  rw [cnt3, hpc, hcard, nbits]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have hiff := prime_iff_PS3 (m := n + 1 + i) (by omega) (by omega)
  rw [hbits]
  by_cases hp : (n + 1 + i).Prime
  · have : ¬ ∃ p ∈ PS3, p ∣ n + 1 + i := by push Not; exact hiff.1 hp
    simp [hi', this, hp]
  · have : ∃ p ∈ PS3, p ∣ n + 1 + i := by
      by_contra hc; push Not at hc; exact hp (hiff.2 hc)
    simp [hi', this, hp]

theorem outerT3_spec {aN aD bN bD : ℕ} (haD : 0 < aD) (hbD : 0 < bD) :
    ∀ (gs : List (ℕ × ℕ × ℕ)) (n tlo thi LL LH n' tlo' thi' LL' LH' : ℕ),
    1 ≤ n → InvT n tlo thi → (LL : ℝ) / S ≤ Real.log n → Real.log n ≤ (LH : ℝ) / S →
    outerT3 aN aD bN bD n tlo thi LL LH gs = some (n', tlo', thi', LL', LH') →
    (∀ t : ℝ, (n : ℝ) ≤ t → t < n' → RtT aN aD bN bD t) ∧ InvT n' tlo' thi' ∧
      (LL' : ℝ) / S ≤ Real.log n' ∧ Real.log n' ≤ (LH' : ℝ) / S := by
  intro gs
  induction gs with
  | nil =>
    intro n tlo thi LL LH n' tlo' thi' LL' LH' _ hI hL hH h
    simp only [outerT3, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨fun t h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _), hI, hL, hH⟩
  | cons g gs ih =>
    obtain ⟨G, L1, H1⟩ := g
    intro n tlo thi LL LH n' tlo' thi' LL' LH' hn hI hL hH h
    have hS := S_pos
    have hS0 : (0 : ℕ) < S := by unfold S; norm_num
    unfold outerT3 at h
    simp only at h
    by_cases hc : (L1 = 0 ∨ (chkLow L1 S (n + G) = true ∧ chkStep H1 S 1 (n + G) = true)) ∧ 1 ≤ G ∧
        G ≤ 32768 ∧ 31622 ≤ n ∧ n + G < 1000014129
    swap
    · rw [ite_eq_right hc] at h; exact absurd h (by simp)
    rw [ite_eq_left hc] at h
    obtain ⟨hc, hG1, hG2, hn1, hn2⟩ := hc
    have hlog : ((if L1 = 0 then LL + S * G / (n + G) else L1 : ℕ) : ℝ) / S ≤ Real.log ((n + G : ℕ)
      : ℝ) ∧
        Real.log ((n + G : ℕ) : ℝ) ≤ ((if L1 = 0 then LH + (S * G + n - 1) / n else H1 : ℕ) : ℝ) / S
          := by
      by_cases h0 : L1 = 0
      · simp only [h0, ite_true]
        exact ⟨log_chain_lo hn hL, log_chain_hi hn hH⟩
      · simp only [h0, ite_false]
        rcases hc with hc | ⟨hc1, hc2⟩
        · exact absurd hc h0
        · have hpos : 0 < n + G := by omega
          exact ⟨le_log_of_chk hS0 hpos hc1, (log_lt_of_chk hS0 hpos hc2).le.trans (by simp)⟩
    set LLe := (if L1 = 0 then LL + S * G / (n + G) else L1 : ℕ) with hLLe
    set LHe := (if L1 = 0 then LH + (S * G + n - 1) / n else H1 : ℕ) with hLHe
    by_cases hw : winOKT n (n + G) tlo (thi + cnt3 n G * LHe) aN aD bN bD = true
    swap
    · rw [ite_eq_right hw] at h; exact absurd h (by simp)
    rw [ite_eq_left hw] at h
    -- the window's primes
    have hcnt := cnt3_spec hn1 hn2 hG2
    have hsub := thS_sub (show n ≤ n + G by omega)
    have hlo : (cnt3 n G : ℝ) * ((LL : ℝ) / S) ≤ thS (n + G) - thS n := by
      rw [hsub, hcnt, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun p hp => ?_
      have hp' := mem_filter.1 hp
      have hp1 := (mem_Ioc.1 hp'.1).1
      exact hL.trans (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hp1.le))
    have hhi : thS (n + G) - thS n ≤ (cnt3 n G : ℝ) * ((LHe : ℝ) / S) := by
      rw [hsub, hcnt, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      have hp' := mem_filter.1 hp
      have hp2 := (mem_Ioc.1 hp'.1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
      exact (Real.log_le_log hp0 (by exact_mod_cast hp2)).trans hlog.2
    have hI1 : InvT (n + G) (tlo + cnt3 n G * LL) (thi + cnt3 n G * LHe) := by
      obtain ⟨i1, i2⟩ := hI
      constructor
      · push_cast; rw [add_div, mul_div_assoc]; linarith
      · push_cast; rw [add_div, mul_div_assoc]; linarith
    obtain ⟨ihR, ihI, ihL, ihH⟩ := ih (n + G) _ _ LLe LHe n' tlo' thi' LL' LH' (by omega) hI1
      hlog.1 hlog.2 h
    refine ⟨fun t ht1 ht2 => ?_, ihI, ihL, ihH⟩
    by_cases htG : t < ((n + G : ℕ) : ℝ)
    · exact window_okT haD hbD hI hI1 hw ht1 htG
    · push Not at htG
      exact ihR t htG ht2


end TernaryGoldbach.Prelim.SieveTab
