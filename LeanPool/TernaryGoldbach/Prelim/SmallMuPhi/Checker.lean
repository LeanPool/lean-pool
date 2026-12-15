/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic

/-!
# `∑_{q ≤ 150000, q odd} μ²(q)/φ(q) ∈ [6.798779, 6.79878]`, checked by the kernel

For odd `q`, trial division (`phiTD`, proved correct) decides whether `q` is squarefree and computes
`φ(q)`. The kernel walks `q = 1, …, 150000` accumulating `L(K) = ∑_{q ≤ K odd squarefree}
  ⌊10¹⁸/φ(q)⌋`,
with the state certified every 1000 steps; then `L ≤ 10¹⁸ S ≤ L + 150000`.
-/

@[expose] public section

open Finset

namespace TernaryGoldbach.Prelim.SmallMuPhi

/-- Trial division by odd `d`, for `m` without prime factors below `d`: `some none` if `m` is not
squarefree, `some (some φ(m))` if it is, `none` when out of fuel. -/
def phiTD : ℕ → ℕ → ℕ → Option (Option ℕ)
  | 0, _, _ => none
  | f + 1, m, d =>
    bif Nat.blt m 2 then some (some 1)
    else bif Nat.blt m (d * d) then some (some (m - 1))
    else bif m % d == 0 then
      (bif (m / d) % d == 0 then some none
        else (phiTD f (m / d) (d + 2)).map (Option.map (· * (d - 1))))
    else phiTD f m (d + 2)

theorem next_le {d p : ℕ} (h3 : 3 ≤ d) (hd : d % 2 = 1) (hp : p.Prime) (hdp : d ≤ p) (hne : p ≠ d) :
    d + 2 ≤ p := by
  by_contra hlt
  have hp1 : p = d + 1 := by omega
  have hev : 2 ∣ p := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hev
  omega

theorem phiTD_spec : ∀ (f m d : ℕ) (r : Option ℕ), 3 ≤ d → d % 2 = 1 → 1 ≤ m →
    (∀ p, p.Prime → p ∣ m → d ≤ p) → phiTD f m d = some r →
    (r = none → ¬ Squarefree m) ∧ (∀ t, r = some t → Squarefree m ∧ m.totient = t) := by
  intro f
  induction f with
  | zero => intro m d r _ _ _ _ h; simp [phiTD] at h
  | succ f ih =>
    intro m d r hd hodd hm1 hinv h
    simp only [phiTD, Bool.cond_eq_ite, Nat.blt_eq, beq_iff_eq] at h
    split_ifs at h with h1 h2 h3 h4
    · cases h
      have : m = 1 := by omega
      subst this
      exact ⟨fun h => by simp at h, fun t ht => by
        simp only [Option.some.injEq] at ht; subst ht; exact ⟨squarefree_one, Nat.totient_one⟩⟩
    · cases h
      have hp : m.Prime := by
        by_contra hnp
        have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
        have hle := hinv _ hmf (Nat.minFac_dvd m)
        have hsq := Nat.minFac_sq_le_self (by omega) hnp
        have : d * d ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hle hle
        omega
      exact ⟨fun h => by simp at h, fun t ht => by
        simp only [Option.some.injEq] at ht; subst ht; exact ⟨hp.squarefree, Nat.totient_prime hp⟩⟩
    · cases h
      refine ⟨fun _ hsq => ?_, fun t ht => by simp at ht⟩
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero h3
      have hdd : d ∣ m / d := Nat.dvd_of_mod_eq_zero h4
      have : d * d ∣ m := by
        rw [← Nat.mul_div_cancel' hdm]; exact Nat.mul_dvd_mul_left d hdd
      have := Nat.isUnit_iff.1 (hsq d this)
      omega
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 h
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero h3
      have hnd : ¬ d ∣ m / d := fun hc => h4 (Nat.mod_eq_zero_of_dvd hc)
      have hdp : d.Prime := by
        rw [Nat.prime_def_minFac]
        refine ⟨by omega, ?_⟩
        have hmf := Nat.minFac_prime (show d ≠ 1 by omega)
        have h1' := hinv _ hmf ((Nat.minFac_dvd d).trans hdm)
        have h2' := Nat.minFac_le (show 0 < d by omega)
        omega
      have hq : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (by omega)
      have hcop : Nat.Coprime d (m / d) := (Nat.Prime.coprime_iff_not_dvd hdp).2 hnd
      have ih' := ih (m / d) (d + 2) r' (by omega) (by omega) hq (fun p hp hpd => by
        have h1' := hinv p hp (hpd.trans (Nat.div_dvd_of_dvd hdm))
        have hne : p ≠ d := fun e => hnd (e ▸ hpd)
        exact next_le hd hodd hp h1' hne) hr'
      have hm : m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
      refine ⟨fun hr hsq => ?_, fun t ht => ?_⟩
      · cases r' with
        | none => exact ih'.1 rfl (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdm))
        | some _ => simp at hr
      · cases r' with
        | none => simp at ht
        | some t' =>
          simp only [Option.map_some, Option.some.injEq] at ht
          obtain ⟨hs', ht'⟩ := ih'.2 t' rfl
          rw [hm, Nat.squarefree_mul hcop, Nat.totient_mul hcop, Nat.totient_prime hdp, ht', ← ht]
          exact ⟨⟨hdp.squarefree, hs'⟩, by ring⟩
    · refine ih m (d + 2) r (by omega) (by omega) hm1 (fun p hp hpm => ?_) h
      have h1' := hinv p hp hpm
      have hne : p ≠ d := fun e => h3 (Nat.mod_eq_zero_of_dvd (e ▸ hpm))
      exact next_le hd hodd hp h1' hne

/-- `L(K) = ∑_{q ≤ K, q odd squarefree} ⌊10¹⁸/φ(q)⌋`. -/
noncomputable def Lt (K : ℕ) : ℕ :=
  ∑ q ∈ Icc 1 K, if q % 2 = 1 ∧ Squarefree q then 1000000000000000000 / q.totient else 0

theorem Lt_succ (K : ℕ) : Lt (K + 1) = Lt K +
    if (K + 1) % 2 = 1 ∧ Squarefree (K + 1) then 1000000000000000000 / (K + 1).totient else 0 := by
  rw [Lt, Lt, sum_Icc_succ_top (by omega)]

/-- Processes `q + 1, …, q + len` from the state `L` at `q`. -/
def walkS : ℕ → ℕ → ℕ → Option ℕ
  | _, L, 0 => some L
  | q, L, len + 1 =>
    bif Nat.ble L (10 ^ 20) then
      bif (q + 1) % 2 == 0 then walkS (q + 1) L len
      else match phiTD (q + 3) (q + 1) 3 with
        | none => none
        | some none => walkS (q + 1) L len
        | some (some t) => walkS (q + 1) (L + 1000000000000000000 / t) len
    else none

theorem odd_factor {q p : ℕ} (hq : (q + 1) % 2 = 1) (hp : p.Prime) (hpq : p ∣ q + 1) : 3 ≤ p := by
  have h2 := hp.two_le
  by_contra hlt
  have : p = 2 := by omega
  subst this
  omega

theorem walkS_spec : ∀ (len q r : ℕ), walkS q (Lt q) len = some r → r = Lt (q + len) := by
  intro len
  induction len with
  | zero => intro q r h; simp only [walkS, Option.some.injEq] at h; exact h.symm
  | succ len ih =>
    intro q r h
    simp only [walkS, Bool.cond_eq_ite, Nat.ble_eq, beq_iff_eq] at h
    split_ifs at h with hL hev
    · have e : Lt (q + 1) = Lt q := by rw [Lt_succ, ite_eq_right (by omega), add_zero]
      rw [← e] at h
      rw [ih (q + 1) r h]; congr 1; omega
    · have hodd : (q + 1) % 2 = 1 := by omega
      rcases hpt : phiTD (q + 3) (q + 1) 3 with _ | _ | t
      · rw [hpt] at h; simp at h
      · rw [hpt] at h
        have hs := (phiTD_spec _ _ _ _ le_rfl rfl (by omega)
          (fun p hp hpq => odd_factor hodd hp hpq) hpt).1 rfl
        have e : Lt (q + 1) = Lt q := by
          rw [Lt_succ, ite_eq_right (fun hc => hs hc.2), add_zero]
        simp only at h
        rw [← e] at h
        rw [ih (q + 1) r h]; congr 1; omega
      · rw [hpt] at h
        obtain ⟨hs, ht⟩ := (phiTD_spec _ _ _ _ le_rfl rfl (by omega)
          (fun p hp hpq => odd_factor hodd hp hpq) hpt).2 t rfl
        have e : Lt (q + 1) = Lt q + 1000000000000000000 / t := by
          rw [Lt_succ, ite_eq_left ⟨hodd, hs⟩, ht]
        simp only at h
        rw [← e] at h
        rw [ih (q + 1) r h]; congr 1; omega

/-- `S(K) = ∑_{q ≤ K odd} μ²(q)/φ(q)`, with `μ²` as an indicator. -/
noncomputable def S (K : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 K).filter Odd, (if Squarefree q then (1 : ℝ) else 0) / q.totient

theorem S_approx (K : ℕ) : (Lt K : ℝ) ≤ 1000000000000000000 * S K ∧
    1000000000000000000 * S K ≤ Lt K + K := by
  induction K with
  | zero => simp [Lt, S]
  | succ K ih =>
    have hS : S (K + 1) = S K + if Odd (K + 1) then
        (if Squarefree (K + 1) then (1 : ℝ) else 0) / (K + 1).totient else 0 := by
      rw [S, S, sum_filter, sum_filter, sum_Icc_succ_top (by omega)]
    rw [hS, Lt_succ]
    by_cases ho : (K + 1) % 2 = 1
    · have hO : Odd (K + 1) := Nat.odd_iff.2 ho
      rw [ite_eq_left hO]
      by_cases hsq : Squarefree (K + 1)
      · rw [ite_eq_left hsq, ite_eq_left ⟨ho, hsq⟩]
        have ht : 0 < (K + 1).totient := Nat.totient_pos.2 (by omega)
        have ht' : (0 : ℝ) < (K + 1).totient := by exact_mod_cast ht
        set t := (K + 1).totient
        have hf1 : (((1000000000000000000 / t : ℕ) : ℝ)) ≤ 1000000000000000000 / (t : ℝ) := by
          have := Nat.cast_div_le (α := ℝ) (m := 1000000000000000000) (n := t)
          push_cast at this; exact this
        have hf2 : 1000000000000000000 / (t : ℝ) < (((1000000000000000000 / t : ℕ) : ℝ)) + 1 := by
          rw [div_lt_iff₀ ht']
          have h2 := Nat.lt_mul_div_succ 1000000000000000000 ht
          have := (Nat.cast_lt (α := ℝ)).2 h2
          push_cast at this
          linarith
        have e : (1000000000000000000 : ℝ) * (S K + 1 / (t : ℝ)) =
            1000000000000000000 * S K + 1000000000000000000 / (t : ℝ) := by ring
        rw [e]; push_cast
        constructor <;> linarith [ih.1, ih.2]
      · rw [ite_eq_right hsq, ite_eq_right (fun hc => hsq hc.2), zero_div]
        push_cast
        constructor <;> linarith [ih.1, ih.2]
    · have hO : ¬ Odd (K + 1) := fun h => ho (Nat.odd_iff.1 h)
      rw [ite_eq_right hO, ite_eq_right (fun hc => ho hc.1)]
      push_cast
      constructor <;> linarith [ih.1, ih.2]

end TernaryGoldbach.Prelim.SmallMuPhi
