/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Checker
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner9.Primes67To79
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner9.Primes83To101
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner9.Primes103To113
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner9.Primes127To139
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner9.Primes149To157
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner10.Primes83To101
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner10.Primes103To113
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner10.Primes127To139
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner10.Primes149To163
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner10.Primes167To181
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner10.Primes191To199
public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Runner10.Prime211
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.SplitIfs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Shift
public import LeanPool.LonelyRunnerTen.LonelyRunner.Criterion
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Soundness
public import LeanPool.LonelyRunnerTen.LonelyRunner.UpTo15.FlagNumerics

/-!
# Pure-Kernel Tight-Orbit Closure for `K = 8` (`P8`) and `K = 9` (`P9`)

Proves `tight_contra_P8` and `tight_contra_P9` (`0 sorry`, `0 axiom`, `0 native_decide`)
via `O(m * d)` block-shift cylinder masks in GMP `Nat` arithmetic:
* **`K = 8` (`N = 9 = 3^2`):** 2-stage `3`-adic covering on `3 * q` (`3^8 = 6,561` bits)
  followed by `9 * q` on the `2..8` surviving mod-`3` fibres, with primitivity closing the
  unique `3 ∣ x` fibre.
* **`K = 9` (`N = 10 = 2 · 5`):** mod-`2` covering on `2 * q` (`2^9 = 512` bits) + mod-`5`
  covering on `5 * q` (`125` prefixes × `5^6 = 15,625` bits) + finite CRT check on `10 * q`
  with primitivity and `HypH 9` weighted-shift closing `≤ 1` non-multiple of `2` or `5`.
-/

@[expose] public section

namespace LonelyRunner

namespace Tight89

/-! ## §1  `O(m * d)` Block-Shift Base-`d` Cylinder Masks & Soundness -/

theorem encodeTuple_lt {d : ℕ} (hd : 0 < d) : ∀ {m : ℕ} (u : Fin m → ℕ),
    (∀ i, u i < d) → encodeTuple d u < d ^ m
  | 0, _, _ => by simp [encodeTuple]
  | m + 1, u, hu => by
    simp only [encodeTuple]
    have h1 := encodeTuple_lt hd (fun i : Fin m => u i.castSucc) (fun i => hu i.castSucc)
    have h2 : u (Fin.last m) + 1 ≤ d := hu (Fin.last m)
    calc encodeTuple d (fun i : Fin m => u i.castSucc) + d ^ m * u (Fin.last m)
        < d ^ m + d ^ m * u (Fin.last m) := Nat.add_lt_add_right h1 _
      _ = d ^ m * (u (Fin.last m) + 1) := by ring
      _ ≤ d ^ m * d := Nat.mul_le_mul_left _ h2
      _ = d ^ (m + 1) := by rw [pow_succ]

theorem encodeTuple_inj {d : ℕ} (hd : 0 < d) : ∀ {m : ℕ} {u₁ u₂ : Fin m → ℕ},
    (∀ i, u₁ i < d) → (∀ i, u₂ i < d) → encodeTuple d u₁ = encodeTuple d u₂ → u₁ = u₂
  | 0, u₁, u₂, _, _, _ => funext fun i => i.elim0
  | m + 1, u₁, u₂, hu₁, hu₂, heq => by
    simp only [encodeTuple] at heq
    set L := d ^ m
    have h1 := encodeTuple_lt hd (fun i : Fin m => u₁ i.castSucc) (fun i => hu₁ i.castSucc)
    have h2 := encodeTuple_lt hd (fun i : Fin m => u₂ i.castSucc) (fun i => hu₂ i.castSucc)
    have hlast : u₁ (Fin.last m) = u₂ (Fin.last m) := by
      change encodeTuple d (fun i : Fin m => u₁ i.castSucc) < L at h1
      change encodeTuple d (fun i : Fin m => u₂ i.castSucc) < L at h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : L * u₁ (Fin.last m) + L ≤ L * u₂ (Fin.last m) := by
          have := Nat.mul_le_mul_left L hlt; linarith
        omega
      · have hle : L * u₂ (Fin.last m) + L ≤ L * u₁ (Fin.last m) := by
          have := Nat.mul_le_mul_left L hgt; linarith
        omega
    have hinit_eq : encodeTuple d (fun i : Fin m => u₁ i.castSucc) =
        encodeTuple d (fun i : Fin m => u₂ i.castSucc) := by
      rw [hlast] at heq; omega
    have hinit := encodeTuple_inj hd (fun i => hu₁ i.castSucc) (fun i => hu₂ i.castSucc) hinit_eq
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact congrFun hinit j
    · exact hlast

private theorem blockMask_lt {d L v : ℕ} (_hL : 0 < L) (hv : v < d) :
    blockMask L v < 2 ^ (d * L) := by
  unfold blockMask
  rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
  have h1 : 2 ^ L - 1 < 2 ^ L := Nat.sub_lt (by positivity) (by norm_num)
  calc (2 ^ L - 1) * 2 ^ (v * L)
      < 2 ^ L * 2 ^ (v * L) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2 ^ ((v + 1) * L) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (d * L) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L hv)

private theorem repMask_lt {L mask : ℕ} (hmask : mask < 2 ^ L) :
    ∀ k : ℕ, repMask k L mask < 2 ^ (k * L)
  | 0 => by simp [repMask]
  | k + 1 => by
    simp only [repMask]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    · rw [Nat.shiftLeft_eq]
      calc repMask k L mask * 2 ^ L
          < 2 ^ (k * L) * 2 ^ L := Nat.mul_lt_mul_of_pos_right (repMask_lt hmask k) (by positivity)
        _ = 2 ^ ((k + 1) * L) := by rw [← pow_add]; congr 1; ring

private theorem fastPat_lt {d : ℕ} (hd : 0 < d) :
    ∀ (m a v : ℕ), v < d → fastPat d m a v < 2 ^ (d ^ m)
  | 0, _, _, _ => by simp [fastPat]
  | m + 1, a, v, hv => by
    simp only [fastPat]
    have hL : 0 < d ^ m := Nat.pow_pos hd
    split_ifs with hlt heq
    · have ih := fastPat_lt hd m a v hv
      have hr := repMask_lt ih d
      rwa [show d * d ^ m = d ^ (m + 1) by rw [pow_succ']] at hr
    · have hb := blockMask_lt hL hv
      rwa [show d * d ^ m = d ^ (m + 1) by rw [pow_succ']] at hb
    · positivity

private theorem testBit_blockMask_eq {L v idx₀ uL : ℕ} (h₀ : idx₀ < L)
    (ht : Nat.testBit (blockMask L v) (idx₀ + L * uL) = true) : uL = v := by
  unfold blockMask at ht
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hge, hbit⟩ := ht
  have hv_le : v ≤ uL := by
    by_contra hlt
    have h1 : L * (uL + 1) ≤ v * L := by
      have : uL + 1 ≤ v := by omega
      nlinarith
    nlinarith
  have hsub_lt : idx₀ + L * uL - v * L < L := by
    by_contra hnot
    have hle : 2 ^ L ≤ 2 ^ (idx₀ + L * uL - v * L) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt2 : (1 <<< L) - 1 < 2 ^ (idx₀ + L * uL - v * L) := by
      rw [Nat.one_shiftLeft]
      exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num)) hle
    rw [Nat.testBit_lt_two_pow hlt2] at hbit
    exact Bool.false_ne_true hbit
  by_contra hne
  have hgt : v + 1 ≤ uL := by omega
  have hmul : v * L + L ≤ L * uL := by nlinarith
  omega

private theorem testBit_repMask {L mask idx₀ : ℕ} (h₀ : idx₀ < L) (hmask : mask < 2 ^ L) :
    ∀ (k uL : ℕ), Nat.testBit (repMask k L mask) (idx₀ + L * uL) = true →
      Nat.testBit mask idx₀ = true
  | 0, _, ht => by simp [repMask] at ht
  | k + 1, uL, ht => by
    simp only [repMask, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · by_cases hu0 : uL = 0
      · subst hu0; simpa using h1
      · exfalso
        have hge : L ≤ idx₀ + L * uL := by
          have : 1 ≤ uL := by omega
          nlinarith
        have hlt2 : mask < 2 ^ (idx₀ + L * uL) :=
          lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by norm_num) hge)
        rw [Nat.testBit_lt_two_pow hlt2] at h1
        exact Bool.false_ne_true h1
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hge, hbit⟩ := h2
      have hu_pos : 1 ≤ uL := by
        by_contra h0
        have : uL = 0 := by omega
        subst this; omega
      have hsub : idx₀ + L * uL - L = idx₀ + L * (uL - 1) := by
        have hmul : L * uL = L * (uL - 1) + L := by
          cases uL with
          | zero => omega
          | succ u' => simp [Nat.mul_succ]
        omega
      rw [hsub] at hbit
      exact testBit_repMask h₀ hmask k (uL - 1) hbit

theorem testBit_fastPat_eq {d : ℕ} (hd : 0 < d) :
    ∀ {m : ℕ} (u : Fin m → ℕ) (_hu : ∀ i, u i < d) (a : Fin m) (v : ℕ) (_hv : v < d),
      Nat.testBit (fastPat d m a.val v) (encodeTuple d u) = true → u a = v
  | 0, _, _, a, _, _, _ => a.elim0
  | m + 1, u, hu, a, v, hv, ht => by
    simp only [fastPat, encodeTuple] at ht
    have h₀ : encodeTuple d (fun i : Fin m => u i.castSucc) < d ^ m :=
      encodeTuple_lt hd _ (fun i => hu i.castSucc)
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a₀, rfl⟩ | rfl
    · have ha_lt : a₀.castSucc.val < m := a₀.isLt
      simp only [ha_lt, ↓reduceIte] at ht
      have hbit0 := testBit_repMask h₀ (fastPat_lt hd m a₀.val v hv) d (u (Fin.last m)) ht
      exact testBit_fastPat_eq hd (fun i : Fin m => u i.castSucc) (fun i => hu i.castSucc)
        a₀ v hv hbit0
    · have ha_nlt : ¬ (Fin.last m).val < m := by simp
      have ha_eq : ((Fin.last m).val == m) = true := by simp
      simp only [ha_nlt, ↓reduceIte, ha_eq] at ht
      exact testBit_blockMask_eq h₀ ht

private theorem testBit_foldl_coordGood {K G q d m coord off step T idx : ℕ}
    (a : Fin m) :
    ∀ (l : List ℕ) (acc : ℕ),
      (∀ v ∈ l, v < d) →
      Nat.testBit (l.foldl (fun acc v =>
        if Sieve567.isBad K G ((coord + 1) + q * (off + step * v)) T then acc
        else acc ||| ((List.range d).map (fastPat d m a.val)).getD v 0) acc) idx = true →
      Nat.testBit acc idx = true ∨
        ∃ v < d, Sieve567.isBad K G ((coord + 1) + q * (off + step * v)) T = false ∧
          Nat.testBit (fastPat d m a.val v) idx = true
  | [], acc, _, ht => Or.inl ht
  | v :: vs, acc, hvs, ht => by
    simp only [List.foldl_cons] at ht
    have hv_lt : v < d := hvs v (List.mem_cons_self ..)
    rcases ih : testBit_foldl_coordGood a vs _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) ht
      with
      hacc | hfound
    · by_cases hb : Sieve567.isBad K G ((coord + 1) + q * (off + step * v)) T = true
      · simp only [hb, ↓reduceIte] at hacc
        exact Or.inl hacc
      · have hbf : Sieve567.isBad K G ((coord + 1) + q * (off + step * v)) T = false :=
          Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc
        rcases hacc with h0 | h1
        · exact Or.inl h0
        · rw [List.getD_eq_getElem _ _
            (by simpa only [List.length_map, List.length_range] using hv_lt),
            List.getElem_map, List.getElem_range] at h1
          exact Or.inr ⟨v, hv_lt, hbf, h1⟩
    · exact Or.inr hfound

private theorem testBit_foldl_and_true {α : Type*} (f : α → ℕ) (idx : ℕ) :
    ∀ (l : List α) (acc : ℕ),
      Nat.testBit (l.foldl (fun acc a => acc &&& f a) acc) idx = true →
      Nat.testBit acc idx = true ∧ ∀ a ∈ l, Nat.testBit (f a) idx = true
  | [], acc, ht => ⟨ht, fun _ h => by simp at h⟩
  | a :: as, acc, ht => by
    simp only [List.foldl_cons] at ht
    obtain ⟨h1, h2⟩ := testBit_foldl_and_true f idx as (acc &&& f a) ht
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbs
    · exact h1.2
    · exact h2 b hbs

theorem isBad_false_of_testBit_killMaskG {K G q d m full coordStart step T : ℕ}
    (hd : 0 < d) (offset : List ℕ)
    {u : Fin m → ℕ} (hu : ∀ i, u i < d)
    (ht : Nat.testBit (killMaskG K G q d m full coordStart step T offset (mkPatTable d m))
      (encodeTuple d u) = true) :
    ∀ a : Fin m,
      Sieve567.isBad K G ((coordStart + a.val + 1) + q * (offset.getD a.val 0 + step * u a)) T =
        false := by
  unfold killMaskG at ht
  obtain ⟨_, hall⟩ := testBit_foldl_and_true _ (encodeTuple d u) (List.range m) full ht
  intro a
  have ha_mem : a.val ∈ List.range m := List.mem_range.mpr a.isLt
  have hca := hall a.val ha_mem
  have hpat : (mkPatTable d m).getD a.val [] = (List.range d).map (fastPat d m a.val) := by
    unfold mkPatTable
    have ha_len : a.val < ((List.range m).map fun a => (List.range d).map fun v =>
      fastPat d m a v).length := by
      simp
    rw [List.getD_eq_getElem _ _ ha_len]
    simp
  rw [hpat] at hca
  unfold coordGoodMask at hca
  rcases testBit_foldl_coordGood a (List.range d) 0 (fun v hv => List.mem_range.mp hv) hca with
    h0 | ⟨v, hv_lt, hbf, hbit⟩
  · simp at h0
  · have hueq : u a = v := testBit_fastPat_eq hd u hu a v hv_lt hbit
    rwa [hueq]

private theorem testBit_foldl_or_true {α : Type*} (f : α → ℕ) (idx : ℕ) :
    ∀ (l : List α) (acc : ℕ),
      Nat.testBit (l.foldl (fun acc x => acc ||| f x) acc) idx = true →
      Nat.testBit acc idx = true ∨ ∃ x ∈ l, Nat.testBit (f x) idx = true
  | [], acc, ht => Or.inl ht
  | x :: xs, acc, ht => by
    simp only [List.foldl_cons] at ht
    rcases testBit_foldl_or_true f idx xs (acc ||| f x) ht with h1 | ⟨y, hy, hbit⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with h0 | hx
      · exact Or.inl h0
      · exact Or.inr ⟨x, List.mem_cons_self .., hx⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hbit⟩

private theorem testBit_bit (r p : ℕ) :
    Nat.testBit (1 <<< r) p = true ↔ r = p := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]

private theorem testBit_or_and_full {a b m idx : ℕ} (h : idx < m)
    (heq : ((a ||| b) &&& ((1 <<< m) - 1)) = (1 <<< m) - 1) :
    Nat.testBit a idx = true ∨ Nat.testBit b idx = true := by
  have hbit := congrArg (fun x => Nat.testBit x idx) heq
  rw [Nat.testBit_and] at hbit
  have hfull : Nat.testBit ((1 <<< m) - 1) idx = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact h
  rw [hfull, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at hbit
  exact hbit

private theorem testBit_and_full {a m idx : ℕ} (h : idx < m)
    (heq : (a &&& ((1 <<< m) - 1)) = (1 <<< m) - 1) :
    Nat.testBit a idx = true := by
  have hbit := congrArg (fun x => Nat.testBit x idx) heq
  rw [Nat.testBit_and] at hbit
  have hfull : Nat.testBit ((1 <<< m) - 1) idx = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact h
  rwa [hfull, Bool.and_true] at hbit

/-! ## §2  Shared Tight-Orbit Lift Normalization & Primitivity / Weighted-Shift Lemma -/

theorem tight_lift_normalized {K q : ℕ} (hq : q.Prime) (hqK : K + 1 < q) (H : HypH K)
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (hlift : IsTightLift K q (fun i => (v i : ℤ))) :
    ∃ (x m : Fin K → ℤ),
      (∀ j : Fin K, x j = (j.val : ℤ) + 1 + (q : ℤ) * m j) ∧
      (∀ M : ℕ, 0 < M → WitnessFree K M x) ∧
      (∀ p : ℕ, p.Prime → p ∣ K + 1 → 2 * p ≤ K + 1 →
        (¬ ∀ j : Fin K, (p : ℤ) ∣ x j) ∧
        (∀ j₀ : Fin K, ¬ ∀ j : Fin K, j ≠ j₀ → (p : ℤ) ∣ x j)) := by
  obtain ⟨b, b', ε, σ, hbb', hε, hw⟩ := hlift
  have hcop : Nat.Coprime (K + 1) q := by
    refine ((Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hd => ?_)).symm
    have := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨u0, v0, huv0⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  set b0 : ℤ := b' * (u0 * ((K + 1 : ℕ) : ℤ)) + 1 * (v0 * (q : ℤ))
  have hb0_q : b0 ≡ b' [ZMOD (q : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨(b' - 1) * v0, ?_⟩
    dsimp only [b0]
    linear_combination -b' * huv0
  have hb0_N : b0 ≡ 1 [ZMOD ((K + 1 : ℕ) : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨(1 - b') * u0, ?_⟩
    dsimp only [b0]
    linear_combination -huv0
  let x : Fin K → ℤ := fun j => ε (σ.symm j) * (b0 * (v (σ.symm j) : ℤ))
  have hx_mod : ∀ j : Fin K, x j ≡ (j.val : ℤ) + 1 [ZMOD (q : ℤ)] := by
    intro j
    dsimp only [x]
    have h1 : b0 * (v (σ.symm j) : ℤ) ≡ b' * (b * (ε (σ.symm j) * (((σ (σ.symm j) : ℕ) : ℤ) + 1)))
        [ZMOD (q : ℤ)] := hb0_q.mul (hw (σ.symm j))
    rw [Equiv.apply_symm_apply] at h1
    have h2 := h1.mul_left (ε (σ.symm j))
    have hε2 : ε (σ.symm j) * ε (σ.symm j) = 1 := by
      rcases hε (σ.symm j) with h | h <;> rw [h] <;> norm_num
    have hrew : ε (σ.symm j) * (b' * (b * (ε (σ.symm j) * ((j.val : ℤ) + 1)))) =
        (b * b') * ((ε (σ.symm j) * ε (σ.symm j)) * ((j.val : ℤ) + 1)) := by ring
    rw [hrew, hε2, one_mul] at h2
    have h3 : (b * b') * ((j.val : ℤ) + 1) ≡ 1 * ((j.val : ℤ) + 1) [ZMOD (q : ℤ)] :=
      hbb'.mul_right _
    rw [one_mul] at h3
    exact h2.trans h3
  have hm_ex : ∀ j : Fin K, ∃ mj : ℤ, x j = (j.val : ℤ) + 1 + (q : ℤ) * mj := by
    intro j
    obtain ⟨mj, hmj⟩ := Int.modEq_iff_dvd.mp (hx_mod j).symm
    exact ⟨mj, by linarith⟩
  choose m hm using hm_ex
  have hWF : ∀ M : ℕ, 0 < M → WitnessFree K M x := by
    intro M _
    have h0 := ((witnessFree_of_counterexample v hv.2 M).smul b0).perm σ.symm
    exact h0.signs (fun j => ε (σ.symm j)) (fun j => hε (σ.symm j))
  refine ⟨x, m, hm, hWF, fun p hp hpN h2p => ?_⟩
  have hpZ_N : (p : ℤ) ∣ ((K + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpN
  have hb0_p : b0 ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.of_dvd hpZ_N hb0_N
  have hnb0_p : ¬ (p : ℤ) ∣ b0 := by
    intro hd
    have h1 : (0 : ℤ) ≡ 1 [ZMOD (p : ℤ)] := (Int.modEq_zero_iff_dvd.mpr hd).symm.trans hb0_p
    have hp1 : (p : ℤ) ∣ 1 := by simpa using h1.symm.dvd
    have : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
    exact hp.not_dvd_one this
  have hvp_iff : ∀ i : Fin K, (p : ℤ) ∣ x (σ i) → p ∣ v i := by
    intro i h1
    dsimp only [x] at h1
    rw [Equiv.symm_apply_apply] at h1
    have hεu : IsUnit (ε i) := by rcases hε i with h | h <;> rw [h] <;> simp
    have h2 : (p : ℤ) ∣ b0 * (v i : ℤ) := hεu.dvd_mul_left.mp h1
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h3 | h3
    · exact absurd h3 hnb0_p
    · exact Int.natCast_dvd_natCast.mp h3
  refine ⟨?_, ?_⟩
  · intro hall
    have := hprim p (fun i => hvp_iff i (hall (σ i)))
    exact hp.ne_one this
  · intro j₀ hall
    have hcost := sum_cost_ge_of_counterexample H hv hprim hp.two_le
    have hc1 : ∀ i ∈ Finset.univ.filter (fun i : Fin K => ¬ p ∣ v i), cost K p (v i) = 1 := by
      intro i hi
      have hnd : ¬ p ∣ v i := (Finset.mem_filter.mp hi).2
      have hg : Nat.gcd (v i) p = 1 := (hp.coprime_iff_not_dvd.mpr hnd).symm
      unfold cost ceilDiv
      rw [hg, one_mul, mul_one]
      have hp2 := hp.two_le
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have hsum_eq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ p ∣ v i), cost K p (v i) =
          (Finset.univ.filter (fun i : Fin K => ¬ p ∣ v i)).card := by
      rw [Finset.sum_congr rfl hc1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum_eq] at hcost
    have hsub : Finset.univ.filter (fun i : Fin K => ¬ p ∣ v i) ⊆ {σ.symm j₀} := by
      intro i hi
      rw [Finset.mem_singleton]
      by_contra hne
      have hj : σ i ≠ j₀ := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
      exact (Finset.mem_filter.mp hi).2 (hvp_iff i (hall (σ i) hj))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    have hp2 := hp.two_le
    omega

/-! ## §3  `K = 8` (`N = 9 = 3^2`) Two-Stage `3`-Adic Checker & Soundness -/

theorem tight8_contra_of_check {q : ℕ} (hq : q.Prime) (hqK : 9 < q) (H8 : HypH 8)
    {div3Vec ts3 : List ℕ} {lifts : List (List ℕ × List ℕ)}
    (hchk : checkTight8Prime q div3Vec ts3 lifts = true)
    {v : Fin 8 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (hlift : IsTightLift 8 q (fun i => (v i : ℤ))) : False := by
  obtain ⟨x, m, hm, hWF, hpProp⟩ := tight_lift_normalized hq hqK H8 hv hprim hlift
  obtain ⟨hndiv3, _⟩ := hpProp 3 Nat.prime_three (by decide) (by decide)
  unfold checkTight8Prime at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hdivLen, hdivAll⟩, hstage1⟩, hstage2⟩ := hchk
  let m3 : Fin 8 → ℕ := fun j => (m j % 3).toNat
  let u3 : Fin 8 → ℕ := fun j => ((m j / 3) % 3).toNat
  have hm3_lt : ∀ j, m3 j < 3 := fun j => by
    have h0 : 0 ≤ m j % 3 := Int.emod_nonneg _ (by norm_num)
    have h1 : m j % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    dsimp [m3]; omega
  have hu3_lt : ∀ j, u3 j < 3 := fun j => by
    have h0 : 0 ≤ (m j / 3) % 3 := Int.emod_nonneg _ (by norm_num)
    have h1 : (m j / 3) % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    dsimp [u3]; omega
  have hx_mod3q : ∀ j : Fin 8, x j ≡ (((j.val + 1) + q * m3 j : ℕ) : ℤ) [ZMOD ((3 * q : ℕ) : ℤ)]
    := by
    intro j
    rw [hm j]
    have hm_m3 : m j ≡ (m3 j : ℤ) [ZMOD 3] := by
      change m j % 3 = (m3 j : ℤ) % 3
      have h0 : 0 ≤ m j % 3 := Int.emod_nonneg _ (by norm_num)
      dsimp [m3]; rw [Int.toNat_of_nonneg h0, Int.emod_emod]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm_m3
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast; linear_combination (q : ℤ) * hk
  have hx_mod9q : ∀ j : Fin 8,
      x j ≡ (((j.val + 1) + q * (m3 j + 3 * u3 j) : ℕ) : ℤ) [ZMOD ((9 * q : ℕ) : ℤ)] := by
    intro j
    rw [hm j]
    have hm_m9 : m j ≡ ((m3 j + 3 * u3 j : ℕ) : ℤ) [ZMOD 9] := by
      have h0 : 0 ≤ m j % 3 := Int.emod_nonneg _ (by norm_num)
      have h1 : 0 ≤ (m j / 3) % 3 := Int.emod_nonneg _ (by norm_num)
      have hc1 : (m3 j : ℤ) = m j % 3 := Int.toNat_of_nonneg h0
      have hc2 : (u3 j : ℤ) = (m j / 3) % 3 := Int.toNat_of_nonneg h1
      have hdiv1 : m j = 3 * (m j / 3) + m j % 3 := (Int.mul_ediv_add_emod (m j) 3).symm
      have hdiv2 : m j / 3 = 3 * ((m j / 3) / 3) + (m j / 3) % 3 :=
        (Int.mul_ediv_add_emod (m j / 3) 3).symm
      refine Int.modEq_iff_dvd.mpr ⟨-((m j / 3) / 3), ?_⟩
      push_cast; linarith
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm_m9
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast at hk ⊢; linear_combination (q : ℤ) * hk
  set idx3 := encodeTuple 3 m3
  have hidx3_lt : idx3 < 6561 := by simpa using encodeTuple_lt (by norm_num) m3 hm3_lt
  have hbit1 := testBit_or_and_full hidx3_lt hstage1
  rcases hbit1 with hcov3 | hlift3
  · rcases testBit_foldl_or_true _ idx3 ts3 0 hcov3 with h0 | ⟨T, _, hT⟩
    · simp at h0
    · have hgood := isBad_false_of_testBit_killMaskG (by norm_num) [0, 0, 0, 0, 0, 0, 0,
        0] hm3_lt hT
      obtain ⟨j, hj⟩ := hWF (3 * q) (by omega) (T : ℤ)
      have hb := Sieve567.isBad_eq_true_of_badAt (by omega) (hx_mod3q j) hj
      have hgj := hgood j
      have hget0 : ([0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD j.val 0 = 0 := by
        fin_cases j <;> rfl
      simp only [Nat.zero_add, hget0, Nat.one_mul] at hgj
      rw [hgj] at hb
      exact Bool.false_ne_true hb
  · rcases testBit_foldl_or_true _ idx3 lifts (1 <<< encodeListVec 3 8 div3Vec) hlift3 with
      hdivBit | ⟨⟨m3L, ts9⟩, hmem, hbitL⟩
    · rw [testBit_bit] at hdivBit
      have hm3_eq : m3 = fun j : Fin 8 => div3Vec.getD j.val 0 :=
        encodeTuple_inj (by norm_num) hm3_lt (fun j => (hdivAll j.val j.isLt).1) hdivBit.symm
      apply hndiv3
      intro j
      have hmod0 : ((j.val + 1) + q * m3 j) % 3 = 0 := by
        rw [congrFun hm3_eq j]; exact (hdivAll j.val j.isLt).2
      have h3_3q : (3 : ℤ) ∣ ((3 * q : ℕ) : ℤ) := ⟨q, by push_cast; ring⟩
      have hx3 : x j ≡ (((j.val + 1) + q * m3 j : ℕ) : ℤ) [ZMOD 3] :=
        Int.ModEq.of_dvd h3_3q (hx_mod3q j)
      have hr3 : (3 : ℤ) ∣ (((j.val + 1) + q * m3 j : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hmod0)
      exact Int.modEq_zero_iff_dvd.mp (hx3.trans (Int.modEq_zero_iff_dvd.mpr hr3))
    · rw [testBit_bit] at hbitL
      obtain ⟨⟨hm3Len, hm3Lt⟩, hcov9⟩ := hstage2 (m3L, ts9) hmem
      have hm3L_lt_fin : ∀ j : Fin 8, m3L.getD j.val 0 < 3 := by
        intro j
        have hj : j.val < m3L.length := by rw [hm3Len]; exact j.isLt
        rw [List.getD_eq_getElem _ _ hj]
        exact hm3Lt _ (List.getElem_mem hj)
      have hm3_eq : m3 = fun j : Fin 8 => m3L.getD j.val 0 :=
        encodeTuple_inj (by norm_num) hm3_lt hm3L_lt_fin hbitL.symm
      set idx9 := encodeTuple 3 u3
      have hidx9_lt : idx9 < 6561 := by simpa using encodeTuple_lt (by norm_num) u3 hu3_lt
      have hbit9 := testBit_and_full hidx9_lt hcov9
      rcases testBit_foldl_or_true _ idx9 ts9 0 hbit9 with h0 | ⟨T, _, hT⟩
      · simp at h0
      · have hgood := isBad_false_of_testBit_killMaskG (by norm_num) m3L hu3_lt hT
        obtain ⟨j, hj⟩ := hWF (9 * q) (by omega) (T : ℤ)
        have hb := Sieve567.isBad_eq_true_of_badAt (by omega) (hx_mod9q j) hj
        have hgj := hgood j
        simp only [Nat.zero_add, ← congrFun hm3_eq j] at hgj
        rw [hgj] at hb
        exact Bool.false_ne_true hb

/-! ## §4  `K = 9` (`N = 10 = 2 · 5`) Mod-`2` × Mod-`5` CRT Checker & Soundness -/

private theorem testBit_prefix125Mask {q T p : ℕ}
    (ht : Nat.testBit (prefix125Mask q T) p = true) :
    Sieve567.isBad 9 (5 * q) (1 + q * (p % 5)) T = false ∧
    Sieve567.isBad 9 (5 * q) (2 + q * ((p / 5) % 5)) T = false ∧
    Sieve567.isBad 9 (5 * q) (3 + q * (p / 25)) T = false := by
  unfold prefix125Mask at ht
  have haux : ∀ (l : List ℕ) (acc : ℕ),
      Nat.testBit (l.foldl (fun acc r =>
        if !Sieve567.isBad 9 (5 * q) (1 + q * (r % 5)) T &&
           !Sieve567.isBad 9 (5 * q) (2 + q * ((r / 5) % 5)) T &&
           !Sieve567.isBad 9 (5 * q) (3 + q * (r / 25)) T then
          acc ||| (1 <<< r)
        else acc) acc) p = true →
      Nat.testBit acc p = true ∨
        (Sieve567.isBad 9 (5 * q) (1 + q * (p % 5)) T = false ∧
         Sieve567.isBad 9 (5 * q) (2 + q * ((p / 5) % 5)) T = false ∧
         Sieve567.isBad 9 (5 * q) (3 + q * (p / 25)) T = false) := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons r rs ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      rcases ih _ h with hacc | hok
      · by_cases hc : (!Sieve567.isBad 9 (5 * q) (1 + q * (r % 5)) T &&
            !Sieve567.isBad 9 (5 * q) (2 + q * ((r / 5) % 5)) T &&
            !Sieve567.isBad 9 (5 * q) (3 + q * (r / 25)) T) = true
        · simp only [hc, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_bit] at hacc
          rcases hacc with h0 | rfl
          · exact Or.inl h0
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            exact Or.inr ⟨hc.1.1, hc.1.2, hc.2⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hacc
          exact Or.inl hacc
      · exact Or.inr hok
  rcases haux (List.range 125) 0 ht with h0 | hok
  · simp at h0
  · exact hok

private theorem checkCRTList_mem {q : ℕ} :
    ∀ (pairs : List (List ℕ × List ℕ)) (wits : List ℕ),
      checkCRTList q pairs wits = true →
      ∀ pr ∈ pairs, ∃ T10 : ℕ,
        let m10 : List ℕ := (List.range 9).map fun a => (5 * pr.1.getD a 0 + 6 * pr.2.getD a 0) % 10
        if T10 == 0 then
          (((List.range 9).filter fun a => ((a + 1) + q * m10.getD a 0) % 2 != 0).length ≤ 1) ∨
          (((List.range 9).filter fun a => ((a + 1) + q * m10.getD a 0) % 5 != 0).length ≤ 1)
        else
          ∀ a < 9, Sieve567.isBad 9 (10 * q) ((a + 1) + q * m10.getD a 0) T10 = false
  | [], [], _, _, hmem => by simp at hmem
  | [], _ :: _, h, _, _ => by simp [checkCRTList] at h
  | _ :: _, [], h, _, _ => by simp [checkCRTList] at h
  | (m2, m5) :: rest, T10 :: ts, h, pr, hmem => by
    simp only [checkCRTList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hrest
    · refine ⟨T10, ?_⟩
      dsimp only
      by_cases hT0 : T10 == 0
      · simp only [hT0, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
        exact h.1
      · simp only [hT0, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range,
          Bool.not_eq_true'] at h ⊢
        exact h.1
    · exact checkCRTList_mem rest ts h.2 pr hrest

private theorem filter_range_len_le_one_contra {n : ℕ} {P : ℕ → Bool}
    (hlen : ((List.range n).filter P).length ≤ 1)
    (hnot0 : ¬ ∀ j : Fin n, P j.val = false)
    (hnot1 : ∀ j₀ : Fin n, ¬ ∀ j : Fin n, j ≠ j₀ → P j.val = false) : False := by
  have hex : ∃ j₀ : Fin n, P j₀.val = true := by
    by_contra hall
    push Not at hall
    exact hnot0 fun j => Bool.eq_false_iff.mpr (hall j)
  obtain ⟨j₀, hj₀⟩ := hex
  have hex2 : ∃ j₁ : Fin n, j₁ ≠ j₀ ∧ P j₁.val = true := by
    by_contra hall
    push Not at hall
    exact hnot1 j₀ fun j hj => Bool.eq_false_iff.mpr (hall j hj)
  obtain ⟨j₁, hne, hj₁⟩ := hex2
  have hnodup : ((List.range n).filter P).Nodup := List.nodup_range.filter P
  have hm0 : j₀.val ∈ (List.range n).filter P :=
    List.mem_filter.mpr ⟨List.mem_range.mpr j₀.isLt, hj₀⟩
  have hm1 : j₁.val ∈ (List.range n).filter P :=
    List.mem_filter.mpr ⟨List.mem_range.mpr j₁.isLt, hj₁⟩
  have hval_ne : j₁.val ≠ j₀.val := fun h => hne (Fin.ext h)
  rcases hL : (List.range n).filter P with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · rw [hL] at hm0; simp at hm0
  · rw [hL] at hm0 hm1
    simp only [List.mem_singleton] at hm0 hm1
    exact hval_ne (hm1.trans hm0.symm)
  · rw [hL] at hlen
    simp only [List.length_cons] at hlen
    omega

/-- The residues at modulus five belong to the certified survivors. -/
private theorem residues_mem_survivors_five {q : ℕ} (hqPos : 0 < q)
    (ts5 : List ℕ) (surv5 : List (List ℕ)) (x : Fin 9 → ℤ) (m5 : Fin 9 → ℕ)
    (hm5_lt : ∀ j, m5 j < 5)
    (hsurv5_wf : ∀ m5L ∈ surv5, m5L.length = 9 ∧ ∀ v ∈ m5L, v < 5)
    (hWF : ∀ M : ℕ, 0 < M → WitnessFree 9 M x)
    (hx_mod5q : ∀ j : Fin 9, x j ≡ (((j.val + 1) + q * m5 j : ℕ) : ℤ)
      [ZMOD ((5 * q : ℕ) : ℤ)])
    (hcov5_all : ∀ p < 125,
      (((ts5.map fun T =>
          (prefix125Mask q T,
            killMaskG 9 (5 * q) q 5 6 ((1 <<< 15625) - 1) 3 1 T [0, 0, 0, 0, 0, 0]
              (mkPatTable 5 6))).foldl
          (fun acc (m125, km6) => if Nat.testBit m125 p then acc ||| km6 else acc) 0 |||
        surv5.foldl (fun acc m5 =>
          if m5.getD 0 0 + 5 * m5.getD 1 0 + 25 * m5.getD 2 0 == p then
            acc ||| (1 <<< encodeTuple 5 (fun i : Fin 6 => m5.getD (i.val + 3) 0))
          else acc) 0) &&& ((1 <<< 15625) - 1)) = (1 <<< 15625) - 1) :
    ∃ m5L ∈ surv5, ∀ j : Fin 9, m5 j = m5L.getD j.val 0 := by
  set p0 := m5 0 + 5 * m5 1 + 25 * m5 2
  have hp0_lt : p0 < 125 := by
    have := hm5_lt 0; have := hm5_lt 1; have := hm5_lt 2; dsimp [p0]; omega
  let m5Tail : Fin 6 → ℕ := fun i => m5 ⟨i.val + 3, by omega⟩
  have hm5Tail_lt : ∀ i, m5Tail i < 5 := fun i => hm5_lt _
  set idx6 := encodeTuple 5 m5Tail
  have hidx6_lt : idx6 < 15625 := by simpa using encodeTuple_lt (by norm_num) m5Tail hm5Tail_lt
  have hbit5 := testBit_or_and_full hidx6_lt (hcov5_all p0 hp0_lt)
  have hex_m5 : ∃ m5L ∈ surv5, ∀ j : Fin 9, m5 j = m5L.getD j.val 0 := by
    rcases hbit5 with hcov5 | hs5
    · exfalso
      have hfold_cov : ∀ (l : List ℕ) (acc : ℕ),
          Nat.testBit ((l.map fun T =>
            (prefix125Mask q T,
              killMaskG 9 (5 * q) q 5 6 ((1 <<< 15625) - 1) 3 1 T [0, 0, 0, 0, 0, 0]
                (mkPatTable 5 6))).foldl
            (fun acc (m125, km6) => if Nat.testBit m125 p0 then acc ||| km6 else acc) acc)
            idx6 = true →
          Nat.testBit acc idx6 = true ∨
            ∃ T ∈ l, Nat.testBit (prefix125Mask q T) p0 = true ∧
              Nat.testBit (killMaskG 9 (5 * q) q 5 6 ((1 <<< 15625) - 1) 3 1 T [0, 0, 0, 0, 0, 0]
                (mkPatTable 5 6)) idx6 = true := by
        intro l
        induction l with
        | nil => intro acc h; exact Or.inl h
        | cons T ts ih =>
          intro acc h
          simp only [List.map_cons, List.foldl_cons] at h
          rcases ih _ h with hacc | ⟨T', hT', h1, h2⟩
          · by_cases htb : Nat.testBit (prefix125Mask q T) p0 = true
            · simp only [htb, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc
              rcases hacc with h0 | hk
              · exact Or.inl h0
              · exact Or.inr ⟨T, List.mem_cons_self .., htb, hk⟩
            · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hacc
              exact Or.inl hacc
          · exact Or.inr ⟨T', List.mem_cons_of_mem _ hT', h1, h2⟩
      rcases hfold_cov ts5 0 hcov5 with h0 | ⟨T, _, hp_ok, hk_ok⟩
      · simp at h0
      · obtain ⟨hg0, hg1, hg2⟩ := testBit_prefix125Mask hp_ok
        have hgood6 := isBad_false_of_testBit_killMaskG (by norm_num)
          [0, 0, 0, 0, 0, 0] hm5Tail_lt hk_ok
        obtain ⟨j, hj⟩ := hWF (5 * q) (by omega) (T : ℤ)
        have hb := Sieve567.isBad_eq_true_of_badAt (by omega) (hx_mod5q j) hj
        have hp0_0 : p0 % 5 = m5 0 := by have := hm5_lt 0; dsimp [p0]; omega
        have hp0_1 : (p0 / 5) % 5 = m5 1 := by
          have := hm5_lt 0; have := hm5_lt 1; dsimp [p0]; omega
        have hp0_2 : p0 / 25 = m5 2 := by
          have := hm5_lt 0; have := hm5_lt 1; have := hm5_lt 2; dsimp [p0]; omega
        rw [hp0_0] at hg0; rw [hp0_1] at hg1; rw [hp0_2] at hg2
        by_cases hj3 : j.val < 3
        · rcases j with ⟨_ | _ | _ | j', hjlt⟩
          · change Sieve567.isBad 9 (5 * q) (1 + q * m5 0) T = true at hb
            rw [hg0] at hb; exact Bool.false_ne_true hb
          · change Sieve567.isBad 9 (5 * q) (2 + q * m5 1) T = true at hb
            rw [hg1] at hb; exact Bool.false_ne_true hb
          · change Sieve567.isBad 9 (5 * q) (3 + q * m5 2) T = true at hb
            rw [hg2] at hb; exact Bool.false_ne_true hb
          · simp at hj3; omega
        · let a6 : Fin 6 := ⟨j.val - 3, by omega⟩
          have hg_a := hgood6 a6
          have hget0 : ([0, 0, 0, 0, 0, 0] : List ℕ).getD a6.val 0 = 0 := by
            have ha6_lt : a6.val < 6 := a6.isLt
            interval_cases a6.val <;> rfl
          have hcoord : 3 + a6.val + 1 = j.val + 1 := by dsimp [a6]; omega
          have htail_j : m5Tail a6 = m5 j := by
            dsimp [m5Tail, a6]; congr 1; ext; dsimp; omega
          rw [hget0, Nat.zero_add, Nat.one_mul, hcoord, htail_j] at hg_a
          rw [hg_a] at hb
          exact Bool.false_ne_true hb
    · have hfold_s5 : ∀ (l : List (List ℕ)) (acc : ℕ),
          Nat.testBit (l.foldl (fun acc m5L =>
            if m5L.getD 0 0 + 5 * m5L.getD 1 0 + 25 * m5L.getD 2 0 == p0 then
              acc ||| (1 <<< encodeTuple 5 (fun i : Fin 6 => m5L.getD (i.val + 3) 0))
            else acc) acc) idx6 = true →
          Nat.testBit acc idx6 = true ∨
            ∃ m5L ∈ l,
              m5L.getD 0 0 + 5 * m5L.getD 1 0 + 25 * m5L.getD 2 0 = p0 ∧
              encodeTuple 5 (fun i : Fin 6 => m5L.getD (i.val + 3) 0) = idx6 := by
        intro l
        induction l with
        | nil => intro acc h; exact Or.inl h
        | cons m5L ls ih =>
          intro acc h
          simp only [List.foldl_cons] at h
          rcases ih _ h with hacc | ⟨m5', hm', h1, h2⟩
          · by_cases hpeq : (m5L.getD 0 0 + 5 * m5L.getD 1 0 + 25 * m5L.getD 2 0 == p0) = true
            · simp only [hpeq, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_bit] at hacc
              rcases hacc with h0 | heq6
              · exact Or.inl h0
              · rw [beq_iff_eq] at hpeq
                exact Or.inr ⟨m5L, List.mem_cons_self .., hpeq, heq6⟩
            · simp only [hpeq, Bool.false_eq_true, ↓reduceIte] at hacc
              exact Or.inl hacc
          · exact Or.inr ⟨m5', List.mem_cons_of_mem _ hm', h1, h2⟩
      rcases hfold_s5 surv5 0 hs5 with h0 | ⟨m5L, hm5_mem, hpeq, heq6⟩
      · simp at h0
      · obtain ⟨hlen5, hlt5⟩ := hsurv5_wf m5L hm5_mem
        have hm5L_lt : ∀ j : Fin 9, m5L.getD j.val 0 < 5 := fun j => by
          have hj : j.val < m5L.length := by rw [hlen5]; exact j.isLt
          rw [List.getD_eq_getElem _ _ hj]; exact hlt5 _ (List.getElem_mem hj)
        have htail_eq := encodeTuple_inj (by norm_num) (fun i : Fin 6 => hm5L_lt ⟨i.val + 3,
          by omega⟩)
          hm5Tail_lt heq6
        refine ⟨m5L, hm5_mem, fun j => ?_⟩
        have hl0 := hm5L_lt 0; have hl1 := hm5L_lt 1; have hl2 := hm5L_lt 2
        have hr0 := hm5_lt 0; have hr1 := hm5_lt 1; have hr2 := hm5_lt 2
        change m5L.getD 0 0 < 5 at hl0
        change m5L.getD 1 0 < 5 at hl1
        change m5L.getD 2 0 < 5 at hl2
        by_cases hj3 : j.val < 3
        · rcases j with ⟨_ | _ | _ | j', hjlt⟩
          · change m5 0 = m5L.getD 0 0; dsimp [p0] at hpeq; omega
          · change m5 1 = m5L.getD 1 0; dsimp [p0] at hpeq; omega
          · change m5 2 = m5L.getD 2 0; dsimp [p0] at hpeq; omega
          · simp at hj3; omega
        · have h6 := congrFun htail_eq ⟨j.val - 3, by omega⟩
          dsimp [m5Tail] at h6
          let j' : Fin 9 := ⟨j.val - 3 + 3, by omega⟩
          have hj'_eq : j' = j := Fin.ext (by dsimp [j']; omega)
          have hsub : j.val - 3 + 3 = j.val := by omega
          change m5L.getD (j.val - 3 + 3) 0 = m5 j' at h6
          rw [hj'_eq, hsub] at h6
          exact h6.symm
  exact hex_m5

theorem tight9_contra_of_check {q : ℕ} (hq : q.Prime) (hqK : 10 < q) (H9 : HypH 9)
    {ts2 : List ℕ} {surv2 : List (List ℕ)} {ts5 : List ℕ} {surv5 : List (List ℕ)}
    {crtWits : List ℕ}
    (hchk : checkTight9Prime q ts2 surv2 ts5 surv5 crtWits = true)
    {v : Fin 9 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (hlift : IsTightLift 9 q (fun i => (v i : ℤ))) : False := by
  obtain ⟨x, m, hm, hWF, hpProp⟩ := tight_lift_normalized hq hqK H9 hv hprim hlift
  obtain ⟨hndiv2, hndiv2_1⟩ := hpProp 2 Nat.prime_two (by decide) (by decide)
  obtain ⟨hndiv5, hndiv5_1⟩ := hpProp 5 (by decide) (by decide) (by decide)
  unfold checkTight9Prime at hchk
  obtain ⟨hchk12, hcrt⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hok2, hok5⟩ := Bool.and_eq_true_iff.mp hchk12
  obtain ⟨hcov2_b, hsurv2_b⟩ := Bool.and_eq_true_iff.mp hok2
  have hcov2_eq := beq_iff_eq.mp hcov2_b
  have hsurv2_wf : ∀ m2L ∈ surv2, m2L.length = 9 ∧ ∀ v ∈ m2L, v < 2 := by
    simpa [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] using hsurv2_b
  obtain ⟨hsurv5_b, hcov5_b⟩ := Bool.and_eq_true_iff.mp hok5
  have hsurv5_wf : ∀ m5L ∈ surv5, m5L.length = 9 ∧ ∀ v ∈ m5L, v < 5 := by
    simpa [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] using hsurv5_b
  have hcov5_all : ∀ p < 125,
      (((ts5.map fun T =>
          (prefix125Mask q T,
            killMaskG 9 (5 * q) q 5 6 ((1 <<< 15625) - 1) 3 1 T [0, 0, 0, 0, 0, 0]
              (mkPatTable 5 6))).foldl
          (fun acc (m125, km6) => if Nat.testBit m125 p then acc ||| km6 else acc) 0 |||
        surv5.foldl (fun acc m5 =>
          if m5.getD 0 0 + 5 * m5.getD 1 0 + 25 * m5.getD 2 0 == p then
            acc ||| (1 <<< encodeTuple 5 (fun i : Fin 6 => m5.getD (i.val + 3) 0))
          else acc) 0) &&& ((1 <<< 15625) - 1)) = (1 <<< 15625) - 1 := by
    intro p hp
    have hall := List.all_eq_true.mp hcov5_b p (List.mem_range.mpr hp)
    exact beq_iff_eq.mp hall
  let m10 : Fin 9 → ℕ := fun j => (m j % 10).toNat
  have hm10_lt : ∀ j, m10 j < 10 := fun j => by
    have h0 : 0 ≤ m j % 10 := Int.emod_nonneg _ (by norm_num)
    have h1 : m j % 10 < 10 := Int.emod_lt_of_pos _ (by norm_num)
    dsimp [m10]; omega
  let m2 : Fin 9 → ℕ := fun j => m10 j % 2
  let m5 : Fin 9 → ℕ := fun j => m10 j % 5
  have hm2_lt : ∀ j, m2 j < 2 := fun j => Nat.mod_lt _ (by norm_num)
  have hm5_lt : ∀ j, m5 j < 5 := fun j => Nat.mod_lt _ (by norm_num)
  have hx_mod10q : ∀ j : Fin 9,
      x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD ((10 * q : ℕ) : ℤ)] := by
    intro j
    rw [hm j]
    have hm_m10 : m j ≡ (m10 j : ℤ) [ZMOD 10] := by
      change m j % 10 = (m10 j : ℤ) % 10
      have h0 : 0 ≤ m j % 10 := Int.emod_nonneg _ (by norm_num)
      dsimp [m10]; rw [Int.toNat_of_nonneg h0, Int.emod_emod]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm_m10
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast; linear_combination (q : ℤ) * hk
  have hx_mod2q : ∀ j : Fin 9,
      x j ≡ (((j.val + 1) + q * m2 j : ℕ) : ℤ) [ZMOD ((2 * q : ℕ) : ℤ)] := by
    intro j
    have h1 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD ((2 * q : ℕ) : ℤ)] :=
      Int.ModEq.of_dvd ⟨5, by push_cast; ring⟩ (hx_mod10q j)
    set k2 : ℕ := m10 j / 2
    have hdiv : (m10 j : ℤ) = 2 * (k2 : ℤ) + (m2 j : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (m10 j) 2).symm
    refine h1.trans (Int.modEq_iff_dvd.mpr ⟨-(k2 : ℤ), ?_⟩)
    push_cast; linear_combination -(q : ℤ) * hdiv
  have hx_mod5q : ∀ j : Fin 9,
      x j ≡ (((j.val + 1) + q * m5 j : ℕ) : ℤ) [ZMOD ((5 * q : ℕ) : ℤ)] := by
    intro j
    have h1 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD ((5 * q : ℕ) : ℤ)] :=
      Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ (hx_mod10q j)
    set k5 : ℕ := m10 j / 5
    have hdiv : (m10 j : ℤ) = 5 * (k5 : ℤ) + (m5 j : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (m10 j) 5).symm
    refine h1.trans (Int.modEq_iff_dvd.mpr ⟨-(k5 : ℤ), ?_⟩)
    push_cast; linear_combination -(q : ℤ) * hdiv
  -- Step 1: `m2` matches some `m2L ∈ surv2`:
  set idx2 := encodeTuple 2 m2
  have hidx2_lt : idx2 < 512 := by simpa using encodeTuple_lt (by norm_num) m2 hm2_lt
  have hbit2 := testBit_or_and_full hidx2_lt hcov2_eq
  have hex_m2 : ∃ m2L ∈ surv2, ∀ j : Fin 9, m2 j = m2L.getD j.val 0 := by
    rcases hbit2 with hcov2 | hs2
    · exfalso
      rcases testBit_foldl_or_true _ idx2 ts2 0 hcov2 with h0 | ⟨T, _, hT⟩
      · simp at h0
      · have hgood := isBad_false_of_testBit_killMaskG (by norm_num)
          [0, 0, 0, 0, 0, 0, 0, 0, 0] hm2_lt hT
        obtain ⟨j, hj⟩ := hWF (2 * q) (by omega) (T : ℤ)
        have hb := Sieve567.isBad_eq_true_of_badAt (by omega) (hx_mod2q j) hj
        have hgj := hgood j
        have hget0 : ([0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD j.val 0 = 0 := by
          fin_cases j <;> rfl
        simp only [Nat.zero_add, hget0, Nat.one_mul] at hgj
        rw [hgj] at hb
        exact Bool.false_ne_true hb
    · rcases testBit_foldl_or_true _ idx2 surv2 0 hs2 with h0 | ⟨m2L, hm2_mem, hbitL⟩
      · simp at h0
      · rw [testBit_bit] at hbitL
        obtain ⟨hlen2, hlt2⟩ := hsurv2_wf m2L hm2_mem
        have hm2L_lt : ∀ j : Fin 9, m2L.getD j.val 0 < 2 := fun j => by
          have hj : j.val < m2L.length := by rw [hlen2]; exact j.isLt
          rw [List.getD_eq_getElem _ _ hj]; exact hlt2 _ (List.getElem_mem hj)
        have heq := encodeTuple_inj (by norm_num) hm2_lt hm2L_lt hbitL.symm
        exact ⟨m2L, hm2_mem, fun j => congrFun heq j⟩
  obtain ⟨m2L, hm2_mem, hm2_eq⟩ := hex_m2
  obtain ⟨m5L, hm5_mem, hm5_eq⟩ :=
    residues_mem_survivors_five hq.pos ts5 surv5 x m5 hm5_lt hsurv5_wf hWF
      hx_mod5q hcov5_all
  -- Step 3: CRT pair `(m2L, m5L)` closes `m10`!
  have hpair_mem : (m2L, m5L) ∈ (surv2.flatMap fun a => surv5.map fun b => (a, b)) :=
    List.mem_flatMap.mpr ⟨m2L, hm2_mem, List.mem_map.mpr ⟨m5L, hm5_mem, rfl⟩⟩
  obtain ⟨T10, hT10⟩ := checkCRTList_mem _ _ hcrt (m2L, m5L) hpair_mem
  dsimp only at hT10
  set m10L : List ℕ := (List.range 9).map fun a => (5 * m2L.getD a 0 + 6 * m5L.getD a 0) % 10
  have hm10_eq : ∀ j : Fin 9, m10L.getD j.val 0 = m10 j := by
    intro j
    dsimp only [m10L]
    have ha_len : j.val < ((List.range 9).map fun a => (5 * m2L.getD a 0 + 6 * m5L.getD a 0) %
      10).length := by
      simp
    rw [List.getD_eq_getElem _ _ ha_len, List.getElem_map, List.getElem_range,
      ← hm2_eq j, ← hm5_eq j]
    dsimp only [m2, m5]
    have hlt := hm10_lt j
    omega
  by_cases hT0 : T10 == 0
  · simp only [hT0, ↓reduceIte] at hT10
    rcases hT10 with hle2 | hle5
    · apply filter_range_len_le_one_contra hle2
      · intro hall
        apply hndiv2; intro j
        have hf := hall j
        simp only [hm10_eq j, bne_eq_false_iff_eq] at hf
        have hx2 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD 2] :=
          Int.ModEq.of_dvd ⟨5 * q, by push_cast; ring⟩ (hx_mod10q j)
        have hr2 : (2 : ℤ) ∣ (((j.val + 1) + q * m10 j : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hf)
        exact Int.modEq_zero_iff_dvd.mp (hx2.trans (Int.modEq_zero_iff_dvd.mpr hr2))
      · intro j₀ hall
        apply hndiv2_1 j₀; intro j hj
        have hf := hall j hj
        simp only [hm10_eq j, bne_eq_false_iff_eq] at hf
        have hx2 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD 2] :=
          Int.ModEq.of_dvd ⟨5 * q, by push_cast; ring⟩ (hx_mod10q j)
        have hr2 : (2 : ℤ) ∣ (((j.val + 1) + q * m10 j : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hf)
        exact Int.modEq_zero_iff_dvd.mp (hx2.trans (Int.modEq_zero_iff_dvd.mpr hr2))
    · apply filter_range_len_le_one_contra hle5
      · intro hall
        apply hndiv5; intro j
        have hf := hall j
        simp only [hm10_eq j, bne_eq_false_iff_eq] at hf
        have hx5 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD 5] :=
          Int.ModEq.of_dvd ⟨2 * q, by push_cast; ring⟩ (hx_mod10q j)
        have hr5 : (5 : ℤ) ∣ (((j.val + 1) + q * m10 j : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hf)
        exact Int.modEq_zero_iff_dvd.mp (hx5.trans (Int.modEq_zero_iff_dvd.mpr hr5))
      · intro j₀ hall
        apply hndiv5_1 j₀; intro j hj
        have hf := hall j hj
        simp only [hm10_eq j, bne_eq_false_iff_eq] at hf
        have hx5 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD 5] :=
          Int.ModEq.of_dvd ⟨2 * q, by push_cast; ring⟩ (hx_mod10q j)
        have hr5 : (5 : ℤ) ∣ (((j.val + 1) + q * m10 j : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hf)
        exact Int.modEq_zero_iff_dvd.mp (hx5.trans (Int.modEq_zero_iff_dvd.mpr hr5))
  · simp only [hT0, Bool.false_eq_true, ↓reduceIte] at hT10
    obtain ⟨j, hj⟩ := hWF (10 * q) (by omega) (T10 : ℤ)
    have hb := Sieve567.isBad_eq_true_of_badAt (by omega) (hx_mod10q j) hj
    have hgj := hT10 j.val j.isLt
    change Sieve567.isBad 9 (10 * q) ((j.val + 1) + q * m10L.getD j.val 0) T10 = false at hgj
    rw [hm10_eq j] at hgj
    rw [hgj] at hb
    exact Bool.false_ne_true hb

end Tight89

/-- Tight-orbit contradiction for every prime `q ∈ P8` (`K = 8`). -/
theorem tight_contra_P8 {q : ℕ} (hq : q ∈ P8) (H8 : HypH 8)
    {v : Fin 8 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (hlift : IsTightLift 8 q (fun i => (v i : ℤ))) : False := by
  have hqp : q.Prime := P8_prime q hq
  simp only [P8, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p67 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p71 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p73 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p79 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p83 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p89 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p97 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p101 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p103 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p107 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p109 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p113 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p127 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p131 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p137 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p139 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p149 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p151 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p157 hv hprim hlift

/-- Tight-orbit contradiction for every prime `q ∈ P9` (`K = 9`). -/
theorem tight_contra_P9 {q : ℕ} (hq : q ∈ P9) (H9 : HypH 9)
    {v : Fin 9 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (hlift : IsTightLift 9 q (fun i => (v i : ℤ))) : False := by
  have hqp : q.Prime := P9_prime q hq
  simp only [P9, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p83 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p89 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p97 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p101 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p103 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p107 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p109 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p113 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p127 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p131 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p137 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p139 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p149 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p151 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p157 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p163 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p167 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p173 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p179 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p181 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p191 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p193 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p197 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p199 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p211 hv hprim hlift

end LonelyRunner
