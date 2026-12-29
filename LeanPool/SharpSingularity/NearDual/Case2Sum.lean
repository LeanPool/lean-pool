/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.Case2
public import LeanPool.SharpSingularity.NearDual.NearReduce
public import LeanPool.SharpSingularity.TypeSum.Twist3
public import LeanPool.SharpSingularity.TypeSum.Params
public import LeanPool.SharpSingularity.NearDual.NearExp

/-!
# Long deviations in degree three, case `j₀ + j_H < s/20`: the summed bound

For a support `S` with `20 (|Z| + |H|) < |S|`, the per-support quantities `W2`, `W1` of the
near-dual sums are bounded by the deterministic count of `Case2.lean`: the `r`-kernel words
live on `Z` (at most `r^{|Z|}` of them), the component supports `Sp ⊇ S \ Z ⊇ J ∪ H` number
at most `2^{|S|}`, and `case2_bound` controls each `Sp`.

With the degree-three parameters (`p ≈ n^{0.49}`, `r ≈ B n^{0.01}`, `cap = ⌊n^{0.99}⌋`) and
`s > sZero n = ⌊n^{0.99}/10⌋`, each size-`s` contribution is at most `2 n^{-s/100}`, so the
whole long-deviation sum in this case is superpolynomially small, uniformly in the matrix.
Exponents are handled through `t = n^{1/2000}`, in which all of them are integers.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix Filter Topology

variable {n : ℕ}

/-! ### Per-support bounds -/

theorem wsupp_eq_iff {m : ℕ} {z : Fin n → ZMod m} {Sp : Finset (Fin n)} :
    wsupp z = Sp ↔ ∀ i, z i ≠ 0 ↔ i ∈ Sp := by
  simp only [Finset.ext_iff, mem_wsupp]

/-- `|Z| + |J| + |H| = |S|`. -/
theorem card_zjh (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) :
    (zSet A S).card + (jSet A S).card + (hSet A S).card = S.card := by
  unfold zSet jSet hSet
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
    card_eq_sum_ones]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

/-- Every column of `J` carries its own singleton row: `|J| ≤ m`. -/
theorem card_jSet_le_mCnt {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (S : Finset (Fin n)) :
    (jSet A S).card ≤ mCnt A S := by
  classical
  have hex : ∀ j ∈ jSet A S, ∃ i, SingAt A S i j := by
    intro j hj
    have h1 : hCnt A S j = 1 := (mem_filter.mp hj).2
    have : 0 < hCnt A S j := by omega
    unfold hCnt at this
    obtain ⟨i, hi⟩ := card_pos.mp this
    exact ⟨i, (mem_filter.mp hi).2⟩
  choose! g hg using hex
  refine card_le_card_of_injOn g (fun j hj => ?_) (fun j hj j' hj' he => ?_)
  · have := (hg j hj).2.1
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact this
  · have h1 := hg j hj
    have h2 := hg j' hj'
    rw [he] at h1
    obtain ⟨hjS, hrow, hij⟩ := h1
    obtain ⟨hj'S, _, hij'⟩ := h2
    obtain ⟨j0, _, _, h0⟩ := singleton_row hA hrow
    by_contra hne
    by_cases hj0 : j = j0
    · subst hj0
      have := h0 j' hj'S (Ne.symm hne)
      omega
    · have := h0 j hjS hj0
      omega

theorem pow_le_pow_of_le_one' {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {a b : ℕ} (h : a ≤ b) :
    ρ ^ b ≤ ρ ^ a := pow_le_pow_of_le_one h0 h1 h

/-- **Case 2, two primes, one support.** -/
theorem W2_case2_le {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {p r : ℕ} [Fact p.Prime]
    [NeZero r] (hp3 : 3 < p) (α : ZMod p) (hα : α ≠ 0) (f : (Fin n → ZMod p) → ℝ) {K ρ : ℝ}
    (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : ∀ v, v ≠ 0 → ‖fhat p f v‖ ≤ K * ρ ^ (wsupp v).card) (S : Finset (Fin n))
    (hJ : 1 ≤ (jSet A S).card) (U k : ℕ)
    (hk : 9 * k + 3 * U ≤ 3 * (S.card - (zSet A S).card) + 2 * (jSet A S).card) :
    W2 A r α f S ≤ (r : ℝ) ^ (zSet A S).card * 2 ^ S.card *
      (K * ((p : ℝ) ^ S.card * ρ ^ U +
        2 ^ (3 * S.card) * (p : ℝ) ^ (S.card - k) * ρ ^ (jSet A S).card)) := by
  classical
  set Q : ℝ := K * ((p : ℝ) ^ S.card * ρ ^ U +
    2 ^ (3 * S.card) * (p : ℝ) ^ (S.card - k) * ρ ^ (jSet A S).card) with hQ
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hQ0 : 0 ≤ Q := by positivity
  have hZS : zSet A S ⊆ S := filter_subset _ _
  have hm := card_jSet_le_mCnt hA S
  -- each inner term
  have hinner : ∀ zr ∈ univ.filter (fun zr : Fin n → ZMod r =>
      wsupp zr ⊆ S ∧ A.map (Int.cast : ℤ → ZMod r) *ᵥ zr = 0),
      ∀ Sp ∈ S.powerset.filter (fun Sp => S \ wsupp zr ⊆ Sp),
      ‖∑ zp ∈ univ.filter (fun zp : Fin n → ZMod p => wsupp zp = Sp),
        fhat p f (α • (A.map (Int.cast : ℤ → ZMod p) *ᵥ zp))‖ ≤ Q := by
    intro zr hzr Sp hSp
    obtain ⟨hzrS, hker⟩ := (mem_filter.mp hzr).2
    obtain ⟨hSpS, hcov⟩ := mem_filter.mp hSp
    have hSpS' : Sp ⊆ S := mem_powerset.mp hSpS
    have hzZ : wsupp zr ⊆ zSet A S := wsupp_subset_zSet hA hzrS hker
    have hSZ : S \ zSet A S ⊆ Sp := fun j hj => hcov (by
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨h1, fun h => h2 (hzZ h)⟩)
    have hJH : jSet A S ∪ hSet A S ⊆ Sp := by
      intro j hj
      refine hSZ (mem_sdiff.mpr ⟨?_, ?_⟩)
      · rcases mem_union.mp hj with h | h
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
      · intro hz
        have h0 : hCnt A S j = 0 := (mem_filter.mp hz).2
        rcases mem_union.mp hj with h | h
        · have := (mem_filter.mp h).2; omega
        · have := (mem_filter.mp h).2; omega
    have hcardSp : S.card - (zSet A S).card ≤ Sp.card := by
      rw [← card_sdiff_of_subset hZS]; exact card_le_card hSZ
    have hSpc : Sp.card ≤ S.card := card_le_card hSpS'
    have hfilt : (univ.filter fun zp : Fin n → ZMod p => wsupp zp = Sp) =
        univ.filter (fun z : Fin n → ZMod p => ∀ i, z i ≠ 0 ↔ i ∈ Sp) := by
      ext z; simp only [mem_filter, mem_univ, true_and, wsupp_eq_iff]
    have hc2 := case2_bound hA hp3 S Sp hSpS' hJH (by omega) (fhat p f) hK hρ0 hρ1
      (fun v hv => hf v hv) α hα U k (by omega)
    refine (norm_sum_le _ _).trans ?_
    rw [hfilt]
    refine hc2.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have h1 : (p : ℝ) ^ Sp.card ≤ (p : ℝ) ^ S.card := pow_le_pow_right₀ hp1 hSpc
    have h2 : (p : ℝ) ^ (Sp.card - k) ≤ (p : ℝ) ^ (S.card - k) :=
      pow_le_pow_right₀ hp1 (by omega)
    have h3 : ρ ^ mCnt A S ≤ ρ ^ (jSet A S).card := pow_le_pow_of_le_one hρ0 hρ1 hm
    have hU0 : 0 ≤ ρ ^ U := pow_nonneg hρ0 U
    have h20 : (0 : ℝ) ≤ 2 ^ (3 * S.card) := by positivity
    gcongr
  -- sum up
  unfold W2
  calc ∑ zr ∈ univ.filter (fun zr : Fin n → ZMod r =>
        wsupp zr ⊆ S ∧ A.map (Int.cast : ℤ → ZMod r) *ᵥ zr = 0),
        ∑ Sp ∈ S.powerset.filter (fun Sp => S \ wsupp zr ⊆ Sp),
          ‖∑ zp ∈ univ.filter (fun zp : Fin n → ZMod p => wsupp zp = Sp),
            fhat p f (α • (A.map (Int.cast : ℤ → ZMod p) *ᵥ zp))‖
      ≤ ∑ _zr ∈ univ.filter (fun zr : Fin n → ZMod r =>
          wsupp zr ⊆ S ∧ A.map (Int.cast : ℤ → ZMod r) *ᵥ zr = 0), (2 : ℝ) ^ S.card * Q := by
        refine sum_le_sum fun zr hzr => ?_
        refine (sum_le_sum fun Sp hSp => hinner zr hzr Sp hSp).trans ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hQ0
        have : ((S.powerset.filter fun Sp => S \ wsupp zr ⊆ Sp).card : ℝ) ≤ S.powerset.card := by
          exact_mod_cast card_filter_le _ _
        rwa [card_powerset, Nat.cast_pow, Nat.cast_two] at this
    _ ≤ (r : ℝ) ^ (zSet A S).card * ((2 : ℝ) ^ S.card * Q) := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsub : (univ.filter fun zr : Fin n → ZMod r =>
            wsupp zr ⊆ S ∧ A.map (Int.cast : ℤ → ZMod r) *ᵥ zr = 0) ⊆
            univ.filter fun zr : Fin n → ZMod r => wsupp zr ⊆ zSet A S := by
          intro zr hzr
          obtain ⟨h1, h2⟩ := (mem_filter.mp hzr).2
          exact mem_filter.mpr ⟨mem_univ _, wsupp_subset_zSet hA h1 h2⟩
        have := (card_le_card hsub).trans (card_wsupp_subset_le (m := r) (zSet A S))
        exact_mod_cast this
    _ = _ := by ring

/-- **Case 2, one prime, one support.** -/
theorem W1_case2_le {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (f : (Fin n → ZMod p) → ℝ) {K ρ : ℝ}
    (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : ∀ v, v ≠ 0 → ‖fhat p f v‖ ≤ K * ρ ^ (wsupp v).card) (S : Finset (Fin n))
    (hJ : 1 ≤ (jSet A S).card) (U k : ℕ)
    (hk : 9 * k + 3 * U ≤ 3 * (S.card - (zSet A S).card) + 2 * (jSet A S).card) :
    W1 A f S ≤ K * ((p : ℝ) ^ S.card * ρ ^ U +
        2 ^ (3 * S.card) * (p : ℝ) ^ (S.card - k) * ρ ^ (jSet A S).card) := by
  classical
  have hm := card_jSet_le_mCnt hA S
  have hJH : jSet A S ∪ hSet A S ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hfilt : (univ.filter fun zp : Fin n → ZMod p => wsupp zp = S) =
      univ.filter (fun z : Fin n → ZMod p => ∀ i, z i ≠ 0 ↔ i ∈ S) := by
    ext z; simp only [mem_filter, mem_univ, true_and, wsupp_eq_iff]
  have hc2 := case2_bound hA hp3 S S subset_rfl hJH (by omega) (fhat p f) hK hρ0 hρ1
    (fun v hv => hf v hv) 1 one_ne_zero U k (by omega)
  simp only [one_smul] at hc2
  unfold W1
  refine (norm_sum_le _ _).trans ?_
  rw [hfilt]
  refine hc2.trans (mul_le_mul_of_nonneg_left ?_ hK)
  have h3 : ρ ^ mCnt A S ≤ ρ ^ (jSet A S).card := pow_le_pow_of_le_one hρ0 hρ1 hm
  have hU0 : 0 ≤ ρ ^ U := pow_nonneg hρ0 U
  gcongr

/-! ### The size-`s` numerics -/

/-- `X := ch · r^{⌊s/20⌋} · 2^s · Kf ≤ (20 e² B')^s t^{21 s}`. -/
theorem prefactor_le {t B' : ℝ} (ht : 1 ≤ t) (hB' : 1 ≤ B') {s : ℕ} {r Kf ch : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ B' * t ^ 20) (hK0 : 0 ≤ Kf) (hK : Kf ≤ Real.exp 1 ^ s)
    (_hch0 : 0 ≤ ch) (hch : ch ≤ (10 * Real.exp 1 * t ^ 20) ^ s) :
    ch * (r ^ (s / 20) * 2 ^ s) * Kf ≤ (20 * Real.exp 1 ^ 2 * B') ^ s * t ^ (21 * s) := by
  have ht0 : 0 ≤ t := by linarith
  have hr' : r ^ (s / 20) ≤ B' ^ s * t ^ s := by
    calc r ^ (s / 20) ≤ (B' * t ^ 20) ^ (s / 20) := pow_le_pow_left₀ hr0 hr _
      _ = B' ^ (s / 20) * t ^ (20 * (s / 20)) := by rw [mul_pow, ← pow_mul]
      _ ≤ B' ^ s * t ^ s := by
          gcongr
          all_goals omega
  calc ch * (r ^ (s / 20) * 2 ^ s) * Kf
      ≤ (10 * Real.exp 1 * t ^ 20) ^ s * ((B' ^ s * t ^ s) * 2 ^ s) * Real.exp 1 ^ s := by
        gcongr
    _ = (20 * Real.exp 1 ^ 2 * B') ^ s * t ^ (21 * s) := by
        rw [show 21 * s = 20 * s + s by ring, pow_add, pow_mul]
        rw [show (20 * Real.exp 1 ^ 2 * B') = 10 * Real.exp 1 * 2 * Real.exp 1 * B' by ring]
        simp only [mul_pow]
        ring

/-- The first branch: `p^s ρ^U t^{76 s} ≤ 16^s`. -/
theorem branch1_le {t : ℝ} (ht : 1 ≤ t) {s U : ℕ} {p ρ : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 4 * t ^ 980)
    (hρ0 : 0 ≤ ρ) (hρ : ρ * t ^ 960 ≤ 2) (hU : 1056 * s ≤ 960 * U) (hU2 : U ≤ 2 * s) :
    p ^ s * ρ ^ U * t ^ (76 * s) ≤ 16 ^ s := by
  have ht0 : 0 ≤ t := by linarith
  calc p ^ s * ρ ^ U * t ^ (76 * s) ≤ (4 * t ^ 980) ^ s * ρ ^ U * t ^ (76 * s) := by gcongr
    _ = 4 ^ s * (ρ ^ U * t ^ (1056 * s)) := by
        rw [mul_pow, ← pow_mul, show 1056 * s = 980 * s + 76 * s by ring, pow_add]; ring
    _ ≤ 4 ^ s * (ρ ^ U * t ^ (960 * U)) := by gcongr
    _ = 4 ^ s * (ρ * t ^ 960) ^ U := by rw [mul_pow, ← pow_mul]
    _ ≤ 4 ^ s * 2 ^ U := by gcongr
    _ ≤ 4 ^ s * 2 ^ (2 * s) := by gcongr; norm_num
    _ = 16 ^ s := by rw [pow_mul]; norm_num; rw [← mul_pow]; norm_num

/-- The second branch: `2^{3s} p^{s-k} ρ^j t^{76 s} ≤ 64^s`. -/
theorem branch2_le {t : ℝ} (ht : 1 ≤ t) {s j k : ℕ} {p ρ : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 4 * t ^ 980) (hρ0 : 0 ≤ ρ) (hρ : ρ * t ^ 960 ≤ 2)
    (hjk : 980 * (s - k) + 76 * s ≤ 960 * j) (hj : j ≤ s) :
    2 ^ (3 * s) * p ^ (s - k) * ρ ^ j * t ^ (76 * s) ≤ 64 ^ s := by
  have ht0 : 0 ≤ t := by linarith
  calc 2 ^ (3 * s) * p ^ (s - k) * ρ ^ j * t ^ (76 * s)
      ≤ 2 ^ (3 * s) * (4 * t ^ 980) ^ (s - k) * ρ ^ j * t ^ (76 * s) := by gcongr
    _ = 2 ^ (3 * s) * 4 ^ (s - k) * (ρ ^ j * t ^ (980 * (s - k) + 76 * s)) := by
        rw [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ 2 ^ (3 * s) * 4 ^ s * (ρ ^ j * t ^ (960 * j)) := by
        gcongr
        all_goals first | norm_num
    _ = 2 ^ (3 * s) * 4 ^ s * (ρ * t ^ 960) ^ j := by rw [mul_pow (ρ), ← pow_mul]
    _ ≤ 2 ^ (3 * s) * 4 ^ s * 2 ^ j := by gcongr
    _ ≤ 2 ^ (3 * s) * 4 ^ s * 2 ^ s := by gcongr; norm_num
    _ = 64 ^ s := by
        rw [pow_mul, ← mul_pow, ← mul_pow]; norm_num

/-- **The size-`s` bound**: `ch · Bnd · t^{55 s} ≤ 2 (1280 e² B')^s`. -/
theorem core_bound {t B' : ℝ} (ht : 1 ≤ t) (hB' : 1 ≤ B') {s U j k : ℕ} {p ρ r Kf ch : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 4 * t ^ 980) (hρ0 : 0 ≤ ρ) (hρ : ρ * t ^ 960 ≤ 2)
    (hr0 : 0 ≤ r) (hr : r ≤ B' * t ^ 20) (hK0 : 0 ≤ Kf) (hK : Kf ≤ Real.exp 1 ^ s)
    (hch0 : 0 ≤ ch) (hch : ch ≤ (10 * Real.exp 1 * t ^ 20) ^ s)
    (hU : 1056 * s ≤ 960 * U) (hU2 : U ≤ 2 * s) (hjk : 980 * (s - k) + 76 * s ≤ 960 * j)
    (hj : j ≤ s) :
    ch * (r ^ (s / 20) * 2 ^ s * (Kf * (p ^ s * ρ ^ U + 2 ^ (3 * s) * p ^ (s - k) * ρ ^ j))) *
        t ^ (55 * s) ≤ 2 * (1280 * Real.exp 1 ^ 2 * B') ^ s := by
  have ht0 : 0 ≤ t := by linarith
  have hX := prefactor_le ht hB' hr0 hr hK0 hK hch0 hch
  have h1 := branch1_le ht hp0 hp hρ0 hρ hU hU2
  have h2 := branch2_le ht hp0 hp hρ0 hρ hjk hj
  have hsum : (p ^ s * ρ ^ U + 2 ^ (3 * s) * p ^ (s - k) * ρ ^ j) * t ^ (76 * s) ≤ 2 * 64 ^ s := by
    have : (16 : ℝ) ^ s ≤ 64 ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
    nlinarith
  have hX0 : 0 ≤ ch * (r ^ (s / 20) * 2 ^ s) * Kf := by positivity
  have hS0 : 0 ≤ p ^ s * ρ ^ U + 2 ^ (3 * s) * p ^ (s - k) * ρ ^ j := by positivity
  calc ch * (r ^ (s / 20) * 2 ^ s * (Kf * (p ^ s * ρ ^ U + 2 ^ (3 * s) * p ^ (s - k) * ρ ^ j))) *
        t ^ (55 * s)
      = (ch * (r ^ (s / 20) * 2 ^ s) * Kf) *
          ((p ^ s * ρ ^ U + 2 ^ (3 * s) * p ^ (s - k) * ρ ^ j) * t ^ (55 * s)) := by ring
    _ ≤ ((20 * Real.exp 1 ^ 2 * B') ^ s * t ^ (21 * s)) *
          ((p ^ s * ρ ^ U + 2 ^ (3 * s) * p ^ (s - k) * ρ ^ j) * t ^ (55 * s)) := by
        gcongr
    _ = (20 * Real.exp 1 ^ 2 * B') ^ s *
          ((p ^ s * ρ ^ U + 2 ^ (3 * s) * p ^ (s - k) * ρ ^ j) * t ^ (76 * s)) := by
        rw [show 76 * s = 21 * s + 55 * s by ring, pow_add]; ring
    _ ≤ (20 * Real.exp 1 ^ 2 * B') ^ s * (2 * 64 ^ s) := by gcongr
    _ = 2 * ((20 * Real.exp 1 ^ 2 * B') * 64) ^ s
      := by rw [mul_pow (20 * Real.exp 1 ^ 2 * B')]; ring
    _ = 2 * (1280 * Real.exp 1 ^ 2 * B') ^ s := by congr 2; ring

/-! ### The degree-three parameters -/

/-- `t = n^{1/2000}`: all exponents below are integer powers of `t`. -/
noncomputable def tt (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2000)

theorem tt_pow (n k : ℕ) : tt n ^ k = (n : ℝ) ^ ((k : ℝ) / 2000) := by
  unfold tt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; ring

theorem tt_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tt n := by
  unfold tt; have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem one_le_tt {n : ℕ} (hn : 1 ≤ n) : 1 ≤ tt n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem tt_pow_2000 (n : ℕ) : tt n ^ 2000 = n := by
  rw [tt_pow]; norm_num

/-- The occupancy Fourier constant `(p+1)^L` of (13). -/
noncomputable def KfThree (n : ℕ) : ℝ := ((pThree n : ℝ) + 1) ^ (n / (capThree n + 1))

/-- The occupancy Fourier ratio `2L/p` of (13). -/
noncomputable def rhoThree (n : ℕ) : ℝ := ((2 * (n / (capThree n + 1)) : ℕ) : ℝ) / pThree n

theorem KfThree_nonneg (n : ℕ) : 0 ≤ KfThree n := by unfold KfThree; positivity

theorem rhoThree_nonneg (n : ℕ) : 0 ≤ rhoThree n := by unfold rhoThree; positivity

theorem pThree_le_tt {n : ℕ} (hn : 1 ≤ n) : (pThree n : ℝ) ≤ 4 * tt n ^ 980 := by
  have h := pThree_le n
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (49 / 100 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by
    norm_num)
  have : tt n ^ 980 = (n : ℝ) ^ (49 / 100 : ℝ) := by rw [tt_pow]; norm_num
  rw [this]; linarith

theorem tt_lt_pThree (n : ℕ) : tt n ^ 980 < pThree n := by
  have : tt n ^ 980 = (n : ℝ) ^ (49 / 100 : ℝ) := by rw [tt_pow]; norm_num
  rw [this]; exact pThree_gt n

/-- `L = ⌊n/(cap+1)⌋ ≤ n^{0.01} = t^{20}`. -/
theorem L_le_tt {n : ℕ} (hn : 1 ≤ n) : ((n / (capThree n + 1) : ℕ) : ℝ) ≤ tt n ^ 20 := by
  have ht := tt_pos hn
  have hc : tt n ^ 1980 < (capThree n : ℝ) + 1 := by
    have : tt n ^ 1980 = (n : ℝ) ^ (99 / 100 : ℝ) := by rw [tt_pow]; norm_num
    rw [this]; unfold capThree; exact Nat.lt_floor_add_one _
  have hc0 : (0 : ℝ) < (capThree n : ℝ) + 1 := by positivity
  refine (Nat.cast_div_le).trans ?_
  push_cast
  rw [div_le_iff₀ hc0]
  calc (n : ℝ) = tt n ^ 20 * tt n ^ 1980 := by rw [← pow_add, tt_pow_2000]
    _ ≤ tt n ^ 20 * ((capThree n : ℝ) + 1) := by gcongr

theorem rho_mul_le {n : ℕ} (hn : 1 ≤ n) : rhoThree n * tt n ^ 960 ≤ 2 := by
  have hp := tt_lt_pThree n
  have ht := tt_pos hn
  have hp0 : (0 : ℝ) < pThree n := pThree_pos n
  have hL := L_le_tt hn
  unfold rhoThree
  rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
  push_cast
  calc 2 * ((n / (capThree n + 1) : ℕ) : ℝ) * tt n ^ 960 ≤ 2 * tt n ^ 20 * tt n ^ 960 := by
        gcongr
    _ = 2 * tt n ^ 980 := by rw [mul_assoc, ← pow_add]
    _ ≤ 2 * pThree n := by linarith

theorem rThree_le_tt {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    (rThree B n : ℝ) ≤ (2 * B + 4) * tt n ^ 20 := by
  have hr := rThree_le (by linarith : (0 : ℝ) ≤ B) n
  have hp := tt_lt_pThree n
  have hp0 : (0 : ℝ) < pThree n := pThree_pos n
  have ht1 : 1 ≤ tt n ^ 20 := one_le_pow₀ (one_le_tt hn)
  have hsq : Real.sqrt n = tt n ^ 20 * tt n ^ 980 := by
    rw [← pow_add, tt_pow, Real.sqrt_eq_rpow]; norm_num
  have hdiv : B * Real.sqrt n / pThree n ≤ B * tt n ^ 20 := by
    rw [div_le_iff₀ hp0, hsq]
    have : 0 ≤ B * tt n ^ 20 := by positivity
    nlinarith
  nlinarith

/-- For `s > sZero n`: `t^{1980} < 10 s`. -/
theorem tt_lt_of_sZero {n s : ℕ} (hs : sZero n < s) : tt n ^ 1980 < 10 * s := by
  have : tt n ^ 1980 = (n : ℝ) ^ (99 / 100 : ℝ) := by rw [tt_pow]; norm_num
  rw [this]
  unfold sZero at hs
  have := Nat.lt_of_floor_lt hs
  linarith

theorem KfThree_le {n s : ℕ} (hn : 1 ≤ n) (h40 : 40 ≤ tt n ^ 980) (hs : sZero n < s) :
    KfThree n ≤ Real.exp 1 ^ s := by
  have hL := L_le_tt hn
  have hp := pThree_le_tt hn
  have ht := tt_pos hn
  have hts := tt_lt_of_sZero hs
  have hp0 : (0 : ℝ) ≤ pThree n := (pThree_pos n).le
  unfold KfThree
  rw [Real.exp_one_pow]
  calc ((pThree n : ℝ) + 1) ^ (n / (capThree n + 1))
      ≤ Real.exp (pThree n) ^ (n / (capThree n + 1)) := by
        gcongr; linarith [Real.add_one_le_exp (pThree n : ℝ)]
    _ = Real.exp (((n / (capThree n + 1) : ℕ) : ℝ) * pThree n) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp s := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : ((n / (capThree n + 1) : ℕ) : ℝ) * pThree n ≤ tt n ^ 20 * (4 * tt n ^ 980) := by
          gcongr
        have h2 : tt n ^ 20 * (4 * tt n ^ 980) * 10 ≤ tt n ^ 1980 := by
          have : tt n ^ 1980 = tt n ^ 980 * tt n ^ 1000 := by rw [← pow_add]
          have h3 : tt n ^ 20 * tt n ^ 980 = tt n ^ 1000 := by rw [← pow_add]
          have h4 : 0 ≤ tt n ^ 1000 := by positivity
          nlinarith
        linarith

theorem choose_le_tt {n s : ℕ} (hn : 1 ≤ n) (hs : sZero n < s) :
    (n.choose s : ℝ) ≤ (10 * Real.exp 1 * tt n ^ 20) ^ s := by
  have hs1 : 1 ≤ s := by omega
  have ht := tt_pos hn
  have hts := tt_lt_of_sZero hs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (choose_le_exp_div hn hs1).trans (pow_le_pow_left₀ (by positivity) ?_ s)
  rw [div_le_iff₀ (by positivity)]
  have : (n : ℝ) ≤ 10 * tt n ^ 20 * s := by
    calc (n : ℝ) = tt n ^ 20 * tt n ^ 1980 := by rw [← pow_add, tt_pow_2000]
      _ ≤ tt n ^ 20 * (10 * s) := by gcongr
      _ = 10 * tt n ^ 20 * s := by ring
  have he := Real.exp_pos 1
  have h' : 1 ≤ 10 * tt n ^ 20 * ((s : ℝ) / n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn0]; linarith
  nlinarith [mul_le_mul_of_nonneg_left h' he.le]

/-! ### Exponent bookkeeping -/

/-- `U ≈ 1.1 s`. -/
def Uc (s : ℕ) : ℕ := (11 * s + 9) / 10

/-- Lower bound `s - ⌊s/20⌋` for `|J|` in case 2. -/
def jc (s : ℕ) : ℕ := s - s / 20

/-- The rank deficit `k = ⌊(5j - 3U)/9⌋`. -/
def kc (s : ℕ) : ℕ := (5 * jc s - 3 * Uc s) / 9

theorem exps_ok {s : ℕ} (hs : 100 ≤ s) :
    1056 * s ≤ 960 * Uc s ∧ Uc s ≤ 2 * s ∧ 980 * (s - kc s) + 76 * s ≤ 960 * jc s ∧
      jc s ≤ s ∧ 9 * kc s + 3 * Uc s ≤ 5 * jc s ∧ 1 ≤ jc s := by
  unfold kc jc Uc; omega

/-- The size-`s` case-2 bound. -/
noncomputable def bnd (B : ℝ) (n s : ℕ) : ℝ :=
  (rThree B n : ℝ) ^ (s / 20) * 2 ^ s *
    (KfThree n * ((pThree n : ℝ) ^ s * rhoThree n ^ Uc s +
      2 ^ (3 * s) * (pThree n : ℝ) ^ (s - kc s) * rhoThree n ^ jc s))

theorem bnd_nonneg (B : ℝ) (n s : ℕ) : 0 ≤ bnd B n s := by
  have := KfThree_nonneg n
  have := rhoThree_nonneg n
  unfold bnd; positivity

/-- **Per size**: `C(n,s) · bnd ≤ 2 (t^{20})^{-s}` for large `n` and `s > sZero n`. -/
theorem choose_mul_bnd_le {B : ℝ} (hB : 1 ≤ B) {n s : ℕ} (hn : 1 ≤ n)
    (hbig : 1280 * Real.exp 1 ^ 2 * (2 * B + 4) + 40 ≤ tt n) (hs : sZero n < s)
    (hs100 : 100 ≤ s) :
    (n.choose s : ℝ) * bnd B n s ≤ 2 * (tt n ^ 20)⁻¹ ^ s := by
  have ht1 := one_le_tt hn
  have ht0 := tt_pos hn
  have hC0 : 0 < 1280 * Real.exp 1 ^ 2 * (2 * B + 4) := by positivity
  have htM : 1280 * Real.exp 1 ^ 2 * (2 * B + 4) ≤ tt n ^ 35 :=
    (by linarith : 1280 * Real.exp 1 ^ 2 * (2 * B + 4) ≤ tt n).trans
      (le_self_pow₀ ht1 (by norm_num))
  have h40 : 40 ≤ tt n ^ 980 :=
    (by linarith : (40 : ℝ) ≤ tt n).trans (le_self_pow₀ ht1 (by norm_num))
  obtain ⟨hU, hU2, hjk, hj, _, _⟩ := exps_ok hs100
  have h := core_bound (t := tt n) (B' := 2 * B + 4) ht1 (by linarith) (s := s) (U := Uc s)
    (j := jc s) (k := kc s) (pThree_pos n).le (pThree_le_tt hn) (rhoThree_nonneg n) (rho_mul_le hn)
    (Nat.cast_nonneg _) (rThree_le_tt hB hn) (KfThree_nonneg n) (KfThree_le hn h40 hs)
    (Nat.cast_nonneg _) (choose_le_tt hn hs) hU hU2 hjk hj
  have hpos : 0 < tt n ^ (55 * s) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc (n.choose s : ℝ) * bnd B n s * tt n ^ (55 * s) ≤ 2 * (1280 * Real.exp 1 ^ 2 * (2 * B + 4)) ^
    s := by
        unfold bnd; exact h
    _ ≤ 2 * (tt n ^ 35) ^ s := by gcongr
    _ = 2 * (tt n ^ 20)⁻¹ ^ s * tt n ^ (55 * s) := by
        rw [inv_pow, ← pow_mul, ← pow_mul, show 55 * s = 20 * s + 35 * s by ring, pow_add]
        field_simp

/-- Geometric tail: `∑_{s ∈ (a, b]} 2 x^s ≤ 4 x^{a+1}` for `0 ≤ x ≤ 1/2`. -/
theorem sum_Ioc_geom_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (a b : ℕ) :
    ∑ s ∈ Ioc a b, 2 * x ^ s ≤ 4 * x ^ (a + 1) := by
  have hI : Ioc a b = Ico (a + 1) (b + 1) := by
    ext s; simp only [mem_Ioc, mem_Ico]; omega
  rw [hI, sum_Ico_eq_sum_range]
  have : ∑ k ∈ range (b + 1 - (a + 1)), 2 * x ^ (a + 1 + k) =
      2 * x ^ (a + 1) * ∑ k ∈ range (b + 1 - (a + 1)), x ^ k := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => by rw [pow_add]; ring
  rw [this]
  have hg : ∑ k ∈ range (b + 1 - (a + 1)), x ^ k ≤ 2 :=
    (sum_le_sum fun k _ => pow_le_pow_left₀ hx0 hx k).trans (sum_geometric_two_le _)
  have : 0 ≤ 2 * x ^ (a + 1) := by positivity
  nlinarith

/-- The error sequence `4 (t^{20})^{-(sZero n + 1)}`. -/
noncomputable def case2Err (n : ℕ) : ℝ := 4 * (tt n ^ 20)⁻¹ ^ (sZero n + 1)

theorem tendsto_case2Err (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K * case2Err n) atTop (𝓝 0) := by
  have hs : ∀ᶠ n : ℕ in atTop, 100 * (K + 1) ≤ sZero n + 1 := by
    filter_upwards [eventually_rpow_gt (y := 99 / 100) (by norm_num) (10 * (100 * (K + 1) : ℕ))]
      with n hn
    unfold sZero
    have : ((100 * (K + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) / 10 := by
      rw [le_div_iff₀ (by norm_num)]; push_cast at hn ⊢; linarith
    have := Nat.le_floor this
    omega
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat 4))
  · unfold case2Err
    have : 0 ≤ (tt n ^ 20)⁻¹ := by unfold tt; positivity
    positivity
  · filter_upwards [hs, eventually_ge_atTop 1] with n hs hn
    have ht1 := one_le_tt hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    unfold case2Err
    have h1 : (1 : ℝ) ≤ tt n ^ 20 := one_le_pow₀ ht1
    have hpow : (n : ℝ) ^ (K + 1) ≤ (tt n ^ 20) ^ (sZero n + 1) := by
      calc (n : ℝ) ^ (K + 1) = (tt n ^ 20) ^ (100 * (K + 1)) := by
            rw [← pow_mul, ← tt_pow_2000, ← pow_mul]; ring_nf
        _ ≤ (tt n ^ 20) ^ (sZero n + 1) := pow_le_pow_right₀ h1 hs
    have hP : 0 < (tt n ^ 20) ^ (sZero n + 1) := by positivity
    rw [inv_pow]
    rw [show (n : ℝ) ^ K * (4 * ((tt n ^ 20) ^ (sZero n + 1))⁻¹) =
      4 * (n : ℝ) ^ K / (tt n ^ 20) ^ (sZero n + 1) by field_simp]
    rw [div_le_div_iff₀ hP hn0]
    calc 4 * (n : ℝ) ^ K * n = 4 * (n : ℝ) ^ (K + 1) := by ring
      _ ≤ 4 * (tt n ^ 20) ^ (sZero n + 1) := by gcongr

/-! ### Assembly -/

theorem eventually_sZero_ge (m : ℕ) : ∀ᶠ n : ℕ in atTop, m ≤ sZero n := by
  filter_upwards [eventually_rpow_gt (y := 99 / 100) (by norm_num) (10 * (m : ℝ))] with n hn
  unfold sZero
  have : (m : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) / 10 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  exact Nat.le_floor this

theorem tendsto_tt : Tendsto tt atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- Common numerics: the size-grouped sum of `bnd` over `(sZero n, T]` is at most the error. -/
theorem sum_bnd_le {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n)
    (hbig : 1280 * Real.exp 1 ^ 2 * (2 * B + 4) + 40 ≤ tt n) (hs100 : 100 ≤ sZero n) (T : ℕ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ∈ Ioc (sZero n) T), bnd B n S.card ≤
      case2Err n := by
  rw [sum_by_card (fun s => s ∈ Ioc (sZero n) T) (fun S => bnd B n S.card) (Ioc (sZero n) T)
    (fun _ => Iff.rfl)]
  have ht1 := one_le_tt hn
  have hx0 : 0 ≤ (tt n ^ 20)⁻¹ := by positivity
  have hx : (tt n ^ 20)⁻¹ ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ tt n ^ 20 :=
      (by nlinarith [Real.exp_pos 1] : (2 : ℝ) ≤ tt n).trans (le_self_pow₀ ht1 (by norm_num))
    rw [one_div]; exact inv_anti₀ (by norm_num) h2
  calc ∑ s ∈ Ioc (sZero n) T, ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s),
        bnd B n S.card
      = ∑ s ∈ Ioc (sZero n) T, (n.choose s : ℝ) * bnd B n s := by
        refine sum_congr rfl fun s _ => ?_
        rw [sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2], sum_const,
          card_filter_card_eq, nsmul_eq_mul]
    _ ≤ ∑ s ∈ Ioc (sZero n) T, 2 * (tt n ^ 20)⁻¹ ^ s := by
        refine sum_le_sum fun s hs => ?_
        have hs' := (mem_Ioc.mp hs).1
        exact choose_mul_bnd_le hB hn hbig hs' (by omega)
    _ ≤ 4 * (tt n ^ 20)⁻¹ ^ (sZero n + 1) := sum_Ioc_geom_le hx0 hx _ _
    _ = case2Err n := rfl

theorem rhoThree_le_one {n : ℕ} (hn : 1 ≤ n) (h2 : 2 ≤ tt n) : rhoThree n ≤ 1 := by
  have ht1 := one_le_tt hn
  have h := rho_mul_le hn
  have h960 : 2 ≤ tt n ^ 960 := h2.trans (le_self_pow₀ ht1 (by norm_num))
  have := rhoThree_nonneg n
  nlinarith

/-- Case-2 data for a support: `|J| ≥ jc s`, `|Z| ≤ s/20`, and the exponent condition. -/
theorem case2_data {A : Matrix (Fin n) (Fin n) ℤ} {S : Finset (Fin n)} (hs100 : 100 ≤ S.card)
    (hc : 20 * ((zSet A S).card + (hSet A S).card) < S.card) :
    jc S.card ≤ (jSet A S).card ∧ (zSet A S).card ≤ S.card / 20 ∧ 1 ≤ (jSet A S).card ∧
      9 * kc S.card + 3 * Uc S.card ≤
        3 * (S.card - (zSet A S).card) + 2 * (jSet A S).card := by
  have hcard := card_zjh A S
  obtain ⟨_, _, _, _, h9, hj1⟩ := exps_ok hs100
  have hJ : jc S.card ≤ (jSet A S).card := by unfold jc; omega
  refine ⟨hJ, by omega, by omega, by omega⟩

/-- **Case 2, two primes: the long-deviation sum is superpolynomially small.** -/
theorem case2_sum_W2 {B : ℝ} (hB : 1 ≤ B) :
    ∃ δ1 > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ1 → ∀ Kexp : ℕ, ∃ ε : ℕ → ℝ,
      Tendsto (fun n : ℕ => (n : ℝ) ^ Kexp * ε n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ [NeZero (pThree n)] [NeZero (rThree B n)],
        ∀ A : Matrix (Fin n) (Fin n) ℤ, IsDeg3 A →
        ∀ (α : ZMod (pThree n)) (f : (Fin n → ZMod (pThree n)) → ℝ), α ≠ 0 →
        (∀ v, v ≠ 0 → ‖fhat (pThree n) f v‖ ≤ KfThree n * rhoThree n ^ (wsupp v).card) →
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊ ∧
            20 * ((zSet A S).card + (hSet A S).card) < S.card),
          W2 A (rThree B n) α f S ≤ ε n := by
  refine ⟨1, one_pos, fun δ _ _ K => ⟨case2Err, tendsto_case2Err K, ?_⟩⟩
  filter_upwards [tendsto_tt.eventually_ge_atTop (1280 * Real.exp 1 ^ 2 * (2 * B + 4) + 40),
    eventually_ge_atTop 1, eventually_sZero_ge 100] with n hbig hn hs100
  intro _ _ A hA α f hα hf
  have : Fact (pThree n).Prime := ⟨pThree_prime n⟩
  have hp3 : 3 < pThree n := by
    have h := tt_lt_pThree n
    have ht1 := one_le_tt hn
    have : (40 : ℝ) ≤ tt n ^ 980 :=
      (by nlinarith [Real.exp_pos 1] : (40 : ℝ) ≤ tt n).trans (le_self_pow₀ ht1 (by norm_num))
    exact_mod_cast (by linarith : (3 : ℝ) < pThree n)
  have hρ1 : rhoThree n ≤ 1 := rhoThree_le_one hn (by nlinarith [Real.exp_pos 1])
  have hr1 : (1 : ℝ) ≤ rThree B n := by exact_mod_cast (rThree_prime B n).one_lt.le
  calc ∑ S ∈ univ.filter (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊ ∧
          20 * ((zSet A S).card + (hSet A S).card) < S.card), W2 A (rThree B n) α f S
      ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊ ∧
          20 * ((zSet A S).card + (hSet A S).card) < S.card), bnd B n S.card := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨hs0, _, hc⟩ := (mem_filter.mp hS).2
        obtain ⟨hJ, hZ, hJ1, hk⟩ := case2_data (by omega) hc
        refine (W2_case2_le hA hp3 α hα f (KfThree_nonneg n) (rhoThree_nonneg n) hρ1 hf S hJ1
          (Uc S.card) (kc S.card) hk).trans ?_
        have h1 : (rThree B n : ℝ) ^ (zSet A S).card ≤ (rThree B n : ℝ) ^ (S.card / 20) :=
          pow_le_pow_right₀ hr1 hZ
        have h2 : rhoThree n ^ (jSet A S).card ≤ rhoThree n ^ jc S.card :=
          pow_le_pow_of_le_one (rhoThree_nonneg n) hρ1 hJ
        have := KfThree_nonneg n
        have := rhoThree_nonneg n
        unfold bnd
        gcongr
    _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ∈ Ioc (sZero n) ⌊δ * n⌋₊),
          bnd B n S.card := by
        refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun S _ _ => bnd_nonneg B n _)
        obtain ⟨h1, h2, _⟩ := (mem_filter.mp hS).2
        exact mem_filter.mpr ⟨mem_univ _, mem_Ioc.mpr ⟨h1, h2⟩⟩
    _ ≤ case2Err n := sum_bnd_le hB hn hbig hs100 _

/-- **Case 2, one prime: the long-deviation sum is superpolynomially small.** -/
theorem case2_sum_W1 :
    ∃ δ1 > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ1 → ∀ Kexp : ℕ, ∃ ε : ℕ → ℝ,
      Tendsto (fun n : ℕ => (n : ℝ) ^ Kexp * ε n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ [NeZero (pThree n)],
        ∀ A : Matrix (Fin n) (Fin n) ℤ, IsDeg3 A →
        ∀ (f : (Fin n → ZMod (pThree n)) → ℝ),
        (∀ v, v ≠ 0 → ‖fhat (pThree n) f v‖ ≤ KfThree n * rhoThree n ^ (wsupp v).card) →
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊ ∧
            20 * ((zSet A S).card + (hSet A S).card) < S.card),
          W1 A f S ≤ ε n := by
  refine ⟨1, one_pos, fun δ _ _ K => ⟨case2Err, tendsto_case2Err K, ?_⟩⟩
  filter_upwards [tendsto_tt.eventually_ge_atTop (1280 * Real.exp 1 ^ 2 * (2 * 1 + 4) + 40),
    eventually_ge_atTop 1, eventually_sZero_ge 100] with n hbig hn hs100
  intro _ A hA f hf
  have : Fact (pThree n).Prime := ⟨pThree_prime n⟩
  have hp3 : 3 < pThree n := by
    have h := tt_lt_pThree n
    have ht1 := one_le_tt hn
    have : (40 : ℝ) ≤ tt n ^ 980 :=
      (by nlinarith [Real.exp_pos 1] : (40 : ℝ) ≤ tt n).trans (le_self_pow₀ ht1 (by norm_num))
    exact_mod_cast (by linarith : (3 : ℝ) < pThree n)
  have hρ1 : rhoThree n ≤ 1 := rhoThree_le_one hn (by nlinarith [Real.exp_pos 1])
  have hr1 : (1 : ℝ) ≤ rThree 1 n := by exact_mod_cast (rThree_prime 1 n).one_lt.le
  calc ∑ S ∈ univ.filter (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊ ∧
          20 * ((zSet A S).card + (hSet A S).card) < S.card), W1 A f S
      ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊ ∧
          20 * ((zSet A S).card + (hSet A S).card) < S.card), bnd 1 n S.card := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨hs0, _, hc⟩ := (mem_filter.mp hS).2
        obtain ⟨hJ, _, hJ1, hk⟩ := case2_data (by omega) hc
        refine (W1_case2_le hA hp3 f (KfThree_nonneg n) (rhoThree_nonneg n) hρ1 hf S hJ1
          (Uc S.card) (kc S.card) hk).trans ?_
        have h2 : rhoThree n ^ (jSet A S).card ≤ rhoThree n ^ jc S.card :=
          pow_le_pow_of_le_one (rhoThree_nonneg n) hρ1 hJ
        have := KfThree_nonneg n
        have := rhoThree_nonneg n
        have hpre : (1 : ℝ) ≤ (rThree 1 n : ℝ) ^ (S.card / 20) * 2 ^ S.card :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) (one_le_pow₀ (by norm_num))
        unfold bnd
        refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hpre)
        gcongr
    _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ∈ Ioc (sZero n) ⌊δ * n⌋₊),
          bnd 1 n S.card := by
        refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun S _ _ => bnd_nonneg 1 n _)
        obtain ⟨h1, h2, _⟩ := (mem_filter.mp hS).2
        exact mem_filter.mpr ⟨mem_univ _, mem_Ioc.mpr ⟨h1, h2⟩⟩
    _ ≤ case2Err n := sum_bnd_le le_rfl hn hbig hs100 _

end SharpSingularity
