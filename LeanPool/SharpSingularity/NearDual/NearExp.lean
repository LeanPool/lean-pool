/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.LocalTransfer
public import LeanPool.SharpSingularity.TypeSum.Params
public import LeanPool.SharpSingularity.TypeSum.TypeCount

/-!
# Expectation estimates for the near-dual analysis in degree three

Summing the local transfer estimate (10) over all supports of a given size:

* `sum_card_local`: the per-size sum is at most `C(n, s) C^s M`;
* `stopping_kernel_sum`: weighted kernel counts over stopping sets (`m = 0`) of size at most
  `δ n` have vanishing expectation;
* `case_one_sum`: in the long-deviation range `s > n^{0.99}/10`, the supports with
  `|Z| + |H| ≥ s/20` contribute a superpolynomially small expectation.
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology

/-- The constant of the local transfer estimate. -/
noncomputable def cLT : ℝ := 2 ^ 6 * 3 * (2 ^ 5 * Real.exp 1 ^ 2 * Real.sqrt 3) ^ 16

theorem cLT_pos : 0 < cLT := by unfold cLT; positivity

/-! ### Generalities -/

theorem pairExp_sum {n d : ℕ} {ι : Type*} (t : Finset ι)
    (f : ι → Equiv.Perm (Fin n × Fin d) → ℝ) :
    pairExp n d (fun σ => ∑ i ∈ t, f i σ) = ∑ i ∈ t, pairExp n d (f i) := by
  unfold pairExp
  rw [sum_comm, sum_div]

theorem kerOn_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) :
    kerOn A Z 1 = 1 := by
  unfold kerOn
  rw [filter_true_of_mem fun x _ => ⟨fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    card_univ, Fintype.card_fun, ZMod.card, one_pow]

theorem exists_emb_of_card {n s : ℕ} (S : Finset (Fin n)) (h : S.card = s) :
    ∃ e : Fin s ↪ Fin n, univ.map e = S := by
  refine ⟨(S.orderEmbOfFin h).toEmbedding, ?_⟩
  ext x
  simp only [Finset.mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem h i
  · intro hx
    have : x ∈ Set.range (S.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi⟩

theorem card_filter_card_eq (n s : ℕ) :
    (univ.filter fun S : Finset (Fin n) => S.card = s).card = n.choose s := by
  rw [← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ,
    Fintype.card_fin]

/-- `C(n, s) ≤ (e / (s/n))^s`. -/
theorem choose_le_exp_div {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (n.choose s : ℝ) ≤ (Real.exp 1 / ((s : ℝ) / n)) ^ s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  refine (Nat.choose_le_pow_div s n).trans ?_
  have hf := factorial_ge_pow_div_exp s
  have hpos : (0 : ℝ) < ((s : ℝ) / Real.exp 1) ^ s := by positivity
  calc (n : ℝ) ^ s / (s.factorial : ℝ) ≤ (n : ℝ) ^ s / ((s : ℝ) / Real.exp 1) ^ s :=
        div_le_div_of_nonneg_left (by positivity) hpos hf
    _ = (Real.exp 1 / ((s : ℝ) / n)) ^ s := by
        rw [← div_pow]; congr 1; field_simp

/-- Grouping a sum over supports by their size. -/
theorem sum_by_card {n : ℕ} (P : ℕ → Prop) [DecidablePred P] (f : Finset (Fin n) → ℝ)
    (t : Finset ℕ) (ht : ∀ s, P s ↔ s ∈ t) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => P S.card), f S =
      ∑ s ∈ t, ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s), f S := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := t)
    (fun S hS => (ht _).mp (mem_filter.mp hS).2)]
  refine sum_congr rfl fun s hs => ?_
  rw [filter_filter]
  congr 1
  ext S
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨(ht _).mpr (h ▸ hs), h⟩

/-! ### The per-size sum -/

open Classical in
/-- **The local transfer estimate summed over all supports of size `s`.** -/
theorem sum_card_local {n s : ℕ} (hs : 1 ≤ s) (hNn : 16 * s ≤ n)
    (hn : Even (n * 3)) {p r ℓ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : r = 1 ∨ (r.Prime ∧ 3 < r ∧ r ≠ p)) (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ)
    [NeZero p] [NeZero r] [NeZero ℓ] (hℓN : ℓ ^ 2 ≤ 4 * (16 * s))
    (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hΦ : ∀ z j h m mH, 0 ≤ Φ z j h m mH) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z j h m mH : ℕ, z + j + h = s → m = j + mH → 2 * h ≤ mH → mH ≤ 3 * h →
      Φ z j h m mH * (((16 * s : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - m) / 2) *
        (max 1 (((p * r : ℕ) : ℝ) / ℓ)) ^ ((2 / 3 : ℝ) * z) ≤ M) :
    pairExp n 3 (fun σ => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s),
      ((kerOn (pairMat σ) (zSet (pairMat σ) S) p * kerOn (pairMat σ) (zSet (pairMat σ) S) r :
        ℕ) : ℝ) *
      Φ (zSet (pairMat σ) S).card (jSet (pairMat σ) S).card (hSet (pairMat σ) S).card
        (mCnt (pairMat σ) S) (mHCnt (pairMat σ) S)) ≤ (n.choose s) * cLT ^ s * M := by
  rw [pairExp_sum]
  calc ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s), pairExp n 3 (fun σ =>
        ((kerOn (pairMat σ) (zSet (pairMat σ) S) p *
          kerOn (pairMat σ) (zSet (pairMat σ) S) r : ℕ) : ℝ) *
        Φ (zSet (pairMat σ) S).card (jSet (pairMat σ) S).card (hSet (pairMat σ) S).card
          (mCnt (pairMat σ) S) (mHCnt (pairMat σ) S))
      ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s), cLT ^ s * M := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨e, he⟩ := exists_emb_of_card S (mem_filter.mp hS).2
        have := local_transfer e hs hNn hn hp hp3 hr hℓ hℓ3 hℓN Φ hΦ hM0 hM
        rw [he] at this
        exact this
    _ = (n.choose s) * cLT ^ s * M := by
        rw [sum_const, card_filter_card_eq, nsmul_eq_mul, mul_assoc]

/-! ### The auxiliary prime `ℓ ≍ √s` -/

/-- A prime `ℓ ∈ (√(16 s), 2√(16 s)]`. -/
noncomputable def ellOf (s : ℕ) : ℕ := bertrandPrime (Nat.sqrt (16 * s))

theorem sqrt_sixteen_pos {s : ℕ} (hs : 1 ≤ s) : 4 ≤ Nat.sqrt (16 * s) :=
  Nat.le_sqrt.mpr (by nlinarith)

theorem ellOf_spec {s : ℕ} (hs : 1 ≤ s) :
    (ellOf s).Prime ∧ 3 < ellOf s ∧ ellOf s ^ 2 ≤ 4 * (16 * s) ∧
      4 * Real.sqrt s ≤ (ellOf s : ℝ) := by
  have h4 := sqrt_sixteen_pos hs
  obtain ⟨hpr, hlt, hle⟩ := bertrandPrime_spec (m := Nat.sqrt (16 * s)) (by omega)
  refine ⟨hpr, by unfold ellOf; omega, ?_, ?_⟩
  · have hsq := Nat.sqrt_le' (16 * s)
    unfold ellOf
    calc bertrandPrime (Nat.sqrt (16 * s)) ^ 2 ≤ (2 * Nat.sqrt (16 * s)) ^ 2 :=
          Nat.pow_le_pow_left hle 2
      _ = 4 * (Nat.sqrt (16 * s) ^ 2) := by ring
      _ ≤ 4 * (16 * s) := Nat.mul_le_mul_left 4 hsq
  · have hlt' := Nat.lt_succ_sqrt' (16 * s)
    have h1 : Nat.sqrt (16 * s) + 1 ≤ ellOf s := hlt
    have h2 : 16 * s < (ellOf s) ^ 2 :=
      lt_of_lt_of_le hlt' (Nat.pow_le_pow_left h1 2)
    have h2' : (16 : ℝ) * s < (ellOf s : ℝ) ^ 2 := by exact_mod_cast h2
    have hsq : (4 * Real.sqrt s) ^ 2 = 16 * s := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
    have h0 : (0 : ℝ) ≤ ellOf s := Nat.cast_nonneg _
    nlinarith [Real.sqrt_nonneg (s : ℝ)]

/-! ### Analytic lemmas -/

/-- `max(1, pr/ℓ) ≤ 5B (s/n)^{-1/2}`. -/
theorem max_le_D {n s : ℕ} {P ℓ B : ℝ} (hB : 1 ≤ B) (hs : 1 ≤ s) (hsn : s ≤ n)
    (hP : P ≤ 20 * B * Real.sqrt n) (hℓ : 4 * Real.sqrt s ≤ ℓ) :
    max 1 (P / ℓ) ≤ 5 * B * ((s : ℝ) / n) ^ (-(1 / 2 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hns : Real.sqrt s ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hsn)
  have hy : ((s : ℝ) / n) ^ (-(1 / 2 : ℝ)) = Real.sqrt n / Real.sqrt s := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div hs0.le, inv_div]
  rw [hy]
  have hratio : 1 ≤ Real.sqrt n / Real.sqrt s := by rw [le_div_iff₀ hss]; linarith
  refine max_le ?_ ?_
  · nlinarith
  · have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
    rw [div_le_iff₀ hℓ0]
    calc P ≤ 20 * B * Real.sqrt n := hP
      _ = 5 * B * (Real.sqrt n / Real.sqrt s) * (4 * Real.sqrt s) := by field_simp; ring
      _ ≤ 5 * B * (Real.sqrt n / Real.sqrt s) * ℓ :=
          mul_le_mul_of_nonneg_left hℓ (by positivity)

/-- The core of the tally weight: `(16y)^{(3s-m)/2} X^{2z/3} ≤ 16^{3s/2} D^s y^{(3s-m)/2 - z/3}`. -/
theorem core16 {y X D : ℝ} (hy0 : 0 < y) (hX0 : 0 ≤ X) (hD : 1 ≤ D)
    (hXD : X ≤ D * y ^ (-(1 / 2 : ℝ))) {s z m : ℝ} (hz0 : 0 ≤ z) (hzs : z ≤ s) (hm0 : 0 ≤ m) :
    (16 * y) ^ ((3 * s - m) / 2) * X ^ ((2 / 3 : ℝ) * z) ≤
      16 ^ ((3 / 2 : ℝ) * s) * D ^ s * (y ^ ((3 * s - m) / 2) * y ^ (-(1 / 3 : ℝ) * z)) := by
  have hy0' := hy0.le
  rw [Real.mul_rpow (by norm_num) hy0']
  have h16 : (16 : ℝ) ^ ((3 * s - m) / 2) ≤ 16 ^ ((3 / 2 : ℝ) * s) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hX : X ^ ((2 / 3 : ℝ) * z) ≤ D ^ s * y ^ (-(1 / 3 : ℝ) * z) := by
    calc X ^ ((2 / 3 : ℝ) * z) ≤ (D * y ^ (-(1 / 2 : ℝ))) ^ ((2 / 3 : ℝ) * z) :=
          Real.rpow_le_rpow hX0 hXD (by positivity)
      _ = D ^ ((2 / 3 : ℝ) * z) * y ^ (-(1 / 3 : ℝ) * z) := by
          rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hy0']
          congr 2; ring
      _ ≤ D ^ s * y ^ (-(1 / 3 : ℝ) * z) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hD (by linarith)) (by positivity)
  have hA : 0 ≤ (16 : ℝ) ^ ((3 * s - m) / 2) := by positivity
  have hB : 0 ≤ y ^ ((3 * s - m) / 2) := by positivity
  calc 16 ^ ((3 * s - m) / 2) * y ^ ((3 * s - m) / 2) * X ^ ((2 / 3 : ℝ) * z)
      ≤ 16 ^ ((3 / 2 : ℝ) * s) * y ^ ((3 * s - m) / 2) * (D ^ s * y ^ (-(1 / 3 : ℝ) * z)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h16 hB) hX (by positivity) (by positivity)
    _ = _ := by ring

/-! ### The integrands -/

variable {n : ℕ}

/-- Weighted kernel count of a stopping set (`m = 0`). -/
noncomputable def stopF (p r : ℕ) [NeZero p] [NeZero r] (C1 : ℝ)
    (σ : Equiv.Perm (Fin n × Fin 3)) (S : Finset (Fin n)) : ℝ :=
  if mCnt (pairMat σ) S = 0 then
    C1 ^ S.card * ((kerOn (pairMat σ) S p * kerOn (pairMat σ) S r : ℕ) : ℝ) else 0

/-- The case-one weight `C1^s (6s/n)^{m_H/2} |ker_p B_Z| |ker_r B_Z|` on `|Z| + |H| ≥ s/20`. -/
noncomputable def case1F (p r : ℕ) [NeZero p] [NeZero r] (C1 : ℝ)
    (σ : Equiv.Perm (Fin n × Fin 3)) (S : Finset (Fin n)) : ℝ :=
  if S.card ≤ 20 * ((zSet (pairMat σ) S).card + (hSet (pairMat σ) S).card) then
    C1 ^ S.card * ((6 * S.card : ℝ) / n) ^ ((mHCnt (pairMat σ) S : ℝ) / 2) *
      ((kerOn (pairMat σ) (zSet (pairMat σ) S) p * kerOn (pairMat σ) (zSet (pairMat σ) S) r :
        ℕ) : ℝ)
  else 0

theorem stopF_nonneg (p r : ℕ) [NeZero p] [NeZero r] {C1 : ℝ} (hC1 : 0 ≤ C1)
    (σ : Equiv.Perm (Fin n × Fin 3)) (S : Finset (Fin n)) : 0 ≤ stopF p r C1 σ S := by
  unfold stopF; split_ifs
  · exact mul_nonneg (pow_nonneg hC1 _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem case1F_nonneg (p r : ℕ) [NeZero p] [NeZero r] {C1 : ℝ} (hC1 : 0 ≤ C1)
    (σ : Equiv.Perm (Fin n × Fin 3)) (S : Finset (Fin n)) : 0 ≤ case1F p r C1 σ S := by
  unfold case1F; split_ifs
  · exact mul_nonneg (mul_nonneg (pow_nonneg hC1 _) (by positivity)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem zSet_eq_of_mCnt {A : Matrix (Fin n) (Fin n) ℤ} {S : Finset (Fin n)}
    (h : mCnt A S = 0) : zSet A S = S := by
  unfold zSet
  refine filter_true_of_mem fun j _ => ?_
  unfold hCnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro i _ hi
  unfold mCnt at h
  rw [card_eq_zero, filter_eq_empty_iff] at h
  exact h (mem_univ i) hi.2.1

/-- The constant of the stopping-set bound. -/
noncomputable def nearStopK (B C1 : ℝ) : ℝ := Real.exp 1 * cLT * C1 * 16 ^ (3 / 2 : ℝ) * (5 * B)

/-- The constant of the case-one bound. -/
noncomputable def caseK (B C1 : ℝ) : ℝ :=
  Real.exp 1 * cLT * C1 * 6 ^ (3 / 2 : ℝ) * 16 ^ (3 / 2 : ℝ) * (5 * B)

theorem nearStopK_pos {B C1 : ℝ} (hB : 1 ≤ B) (hC1 : 1 ≤ C1) : 0 < nearStopK B C1 := by
  unfold nearStopK
  exact mul_pos (mul_pos (mul_pos (mul_pos (Real.exp_pos 1) cLT_pos) (by linarith))
    (by positivity)) (by linarith)

theorem caseK_pos {B C1 : ℝ} (hB : 1 ≤ B) (hC1 : 1 ≤ C1) : 0 < caseK B C1 := by
  unfold caseK
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (Real.exp_pos 1) cLT_pos) (by linarith))
    (by positivity)) (by positivity)) (by linarith)

/-! ### Per-size bounds -/

/-- **Stopping sets of size `s`**: expectation at most `(K (s/n)^{1/6})^s`. -/
theorem stop_term_le {s : ℕ} (hs : 1 ≤ s) (hNn : 16 * s ≤ n) (hn : Even (n * 3)) {p r : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hr : r = 1 ∨ (r.Prime ∧ 3 < r ∧ r ≠ p)) [NeZero p]
    [NeZero r] {B C1 : ℝ} (hB : 1 ≤ B) (hC1 : 1 ≤ C1)
    (hP : ((p * r : ℕ) : ℝ) ≤ 20 * B * Real.sqrt n) :
    pairExp n 3 (fun σ => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s),
      stopF p r C1 σ S) ≤ (nearStopK B C1 * ((s : ℝ) / n) ^ (1 / 6 : ℝ)) ^ s := by
  obtain ⟨hℓ, hℓ3, hℓN, hℓs⟩ := ellOf_spec hs
  have : NeZero (ellOf s) := ⟨hℓ.ne_zero⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hC0 : 0 ≤ C1 := by linarith
  set y : ℝ := (s : ℝ) / n with hy
  have hy0 : 0 < y := by positivity
  have hX := max_le_D (P := ((p * r : ℕ) : ℝ)) hB hs (by omega) hP hℓs
  rw [← hy] at hX
  have hD : 1 ≤ 5 * B := by linarith
  set Φ1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun _ _ _ m _ => if m = 0 then C1 ^ s else 0 with hΦ1
  set M : ℝ := (C1 * 16 ^ (3 / 2 : ℝ) * (5 * B) * y ^ ((1 / 6 : ℝ) + 1)) ^ s with hMdef
  have hM0 : 0 ≤ M :=
    pow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity)) (by linarith))
      (by positivity)) _
  have heq : (fun σ => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s),
      stopF p r C1 σ S) = (fun σ => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s),
      ((kerOn (pairMat σ) (zSet (pairMat σ) S) p * kerOn (pairMat σ) (zSet (pairMat σ) S) r :
        ℕ) : ℝ) *
      Φ1 (zSet (pairMat σ) S).card (jSet (pairMat σ) S).card (hSet (pairMat σ) S).card
        (mCnt (pairMat σ) S) (mHCnt (pairMat σ) S)) := by
    funext σ
    refine sum_congr rfl fun S hS => ?_
    have hc := (mem_filter.mp hS).2
    unfold stopF
    by_cases hm : mCnt (pairMat σ) S = 0
    · rw [zSet_eq_of_mCnt hm]; simp [Φ1, hm, hc, mul_comm]
    · simp [Φ1, hm]
  rw [heq]
  refine (sum_card_local hs hNn hn hp hp3 hr hℓ hℓ3 hℓN Φ1 (fun z j h m mH => by
    simp only [Φ1]; split_ifs
    · exact pow_nonneg hC0 _
    · exact le_rfl) hM0 ?_).trans ?_
  · intro z j h m mH hsum hm h2 h3
    simp only [Φ1]
    split_ifs with hm0
    · have hz : z = s := by omega
      subst hm0 hz
      have h16 : (((16 * z : ℕ) : ℝ) / n) = 16 * y := by rw [hy]; push_cast; ring
      rw [h16, Nat.cast_zero, sub_zero]
      have hc := core16 hy0 (le_trans zero_le_one (le_max_left _ _)) hD hX (s := (z : ℝ))
        (z := (z : ℝ)) (m := 0) (Nat.cast_nonneg _) le_rfl le_rfl
      rw [sub_zero] at hc
      have hyy : y ^ ((3 * (z : ℝ)) / 2) * y ^ (-(1 / 3 : ℝ) * z) =
          y ^ (((1 / 6 : ℝ) + 1) * z) := by
        rw [← Real.rpow_add hy0]; congr 1; ring
      rw [hyy] at hc
      calc C1 ^ z * (16 * y) ^ (3 * (z : ℝ) / 2) *
            max 1 (((p * r : ℕ) : ℝ) / (ellOf z)) ^ ((2 / 3 : ℝ) * z)
          = C1 ^ z * ((16 * y) ^ (3 * (z : ℝ) / 2) *
            max 1 (((p * r : ℕ) : ℝ) / (ellOf z)) ^ ((2 / 3 : ℝ) * z)) := by ring
        _ ≤ C1 ^ z * (16 ^ ((3 / 2 : ℝ) * z) * (5 * B) ^ (z : ℝ) *
            y ^ (((1 / 6 : ℝ) + 1) * z)) := mul_le_mul_of_nonneg_left hc (pow_nonneg hC0 _)
        _ = M := by
            rw [hMdef, mul_pow, mul_pow, mul_pow,
              ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 16),
              ← Real.rpow_mul_natCast hy0.le, Real.rpow_natCast]
            ring
    · rw [zero_mul, zero_mul]; exact hM0
  · calc (n.choose s : ℝ) * cLT ^ s * M ≤ (Real.exp 1 / y) ^ s * cLT ^ s * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (choose_le_exp_div hn1 hs)
            (pow_nonneg cLT_pos.le s)) hM0
      _ = (nearStopK B C1 * y ^ (1 / 6 : ℝ)) ^ s := by
          rw [hMdef, ← mul_pow, ← mul_pow]
          congr 1
          rw [Real.rpow_add hy0, Real.rpow_one]
          unfold nearStopK
          field_simp

/-- **Case-one supports of size `s`**: expectation at most `(K (s/n)^{1/120})^s`. -/
theorem case1_term_le {s : ℕ} (hs : 1 ≤ s) (hNn : 16 * s ≤ n) (hn : Even (n * 3)) {p r : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hr : r = 1 ∨ (r.Prime ∧ 3 < r ∧ r ≠ p)) [NeZero p]
    [NeZero r] {B C1 : ℝ} (hB : 1 ≤ B) (hC1 : 1 ≤ C1)
    (hP : ((p * r : ℕ) : ℝ) ≤ 20 * B * Real.sqrt n) :
    pairExp n 3 (fun σ => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s),
      case1F p r C1 σ S) ≤ (caseK B C1 * ((s : ℝ) / n) ^ (1 / 120 : ℝ)) ^ s := by
  obtain ⟨hℓ, hℓ3, hℓN, hℓs⟩ := ellOf_spec hs
  have : NeZero (ellOf s) := ⟨hℓ.ne_zero⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hC0 : 0 ≤ C1 := by linarith
  set y : ℝ := (s : ℝ) / n with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hn0]; exact_mod_cast (by omega : s ≤ n)
  have hX := max_le_D (P := ((p * r : ℕ) : ℝ)) hB hs (by omega) hP hℓs
  rw [← hy] at hX
  have hD : 1 ≤ 5 * B := by linarith
  set Φ2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun z _ h _ mH =>
    if s ≤ 20 * (z + h) then C1 ^ s * ((6 * s : ℝ) / n) ^ ((mH : ℝ) / 2) else 0 with hΦ2
  set M : ℝ := (C1 * 6 ^ (3 / 2 : ℝ) * 16 ^ (3 / 2 : ℝ) * (5 * B) * y ^ ((1 / 120 : ℝ) + 1)) ^ s
    with hMdef
  have hM0 : 0 ≤ M :=
    pow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity))
      (by positivity)) (by linarith)) (by positivity)) _
  have heq : (fun σ => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s),
      case1F p r C1 σ S) = (fun σ => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s),
      ((kerOn (pairMat σ) (zSet (pairMat σ) S) p * kerOn (pairMat σ) (zSet (pairMat σ) S) r :
        ℕ) : ℝ) *
      Φ2 (zSet (pairMat σ) S).card (jSet (pairMat σ) S).card (hSet (pairMat σ) S).card
        (mCnt (pairMat σ) S) (mHCnt (pairMat σ) S)) := by
    funext σ
    refine sum_congr rfl fun S hS => ?_
    have hc := (mem_filter.mp hS).2
    unfold case1F
    rw [hc]
    simp only [Φ2]
    split_ifs <;> ring
  rw [heq]
  refine (sum_card_local hs hNn hn hp hp3 hr hℓ hℓ3 hℓN Φ2 (fun z j h m mH => by
    simp only [Φ2]; split_ifs
    · exact mul_nonneg (pow_nonneg hC0 _) (by positivity)
    · exact le_rfl) hM0 ?_).trans ?_
  · intro z j h m mH hsum hm h2 h3
    simp only [Φ2]
    split_ifs with h20
    · have h16 : (((16 * s : ℕ) : ℝ) / n) = 16 * y := by rw [hy]; push_cast; ring
      have h6' : ((6 * s : ℝ) / n) = 6 * y := by rw [hy]; ring
      rw [h16, h6']
      have hzs : z ≤ s := by omega
      have hc := core16 hy0 (le_trans zero_le_one (le_max_left _ _)) hD hX (s := (s : ℝ))
        (z := (z : ℝ)) (m := (m : ℝ)) (Nat.cast_nonneg _) (by exact_mod_cast hzs)
        (Nat.cast_nonneg _)
      have h6 : (6 * y) ^ ((mH : ℝ) / 2) ≤ 6 ^ ((3 / 2 : ℝ) * s) * y ^ ((mH : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) hy0.le]
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          (by positivity)
        have : (mH : ℝ) ≤ 3 * s := by exact_mod_cast (by omega : mH ≤ 3 * s)
        linarith
      have hyexp : y ^ ((mH : ℝ) / 2) * (y ^ ((3 * (s : ℝ) - m) / 2) *
          y ^ (-(1 / 3 : ℝ) * z)) ≤ y ^ (((1 / 120 : ℝ) + 1) * s) := by
        rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
        refine Real.rpow_le_rpow_of_exponent_ge hy0 hy1 ?_
        have e1 : (z : ℝ) + j + h = s := by exact_mod_cast hsum
        have e2 : (m : ℝ) = j + mH := by exact_mod_cast hm
        have e3 : (s : ℝ) ≤ 20 * (z + h) := by exact_mod_cast h20
        have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
        have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
        linarith
      have hA : 0 ≤ (6 * y) ^ ((mH : ℝ) / 2) := by positivity
      have hB' : 0 ≤ (16 : ℝ) ^ ((3 / 2 : ℝ) * s) * (5 * B) ^ (s : ℝ) *
          (y ^ ((3 * (s : ℝ) - m) / 2) * y ^ (-(1 / 3 : ℝ) * z)) := by
        have : (0 : ℝ) ≤ 5 * B := by linarith
        positivity
      calc C1 ^ s * (6 * y) ^ ((mH : ℝ) / 2) * (16 * y) ^ ((3 * (s : ℝ) - m) / 2) *
            max 1 (((p * r : ℕ) : ℝ) / (ellOf s)) ^ ((2 / 3 : ℝ) * z)
          = C1 ^ s * ((6 * y) ^ ((mH : ℝ) / 2) * ((16 * y) ^ ((3 * (s : ℝ) - m) / 2) *
            max 1 (((p * r : ℕ) : ℝ) / (ellOf s)) ^ ((2 / 3 : ℝ) * z))) := by ring
        _ ≤ C1 ^ s * ((6 ^ ((3 / 2 : ℝ) * s) * y ^ ((mH : ℝ) / 2)) *
            (16 ^ ((3 / 2 : ℝ) * s) * (5 * B) ^ (s : ℝ) *
              (y ^ ((3 * (s : ℝ) - m) / 2) * y ^ (-(1 / 3 : ℝ) * z)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h6 hc (by positivity) (by positivity))
              (pow_nonneg hC0 _)
        _ = C1 ^ s * 6 ^ ((3 / 2 : ℝ) * s) * 16 ^ ((3 / 2 : ℝ) * s) * (5 * B) ^ (s : ℝ) *
            (y ^ ((mH : ℝ) / 2) * (y ^ ((3 * (s : ℝ) - m) / 2) *
              y ^ (-(1 / 3 : ℝ) * z))) := by ring
        _ ≤ C1 ^ s * 6 ^ ((3 / 2 : ℝ) * s) * 16 ^ ((3 / 2 : ℝ) * s) * (5 * B) ^ (s : ℝ) *
            y ^ (((1 / 120 : ℝ) + 1) * s) :=
            mul_le_mul_of_nonneg_left hyexp (by
              have : (0 : ℝ) ≤ 5 * B := by linarith
              have := pow_nonneg hC0 s
              positivity)
        _ = M := by
            rw [hMdef, mul_pow, mul_pow, mul_pow, mul_pow,
              ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 6),
              ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 16),
              ← Real.rpow_mul_natCast hy0.le, Real.rpow_natCast]
    · rw [zero_mul, zero_mul]; exact hM0
  · calc (n.choose s : ℝ) * cLT ^ s * M ≤ (Real.exp 1 / y) ^ s * cLT ^ s * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (choose_le_exp_div hn1 hs)
            (pow_nonneg cLT_pos.le s)) hM0
      _ = (caseK B C1 * y ^ (1 / 120 : ℝ)) ^ s := by
          rw [hMdef, ← mul_pow, ← mul_pow]
          congr 1
          rw [Real.rpow_add hy0, Real.rpow_one]
          unfold caseK
          field_simp

/-! ### Summation over sizes -/

theorem pairExp_sum_by_size (F : Equiv.Perm (Fin n × Fin 3) → Finset (Fin n) → ℝ)
    (P : ℕ → Prop) [DecidablePred P] (t : Finset ℕ) (ht : ∀ c, P c ↔ c ∈ t) :
    pairExp n 3 (fun σ => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => P S.card), F σ S) =
      ∑ s ∈ t, pairExp n 3
        (fun σ => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = s), F σ S) := by
  rw [← pairExp_sum]
  congr 1
  funext σ
  exact sum_by_card P (F σ) t ht

theorem base_le_half {K y e : ℝ} (hK : 0 < K) {k : ℕ} (he0 : 0 ≤ e) (he : (k : ℝ) * e = 1)
    (hy0 : 0 ≤ y) (hy : y ≤ ((2 * K)⁻¹) ^ k) : K * y ^ e ≤ 1 / 2 := by
  have h1 : y ^ e ≤ (((2 * K)⁻¹) ^ k) ^ e := Real.rpow_le_rpow hy0 hy he0
  have h2 : (((2 * K)⁻¹) ^ k : ℝ) ^ e = (2 * K)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), he, Real.rpow_one]
  rw [h2] at h1
  calc K * y ^ e ≤ K * (2 * K)⁻¹ := mul_le_mul_of_nonneg_left h1 hK.le
    _ = 1 / 2 := by field_simp

theorem pow_le_two_mul_half {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) {s : ℕ} (hs : 1 ≤ s) :
    b ^ s ≤ 2 * b * (1 / 2) ^ s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have := pow_le_pow_left₀ hb0 hb t
  rw [pow_succ, pow_succ]
  calc b ^ t * b ≤ (1 / 2) ^ t * b := mul_le_mul_of_nonneg_right this hb0
    _ = 2 * b * ((1 / 2) ^ t * (1 / 2)) := by ring

theorem rpow_div_le {s : ℕ} (hs : 1 ≤ s) {e : ℝ} (he1 : e ≤ 1) :
    ((s : ℝ) / n) ^ e ≤ s * (n : ℝ) ^ (-e) := by
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _),
    div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (s : ℝ) ^ e ≤ (s : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs) he1
    _ = s := Real.rpow_one _

theorem sum_mul_half_le (t : Finset ℕ) : ∑ s ∈ t, (s : ℝ) * (1 / 2) ^ s ≤ 2 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
  have h2 : (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 := by norm_num
  rw [h2] at h
  exact sum_le_hasSum t (fun i _ => by positivity) h

/-- The threshold for the stopping-set estimate. -/
noncomputable def nearStopδ (B C1 : ℝ) : ℝ := min (1 / 16) (((2 * nearStopK B C1)⁻¹) ^ 6)

/-- The threshold for the case-one estimate. -/
noncomputable def caseδ (B C1 : ℝ) : ℝ := min (1 / 16) (((2 * caseK B C1)⁻¹) ^ 120)

theorem nearStopδ_pos {B C1 : ℝ} (hB : 1 ≤ B) (hC1 : 1 ≤ C1) : 0 < nearStopδ B C1 := by
  have := nearStopK_pos hB hC1
  unfold nearStopδ; positivity

theorem caseδ_pos {B C1 : ℝ} (hB : 1 ≤ B) (hC1 : 1 ≤ C1) : 0 < caseδ B C1 := by
  have := caseK_pos hB hC1
  unfold caseδ; positivity

/-- Supports of size at most `δ n` satisfy `16 s ≤ n` and `s/n ≤ δ`. -/
theorem size_facts {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16) (hn1 : 1 ≤ n) {s : ℕ}
    (hsT : s ≤ ⌊δ * n⌋₊) : 16 * s ≤ n ∧ (s : ℝ) / n ≤ δ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : (s : ℝ) ≤ δ * n :=
    le_trans (by exact_mod_cast hsT) (Nat.floor_le (by positivity))
  refine ⟨?_, by rw [div_le_iff₀ hn0]; linarith⟩
  have : (16 * s : ℝ) ≤ n := by nlinarith
  exact_mod_cast this

/-- **Stopping sets, fixed `n`.** -/
theorem stop_total_le (hn1 : 1 ≤ n) (hn : Even (n * 3)) {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : r = 1 ∨ (r.Prime ∧ 3 < r ∧ r ≠ p)) [NeZero p] [NeZero r] {B C1 : ℝ} (hB : 1 ≤ B)
    (hC1 : 1 ≤ C1) (hP : ((p * r : ℕ) : ℝ) ≤ 20 * B * Real.sqrt n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ nearStopδ B C1) :
    pairExp n 3 (fun σ => ∑ S ∈ univ.filter
        (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ ⌊δ * n⌋₊), stopF p r C1 σ S) ≤
      4 * nearStopK B C1 * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hK := nearStopK_pos hB hC1
  have hδ16 : δ ≤ 1 / 16 := hδ.trans (min_le_left _ _)
  have hδK : δ ≤ ((2 * nearStopK B C1)⁻¹) ^ 6 := hδ.trans (min_le_right _ _)
  refine (le_of_eq (pairExp_sum_by_size (fun σ S => stopF p r C1 σ S)
    (fun c => 1 ≤ c ∧ c ≤ ⌊δ * n⌋₊) (Icc 1 ⌊δ * n⌋₊) (fun c => by simp [mem_Icc]))).trans ?_
  have hterm : ∀ s ∈ Icc 1 ⌊δ * n⌋₊, pairExp n 3 (fun σ => ∑ S ∈ univ.filter
      (fun S : Finset (Fin n) => S.card = s), stopF p r C1 σ S) ≤
      (2 * nearStopK B C1 * (n : ℝ) ^ (-(1 / 6 : ℝ))) * ((s : ℝ) * (1 / 2) ^ s) := by
    intro s hsI
    obtain ⟨hs1, hsT⟩ := mem_Icc.mp hsI
    obtain ⟨h16, hy⟩ := size_facts hδ0 hδ16 hn1 hsT
    have hy0 : 0 ≤ (s : ℝ) / n := by positivity
    have hb := base_le_half hK (e := 1 / 6) (k := 6) (by norm_num) (by norm_num) hy0 (hy.trans hδK)
    have hb0 : 0 ≤ nearStopK B C1 * ((s : ℝ) / n) ^ (1 / 6 : ℝ) := by positivity
    calc _ ≤ (nearStopK B C1 * ((s : ℝ) / n) ^ (1 / 6 : ℝ)) ^ s :=
          stop_term_le hs1 h16 hn hp hp3 hr hB hC1 hP
      _ ≤ 2 * (nearStopK B C1 * ((s : ℝ) / n) ^ (1 / 6 : ℝ)) * (1 / 2) ^ s :=
          pow_le_two_mul_half hb0 hb hs1
      _ ≤ 2 * (nearStopK B C1 * ((s : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)))) * (1 / 2) ^ s := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rpow_div_le hs1 (by norm_num)) hK.le) (by norm_num))
            (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have h0 : 0 ≤ 2 * nearStopK B C1 * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by positivity
  calc 2 * nearStopK B C1 * (n : ℝ) ^ (-(1 / 6 : ℝ)) *
        ∑ s ∈ Icc 1 ⌊δ * n⌋₊, (s : ℝ) * (1 / 2) ^ s
      ≤ 2 * nearStopK B C1 * (n : ℝ) ^ (-(1 / 6 : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_mul_half_le _) h0
    _ = _ := by ring

/-- The threshold `s₀ = ⌊n^{0.99}/10⌋` of the long deviations. -/
noncomputable def sZero (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (99 / 100 : ℝ) / 10⌋₊

/-- **Case one, fixed `n`.** -/
theorem case1_total_le (hn1 : 1 ≤ n) (hn : Even (n * 3)) {p r : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hr : r = 1 ∨ (r.Prime ∧ 3 < r ∧ r ≠ p)) [NeZero p] [NeZero r] {B C1 : ℝ}
    (hB : 1 ≤ B) (hC1 : 1 ≤ C1) (hP : ((p * r : ℕ) : ℝ) ≤ 20 * B * Real.sqrt n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ caseδ B C1) :
    pairExp n 3 (fun σ => ∑ S ∈ univ.filter
        (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊), case1F p r C1 σ S) ≤
      (n : ℝ) * (1 / 2) ^ sZero n := by
  have hK := caseK_pos hB hC1
  have hδ16 : δ ≤ 1 / 16 := hδ.trans (min_le_left _ _)
  have hδK : δ ≤ ((2 * caseK B C1)⁻¹) ^ 120 := hδ.trans (min_le_right _ _)
  refine (le_of_eq (pairExp_sum_by_size (fun σ S => case1F p r C1 σ S)
    (fun c => sZero n < c ∧ c ≤ ⌊δ * n⌋₊) (Ioc (sZero n) ⌊δ * n⌋₊)
    (fun c => by simp [mem_Ioc]))).trans ?_
  have hterm : ∀ s ∈ Ioc (sZero n) ⌊δ * n⌋₊, pairExp n 3 (fun σ => ∑ S ∈ univ.filter
      (fun S : Finset (Fin n) => S.card = s), case1F p r C1 σ S) ≤ (1 / 2 : ℝ) ^ sZero n := by
    intro s hsI
    obtain ⟨hs0, hsT⟩ := mem_Ioc.mp hsI
    have hs1 : 1 ≤ s := by omega
    obtain ⟨h16, hy⟩ := size_facts hδ0 hδ16 hn1 hsT
    have hy0 : 0 ≤ (s : ℝ) / n := by positivity
    have hb := base_le_half hK (e := 1 / 120) (k := 120) (by norm_num) (by norm_num) hy0 (hy.trans
      hδK)
    have hb0 : 0 ≤ caseK B C1 * ((s : ℝ) / n) ^ (1 / 120 : ℝ) := by positivity
    calc _ ≤ (caseK B C1 * ((s : ℝ) / n) ^ (1 / 120 : ℝ)) ^ s :=
          case1_term_le hs1 h16 hn hp hp3 hr hB hC1 hP
      _ ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ hb0 hb s
      _ ≤ (1 / 2 : ℝ) ^ sZero n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs0.le
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hT : ⌊δ * n⌋₊ ≤ n := by
    have : δ * n ≤ n := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith
    exact Nat.floor_le_of_le (by simpa using this) |>.trans le_rfl
  exact_mod_cast (Nat.sub_le _ _).trans hT

/-! ### Asymptotics -/

theorem half_pow_floor_le (x : ℝ) :
    (1 / 2 : ℝ) ^ ⌊x⌋₊ ≤ 2 * Real.exp (-(Real.log 2) * x) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 / 2 : ℝ) ^ ⌊x⌋₊ = Real.exp (⌊x⌋₊ * -(Real.log 2)) := by
    rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h2 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  rw [h1]
  calc Real.exp (⌊x⌋₊ * -(Real.log 2)) ≤ Real.exp ((x - 1) * -(Real.log 2)) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp (Real.log 2) * Real.exp (-(Real.log 2) * x) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = 2 * Real.exp (-(Real.log 2) * x) := by rw [Real.exp_log (by norm_num)]

theorem tendsto_pow_mul_half_sZero (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K * ((n : ℝ) * (1 / 2 : ℝ) ^ sZero n)) atTop (𝓝 0) := by
  set b : ℝ := Real.log 2 / 10 with hb
  have hb0 : 0 < b := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  set a : ℝ := ((K : ℝ) + 1) * (100 / 99) with ha
  have hlim : Tendsto (fun n : ℕ => 2 * (((n : ℝ) ^ (99 / 100 : ℝ)) ^ a *
      Real.exp (-b * (n : ℝ) ^ (99 / 100 : ℝ)))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb0).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp
        tendsto_natCast_atTop_atTop)).const_mul 2
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hpow : ((n : ℝ) ^ (99 / 100 : ℝ)) ^ a = (n : ℝ) ^ K * n := by
    rw [← Real.rpow_mul hn0, ha]
    have : (99 / 100 : ℝ) * (((K : ℝ) + 1) * (100 / 99)) = ((K + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this, Real.rpow_natCast, pow_succ]
  have hh := half_pow_floor_le ((n : ℝ) ^ (99 / 100 : ℝ) / 10)
  have he : -(Real.log 2) * ((n : ℝ) ^ (99 / 100 : ℝ) / 10) = -b * (n : ℝ) ^ (99 / 100 : ℝ) := by
    rw [hb]; ring
  rw [he] at hh
  unfold sZero
  rw [hpow]
  have hnn : 0 ≤ (n : ℝ) ^ K * n := by positivity
  calc (n : ℝ) ^ K * ((n : ℝ) * (1 / 2 : ℝ) ^ ⌊(n : ℝ) ^ (99 / 100 : ℝ) / 10⌋₊)
      = (n : ℝ) ^ K * n * (1 / 2 : ℝ) ^ ⌊(n : ℝ) ^ (99 / 100 : ℝ) / 10⌋₊ := by ring
    _ ≤ (n : ℝ) ^ K * n * (2 * Real.exp (-b * (n : ℝ) ^ (99 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hh hnn
    _ = _ := by ring

/-! ### The two expectation estimates -/

theorem evenAtTop_le_atTop (d : ℕ) : evenAtTop d ≤ atTop := inf_le_left

theorem eventually_even (d : ℕ) : ∀ᶠ n in evenAtTop d, Even (n * d) :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

/-- **Stopping-set kernel sum** (main term of (6) and short deviations): the expected
weighted kernel count over stopping sets of size `1 ≤ s ≤ δ n` tends to zero. -/
theorem stopping_kernel_sum {p r : ℕ → ℕ} [∀ n, NeZero (p n)] [∀ n, NeZero (r n)] {B : ℝ}
    (hB : 1 ≤ B)
    (hpr : ∀ᶠ n in evenAtTop 3, (p n).Prime ∧ 3 < p n ∧
      (r n = 1 ∨ ((r n).Prime ∧ 3 < r n ∧ r n ≠ p n)) ∧
      ((p n * r n : ℕ) : ℝ) ≤ 20 * B * Real.sqrt n)
    {C1 : ℝ} (hC1 : 1 ≤ C1) :
    ∃ δ1 > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ1 →
      Tendsto (fun n : ℕ => pairExp n 3 (fun σ => ∑ S ∈ univ.filter
        (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ ⌊δ * n⌋₊),
          stopF (p n) (r n) C1 σ S)) (evenAtTop 3) (𝓝 0) := by
  refine ⟨nearStopδ B C1, nearStopδ_pos hB hC1, fun δ hδ0 hδ => ?_⟩
  have hlim : Tendsto (fun n : ℕ => 4 * nearStopK B C1 * (n : ℝ) ^ (-(1 / 6 : ℝ)))
      (evenAtTop 3) (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).const_mul (4 * nearStopK B C1)
    rw [mul_zero] at this
    exact this.mono_left (evenAtTop_le_atTop 3)
  refine squeeze_zero' (Eventually.of_forall fun n => pairExp_nonneg fun σ =>
    sum_nonneg fun S _ => stopF_nonneg _ _ (by linarith) σ S) ?_ hlim
  filter_upwards [hpr, eventually_even 3, evenAtTop_le_atTop 3 (eventually_ge_atTop 1)] with
    n ⟨hp, hp3, hr, hP⟩ hn hn1
  exact stop_total_le hn1 hn hp hp3 hr hB hC1 hP hδ0 hδ

/-- **Case-one long deviations**: superpolynomially small expectation. -/
theorem case_one_sum {p r : ℕ → ℕ} [∀ n, NeZero (p n)] [∀ n, NeZero (r n)] {B : ℝ}
    (hB : 1 ≤ B)
    (hpr : ∀ᶠ n in evenAtTop 3, (p n).Prime ∧ 3 < p n ∧
      (r n = 1 ∨ ((r n).Prime ∧ 3 < r n ∧ r n ≠ p n)) ∧
      ((p n * r n : ℕ) : ℝ) ≤ 20 * B * Real.sqrt n)
    {C1 : ℝ} (hC1 : 1 ≤ C1) :
    ∃ δ1 > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ1 → ∀ K : ℕ,
      Tendsto (fun n : ℕ => (n : ℝ) ^ K * pairExp n 3 (fun σ => ∑ S ∈ univ.filter
        (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊),
          case1F (p n) (r n) C1 σ S)) (evenAtTop 3) (𝓝 0) := by
  refine ⟨caseδ B C1, caseδ_pos hB hC1, fun δ hδ0 hδ K => ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
    (pairExp_nonneg fun σ => sum_nonneg fun S _ => case1F_nonneg _ _ (by linarith) σ S)) ?_
    ((tendsto_pow_mul_half_sZero K).mono_left (evenAtTop_le_atTop 3))
  filter_upwards [hpr, eventually_even 3, evenAtTop_le_atTop 3 (eventually_ge_atTop 1)] with
    n ⟨hp, hp3, hr, hP⟩ hn hn1
  exact mul_le_mul_of_nonneg_left (case1_total_le hn1 hn hp hp3 hr hB hC1 hP hδ0 hδ)
    (by positivity)

end SharpSingularity
