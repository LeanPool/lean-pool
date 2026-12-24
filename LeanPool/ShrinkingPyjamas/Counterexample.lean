/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.ShrinkingPyjamas.Defs
public import LeanPool.ShrinkingPyjamas.PlanarMean

/-! # Construction of a divergent sequence of stripe widths that admits no finite covering. -/

@[expose] public section

namespace Li2611

/-- Cumulative block start `K_t` (`PROOF.md`, Section 1, with `0`-indexed block `t = r - 1`). -/
def blockStart : ℕ → ℕ
  | 0 => 0
  | t + 1 => blockStart t + 2 ^ (t + 1) * 9 ^ blockStart t

/-- Block length `n_{t+1} = 2^{t+1} · 9^{K_t}` (`PROOF.md`, Section 1). -/
def blockSize (t : ℕ) : ℕ :=
  2 ^ (t + 1) * 9 ^ blockStart t

/-- Block half-width `δ_{t+1} = 1 / (24 n_{t+1})` (`PROOF.md`, Section 1). -/
noncomputable def blockDelta (t : ℕ) : ℝ :=
  1 / (24 * (blockSize t : ℝ))

lemma blockStart_succ (t : ℕ) : blockStart (t + 1) = blockStart t + blockSize t :=
  rfl

lemma blockSize_ge_two (t : ℕ) : 2 ≤ blockSize t := by
  unfold blockSize
  have h2 : 2 ≤ 2 ^ (t + 1) := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h9 : 1 ≤ 9 ^ blockStart t := Nat.one_le_pow _ 9 (by norm_num)
  calc
    2 = 2 * 1 := by ring
    _ ≤ 2 ^ (t + 1) * 9 ^ blockStart t := Nat.mul_le_mul h2 h9

lemma blockStart_strictMono : StrictMono blockStart := by
  refine strictMono_nat_of_lt_succ (fun t ↦ ?_)
  rw [blockStart_succ]
  have := blockSize_ge_two t
  omega

lemma blockSize_mono : Monotone blockSize := by
  refine monotone_nat_of_le_succ (fun t ↦ ?_)
  unfold blockSize
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (by norm_num) (by omega))
    (Nat.pow_le_pow_right (by norm_num) (blockStart_strictMono.monotone (by omega)))

lemma blockDelta_pos (t : ℕ) : 0 < blockDelta t := by
  unfold blockDelta
  have hb : (2 : ℝ) ≤ (blockSize t : ℝ) := by exact_mod_cast blockSize_ge_two t
  positivity

lemma blockDelta_le (t : ℕ) : blockDelta t ≤ 1 / 48 := by
  unfold blockDelta
  have hb : (2 : ℝ) ≤ (blockSize t : ℝ) := by exact_mod_cast blockSize_ge_two t
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma blockDelta_antitone : Antitone blockDelta := by
  intro a b hab
  unfold blockDelta
  have ha : (2 : ℝ) ≤ (blockSize a : ℝ) := by exact_mod_cast blockSize_ge_two a
  have hle : (blockSize a : ℝ) ≤ (blockSize b : ℝ) := by exact_mod_cast blockSize_mono hab
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma exists_block_idx (n : ℕ) : ∃ t : ℕ, n < blockStart (t + 1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (blockStart_strictMono.id_le (n + 1))⟩

/-- Unique `0`-indexed block index `t` with `K_t ≤ n < K_{t+1}` (`PROOF.md`, Section 1). -/
noncomputable def blockIdx (n : ℕ) : ℕ :=
  @Nat.find (fun t ↦ n < blockStart (t + 1)) (Classical.decPred _) (exists_block_idx n)

lemma blockIdx_bounds (n : ℕ) :
    blockStart (blockIdx n) ≤ n ∧ n < blockStart (blockIdx n + 1) := by
  refine ⟨?_, @Nat.find_spec (fun t ↦ n < blockStart (t + 1)) (Classical.decPred _)
    (exists_block_idx n)⟩
  rcases eq_zero_or_pos (blockIdx n) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le n
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
    have hlt : k < blockIdx n := by omega
    have hnot : ¬ n < blockStart (k + 1) :=
      @Nat.find_min (fun t ↦ n < blockStart (t + 1)) (Classical.decPred _)
        (exists_block_idx n) k hlt
    rw [hk, Nat.succ_eq_add_one]
    omega

lemma blockIdx_eq_of_mem {n t : ℕ} (hlo : blockStart t ≤ n) (hhi : n < blockStart (t + 1)) :
    blockIdx n = t := by
  have hle : blockIdx n ≤ t :=
    @Nat.find_min' (fun r ↦ n < blockStart (r + 1)) (Classical.decPred _)
      (exists_block_idx n) t hhi
  have hge : t ≤ blockIdx n := by
    by_contra hlt
    push Not at hlt
    have hspec := (blockIdx_bounds n).2
    have hmono : blockStart (blockIdx n + 1) ≤ blockStart t :=
      blockStart_strictMono.monotone (by omega)
    omega
  exact le_antisymm hle hge

lemma blockIdx_mono : Monotone blockIdx := by
  intro a b hab
  exact @Nat.find_min' (fun t ↦ a < blockStart (t + 1)) (Classical.decPred _)
    (exists_block_idx a) (blockIdx b) (lt_of_le_of_lt hab (blockIdx_bounds b).2)

/-- Counterexample sequence `ε(n) = δ_{t(n)}` (`PROOF.md`, Section 1). -/
noncomputable def counterSeq (n : ℕ) : ℝ :=
  blockDelta (blockIdx n)

lemma counterSeq_pos (n : ℕ) : 0 < counterSeq n :=
  blockDelta_pos (blockIdx n)

lemma counterSeq_antitone : Antitone counterSeq :=
  blockDelta_antitone.comp_monotone blockIdx_mono

lemma counterSeq_partial_sum (m : ℕ) :
    ∑ n ∈ Finset.range (blockStart m), counterSeq n = (m : ℝ) / 24 := by
  induction m with
  | zero => simp [blockStart]
  | succ t ih =>
    rw [blockStart_succ, Finset.sum_range_add, ih]
    have hblk : ∑ j ∈ Finset.range (blockSize t), counterSeq (blockStart t + j) = 1 / 24 := by
      have hcongr : ∑ j ∈ Finset.range (blockSize t), counterSeq (blockStart t + j) =
          ∑ _ ∈ Finset.range (blockSize t), blockDelta t := by
        refine Finset.sum_congr rfl (fun j hj ↦ ?_)
        rw [Finset.mem_range] at hj
        unfold counterSeq
        rw [blockIdx_eq_of_mem (t := t) (by omega) (by rw [blockStart_succ]; omega)]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold blockDelta
      have hb_pos : 0 < (blockSize t : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (blockSize_ge_two t)
      field_simp [ne_of_gt hb_pos]
    rw [hblk]
    push_cast
    ring

lemma counterSeq_isPositiveDivergent : IsPositiveDivergentSeq counterSeq := by
  have hnn : ∀ n : ℕ, 0 ≤ counterSeq n := fun n ↦ le_of_lt (counterSeq_pos n)
  refine ⟨counterSeq_pos, ?_⟩
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg hnn, Filter.tendsto_atTop_atTop]
  intro M
  let m : ℕ := ⌈max (24 * M) 0⌉₊
  refine ⟨blockStart m, fun k hk ↦ ?_⟩
  have hm_ge : 24 * M ≤ (m : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
  have hM_le : M ≤ (m : ℝ) / 24 := by linarith
  calc
    M ≤ (m : ℝ) / 24 := hM_le
    _ = ∑ n ∈ Finset.range (blockStart m), counterSeq n := (counterSeq_partial_sum m).symm
    _ ≤ ∑ n ∈ Finset.range k, counterSeq n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun i _ _ ↦ hnn i)

private lemma pyjamaStripe_neg (θ : ℂ) (η : ℝ) :
    pyjamaStripe (-θ) η = pyjamaStripe θ η := by
  ext z
  dsimp [pyjamaStripe]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have heq : |(θ * z).re - ((-k : ℤ) : ℝ)| = |((-θ * z).re - (k : ℝ))| := by
      rw [← abs_neg]
      congr 1
      simp [Complex.neg_re]
      ring
    rwa [heq]
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have heq : |((-θ * z).re - ((-k : ℤ) : ℝ))| = |(θ * z).re - (k : ℝ)| := by
      rw [← abs_neg]
      congr 1
      simp [Complex.neg_re]
      ring
    rwa [heq]

private lemma pyjamaStripe_mono_width {θ : ℂ} {η₁ η₂ : ℝ} (hle : η₁ ≤ η₂) :
    pyjamaStripe θ η₁ ⊆ pyjamaStripe θ η₂ := by
  intro z ⟨k, hk⟩
  exact ⟨k, lt_of_lt_of_le hk hle⟩

/-- Product `∏_{i ∈ is} (1 - u_{δ, L}(Re(ψ_i z)))` over a list of indices (`PROOF.md`, Step 2). -/
noncomputable def prodOneSubU {N : ℕ} (δ : ℝ) (L : ℕ) (ψ : Fin N → ℂ) :
    List (Fin N) → ℂ → ℝ
  | [] => fun _ ↦ 1
  | i :: tl => fun z ↦ (1 - uSmooth δ L (ψ i * z).re) * prodOneSubU δ L ψ tl z

lemma prodOneSubU_bounds {N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48)
    (L : ℕ) (ψ : Fin N → ℂ) (is : List (Fin N)) (z : ℂ) :
    0 ≤ prodOneSubU δ L ψ is z ∧ prodOneSubU δ L ψ is z ≤ 1 := by
  induction is with
  | nil =>
    simp [prodOneSubU]
  | cons i tl ih =>
    dsimp [prodOneSubU]
    have hu0 := uSmooth_nonneg hδ0 hδ L (ψ i * z).re
    have hu1 := uSmooth_le_one hδ0 hδ L (ψ i * z).re
    refine ⟨mul_nonneg (by linarith) ih.1, ?_⟩
    calc
      (1 - uSmooth δ L (ψ i * z).re) * prodOneSubU δ L ψ tl z
        ≤ 1 * 1 := mul_le_mul (by linarith) ih.2 ih.1 (by norm_num)
      _ = 1 := one_mul 1

lemma prodOneSubU_le_factor {N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48)
    (L : ℕ) (ψ : Fin N → ℂ) {is : List (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ is) (z : ℂ) :
    prodOneSubU δ L ψ is z ≤ 1 - uSmooth δ L (ψ i₀ * z).re := by
  induction is with
  | nil => cases hi₀
  | cons i tl ih =>
    dsimp [prodOneSubU]
    have hu0 := uSmooth_nonneg hδ0 hδ L (ψ i * z).re
    have hu1 := uSmooth_le_one hδ0 hδ L (ψ i * z).re
    have htl := prodOneSubU_bounds hδ0 hδ L ψ tl z
    rcases List.mem_cons.mp hi₀ with rfl | hmem
    · calc
        (1 - uSmooth δ L (ψ i₀ * z).re) * prodOneSubU δ L ψ tl z
          ≤ (1 - uSmooth δ L (ψ i₀ * z).re) * 1 :=
            mul_le_mul_of_nonneg_left htl.2 (by linarith)
        _ = 1 - uSmooth δ L (ψ i₀ * z).re := mul_one _
    · calc
        (1 - uSmooth δ L (ψ i * z).re) * prodOneSubU δ L ψ tl z
          ≤ 1 * prodOneSubU δ L ψ tl z :=
            mul_le_mul_of_nonneg_right (by linarith) htl.1
        _ = prodOneSubU δ L ψ tl z := one_mul _
        _ ≤ 1 - uSmooth δ L (ψ i₀ * z).re := ih hmem

lemma bernoulli_prodOneSubU {N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48)
    (L : ℕ) (ψ : Fin N → ℂ) {W : ℂ → ℝ} (z : ℂ) (hW : 0 ≤ W z) (is : List (Fin N)) :
    W z - (is.map (fun i ↦ W z * uSmooth δ L (ψ i * z).re)).sum ≤
      W z * prodOneSubU δ L ψ is z := by
  induction is with
  | nil =>
    simp [prodOneSubU]
  | cons i tl ih =>
    simp only [prodOneSubU, List.map_cons, List.sum_cons]
    have hu0 := uSmooth_nonneg hδ0 hδ L (ψ i * z).re
    have htl := prodOneSubU_bounds hδ0 hδ L ψ tl z
    have hWp_le : W z * prodOneSubU δ L ψ tl z ≤ W z := by
      calc
        W z * prodOneSubU δ L ψ tl z ≤ W z * 1 := mul_le_mul_of_nonneg_left htl.2 hW
        _ = W z := mul_one _
    have hmul_le : uSmooth δ L (ψ i * z).re * (W z * prodOneSubU δ L ψ tl z) ≤
        uSmooth δ L (ψ i * z).re * W z :=
      mul_le_mul_of_nonneg_left hWp_le hu0
    have hid : W z * ((1 - uSmooth δ L (ψ i * z).re) * prodOneSubU δ L ψ tl z) =
        W z * prodOneSubU δ L ψ tl z -
          uSmooth δ L (ψ i * z).re * (W z * prodOneSubU δ L ψ tl z) := by
      ring
    rw [hid]
    linarith

/-- `TrigRep` of `prodOneSubU δ L ψ is` (`PROOF.md`, Step 2). -/
noncomputable def prodOneSubURep {N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48)
    (L : ℕ) (ψ : Fin N → ℂ) :
    (is : List (Fin N)) → TrigRep (prodOneSubU δ L ψ is)
  | [] => TrigRep.const 1
  | i :: tl => (oneSubURep hδ0 hδ L (ψ i)).mul (prodOneSubURep hδ0 hδ L ψ tl)

lemma prodOneSubURep_l1Norm_le {N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48)
    (L : ℕ) (ψ : Fin N → ℂ) (is : List (Fin N)) :
    (prodOneSubURep hδ0 hδ L ψ is).l1Norm ≤ (9 : ℝ) ^ is.length := by
  induction is with
  | nil =>
    have heq : (prodOneSubURep hδ0 hδ L ψ []).l1Norm = (TrigRep.const 1).l1Norm := rfl
    rw [heq, TrigRep.const_l1Norm]
    norm_num
  | cons i tl ih =>
    change ((oneSubURep hδ0 hδ L (ψ i)).mul (prodOneSubURep hδ0 hδ L ψ tl)).l1Norm ≤
      (9 : ℝ) ^ (tl.length + 1)
    rw [TrigRep.mul_l1Norm, pow_succ']
    have h9 : (oneSubURep hδ0 hδ L (ψ i)).l1Norm ≤ 9 := oneSubURep_l1Norm_le hδ0 hδ L (ψ i)
    have hnn : 0 ≤ (prodOneSubURep hδ0 hδ L ψ tl).l1Norm :=
      Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    exact mul_le_mul h9 ih hnn (by norm_num)

/-- Unique Resonance Lemma (`PROOF.md`, Step 3): for unit-norm directions `ψ` pairwise distinct up
to sign on `B`, `ω + ℓ ψ_i = 0` has at most one nonzero solution `(i, ℓ) ∈ B × ([-L, L] \ {0})`. -/
lemma unique_resonance_card_le_one {N : ℕ} (ψ : Fin N → ℂ) (B : Finset (Fin N))
    (hnorm : ∀ i ∈ B, ‖ψ i‖ = 1)
    (hdedup : ∀ i₁ ∈ B, ∀ i₂ ∈ B, (ψ i₁ = ψ i₂ ∨ ψ i₁ = -ψ i₂) → i₁ = i₂)
    (L : ℕ) (ω : ℂ) :
    ((B ×ˢ ((Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0)).filter
      (fun p : Fin N × ℤ ↦ ω + (p.2 : ℂ) * ψ p.1 = 0)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro p₁ p₂ hp₁ hp₂
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp₁ hp₂
  rcases p₁ with ⟨i₁, l₁⟩
  rcases p₂ with ⟨i₂, l₂⟩
  rcases hp₁ with ⟨⟨hi₁, hl₁_ne, _⟩, heq₁⟩
  rcases hp₂ with ⟨⟨hi₂, hl₂_ne, _⟩, heq₂⟩
  dsimp at hi₁ hl₁_ne heq₁ hi₂ hl₂_ne heq₂
  have hrel : (l₁ : ℂ) * ψ i₁ = (l₂ : ℂ) * ψ i₂ := by
    have h1 : (l₁ : ℂ) * ψ i₁ = -ω := eq_neg_of_add_eq_zero_right heq₁
    have h2 : (l₂ : ℂ) * ψ i₂ = -ω := eq_neg_of_add_eq_zero_right heq₂
    exact h1.trans h2.symm
  have habs_real : |(l₁ : ℝ)| = |(l₂ : ℝ)| := by
    have hn := congr_arg norm hrel
    rw [norm_mul, norm_mul, hnorm i₁ hi₁, hnorm i₂ hi₂, mul_one, mul_one,
      Complex.norm_intCast, Complex.norm_intCast] at hn
    exact hn
  have habs_int : |l₁| = |l₂| := by exact_mod_cast habs_real
  have hl_cases : l₁ = l₂ ∨ l₁ = -l₂ := abs_eq_abs.mp habs_int
  have hl₁C_ne : (l₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hl₁_ne
  rcases hl_cases with rfl | hl_neg
  · have hψ : ψ i₁ = ψ i₂ := mul_left_cancel₀ hl₁C_ne hrel
    have hi : i₁ = i₂ := hdedup i₁ hi₁ i₂ hi₂ (Or.inl hψ)
    subst hi
    rfl
  · exfalso
    have hψ_neg : ψ i₁ = -ψ i₂ := by
      apply mul_left_cancel₀ hl₁C_ne
      rw [hrel, hl_neg]
      push_cast
      ring
    have hi : i₁ = i₂ := hdedup i₁ hi₁ i₂ hi₂ (Or.inr hψ_neg)
    subst hi
    have h2ψ : (2 : ℂ) * ψ i₁ = 0 := by
      have hsum : ψ i₁ + ψ i₁ = 0 := by
        nth_rw 1 [hψ_neg]
        exact neg_add_cancel (ψ i₁)
      rw [two_mul]
      exact hsum
    have hψ0 : ψ i₁ = 0 := (mul_eq_zero.mp h2ψ).resolve_left two_ne_zero
    have hn1 := hnorm i₁ hi₁
    rw [hψ0, norm_zero] at hn1
    norm_num at hn1

/-- Inductive step (`PROOF.md`, Step 3): multiplying `W` by block `t` preserves `[0, 1]`, bounds
`l1Norm ≤ 9^{K_{t+1}}`, and maintains `mean ≥ (1/2)^{t+1}`. -/
private lemma inductive_block_step {N : ℕ} (ψ : Fin N → ℂ) (L : ℕ) (t : ℕ)
    (B : Finset (Fin N))
    (hB_card : B.card ≤ blockSize t)
    (hnorm : ∀ i ∈ B, ‖ψ i‖ = 1)
    (hdedup : ∀ i₁ ∈ B, ∀ i₂ ∈ B, (ψ i₁ = ψ i₂ ∨ ψ i₁ = -ψ i₂) → i₁ = i₂)
    {W : ℂ → ℝ} (hW_bounds : ∀ z : ℂ, 0 ≤ W z ∧ W z ≤ 1)
    (R : TrigRep W) (hl1 : R.l1Norm ≤ (9 : ℝ) ^ blockStart t)
    (hmean : (1 / 2 : ℝ) ^ t ≤ R.mean) :
    let W' : ℂ → ℝ := fun z ↦ W z * prodOneSubU (blockDelta t) L ψ B.toList z
    let R' : TrigRep W' :=
      R.mul (prodOneSubURep (blockDelta_pos t) (blockDelta_le t) L ψ B.toList)
    (∀ z : ℂ, 0 ≤ W' z ∧ W' z ≤ 1) ∧
    R'.l1Norm ≤ (9 : ℝ) ^ blockStart (t + 1) ∧
    (1 / 2 : ℝ) ^ (t + 1) ≤ R'.mean := by
  dsimp only
  let δ : ℝ := blockDelta t
  have hδ0 : 0 < δ := blockDelta_pos t
  have hδ : δ ≤ 1 / 48 := blockDelta_le t
  let is : List (Fin N) := B.toList
  let W' : ℂ → ℝ := fun z ↦ W z * prodOneSubU δ L ψ is z
  let R' : TrigRep W' := R.mul (prodOneSubURep hδ0 hδ L ψ is)
  have hW'_bounds : ∀ z : ℂ, 0 ≤ W' z ∧ W' z ≤ 1 := by
    intro z
    have hW := hW_bounds z
    have hp := prodOneSubU_bounds hδ0 hδ L ψ is z
    refine ⟨mul_nonneg hW.1 hp.1, ?_⟩
    calc
      W z * prodOneSubU δ L ψ is z ≤ 1 * 1 := mul_le_mul hW.2 hp.2 hp.1 (by norm_num)
      _ = 1 := one_mul 1
  have hR'_l1 : R'.l1Norm ≤ (9 : ℝ) ^ blockStart (t + 1) := by
    change (R.mul (prodOneSubURep hδ0 hδ L ψ is)).l1Norm ≤ (9 : ℝ) ^ blockStart (t + 1)
    rw [TrigRep.mul_l1Norm, blockStart_succ, pow_add]
    have hp_l1 : (prodOneSubURep hδ0 hδ L ψ is).l1Norm ≤ (9 : ℝ) ^ blockSize t := by
      calc
        (prodOneSubURep hδ0 hδ L ψ is).l1Norm
          ≤ (9 : ℝ) ^ is.length := prodOneSubURep_l1Norm_le hδ0 hδ L ψ is
        _ = (9 : ℝ) ^ B.card := by rw [Finset.length_toList]
        _ ≤ (9 : ℝ) ^ blockSize t := pow_le_pow_right₀ (by norm_num) hB_card
    have hnn_p : 0 ≤ (prodOneSubURep hδ0 hδ L ψ is).l1Norm :=
      Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    exact mul_le_mul hl1 hp_l1 hnn_p (by positivity)
  refine ⟨hW'_bounds, hR'_l1, ?_⟩
  let Q : Fin N → ℂ → ℝ := fun i z ↦ W z * uSmooth δ L (ψ i * z).re
  let RQ : ∀ i : Fin N, TrigRep (Q i) := fun i ↦ R.mul (uRep hδ0 hδ L (ψ i))
  let R_rhs : TrigRep (fun z : ℂ ↦ W z - (is.map (fun i ↦ Q i z)).sum) :=
    R.sub (TrigRep.listSum is Q RQ)
  have hbernoulli_mean : R.mean - ∑ i ∈ B, (RQ i).mean ≤ R'.mean := by
    have hle := TrigRep.mean_le_mean R_rhs R' (fun z ↦
      bernoulli_prodOneSubU hδ0 hδ L ψ z (hW_bounds z).1 is)
    have hrhs_mean : R_rhs.mean = R.mean - ∑ i ∈ B, (RQ i).mean := by
      change (R.sub (TrigRep.listSum is Q RQ)).mean = _
      rw [TrigRep.sub_mean, TrigRep.listSum_mean]
      congr 1
      exact Finset.sum_map_toList B (fun i ↦ (RQ i).mean)
    linarith
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by simp
  let nzIcc : Finset ℤ := (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0
  have hsplit_sum : ∑ i ∈ B, (RQ i).mean =
      ((B.card : ℝ) * (6 * δ) * R.mean) +
      (∑ α : R.idx, ∑ i ∈ B, ∑ l ∈ nzIcc,
        if R.ω α + (l : ℂ) * ψ i = 0 then R.a α * uCoeff δ L l else 0) := by
    have h1 : ∀ i ∈ B, (RQ i).mean =
        ((6 * δ) * R.mean) +
        ∑ α : R.idx, ∑ l ∈ nzIcc,
          if R.ω α + (l : ℂ) * ψ i = 0 then R.a α * uCoeff δ L l else 0 := by
      intro i _
      dsimp [RQ]
      rw [mul_uRep_mean R hδ0 hδ L (ψ i)]
      have hsplit_l : ∀ α : R.idx,
          (∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            if R.ω α + (l : ℂ) * ψ i = 0 then R.a α * uCoeff δ L l else 0) =
          (if R.ω α = 0 then R.a α * (6 * δ) else 0) +
          (∑ l ∈ nzIcc, if R.ω α + (l : ℂ) * ψ i = 0 then R.a α * uCoeff δ L l else 0) := by
        intro α
        rw [← Finset.add_sum_erase _ _ h0_mem]
        congr 1
        simp [uCoeff_zero hδ0 hδ L]
      simp_rw [hsplit_l]
      rw [Finset.sum_add_distrib]
      congr 1
      unfold TrigRep.mean
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun α _ ↦ ?_)
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_const, nsmul_eq_mul]
      ring
    · exact Finset.sum_comm
  have hsix_delta : 6 * δ = 1 / (4 * (blockSize t : ℝ)) := by
    dsimp [δ, blockDelta]
    have hb_pos : 0 < (blockSize t : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (blockSize_ge_two t)
    field_simp [ne_of_gt hb_pos]
    ring
  have hR_mean_nn : 0 ≤ R.mean := le_trans (by positivity) hmean
  have hmain_ub : (B.card : ℝ) * (6 * δ) * R.mean ≤ (1 / 4) * R.mean := by
    rw [hsix_delta]
    have hb_pos : 0 < (blockSize t : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (blockSize_ge_two t)
    have hcard_le : (B.card : ℝ) ≤ (blockSize t : ℝ) := by exact_mod_cast hB_card
    have hfrac : (B.card : ℝ) * (1 / (4 * (blockSize t : ℝ))) ≤ 1 / 4 := by
      calc
        (B.card : ℝ) * (1 / (4 * (blockSize t : ℝ)))
          ≤ (blockSize t : ℝ) * (1 / (4 * (blockSize t : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 / 4 := by field_simp [ne_of_gt hb_pos]
    exact mul_le_mul_of_nonneg_right hfrac hR_mean_nn
  have herr_ub : (∑ α : R.idx, ∑ i ∈ B, ∑ l ∈ nzIcc,
      if R.ω α + (l : ℂ) * ψ i = 0 then R.a α * uCoeff δ L l else 0) ≤
      (1 / 4) * (1 / 2 : ℝ) ^ (t + 1) := by
    have hper_alpha : ∀ α : R.idx,
        (∑ i ∈ B, ∑ l ∈ nzIcc,
          if R.ω α + (l : ℂ) * ψ i = 0 then R.a α * uCoeff δ L l else 0) ≤
        |R.a α| * (6 * δ) := by
      intro α
      let S := (B ×ˢ nzIcc).filter (fun p : Fin N × ℤ ↦ R.ω α + (p.2 : ℂ) * ψ p.1 = 0)
      have hcard_S : S.card ≤ 1 := unique_resonance_card_le_one ψ B hnorm hdedup L (R.ω α)
      have hprod_sum : (∑ i ∈ B, ∑ l ∈ nzIcc,
          if R.ω α + (l : ℂ) * ψ i = 0 then R.a α * uCoeff δ L l else 0) =
          ∑ p ∈ S, R.a α * uCoeff δ L p.2 := by
        rw [← Finset.sum_product', Finset.sum_filter]
      rw [hprod_sum]
      calc
        (∑ p ∈ S, R.a α * uCoeff δ L p.2)
          ≤ |∑ p ∈ S, R.a α * uCoeff δ L p.2| := le_abs_self _
        _ ≤ ∑ p ∈ S, |R.a α * uCoeff δ L p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ S, |R.a α| * (6 * δ) := by
            refine Finset.sum_le_sum (fun p hp ↦ ?_)
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_uCoeff_le hδ0 hδ L hp.1.2.2) (abs_nonneg _)
        _ = (S.card : ℝ) * (|R.a α| * (6 * δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (|R.a α| * (6 * δ)) := by
            have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard_S
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = |R.a α| * (6 * δ) := one_mul _
    calc
      (∑ α : R.idx, ∑ i ∈ B, ∑ l ∈ nzIcc,
          if R.ω α + (l : ℂ) * ψ i = 0 then R.a α * uCoeff δ L l else 0)
        ≤ ∑ α : R.idx, |R.a α| * (6 * δ) := Finset.sum_le_sum (fun α _ ↦ hper_alpha α)
      _ = R.l1Norm * (6 * δ) := by
          unfold TrigRep.l1Norm
          rw [← Finset.sum_mul]
      _ ≤ (9 : ℝ) ^ blockStart t * (6 * δ) :=
          mul_le_mul_of_nonneg_right hl1 (by positivity)
      _ = (1 / 4) * (1 / 2 : ℝ) ^ (t + 1) := by
          rw [hsix_delta]
          unfold blockSize
          push_cast
          have h9_ne : (9 : ℝ) ^ blockStart t ≠ 0 := by positivity
          have h2_ne : (2 : ℝ) ^ (t + 1) ≠ 0 := by positivity
          rw [one_div_pow]
          field_simp [h9_ne, h2_ne]
  have htwo_pow : (1 / 2 : ℝ) ^ t = 2 * (1 / 2 : ℝ) ^ (t + 1) := by
    rw [pow_succ]
    ring
  have hpos_pow : 0 < (1 / 2 : ℝ) ^ (t + 1) := by positivity
  linarith

/-- Iterated product `W_r` over the first `r` deduplicated blocks (`PROOF.md`, Step 2). -/
noncomputable def WChain {N : ℕ} (L : ℕ) (ψ : Fin N → ℂ) (BBlk : ℕ → Finset (Fin N)) :
    ℕ → ℂ → ℝ
  | 0 => fun _ ↦ 1
  | t + 1 => fun z ↦ WChain L ψ BBlk t z * prodOneSubU (blockDelta t) L ψ (BBlk t).toList z

private lemma WChain_inductive_invariant {N : ℕ} (ψ : Fin N → ℂ) (L : ℕ)
    (BBlk : ℕ → Finset (Fin N))
    (hB_card : ∀ t : ℕ, (BBlk t).card ≤ blockSize t)
    (hnorm : ∀ t : ℕ, ∀ i ∈ BBlk t, ‖ψ i‖ = 1)
    (hdedup : ∀ t : ℕ, ∀ i₁ ∈ BBlk t, ∀ i₂ ∈ BBlk t, (ψ i₁ = ψ i₂ ∨ ψ i₁ = -ψ i₂) → i₁ = i₂)
    (r : ℕ) :
    (∀ z : ℂ, 0 ≤ WChain L ψ BBlk r z ∧ WChain L ψ BBlk r z ≤ 1) ∧
    (∃ R : TrigRep (WChain L ψ BBlk r),
      R.l1Norm ≤ (9 : ℝ) ^ blockStart r ∧ (1 / 2 : ℝ) ^ r ≤ R.mean) ∧
    (∀ t < r, ∀ i₀ ∈ BBlk t, ∀ z : ℂ,
      WChain L ψ BBlk r z ≤ 1 - uSmooth (blockDelta t) L (ψ i₀ * z).re) := by
  induction r with
  | zero =>
    dsimp only [WChain]
    refine ⟨fun _ ↦ by norm_num, ⟨TrigRep.const 1, ?_, ?_⟩, fun t ht ↦ by omega⟩
    · rw [TrigRep.const_l1Norm]
      norm_num [blockStart]
    · rw [TrigRep.const_mean]
      norm_num
  | succ r ih =>
    rcases ih with ⟨hW_bds, ⟨R, hl1, hmean⟩, hfac⟩
    have hstep := inductive_block_step ψ L r (BBlk r) (hB_card r) (hnorm r) (hdedup r)
      hW_bds R hl1 hmean
    rcases hstep with ⟨hW'_bds, hR'_l1, hR'_mean⟩
    refine ⟨hW'_bds, ⟨_, hR'_l1, hR'_mean⟩, ?_⟩
    intro t ht i₀ hi₀ z
    dsimp [WChain]
    have hp_bds := prodOneSubU_bounds (blockDelta_pos r) (blockDelta_le r) L ψ (BBlk r).toList z
    have hWr_bds := hW_bds z
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
    · calc
        WChain L ψ BBlk r z * prodOneSubU (blockDelta r) L ψ (BBlk r).toList z
          ≤ WChain L ψ BBlk r z * 1 := mul_le_mul_of_nonneg_left hp_bds.2 hWr_bds.1
        _ = WChain L ψ BBlk r z := mul_one _
        _ ≤ 1 - uSmooth (blockDelta t) L (ψ i₀ * z).re := hfac t hlt i₀ hi₀ z
    · have hi₀_list : i₀ ∈ (BBlk t).toList := Finset.mem_toList.mpr hi₀
      calc
        WChain L ψ BBlk t z * prodOneSubU (blockDelta t) L ψ (BBlk t).toList z
          ≤ 1 * prodOneSubU (blockDelta t) L ψ (BBlk t).toList z :=
            mul_le_mul_of_nonneg_right hWr_bds.2 hp_bds.1
        _ = prodOneSubU (blockDelta t) L ψ (BBlk t).toList z := one_mul _
        _ ≤ 1 - uSmooth (blockDelta t) L (ψ i₀ * z).re :=
            prodOneSubU_le_factor (blockDelta_pos t) (blockDelta_le t) L ψ hi₀_list z

/-- The counterexample sequence has no covering by any finite tuple of unit directions. -/
theorem counterSeq_no_tuple_cover (N : ℕ) (ψ : Fin N → ℂ) (hnorm : ∀ i, ‖ψ i‖ = 1) :
    (⋃ i : Fin N, pyjamaStripe (ψ i) (counterSeq i.val)) ≠ Set.univ := by
  intro hcov
  let m : ℕ := N + 1
  have hN_le_Km : N ≤ blockStart m :=
    le_trans (Nat.le_succ N) (blockStart_strictMono.id_le m)
  let IBlk (t : ℕ) : Finset (Fin N) :=
    Finset.univ.filter (fun i : Fin N ↦ blockStart t ≤ i.val ∧ i.val < blockStart (t + 1))
  let BBlk (t : ℕ) : Finset (Fin N) :=
    (IBlk t).filter (fun i : Fin N ↦ ∀ j : Fin N, j.val < i.val → ψ j ≠ ψ i ∧ ψ j ≠ -ψ i)
  have hB_card : ∀ t : ℕ, (BBlk t).card ≤ blockSize t := by
    intro t
    have hsub_card : (BBlk t).card ≤ (IBlk t).card := Finset.card_filter_le _ _
    have hinj : Set.InjOn (fun i : Fin N ↦ i.val) ↑(IBlk t) := by
      intro a _ b _ hab
      exact Fin.ext hab
    have himg_sub : (IBlk t).image (fun i : Fin N ↦ i.val) ⊆
        Finset.Ico (blockStart t) (blockStart (t + 1)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      exact Finset.mem_Ico.mpr hi.2
    have hI_card : (IBlk t).card ≤ blockSize t := by
      calc
        (IBlk t).card = ((IBlk t).image (fun i : Fin N ↦ i.val)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ico (blockStart t) (blockStart (t + 1))).card :=
          Finset.card_le_card himg_sub
        _ = blockStart (t + 1) - blockStart t := Nat.card_Ico _ _
        _ = blockSize t := by rw [blockStart_succ]; omega
    exact le_trans hsub_card hI_card
  have hB_norm : ∀ t : ℕ, ∀ i ∈ BBlk t, ‖ψ i‖ = 1 := fun _ i _ ↦ hnorm i
  have hB_dedup : ∀ t : ℕ, ∀ i₁ ∈ BBlk t, ∀ i₂ ∈ BBlk t,
      (ψ i₁ = ψ i₂ ∨ ψ i₁ = -ψ i₂) → i₁ = i₂ := by
    intro t i₁ hi₁ i₂ hi₂ hrel
    rw [Finset.mem_filter] at hi₁ hi₂
    rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · exfalso
      have hno := hi₂.2 i₁ hlt
      rcases hrel with hpos | hneg
      · exact hno.1 hpos
      · exact hno.2 hneg
    · exact Fin.ext heq
    · exfalso
      have hno := hi₁.2 i₂ hgt
      rcases hrel with hpos | hneg
      · exact hno.1 hpos.symm
      · have hsym : ψ i₂ = -ψ i₁ := by rw [hneg, neg_neg]
        exact hno.2 hsym
  have hB_cover : ∀ z : ℂ, ∃ t < m, ∃ j ∈ BBlk t, z ∈ pyjamaStripe (ψ j) (blockDelta t) := by
    intro z
    have hz : z ∈ ⋃ i : Fin N, pyjamaStripe (ψ i) (counterSeq i.val) := by
      rw [hcov]; trivial
    rw [Set.mem_iUnion] at hz
    rcases hz with ⟨i, hi⟩
    let cand : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ ψ j = ψ i ∨ ψ j = -ψ i)
    have hcand_ne : cand.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩⟩
    let j : Fin N := cand.min' hcand_ne
    have hj_mem : j ∈ cand := Finset.min'_mem cand hcand_ne
    have hj_le_i : j ≤ i :=
      Finset.min'_le cand i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩)
    have hj_rel : ψ j = ψ i ∨ ψ j = -ψ i := (Finset.mem_filter.mp hj_mem).2
    let t : ℕ := blockIdx j.val
    have ht_lt_m : t < m := by
      by_contra hge
      push Not at hge
      have hKm_le : blockStart m ≤ blockStart t := blockStart_strictMono.monotone hge
      have hjt_lo : blockStart t ≤ j.val := (blockIdx_bounds j.val).1
      have hj_lt_N : j.val < N := j.isLt
      omega
    have hj_in_B : j ∈ BBlk t := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, blockIdx_bounds j.val⟩, ?_⟩
      intro j' hj'_lt
      have hj'_lt_fin : j' < j := hj'_lt
      have hj'_not_cand : j' ∉ cand := fun hmem ↦
        not_le_of_gt hj'_lt_fin (Finset.min'_le cand j' hmem)
      rw [Finset.mem_filter] at hj'_not_cand
      push Not at hj'_not_cand
      have hni := hj'_not_cand (Finset.mem_univ j')
      refine ⟨fun heq ↦ ?_, fun hneg ↦ ?_⟩
      · rcases hj_rel with hji | hji_neg
        · exact hni.1 (heq.trans hji)
        · exact hni.2 (heq.trans hji_neg)
      · rcases hj_rel with hji | hji_neg
        · exact hni.2 (hneg.trans (congr_arg Neg.neg hji))
        · have : ψ j' = ψ i := by rw [hneg, hji_neg, neg_neg]
          exact hni.1 this
    have hwidth_le : counterSeq i.val ≤ blockDelta t := by
      have h1 : counterSeq i.val ≤ counterSeq j.val := counterSeq_antitone hj_le_i
      exact h1
    have hz_j : z ∈ pyjamaStripe (ψ j) (counterSeq i.val) := by
      rcases hj_rel with hji | hji_neg
      · rwa [hji]
      · rwa [hji_neg, pyjamaStripe_neg]
    exact ⟨t, ht_lt_m, j, hj_in_B, pyjamaStripe_mono_width hwidth_le hz_j⟩
  let L : ℕ := 2 ^ m * 24 * blockSize m
  rcases WChain_inductive_invariant ψ L BBlk hB_card hB_norm hB_dedup m with
    ⟨_, ⟨R_m, _, hRm_lb⟩, hfac⟩
  have hWm_ub : ∀ z : ℂ, WChain L ψ BBlk m z ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    intro z
    rcases hB_cover z with ⟨t, ht_lt, i₀, hi₀, k, hk⟩
    have h1 := hfac t ht_lt i₀ hi₀ z
    have h2 := one_sub_uSmooth_le_on_strip (blockDelta_pos t) (blockDelta_le t) L hk
    have hdelta_ge : blockDelta m ≤ blockDelta t := blockDelta_antitone (le_of_lt ht_lt)
    have hdm_pos : 0 < blockDelta m := blockDelta_pos m
    have hL_pos : 0 < (L : ℝ) := by
      dsimp [L]
      have hb_pos : 0 < (blockSize m : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (blockSize_ge_two m)
      push_cast
      positivity
    have hL_delta : (L : ℝ) * blockDelta m = (2 : ℝ) ^ m := by
      dsimp [L, blockDelta]
      have hb_pos : 0 < (blockSize m : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (blockSize_ge_two m)
      push_cast
      field_simp [ne_of_gt hb_pos]
    have hden_le : 2 * (L : ℝ) * blockDelta m ≤ 2 * ((L : ℝ) + 1) * blockDelta t := by
      have hL_le : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
      calc
        2 * (L : ℝ) * blockDelta m
          ≤ 2 * ((L : ℝ) + 1) * blockDelta m := by
            nlinarith
        _ ≤ 2 * ((L : ℝ) + 1) * blockDelta t :=
            mul_le_mul_of_nonneg_left hdelta_ge (by positivity)
    have h3 : 1 / (2 * ((L : ℝ) + 1) * blockDelta t) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      calc
        1 / (2 * ((L : ℝ) + 1) * blockDelta t)
          ≤ 1 / (2 * (L : ℝ) * blockDelta m) :=
            one_div_le_one_div_of_le (by positivity) hden_le
        _ = 1 / (2 * (2 : ℝ) ^ m) := by
            have : 2 * (L : ℝ) * blockDelta m = 2 * ((L : ℝ) * blockDelta m) := by ring
            rw [this, hL_delta]
        _ = (1 / 2 : ℝ) ^ (m + 1) := by
            rw [one_div_pow, pow_succ' (2 : ℝ) m]
    exact le_trans h1 (le_trans h2 h3)
  have hRm_ub : R_m.mean ≤ (1 / 2 : ℝ) ^ (m + 1) := R_m.mean_le_const hWm_ub
  have hpow_eq : (1 / 2 : ℝ) ^ m = 2 * (1 / 2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    ring
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  linarith

/-- The counterexample sequence admits no finite pyjama cover. -/
theorem counterSeq_no_finite_pyjama_cover : ¬ AdmitsFinitePyjamaCover counterSeq := by
  rintro ⟨N, ψ, _, hnorm, hcov⟩
  exact counterSeq_no_tuple_cover N ψ hnorm hcov

/-- Problem 5.1 of Sida Li (`arXiv:2611.26622v1`, Section 5, p. 41) has a negative answer. -/
def answer : Bool := false

/-- Main target: `ShrinkingPyjamaProblem` is false (`¬ ShrinkingPyjamaProblem`). -/
theorem main_target :
    if answer then ShrinkingPyjamaProblem else ¬ ShrinkingPyjamaProblem := by
  simp only [answer, Bool.false_eq_true, ↓reduceIte]
  intro hprob
  exact counterSeq_no_finite_pyjama_cover (hprob counterSeq counterSeq_isPositiveDivergent)

end Li2611

end
