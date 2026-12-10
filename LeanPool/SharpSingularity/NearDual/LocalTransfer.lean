/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.LocalTally
public import LeanPool.SharpSingularity.NearDual.LocalRatio
public import LeanPool.SharpSingularity.NearDual.Relabel
public import LeanPool.SharpSingularity.NearDual.LinAlg

/-!
# Local transfer with singleton tallies

The [earlier upstream README][transfer] identifies this argument as estimate (10).
The current cubic paper uses it in Lemma 5.2 and Corollary 5.3.

[transfer]: https://github.com/yuhaolei-ctrl/sharp-singularity-lean/blob/27b7feda1c139c04bb273f9d2c06d351464f478e/README.md#L197

For an embedded vertex set `S = e(Fin s)` in the `n`-vertex degree-three pairing model and any
nonnegative weight `Φ` of the singleton tallies `(|Z|, |J|, |H|, m, m_H)`,

`E_n |ker_p B_Z| |ker_r B_Z| Φ ≤ C^s · M`

whenever `Φ · (N/n)^{(3s-m)/2} · max(1, pr/ℓ)^{2|Z|/3} ≤ M` on all admissible tallies. Here
`N = 16 s` and `ℓ` is a prime with `ℓ² ≤ 4N`. The proof compares the local stub configuration
of `S` in the `n`- and `N`-vertex models, transfers the kernels to modulus `ℓ`, and applies the
local kernel bound (9) at size `N`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {s : ℕ}

/-! ### Helpers -/

theorem card_ext {M : ℕ} (e : Fin s ↪ Fin M) : Fintype.card (Ext M e) = M - s := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  congr 1
  exact (Fintype.card_congr (Equiv.refl _)).trans
    ((Set.card_range_of_injective e.injective).trans (Fintype.card_fin s))

theorem pairExp_congr {n d : ℕ} {f g : Equiv.Perm (Fin n × Fin d) → ℝ}
    (h : ∀ σ, IsPairing σ → f σ = g σ) : pairExp n d f = pairExp n d g := by
  unfold pairExp
  congr 1
  exact sum_congr rfl fun σ hσ => h σ (isPairing_of_mem hσ)

theorem pairExp_mono {n d : ℕ} {f g : Equiv.Perm (Fin n × Fin d) → ℝ}
    (h : ∀ σ, IsPairing σ → f σ ≤ g σ) : pairExp n d f ≤ pairExp n d g := by
  unfold pairExp
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ hσ => h σ (isPairing_of_mem hσ))
    (Nat.cast_nonneg _)

theorem pairExp_const_mul {n d : ℕ} (c : ℝ) (f : Equiv.Perm (Fin n × Fin d) → ℝ) :
    pairExp n d (fun σ => c * f σ) = c * pairExp n d f := by
  unfold pairExp
  rw [← mul_sum, mul_div_assoc]

/-! ### The local weight -/

section Weight

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The local integrand `|ker_p B_Z| |ker_r B_Z| Φ(tallies)`. -/
noncomputable def locG (p r : ℕ) [NeZero p] [NeZero r] (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
    (φ : Fin s × Fin 3 → LocTgt E s) : ℝ :=
  ((kerL φ (zL φ) p * kerL φ (zL φ) r : ℕ) : ℝ) *
    Φ (zL φ).card (jL φ).card (hSetL φ).card (mL φ) (mHL φ)

theorem locG_nonneg (p r : ℕ) [NeZero p] [NeZero r] {Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ}
    (hΦ : ∀ z j h m mH, 0 ≤ Φ z j h m mH) (φ : Fin s × Fin 3 → LocTgt E s) :
    0 ≤ locG p r Φ φ :=
  mul_nonneg (Nat.cast_nonneg _) (hΦ _ _ _ _ _)

theorem locG_relab {E' : Type*} [Fintype E'] [DecidableEq E'] (p r : ℕ) [NeZero p] [NeZero r]
    (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    locG p r Φ (relab ι φ) = locG p r Φ φ := by
  unfold locG
  rw [zL_relab, jL_relab, hSetL_relab, mL_relab, mHL_relab, kerL_relab, kerL_relab]

end Weight

theorem locG_locOf {M : ℕ} (e : Fin s ↪ Fin M) {σ : Equiv.Perm (Fin M × Fin 3)}
    (hσ : IsPairing σ) (p r : ℕ) [NeZero p] [NeZero r] (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ((kerOn (pairMat σ) (zSet (pairMat σ) (univ.map e)) p *
        kerOn (pairMat σ) (zSet (pairMat σ) (univ.map e)) r : ℕ) : ℝ) *
      Φ (zSet (pairMat σ) (univ.map e)).card (jSet (pairMat σ) (univ.map e)).card
        (hSet (pairMat σ) (univ.map e)).card (mCnt (pairMat σ) (univ.map e))
        (mHCnt (pairMat σ) (univ.map e)) = locG p r Φ (locOf e σ) := by
  unfold locG
  rw [zSet_locOf e hσ, jSet_locOf e hσ, hSet_locOf e hσ, mCnt_locOf e hσ, mHCnt_locOf e hσ,
    kerOn_locOf e hσ, kerOn_locOf e hσ, card_map, card_map, card_map]

/-! ### Termwise comparison of weights -/

theorem term_ratio_le {n s : ℕ} (hs : 1 ≤ s) (hNn : 16 * s ≤ n) (hn : Even (n * 3))
    {E : Type*} [Fintype E] [DecidableEq E] {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ)
    {G : ℝ} (hG : 0 ≤ G) :
    G * ((pairCount (3 * n - 2 * pairCntL φ) : ℝ) / pairCount (3 * n)) *
        (((n - s).descFactorial (suppE φ).card : ℝ) / (16 * s - s).descFactorial (suppE φ).card) ≤
      2 ^ (6 * s) * ((((16 * s : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - mL φ) / 2) * G) *
        ((pairCount (3 * (16 * s) - 2 * pairCntL φ) : ℝ) / pairCount (3 * (16 * s))) := by
  obtain ⟨hka, hexp⟩ := exponent_ineq hφ
  rw [extV_eq_card_suppE] at hka hexp
  have ha := pairCntL_le hφ
  have hk := card_suppE_le φ
  have hW := weight_ratio_le (n := n) (N := 16 * s) (s := s) (a := pairCntL φ)
    (k := (suppE φ).card) hs rfl hNn ha hk hka (by rw [mul_comm]; exact hn)
    ⟨24 * s, by ring⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx0 : (0 : ℝ) < ((16 * s : ℕ) : ℝ) / n := by
    have : (0 : ℝ) < ((16 * s : ℕ) : ℝ) := by exact_mod_cast (show 0 < 16 * s by omega)
    positivity
  have hx1 : ((16 * s : ℕ) : ℝ) / n ≤ 1 := by
    rw [div_le_one hn0]; exact_mod_cast hNn
  have hpow : (((16 * s : ℕ) : ℝ) / n) ^ (pairCntL φ - (suppE φ).card) ≤
      (((16 * s : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - mL φ) / 2) := by
    rw [← Real.rpow_natCast]
    exact pow_le_pow_of_le_exp hx0 hx1 (sub_cast_ge hka hexp)
  have h2 : (2 : ℝ) ^ (pairCntL φ + (suppE φ).card) ≤ 2 ^ (6 * s) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hw0 : (0 : ℝ) ≤ (pairCount (3 * (16 * s) - 2 * pairCntL φ) : ℝ) / pairCount (3 * (16 * s)) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpw0 : (0 : ℝ) ≤ (((16 * s : ℕ) : ℝ) / n) ^ (pairCntL φ - (suppE φ).card) := by positivity
  calc G * ((pairCount (3 * n - 2 * pairCntL φ) : ℝ) / pairCount (3 * n)) *
        (((n - s).descFactorial (suppE φ).card : ℝ) / (16 * s - s).descFactorial (suppE φ).card)
      = G * (((pairCount (3 * n - 2 * pairCntL φ) : ℝ) / pairCount (3 * n)) *
        (((n - s).descFactorial (suppE φ).card : ℝ) /
          (16 * s - s).descFactorial (suppE φ).card)) := by ring
    _ ≤ G * (2 ^ (pairCntL φ + (suppE φ).card) *
          (((16 * s : ℕ) : ℝ) / n) ^ (pairCntL φ - (suppE φ).card) *
          ((pairCount (3 * (16 * s) - 2 * pairCntL φ) : ℝ) / pairCount (3 * (16 * s)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hG
        exact_mod_cast hW
    _ ≤ G * (2 ^ (6 * s) * (((16 * s : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - mL φ) / 2) *
          ((pairCount (3 * (16 * s) - 2 * pairCntL φ) : ℝ) / pairCount (3 * (16 * s)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hG
        refine mul_le_mul_of_nonneg_right ?_ hw0
        exact mul_le_mul h2 hpow hpw0 (by positivity)
    _ = _ := by ring

/-! ### The `N`-model integrand -/

theorem integrand_le {s : ℕ} {σ : Equiv.Perm (Fin (16 * s) × Fin 3)} (hσ : IsPairing σ)
    (e' : Fin s ↪ Fin (16 * s)) (n : ℕ) {p r ℓ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : r = 1 ∨ (r.Prime ∧ 3 < r ∧ r ≠ p)) (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ)
    [NeZero p] [NeZero r] [NeZero ℓ] (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
    (hΦ : ∀ z j h m mH, 0 ≤ Φ z j h m mH) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z j h m mH : ℕ, z + j + h = s → m = j + mH → 2 * h ≤ mH → mH ≤ 3 * h →
      Φ z j h m mH * (((16 * s : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - m) / 2) *
        (max 1 (((p * r : ℕ) : ℝ) / ℓ)) ^ ((2 / 3 : ℝ) * z) ≤ M) :
    (((16 * s : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - mL (locOf e' σ)) / 2) *
        locG p r Φ (locOf e' σ) ≤ 3 ^ s * M * (kerCount (pairMat σ) ℓ : ℝ) := by
  set φ := locOf e' σ with hφdef
  set X := max 1 (((p * r : ℕ) : ℝ) / ℓ)
  set Zg := (zL φ).map e'
  have hk := kerOn_compare_real (isDeg3_pairMat hσ) Zg hp hp3 hr hℓ hℓ3
  rw [kerOn_locOf e' hσ, kerOn_locOf e' hσ, kerOn_locOf e' hσ, card_map] at hk
  set Y := (((16 * s : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - mL φ) / 2)
  have hY : 0 ≤ Y := by positivity
  have hΦφ := hΦ (zL φ).card (jL φ).card (hSetL φ).card (mL φ) (mHL φ)
  have hMφ := hM (zL φ).card (jL φ).card (hSetL φ).card (mL φ) (mHL φ) (card_zL_add φ)
    (mL_eq φ) (two_card_hSetL_le φ) (mHL_le φ)
  have hz : (zL φ).card ≤ s := by have := card_zL_add φ; omega
  have h3 : (3 : ℝ) ^ (zL φ).card ≤ 3 ^ s := pow_le_pow_right₀ (by norm_num) hz
  have hkl : (kerL φ (zL φ) ℓ : ℝ) ≤ kerCount (pairMat σ) ℓ := by
    rw [← kerOn_locOf e' hσ]; exact_mod_cast kerOn_le_kerCount _ _ _
  have hX : 0 ≤ X ^ ((2 / 3 : ℝ) * (zL φ).card) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  unfold locG
  calc Y * (((kerL φ (zL φ) p * kerL φ (zL φ) r : ℕ) : ℝ) *
        Φ (zL φ).card (jL φ).card (hSetL φ).card (mL φ) (mHL φ))
      ≤ Y * ((3 ^ (zL φ).card * X ^ ((2 / 3 : ℝ) * (zL φ).card) * kerL φ (zL φ) ℓ) *
        Φ (zL φ).card (jL φ).card (hSetL φ).card (mL φ) (mHL φ)) := by
        gcongr
    _ = 3 ^ (zL φ).card * (Φ (zL φ).card (jL φ).card (hSetL φ).card (mL φ) (mHL φ) * Y *
          X ^ ((2 / 3 : ℝ) * (zL φ).card)) * kerL φ (zL φ) ℓ := by ring
    _ ≤ 3 ^ s * M * kerCount (pairMat σ) ℓ := by
        gcongr

/-! ### Estimate (10) -/

open Classical in
/-- **Local transfer in degree three**: for `S = e(Fin s)`, `16 s ≤ n`, a prime
`ℓ > 3` with `ℓ² ≤ 64 s`, and a nonnegative tally weight `Φ` dominated by `M` after the factor
`(16s/n)^{(3s-m)/2} max(1, pr/ℓ)^{2|Z|/3}`, the weighted local kernel product has expectation
at most `C^s M`. -/
theorem local_transfer {n s : ℕ} (e : Fin s ↪ Fin n) (hs : 1 ≤ s) (hNn : 16 * s ≤ n)
    (hn : Even (n * 3)) {p r ℓ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : r = 1 ∨ (r.Prime ∧ 3 < r ∧ r ≠ p)) (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ)
    [NeZero p] [NeZero r] [NeZero ℓ] (hℓN : ℓ ^ 2 ≤ 4 * (16 * s))
    (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hΦ : ∀ z j h m mH, 0 ≤ Φ z j h m mH) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z j h m mH : ℕ, z + j + h = s → m = j + mH → 2 * h ≤ mH → mH ≤ 3 * h →
      Φ z j h m mH * (((16 * s : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - m) / 2) *
        (max 1 (((p * r : ℕ) : ℝ) / ℓ)) ^ ((2 / 3 : ℝ) * z) ≤ M) :
    pairExp n 3 (fun σ => ((kerOn (pairMat σ) (zSet (pairMat σ) (univ.map e)) p *
        kerOn (pairMat σ) (zSet (pairMat σ) (univ.map e)) r : ℕ) : ℝ) *
      Φ (zSet (pairMat σ) (univ.map e)).card (jSet (pairMat σ) (univ.map e)).card
        (hSet (pairMat σ) (univ.map e)).card (mCnt (pairMat σ) (univ.map e))
        (mHCnt (pairMat σ) (univ.map e))) ≤
      (2 ^ 6 * 3 * (2 ^ 5 * Real.exp 1 ^ 2 * Real.sqrt 3) ^ 16) ^ s * M := by
  set N := 16 * s with hNdef
  have hsN : s ≤ N := by omega
  let e' : Fin s ↪ Fin N := Fin.castLEEmb hsN
  have hNe : Even (N * 3) := ⟨24 * s, by rw [hNdef]; ring⟩
  -- step 1: localize
  rw [pairExp_congr (g := fun σ => locG p r Φ (locOf e σ)) fun σ hσ => locG_locOf e hσ p r Φ]
  -- step 2: decompose in the `n`-model
  rw [pairExp_locOf e hn]
  -- step 3: relabel down to the `N`-model
  have hE : Fintype.card (Ext N e') = N - s := card_ext e'
  have hE' : Fintype.card (Ext n e) = n - s := card_ext e
  rw [sum_valid_relab (E := Ext N e') (E' := Ext n e) (by rw [hE]; omega)
    (by rw [hE, hE']; omega)
    (fun ψ => locG p r Φ ψ * ((pairCount (3 * n - 2 * pairCntL ψ) : ℝ) / pairCount (3 * n)))
    (fun φ => locG p r Φ φ * ((pairCount (3 * n - 2 * pairCntL φ) : ℝ) / pairCount (3 * n)))
    (fun ι φ _ => by simp only [locG_relab, pairCntL_relab])]
  rw [hE, hE']
  -- step 4: termwise comparison
  refine (sum_le_sum fun φ hφ => term_ratio_le hs hNn hn (mem_filter.mp hφ).2
    (locG_nonneg p r hΦ φ)).trans ?_
  -- step 5: fold back in the `N`-model
  rw [sum_congr rfl fun φ _ => mul_assoc ((2 : ℝ) ^ (6 * s)) _ _, ← mul_sum]
  have hfold := pairExp_locOf e' hNe (fun φ =>
    (((N : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - mL φ) / 2) * locG p r Φ φ)
  rw [← hfold]
  -- steps 6, 7
  have hint : pairExp N 3 (fun σ => (((N : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - mL (locOf e' σ)) / 2) *
      locG p r Φ (locOf e' σ)) ≤
      pairExp N 3 (fun σ => 3 ^ s * M * (kerCount (pairMat σ) ℓ : ℝ)) :=
    pairExp_mono fun σ hσ => integrand_le hσ e' n hp hp3 hr hℓ hℓ3 Φ hΦ hM0 hM
  rw [pairExp_const_mul] at hint
  have hker := kernel_bound_three (ℓ := ℓ) (N := N) (by omega) hNe hℓN
  have h3M : (0 : ℝ) ≤ 3 ^ s * M := by positivity
  calc (2 : ℝ) ^ (6 * s) * pairExp N 3 (fun σ =>
        (((N : ℕ) : ℝ) / n) ^ (((3 * s : ℝ) - mL (locOf e' σ)) / 2) * locG p r Φ (locOf e' σ))
      ≤ 2 ^ (6 * s) * (3 ^ s * M * (2 ^ 5 * Real.exp 1 ^ 2 * Real.sqrt 3) ^ N) := by
        refine mul_le_mul_of_nonneg_left (hint.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hker h3M
    _ = (2 ^ 6 * 3 * (2 ^ 5 * Real.exp 1 ^ 2 * Real.sqrt 3) ^ 16) ^ s * M := by
        rw [hNdef, pow_mul (2 ^ 5 * Real.exp 1 ^ 2 * Real.sqrt 3) 16 s, pow_mul (2 : ℝ) 6 s]
        generalize (2 ^ 5 * Real.exp 1 ^ 2 * Real.sqrt 3) ^ 16 = K
        rw [mul_pow, mul_pow]
        ring

end SharpSingularity
