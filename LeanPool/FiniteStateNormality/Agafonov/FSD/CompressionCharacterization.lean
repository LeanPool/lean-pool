/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.GamblerCompressor
public import LeanPool.FiniteStateNormality.Agafonov.FSD.CompressorGambler
public import LeanPool.FiniteStateNormality.Agafonov.FSD.UniformGambler

/-!
# The compression characterization

Dai, Lathrop, Lutz and Mayordomo (2004), Theorem 7.2.
The strict gap between a threshold and an infimum absorbs block
overhead. Ordinary success and the lower compression rate both
use arbitrarily late prefixes.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology
open scoped BigOperators

open Classical in
private theorem two_pos : (0 : ℝ) < 2 := by norm_num

open Classical in
private theorem penalty_ratio_tendsto (C : Compressor) :
    Tendsto (fun k : ℕ => C.blockPenalty k / (k : ℝ)) atTop (𝓝 0) := by
  let A : ℝ := (⌈Real.logb 2 (C.states : ℝ)⌉₊ : ℝ) +
    Real.logb 2 (C.maxOutputLength : ℝ) + 1
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_div_atTop_nhds_zero_nat A).add (hlog.div_const (Real.log 2))
  simp only [zero_div, add_zero] at h
  convert h using 1
  funext k
  dsimp [Compressor.blockPenalty, A, Real.logb]
  ring

open Classical in
private theorem grow_after_constant_loss {δ : ℝ} (hδ : 0 < δ) (K M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M < (2 : ℝ) ^ (δ * n - K) := by
  let a : ℝ := (2 : ℝ) ^ (-K)
  have ha : 0 < a := Real.rpow_pos_of_pos two_pos _
  have hp : Tendsto (fun n : ℕ => ((2 : ℝ) ^ δ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hδ)
  filter_upwards [hp.eventually (eventually_gt_atTop (M/a))] with n hn
  have hb := (div_lt_iff₀ ha).mp hn
  change M < ((2 : ℝ)^δ)^n * (2 : ℝ)^(-K) at hb
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
    ← sub_eq_add_neg] at hb
  exact hb

open Classical in
private theorem dim_le_compression (S : Sequence) : paperDim {S} ≤ fsCompressionRatio S := by
  apply le_of_forall_pos_le_add
  intro η hη
  let s := fsCompressionRatio S + η
  have hs : fsCompressionRatio S < s := lt_add_of_pos_right _ hη
  obtain ⟨t, ht, hts⟩ := exists_between hs
  obtain ⟨C, hC, hCt⟩ := exists_ratio_lt S ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((penalty_ratio_tendsto C).eventually (gt_mem_nhds (sub_pos.mpr hts)))
  let k := max N 1
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hsmall : C.blockPenalty k / (k : ℝ) < s-t := hN k (le_max_left _ _)
  obtain ⟨G, hG⟩ := compressorGamblerConstruction_holds C k hk
  refine paperDim_le_of_mem ⟨(fsCompressionRatio_nonneg S).trans hs.le, G, ?_⟩
  intro T hT M L
  have hTS : T = S := hT
  subst T
  let δ := s - t - C.blockPenalty k/(k : ℝ)
  let K := (k : ℝ)*C.maxOutputLength + C.blockPenalty k
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨P, hP⟩ := eventually_atTop.mp (grow_after_constant_loss hδ K M)
  obtain ⟨n, hn, hratio⟩ := C.cofinal_lt_of_ratio_lt S hCt (max (max L P) 1)
  have hnL : L ≤ n := (le_max_left L P).trans ((le_max_left _ _).trans hn)
  have hnP : P ≤ n := (le_max_right L P).trans ((le_max_left _ _).trans hn)
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
  let w := pref S n
  have hw : w.length = n := List.length_ofFn
  have hsize : ((C.encode w).length : ℝ) < t * n := (div_lt_iff₀ hnR).mp hratio
  have hbound := compressorGamblerBound_holds C k hk G hG hC w
  refine ⟨n, hnL, (hP n hnP).trans_le ?_⟩
  change _ ≤ G.gale s w
  rw [Gambler.gale]
  calc
    _ = (2 : ℝ) ^ ((s - 1) * w.length) *
        (2 : ℝ) ^ (δ * n - K - (s - 1) * w.length) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg two_pos.le _)
      apply le_trans _ hbound
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hw]
      have he : δ * n - K - (s-1)*n =
          (n : ℝ) - t*n - (n : ℝ)/(k : ℝ)*C.blockPenalty k - K := by
        dsimp only [δ]
        ring
      rw [he]
      linarith [hsize]

open Classical in
private theorem normalize_positive (G : Gambler) (h : G.accounts = 1)
    (hpos : G.nonvanishing) {s : ℝ} {S : Sequence} (hG : Succeeds (G.gale s) S) :
    ∃ H : Gambler, H.accounts = 1 ∧ H.nonvanishing ∧ H.capital [] = 1 ∧ Succeeds (H.gale s) S := by
  let j := G.sole h
  let H : Gambler := {G with seed := fun _ => 1, seed_nonneg := fun _ => zero_le_one}
  have hc : 0 < G.seed j := by
    by_contra hz
    have he : G.seed j = 0 := le_antisymm (le_of_not_gt hz) (G.seed_nonneg j)
    obtain ⟨n, _, hn⟩ := hG 0 0
    rw [Gambler.gale, G.capital_single h, show G.sole h = j from rfl, he,
      zero_mul, Rat.cast_zero, mul_zero] at hn
    exact lt_irrefl _ hn
  have hfund (q : Fin G.states) (w : Word) :
      H.multiplier (H.sole h) q w = G.multiplier j q w := by
    induction w generalizing q with
    | nil => rfl
    | cons b w ih =>
      change (2 * (if b then G.bet q j else 1-G.bet q j)) *
        H.multiplier (H.sole h) (G.step q b) w =
        (2 * (if b then G.bet q j else 1-G.bet q j)) * G.multiplier j (G.step q b) w
      rw [ih]
  have hvalue (w : Word) : G.gale s w = (G.seed j : ℝ) * H.gale s w := by
    rw [Gambler.gale, Gambler.gale, G.capital_single h, H.capital_single h]
    change (2 : ℝ)^((s-1)*w.length) * ((G.seed j * G.multiplier j G.start w : ℚ) : ℝ) =
      (G.seed j : ℝ) * ((2 : ℝ)^((s-1)*w.length) *
        ((1 * H.multiplier (H.sole h) G.start w : ℚ) : ℝ))
    rw [one_mul, hfund, Rat.cast_mul]
    ring
  have hunit : H.capital [] = 1 := by
    rw [H.capital_single h, Gambler.multiplier, mul_one]
  have hcR : 0 < (G.seed j : ℝ) := by exact_mod_cast hc
  refine ⟨H,h,hpos,hunit,(succeeds_mul_const hcR).mp ?_⟩
  intro M N
  obtain ⟨n,hn,hm⟩ := hG M N
  rw [hvalue] at hm
  exact ⟨n,hn,hm⟩

open Classical in
private theorem compression_le_dim (S : Sequence) : fsCompressionRatio S ≤ paperDim {S} := by
  apply le_of_forall_pos_le_add
  intro η hη
  let s := paperDim {S} + η
  have hs : paperDim {S} < s := lt_add_of_pos_right _ hη
  obtain ⟨t, hdt, hts⟩ := exists_between hs
  obtain ⟨u, hdu, hut⟩ := exists_between hdt
  obtain ⟨_, G, hone, hg⟩ := mem_oneAccountExponents_of_dim_lt hdu
  obtain ⟨P, hpone, hp, hApprox⟩ := positiveApproximation_holds G hone (t-u) (sub_pos.mpr hut)
  have hdom (w : Word) : G.gale u w ≤ P.gale t w := by
    have hscale : (2 : ℝ)^((t-1)*w.length) * (2 : ℝ)^(-(t-u)*w.length) =
        (2 : ℝ)^((u-1)*w.length) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    have hle := mul_le_mul_of_nonneg_left (hApprox w) (Real.rpow_nonneg two_pos.le ((t-1)*w.length))
    rw [← mul_assoc, hscale] at hle
    exact hle
  have hS : Succeeds (P.gale t) S := by
    intro M N
    obtain ⟨n,hn,hm⟩ := hg S (Set.mem_singleton S) M N
    exact ⟨n,hn,hm.trans_le (hdom _)⟩
  obtain ⟨H,hHone,hH,hunit,hSucc⟩ := normalize_positive P hpone hp hS
  obtain ⟨k,hk⟩ := exists_nat_gt (2/(s-t))
  have hkpos : (0 : ℝ) < k := (div_pos (by norm_num) (sub_pos.mpr hts)).trans hk
  have hkN : 0 < k := by exact_mod_cast hkpos
  have hkerr : 2/(k : ℝ) < s-t := (div_lt_iff₀ hkpos).mpr (by
    simpa only [mul_comm] using (div_lt_iff₀ (sub_pos.mpr hts)).mp hk)
  obtain ⟨C,hC,hIL⟩ := gamblerCompressorConstruction_holds H k hkN hHone hH hunit
  apply (fsCompressionRatio_le S C hIL).trans
  apply (C.ratio_le_of_cofinal S (t+2/(k : ℝ)) ?_).trans
  · linarith
  · intro N
    obtain ⟨n,hn,hm⟩ := hSucc 1 (max N 1)
    have hnpos : 0 < (n : ℝ) :=
      by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn))
    let w := pref S n
    have hw : w.length = n := List.length_ofFn
    have hscale : (0 : ℝ) < 2^((t-1)*w.length) := Real.rpow_pos_of_pos two_pos _
    have hpos : (0 : ℝ) < H.capital w := by
      exact pos_of_mul_pos_right (zero_lt_one.trans hm) hscale.le
    have hlog := Real.log_pos hm
    change 0 < Real.log ((2 : ℝ)^((t-1)*w.length) * (H.capital w : ℝ)) at hlog
    rw [Real.log_mul hscale.ne' hpos.ne', Real.log_rpow two_pos, hw] at hlog
    have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlower : (1-t) * (n : ℝ) ≤ Real.logb 2 (H.capital w : ℝ) := by
      apply (le_div_iff₀ hl2).mpr
      linarith
    have hlen := gamblerCompressorBound_holds H k hkN C hHone hH hunit hC w
    rw [hw] at hlen
    refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
    change ((C.encode w).length : ℝ) / n ≤ _
    apply (div_le_iff₀ hnpos).mpr
    nlinarith

open Classical in
/-- The lower lossless compression ratio equals finite-state dimension (DLLM 7.2). -/
theorem compressionCharacterization_holds : compressionCharacterizationStatement := by
  intro S
  exact le_antisymm (dim_le_compression S) (compression_le_dim S)


end Agafonov.FSD
