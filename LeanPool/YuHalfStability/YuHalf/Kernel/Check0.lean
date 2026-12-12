/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Kernel.Defs
public import LeanPool.YuHalfStability.YuHalf.Cert.Check0Eval

/-!
# `YuHalf.Kernel.Check0`: Analytical Consequences of `check0All_true` (Proposition 3.2)

Connects the pure-core kernel certificate `YuHalf.Cert.Check0Eval.check0All_true` to `ℝ`:
1. Exact 19-band rational partition covering `d ∈ (0, 1/20]` (`ρ ∈ [9/10, 1)`).
2. Global strict concavity `G''(p) < 0` on `(0, 1)`, strict concavity of `G_kern` on `[0, 1]`,
   positivity `G_kern p > 0` on `(0, 1)`, strict decrease of `G_deriv1` on `[0, 1)`, and strict
   increase of `fSh_real` on `[0, 1]`.
3. Positivity and strict decrease of `gtilde_kern` on `[0, 1/8]`.
4. Strict increase of `KOde_real` and `dOverS2_real` on `[0, 1/16]` (`⊇ [0, 1/20]`).
5. Soundness of `GDerivPt`, `GDerivSafe`, `GValEncl`, `shEnclNonneg`, and `precomputeCornerConsts`.
-/

@[expose] public section

namespace YuHalf.Kernel

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval

/-! ## Unpacking `check0All_true` and Grid / Loop Helpers -/

private theorem check0_parts :
    checkBands = true ∧
    checkW0Loop 16 = true ∧
    checkNegGppInteriorLoop 56 = true ∧
    checkGtildeDerivLoop 8 = true ∧
    B.pos (gtildeVal (B.ofRat 1 8)) = true ∧
    checkKOdeLoop 16 = true ∧
    checkCornerBounds = true := by
  obtain ⟨h1, r1⟩ := band_eq_true_iff.mp check0All_true
  obtain ⟨h2, r2⟩ := band_eq_true_iff.mp r1
  obtain ⟨h2a, h2b⟩ := band_eq_true_iff.mp h2
  obtain ⟨h3, r3⟩ := band_eq_true_iff.mp r2
  obtain ⟨h3a, h3b⟩ := band_eq_true_iff.mp h3
  obtain ⟨h4, h5⟩ := band_eq_true_iff.mp r3
  exact ⟨h1, h2a, h2b, h3a, h3b, h4, h5⟩

private theorem nat_grid_cover (P : ℝ → Prop) (e : Nat → ℝ) {n : Nat} (hn : 0 < n)
    (hstep : ∀ k < n, ∀ x, e k ≤ x → x ≤ e (k + 1) → P x)
    {x : ℝ} (h0 : e 0 ≤ x) (hnx : x ≤ e n) : P x := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · exact hstep 0 Nat.zero_lt_one x h0 hnx
    · rcases le_total x (e (m + 1)) with hle | hge
      · exact ih (Nat.succ_pos m) (fun k hk => hstep k (Nat.lt_succ_of_lt hk)) hle
      · exact hstep (m + 1) (Nat.lt_succ_self _) x hge hnx

private theorem Bmem_hull_rat64 (k : Nat) {t : ℝ}
    (hlo : (k : ℝ) / 64 ≤ t) (hhi : t ≤ ((k + 1 : Nat) : ℝ) / 64) :
    Bmem (B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)) t := by
  have ha : Bmem (B.ofRat (Int.ofNat k) 64) ((k : ℝ) / 64) := by
    simpa using Bmem_ofRat (Int.ofNat k) 64
  have hb : Bmem (B.ofRat (Int.ofNat (k + 1)) 64) (((k + 1 : Nat) : ℝ) / 64) := by
    simpa using Bmem_ofRat (Int.ofNat (k + 1)) 64
  exact Bmem_hull ha hb ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_right _ _)⟩

private theorem psiJet_sound_proj {tB : B} {t : ℝ}
    (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    Bmem (psiJet tB).1 (psi_kern t) ∧
    Bmem (psiJet tB).2.1 (deriv psi_kern t) ∧
    Bmem (psiJet tB).2.2 (deriv (deriv psi_kern) t) := by
  rcases hpj : psiJet tB with ⟨pj0, pj1, pj2⟩
  have h := psiJet_sound ht ht0 ht1
  rw [hpj] at h
  exact h

/-! ## 0a. Exact 19-Band Partition of `(0, 1/20]` -/

theorem allBands_length : allBands.length = 19 := rfl

private theorem checkBandWellFormed_unpack {b : BandSpec} (h : checkBandWellFormed b = true) :
    0 < b.dLo.den ∧ 0 < b.dHi.den ∧
    0 ≤ b.dLoR ∧ b.dLoR < b.dHiR ∧
    1 / 2 < b.alR ∧ b.alR < 1 ∧
    0 < b.muR ∧ b.muR < b.lamR := by
  unfold checkBandWellFormed at h
  obtain ⟨c1, r⟩ := band_eq_true_iff.mp h
  obtain ⟨c2, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c3, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c4, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c5, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c6, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c7, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c8, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c9, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c10, c11⟩ := band_eq_true_iff.mp r
  have hdLo_den : 0 < b.dLo.den := Eq.mp Nat.blt_eq c1
  have hdHi_den : 0 < b.dHi.den := Eq.mp Nat.blt_eq c2
  have hal_den : 0 < b.al.den := Eq.mp Nat.blt_eq c3
  have hmu_den : 0 < b.mu.den := Eq.mp Nat.blt_eq c4
  have hlam_den : 0 < b.lam.den := Eq.mp Nat.blt_eq c5
  have hdLo_num : 0 ≤ b.dLo.num := of_decide_eq_true c6
  have hmu_num : 0 < b.mu.num := of_decide_eq_true c7
  have hd_lt : b.dLo.num * Int.ofNat b.dHi.den < b.dHi.num * Int.ofNat b.dLo.den :=
    of_decide_eq_true c8
  have hal_gt : Int.ofNat b.al.den < b.al.num * 2 := of_decide_eq_true c9
  have hal_lt : b.al.num < Int.ofNat b.al.den := of_decide_eq_true c10
  have hmu_lt : b.mu.num * Int.ofNat b.lam.den < b.lam.num * Int.ofNat b.mu.den :=
    of_decide_eq_true c11
  have hdLo_denR : (0 : ℝ) < b.dLo.den := Nat.cast_pos.mpr hdLo_den
  have hdHi_denR : (0 : ℝ) < b.dHi.den := Nat.cast_pos.mpr hdHi_den
  have hal_denR : (0 : ℝ) < b.al.den := Nat.cast_pos.mpr hal_den
  have hmu_denR : (0 : ℝ) < b.mu.den := Nat.cast_pos.mpr hmu_den
  have hlam_denR : (0 : ℝ) < b.lam.den := Nat.cast_pos.mpr hlam_den
  refine ⟨hdLo_den, hdHi_den, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold BandSpec.dLoR RatPair.toR
    exact div_nonneg (by exact_mod_cast hdLo_num) hdLo_denR.le
  · unfold BandSpec.dLoR BandSpec.dHiR RatPair.toR
    rw [div_lt_div_iff₀ hdLo_denR hdHi_denR]
    exact_mod_cast hd_lt
  · unfold BandSpec.alR RatPair.toR
    rw [div_lt_div_iff₀ (by positivity) hal_denR]
    have hal_gtR : (b.al.den : ℝ) < (b.al.num : ℝ) * 2 := by exact_mod_cast hal_gt
    linarith
  · unfold BandSpec.alR RatPair.toR
    rw [div_lt_one hal_denR]
    exact_mod_cast hal_lt
  · unfold BandSpec.muR RatPair.toR
    exact div_pos (by exact_mod_cast hmu_num) hmu_denR
  · unfold BandSpec.muR BandSpec.lamR RatPair.toR
    rw [div_lt_div_iff₀ hmu_denR hlam_denR]
    exact_mod_cast hmu_lt

private theorem checkBandChain_head_wf {b : BandSpec} {rest : List BandSpec}
    (h : checkBandChain (b :: rest) = true) : checkBandWellFormed b = true := by
  cases rest with
  | nil => exact (band_eq_true_iff.mp h).1
  | cons b2 rest' => exact (band_eq_true_iff.mp h).1

private theorem checkBandChain_valid :
    ∀ (l : List BandSpec), checkBandChain l = true → ∀ (i : Fin l.length), (l.get i).Valid
  | [], h, _ => Bool.noConfusion h
  | [b], h, ⟨0, _⟩ => by
    obtain ⟨hwf, hhi⟩ := band_eq_true_iff.mp h
    obtain ⟨_, hdHi_den, h1, h2, h3, h4, h5, h6⟩ := checkBandWellFormed_unpack hwf
    have hhi_eq : (b.dHi.num : ℝ) * 20 = (b.dHi.den : ℝ) := by
      exact_mod_cast of_decide_eq_true hhi
    have hdHi_denR : (0 : ℝ) < b.dHi.den := Nat.cast_pos.mpr hdHi_den
    have hdHi_le : b.dHiR ≤ 1 / 20 := by
      unfold BandSpec.dHiR RatPair.toR
      have : (b.dHi.num : ℝ) / (b.dHi.den : ℝ) = 1 / 20 := by
        rw [div_eq_div_iff hdHi_denR.ne' (by norm_num)]; linarith
      linarith
    exact ⟨h1, h2, hdHi_le, h3, h4, h5, h6⟩
  | [b], _, ⟨n + 1, hi⟩ => absurd hi (by simp)
  | b1 :: b2 :: rest, h, i => by
    obtain ⟨hwf1, r1⟩ := band_eq_true_iff.mp h
    obtain ⟨hjoin, hchain⟩ := band_eq_true_iff.mp r1
    have ih := checkBandChain_valid (b2 :: rest) hchain
    rcases i with ⟨_ | k, hk⟩
    · obtain ⟨_, hdHi1_den, h1, h2, h3, h4, h5, h6⟩ := checkBandWellFormed_unpack hwf1
      have hwf2 := checkBandChain_head_wf hchain
      obtain ⟨hdLo2_den, _, _, _, _, _, _, _⟩ := checkBandWellFormed_unpack hwf2
      have hb2_valid : b2.Valid := ih ⟨0, Nat.succ_pos _⟩
      have hjoinR : (b1.dHi.num : ℝ) * (b2.dLo.den : ℝ) =
          (b2.dLo.num : ℝ) * (b1.dHi.den : ℝ) := by
        exact_mod_cast of_decide_eq_true hjoin
      have hdHi1_eq : b1.dHiR = b2.dLoR := by
        unfold BandSpec.dHiR BandSpec.dLoR RatPair.toR
        rw [div_eq_div_iff (Nat.cast_pos.mpr hdHi1_den).ne' (Nat.cast_pos.mpr hdLo2_den).ne']
        exact hjoinR
      have hdHi1_le : b1.dHiR ≤ 1 / 20 := by
        linarith [hb2_valid.dLo_lt_dHi, hb2_valid.dHi_le_max, hdHi1_eq]
      exact ⟨h1, h2, hdHi1_le, h3, h4, h5, h6⟩
    · exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem band_valid (i : Fin 19) : (allBands.get (i.cast allBands_length.symm)).Valid := by
  have hb := check0_parts.1
  unfold checkBands at hb
  exact checkBandChain_valid allBands (band_eq_true_iff.mp hb).2 (i.cast allBands_length.symm)

private theorem checkBandChain_cover :
    ∀ (b1 : BandSpec) (rest : List BandSpec),
      checkBandChain (b1 :: rest) = true →
      ∀ {d : ℝ}, b1.dLoR ≤ d → d ≤ 1 / 20 →
        ∃ i : Fin (b1 :: rest).length,
          ((b1 :: rest).get i).dLoR ≤ d ∧ d ≤ ((b1 :: rest).get i).dHiR
  | b, [], h, d, hdLo, hdHi => by
    obtain ⟨hwf, hhi⟩ := band_eq_true_iff.mp h
    obtain ⟨_, hdHi_den, _, _, _, _, _, _⟩ := checkBandWellFormed_unpack hwf
    have hhi_eq : (b.dHi.num : ℝ) * 20 = (b.dHi.den : ℝ) := by
      exact_mod_cast of_decide_eq_true hhi
    have hdHi_eq : b.dHiR = 1 / 20 := by
      unfold BandSpec.dHiR RatPair.toR
      rw [div_eq_div_iff (Nat.cast_pos.mpr hdHi_den).ne' (by norm_num)]
      linarith
    exact ⟨⟨0, Nat.zero_lt_one⟩, hdLo, hdHi_eq ▸ hdHi⟩
  | b1, b2 :: rest, h, d, hdLo, hdHi => by
    obtain ⟨hwf1, r1⟩ := band_eq_true_iff.mp h
    obtain ⟨hjoin, hchain⟩ := band_eq_true_iff.mp r1
    obtain ⟨_, hdHi1_den, _, _, _, _, _, _⟩ := checkBandWellFormed_unpack hwf1
    obtain ⟨hdLo2_den, _, _, _, _, _, _, _⟩ :=
      checkBandWellFormed_unpack (checkBandChain_head_wf hchain)
    have hjoinR : (b1.dHi.num : ℝ) * (b2.dLo.den : ℝ) =
        (b2.dLo.num : ℝ) * (b1.dHi.den : ℝ) := by
      exact_mod_cast of_decide_eq_true hjoin
    have hdHi1_eq : b1.dHiR = b2.dLoR := by
      unfold BandSpec.dHiR BandSpec.dLoR RatPair.toR
      rw [div_eq_div_iff (Nat.cast_pos.mpr hdHi1_den).ne' (Nat.cast_pos.mpr hdLo2_den).ne']
      exact hjoinR
    rcases le_total d b1.dHiR with hle | hge
    · exact ⟨⟨0, Nat.succ_pos _⟩, hdLo, hle⟩
    · obtain ⟨j, hj1, hj2⟩ := checkBandChain_cover b2 rest hchain (hdHi1_eq ▸ hge) hdHi
      exact ⟨j.succ, hj1, hj2⟩

private theorem checkBands_list_cover (l : List BandSpec)
    (h : (match l with
      | [] => false
      | b0 :: _ => band (decide (b0.dLo.num = 0)) (checkBandChain l)) = true)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 20) :
    ∃ i : Fin l.length, (l.get i).dLoR ≤ d ∧ d ≤ (l.get i).dHiR := by
  cases l with
  | nil => exact Bool.noConfusion h
  | cons b0 rest =>
    obtain ⟨hd0_eq, hchain⟩ := band_eq_true_iff.mp h
    have hnum0 : b0.dLo.num = 0 := of_decide_eq_true hd0_eq
    have hdLo0 : b0.dLoR = 0 := by unfold BandSpec.dLoR RatPair.toR; simp [hnum0]
    exact checkBandChain_cover b0 rest hchain (hdLo0 ▸ hd0) hd1

theorem allBands_cover {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20) :
    ∃ i : Fin 19,
      let b := allBands.get (i.cast allBands_length.symm)
      b.dLoR ≤ d ∧ d ≤ b.dHiR := by
  obtain ⟨j, hj1, hj2⟩ := checkBands_list_cover allBands check0_parts.1 hd0.le hd1
  refine ⟨j.cast allBands_length, ?_⟩
  have hcast : (j.cast allBands_length).cast allBands_length.symm = j := Fin.ext rfl
  rw [hcast]
  exact ⟨hj1, hj2⟩

/-! ## 0b. Global Strict Concavity of `G_kern` -/

private theorem checkW0Loop_step (n : Nat) (h : checkW0Loop n = true) :
    ∀ k < n,
      let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
      let pj := psiJet tk
      let w0 := B.div
        (B.add (B.add (B.mul B.three pj.1) (B.mul (B.mul B.five tk) pj.2.1))
          (B.mul (B.sq tk) pj.2.2))
        B.four
      let rem := B.sub B.one (B.mul (B.sq tk) w0)
      B.pos w0 = true ∧ B.pos rem = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkW0Loop] at h
    dsimp only at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · exact band_eq_true_iff.mp hstep

theorem w0_pos_and_rem_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    0 < w0_kern t ∧ 0 < 1 - t ^ 2 * w0_kern t := by
  have hloop := checkW0Loop_step 16 check0_parts.2.1
  refine nat_grid_cover (fun x => 0 < w0_kern x ∧ 0 < 1 - x ^ 2 * w0_kern x)
    (fun k => (k : ℝ) / 64) (n := 16) (by omega) ?_
    (by push_cast; linarith) (by push_cast; linarith)
  intro k hk x hx0 hx1
  have hx_nonneg : 0 ≤ x := le_trans (by positivity) hx0
  have hx_le34 : x ≤ 3 / 4 := by
    have hk1 : ((k + 1 : Nat) : ℝ) ≤ 16 := by exact_mod_cast hk
    linarith
  let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
  have htk : Bmem tk x := Bmem_hull_rat64 k hx0 hx1
  obtain ⟨hpj0, hpj1, hpj2⟩ := psiJet_sound_proj htk hx_nonneg hx_le34
  have hw0B : Bmem (B.div
      (B.add (B.add (B.mul B.three (psiJet tk).1)
        (B.mul (B.mul B.five tk) (psiJet tk).2.1))
        (B.mul (B.sq tk) (psiJet tk).2.2)) B.four) (w0_kern x) := by
    unfold w0_kern
    exact Bmem_div
      (Bmem_add
        (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul (Bmem_mul Bmem_five htk) hpj1))
        (Bmem_mul (Bmem_sq htk) hpj2))
      Bmem_four
  have hremB := Bmem_sub Bmem_one (Bmem_mul (Bmem_sq htk) hw0B)
  obtain ⟨hw0_pos, hrem_pos⟩ := hloop k hk
  exact ⟨B.pos_sound hw0_pos hw0B, B.pos_sound hrem_pos hremB⟩

private theorem mem2_mul_two {f f₁ f₂ : ℝ → ℝ} {p : ℝ} {j : Jet2}
    (hj : HasJet2At f f₁ f₂ p j) :
    Bmem (B.mul B.two j.c2) (f₂ p) := by
  have heq : f₂ p = 2 * (f₂ p / 2) := by ring
  rw [heq]
  exact Bmem_mul Bmem_two hj.mem2

private theorem GJet_def (p : B) :
    GJet p = (let j := GTaylor2 p; (j.c0, j.c1, B.mul B.two j.c2)) := by
  delta GJet; rfl

private theorem GJet_snd_snd (p : B) :
    (GJet p).2.2 = B.mul B.two (GTaylor2 p).c2 := by
  rcases h : GTaylor2 p with ⟨c0, c1, c2⟩
  rw [GJet_def, h]

private theorem GJet_d2_mem {qB : B} {p : ℝ}
    (hpB : Bmem qB p) (hp0 : 0 < p) (hp1 : p < 1) :
    Bmem (GJet qB).2.2 (deriv (deriv G_kern) p) := by
  have hm := mem2_mul_two (GTaylor2_sound hpB hp0 hp1)
  rw [GJet_snd_snd]
  exact hm

private theorem brecOn2_succ_apply {α β γ : Type} (k : Nat)
    (F : (t : Nat) → Nat.below (motive := fun _ => α → β → γ) t → α → β → γ)
    (a : α) (b : β) :
    Nat.brecOn (motive := fun _ => α → β → γ) (k + 1) F a b =
      F k.succ (Nat.brecOn.go k F) a b := rfl

private theorem negGpp_def (fuel : Nat) (pa pb : B) :
    checkNegGppRec fuel pa pb =
      Nat.brecOn (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f pa pb := by
  delta checkNegGppRec; rfl

private theorem negGpp_go_fst (fuel : Nat) (pa pb : B) :
    (Nat.brecOn.go (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f).1 pa pb =
      checkNegGppRec fuel pa pb := by
  delta checkNegGppRec; rfl

private theorem checkNegGppRec_zero_of_eq (pa pb : B) (b : Bool)
    (hb : B.pos (B.neg (GJet (B.hull pa pb)).2.2) = b) :
    checkNegGppRec 0 pa pb = b := by
  rw [negGpp_def]
  exact hb

private theorem checkNegGppRec_succ_of_eq (fuel : Nat) (pa pb : B) (b : Bool)
    (hb : B.pos (B.neg (GJet (B.hull pa pb)).2.2) = b) :
    checkNegGppRec (fuel + 1) pa pb =
      bsel b true
        (let pm := B.midPt pa pb
         band (checkNegGppRec fuel pa pm) (checkNegGppRec fuel pm pb)) := by
  rw [negGpp_def, brecOn2_succ_apply]
  change (let negGpp := B.neg (GJet (B.hull pa pb)).2.2
          bsel (B.pos negGpp) true
            (let pm := B.midPt pa pb
             band ((Nat.brecOn.go (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f).1 pa pm)
                  ((Nat.brecOn.go (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f).1 pm
                    pb))) = _
  dsimp only
  rw [hb, negGpp_go_fst, negGpp_go_fst]

private theorem checkNegGppRec_sound (fuel : Nat) :
    ∀ (pa pb : B) {p : ℝ},
      0 < p → p < 1 → pa.lbOf ≤ p → p ≤ pb.ubOf →
      checkNegGppRec fuel pa pb = true → deriv (deriv G_kern) p < 0 := by
  induction fuel with
  | zero =>
    intro pa pb p hp0 hp1 hlo hhi h
    cases hpos : B.pos (B.neg (GJet (B.hull pa pb)).2.2)
    · rw [checkNegGppRec_zero_of_eq pa pb false hpos] at h
      exact Bool.noConfusion h
    · have hm := GJet_d2_mem (Bmem_hull_Icc hlo hhi) hp0 hp1
      exact neg_pos.mp (B.pos_sound hpos (Bmem_neg hm))
  | succ f ih =>
    intro pa pb p hp0 hp1 hlo hhi h
    cases hpos : B.pos (B.neg (GJet (B.hull pa pb)).2.2)
    · rw [checkNegGppRec_succ_of_eq f pa pb false hpos, bsel_false] at h
      obtain ⟨hl, hr⟩ := band_eq_true_iff.mp h
      rcases B.midPt_split hlo hhi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ih pa (B.midPt pa pb) hp0 hp1 h1 h2 hl
      · exact ih (B.midPt pa pb) pb hp0 hp1 h1 h2 hr
    · have hm := GJet_d2_mem (Bmem_hull_Icc hlo hhi) hp0 hp1
      exact neg_pos.mp (B.pos_sound hpos (Bmem_neg hm))

private theorem checkNegGppInteriorLoop_step (n : Nat) (h : checkNegGppInteriorLoop n = true) :
    ∀ k < n,
      checkNegGppRec 6
        (B.ofRat (Int.ofNat (Nat.add 4 k)) 64)
        (B.ofRat (Int.ofNat (Nat.add 5 k)) 64) = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkNegGppInteriorLoop] at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · exact hstep

theorem G_kern_d2_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv (deriv G_kern) p < 0 := by
  rcases le_or_gt p (1 / 16) with hle_lo | hgt_lo
  · set t := Real.sqrt p
    have ht0 : 0 < t := Real.sqrt_pos.mpr hp0
    have htsq : t ^ 2 = p := Real.sq_sqrt hp0.le
    have ht1 : t ≤ 1 / 4 := by nlinarith
    have hd := (G_deriv_corner_zero ht0 (by linarith)).2.1
    rw [htsq] at hd
    have hw0 := (w0_pos_and_rem_pos ht0.le ht1).1
    have hpos : 0 < w0_kern t / t := div_pos hw0 ht0
    linarith
  · rcases le_or_gt (15 / 16) p with hge_hi | hlt_hi
    · set t := Real.sqrt (1 - p)
      have h1mp0 : 0 < 1 - p := by linarith
      have ht0 : 0 < t := Real.sqrt_pos.mpr h1mp0
      have htsq : t ^ 2 = 1 - p := Real.sq_sqrt h1mp0.le
      have ht1 : t ≤ 1 / 4 := by nlinarith
      have hd := (G_deriv_corner_zero ht0 (by linarith)).2.2
      have hp_eq : 1 - t ^ 2 = p := by linarith
      have hrem := (w0_pos_and_rem_pos ht0.le ht1).2
      have hterm1 : 0 < (1 - t ^ 2 * w0_kern t) / t ^ 3 := div_pos hrem (pow_pos ht0 3)
      have hterm2 : 0 < p ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hp0 _
      rw [hp_eq] at hd
      linarith
    · have hloop := checkNegGppInteriorLoop_step 56 check0_parts.2.2.1
      refine nat_grid_cover (fun x => deriv (deriv G_kern) x < 0)
        (fun k => ((4 + k : Nat) : ℝ) / 64) (n := 56) (by omega) ?_
        (by push_cast; linarith) (by push_cast; linarith)
      intro k hk x hx0 hx1
      have hx_pos : 0 < x := by
        have : (0 : ℝ) < ((4 + k : Nat) : ℝ) / 64 := by positivity
        linarith
      have hx_lt1 : x < 1 := by
        have hk1 : ((4 + (k + 1) : Nat) : ℝ) ≤ 60 := by exact_mod_cast (by omega : 4 + (k + 1) ≤ 60)
        linarith
      set pa := B.ofRat (Int.ofNat (Nat.add 4 k)) 64
      set pb := B.ofRat (Int.ofNat (Nat.add 5 k)) 64
      have hpa_mem := (Bmem_iff_Icc pa (((4 + k : Nat) : ℝ) / 64)).mp
        (by simpa [pa] using Bmem_ofRat (Int.ofNat (4 + k)) 64) (B.ofRat_ok _ _)
      have hk_eq : 4 + (k + 1) = 5 + k := by omega
      have hpb_mem := (Bmem_iff_Icc pb (((4 + (k + 1) : Nat) : ℝ) / 64)).mp
        (by rw [hk_eq]; simpa [pb] using Bmem_ofRat (Int.ofNat (5 + k)) 64) (B.ofRat_ok _ _)
      exact checkNegGppRec_sound 6 pa pb hx_pos hx_lt1
        (le_trans hpa_mem.1 hx0) (le_trans hx1 hpb_mem.2) (hloop k hk)

theorem G_kern_continuousOn : ContinuousOn G_kern (Set.Icc 0 1) := by
  have hb_cont : Continuous b_kern := by
    unfold b_kern
    exact continuous_const.mul
      ((Real.continuous_sqrt.add
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).sub continuous_const)
  have hlam_cont : Continuous (fun p => lam_poly (b_kern p)) := by
    unfold lam_poly
    exact (continuous_const.add (continuous_const.mul hb_cont)).add
      (continuous_const.mul (hb_cont.pow 2))
  have hden_cont : Continuous (fun p => 1 + b_kern p * lam_poly (b_kern p)) :=
    continuous_const.add (hb_cont.mul hlam_cont)
  have hnum_cont : Continuous (fun p : ℝ => 2 * p - 1) :=
    (continuous_const.mul continuous_id).sub continuous_const
  unfold G_kern
  refine hb_cont.continuousOn.mul (continuousOn_const.add ?_)
  refine hnum_cont.continuousOn.div hden_cont.continuousOn ?_
  intro p hp
  linarith [den_G_ge_one hp.1 hp.2]

theorem G_kern_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) G_kern := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) G_kern_continuousOn
  intro p hp
  rw [interior_Icc] at hp
  exact G_kern_d2_neg hp.1 hp.2

theorem G_kern_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < G_kern p := by
  have h := G_kern_strictConcaveOn.2
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    zero_ne_one (sub_pos.mpr hp1) hp0 (by ring)
  simpa [smul_eq_mul, G_kern_zero, G_kern_one] using h

theorem G_kern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ G_kern p := by
  rcases hp0.eq_or_lt with rfl | h0
  · simp [G_kern_zero]
  · rcases hp1.eq_or_lt with rfl | h1
    · simp [G_kern_one]
    · exact (G_kern_pos h0 h1).le

/-! ### Smoothness of `psi_kern` on `[0, 1)` for `G_deriv1` and `gtilde_kern` -/

private theorem c0_ej2_var {p : B} {x : ℝ} (hx : Bmem p x) :
    ExistsJet2At (fun y => y) x (Jet2.var p) :=
  ⟨_, _, HasJet2At.var hx⟩

private theorem c0_ej2_add {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y + g y) x (Jet2.add ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.add hb⟩

private theorem c0_ej2_neg {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => -f y) x (Jet2.neg ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.neg⟩

private theorem c0_ej2_sub {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y - g y) x (Jet2.sub ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.sub hb⟩

private theorem c0_ej2_scale {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv * f y) x (Jet2.scale s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.scale hs⟩

private theorem c0_ej2_addConst {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv + f y) x (Jet2.addConst s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.addConst hs⟩

private theorem c0_ej2_mul {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y * g y) x (Jet2.mul ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.mul hb⟩

private theorem c0_ej2_div {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) (hg : g x ≠ 0) :
    ExistsJet2At (fun y => f y / g y) x (Jet2.div ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.div hb hg⟩

private theorem c0_ej2_sqrt {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hf : 0 < f x) :
    ExistsJet2At (fun y => Real.sqrt (f y)) x (Jet2.sqrt ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.sqrt hf⟩

private theorem c0_ej2_congr {f g : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hfg : ∀ y, f y = g y) :
    ExistsJet2At g x ja := by
  rwa [← funext hfg]

private theorem psi_kern_derivs {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt psi_kern (deriv psi_kern t) t ∧
    HasDerivAt (deriv psi_kern) (deriv (deriv psi_kern) t) t := by
  set tB : B := ⟨0, 0, false⟩
  have ht : Bmem tB t := fun h => Bool.noConfusion h
  have htwoL : Bmem twoL (2 * cL_real) := Bmem_mul Bmem_two Bmem_cL
  have htj := c0_ej2_var ht
  have hom : ExistsJet2At (fun y => 1 - y ^ 2) t
      ⟨B.sub B.one (B.sq tB), B.neg (B.mul B.two tB), B.neg B.one⟩ :=
    ⟨fun y => -(2 * y), fun _ => -2,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_pow 2 y).const_sub (1 : ℝ)).congr_deriv (by ring),
      (((hasDerivAt_id t).const_mul (2 : ℝ)).fun_neg).congr_deriv (by ring),
      Bmem_sub Bmem_one (Bmem_sq ht),
      Bmem_neg (Bmem_mul Bmem_two ht),
      by norm_num; exact Bmem_neg Bmem_one⟩
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq := c0_ej2_sqrt hom h1mt2_pos
  have hden1 := c0_ej2_addConst Bmem_one hsq
  have hden1_ne : 1 + Real.sqrt (1 - t ^ 2) ≠ 0 := by positivity
  have h2t : ExistsJet2At (fun y => 2 * y) t ⟨B.mul B.two tB, B.two, B.zero⟩ :=
    ⟨fun _ => 2, fun _ => 0,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring),
      hasDerivAt_const t (2 : ℝ),
      Bmem_mul Bmem_two ht, Bmem_two, by rw [zero_div]; exact Bmem_zero⟩
  have hfrac1 := c0_ej2_div h2t hden1 hden1_ne
  have hbeta := c0_ej2_addConst Bmem_two (c0_ej2_neg hfrac1)
  have hh := c0_ej2_mul htj hbeta
  have hh2 := c0_ej2_mul hh hh
  have hlam := c0_ej2_addConst Bmem_cL (c0_ej2_add (c0_ej2_scale Bmem_cU hh) (c0_ej2_scale Bmem_cV
    hh2))
  have ht1' := c0_ej2_div (c0_ej2_scale htwoL (c0_ej2_addConst Bmem_two hbeta)) hden1 hden1_ne
  have hb3 := c0_ej2_mul (c0_ej2_mul hbeta hbeta) hbeta
  have ht2 := c0_ej2_mul hb3 (c0_ej2_addConst Bmem_cU (c0_ej2_scale Bmem_cV hh))
  have ht3 := c0_ej2_mul (c0_ej2_scale Bmem_two hbeta)
    (c0_ej2_addConst (Bmem_neg Bmem_one) (c0_ej2_scale htwoL hlam))
  have hnum := c0_ej2_add (c0_ej2_sub ht1' ht2) ht3
  have hhl := c0_ej2_mul hh hlam
  have hden2_ne :
      1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
        (cL_real + (cU_real * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
          cV_real * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
            (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) ≠ 0 := by
    set hval := t * (2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)))
    have hbeta_nonneg : 0 ≤ 2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)) := by
      have hden_gt : 1 < 1 + Real.sqrt (1 - t ^ 2) := by
        linarith [Real.sqrt_pos.mpr h1mt2_pos]
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have hh_nonneg : 0 ≤ hval := mul_nonneg ht0 hbeta_nonneg
    have hrewrite :
        1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
          (cL_real + (cU_real * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
            cV_real * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
              (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) =
        1 + hval * lam_poly hval := by
      unfold lam_poly; dsimp [hval]; ring
    rw [hrewrite]
    have hl := lam_poly_pos hval
    nlinarith
  have hex : ExistsJet2At psi_kern t _ :=
    c0_ej2_congr (c0_ej2_div hnum (c0_ej2_addConst Bmem_one hhl) hden2_ne) fun y => by
      unfold psi_kern
      dsimp only
      congr 1 <;> ring
  have hj := hex.to_deriv
  exact ⟨hj.deriv1.self_of_nhds, hj.deriv2⟩

private theorem deriv_G_strictAntiOn_Ioo : StrictAntiOn (deriv G_kern) (Set.Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro p hp
    have hj := GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) hp.1 hp.2
    exact hj.deriv2.continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioo] at hp
    exact G_kern_d2_neg hp.1 hp.2

private theorem deriv_G_lt_fourL {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv G_kern p < 4 * cL_real := by
  have hsmall : ∀ {q : ℝ}, 0 < q → q ≤ 1 / 16 → deriv G_kern q < 4 * cL_real := by
    intro q hq0 hq1
    set F := fun z : ℝ => (3 * z * psi_kern z + z ^ 2 * deriv psi_kern z) / 2
    have hF_deriv : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt F (2 * w0_kern z) z := by
      intro z hz
      obtain ⟨hd1, hd2⟩ := psi_kern_derivs hz.1 (by linarith [hz.2])
      have hlin : HasDerivAt (fun u : ℝ => 3 * u) 3 z :=
        ((hasDerivAt_id z).const_mul (3 : ℝ)).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * z) z :=
        (hasDerivAt_pow 2 z).congr_deriv (by ring)
      exact (((hlin.fun_mul hd1).fun_add (hp2.fun_mul hd2)).div_const 2).congr_deriv (by
        unfold w0_kern; ring)
    have hF_mono : StrictMonoOn F (Set.Icc 0 (1 / 4)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 4))
      · exact fun z hz => (hF_deriv z hz).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hF_deriv z ⟨hz.1.le, hz.2.le⟩).deriv]
        have hw0 := (w0_pos_and_rem_pos hz.1.le hz.2.le).1
        linarith
    set t := Real.sqrt q
    have ht0 : 0 < t := Real.sqrt_pos.mpr hq0
    have htsq : t ^ 2 = q := Real.sq_sqrt hq0.le
    have ht1 : t ≤ 1 / 4 := by nlinarith
    have hFt_pos : 0 < F t := by
      have hF0 : F 0 = 0 := by dsimp [F]; ring
      rw [← hF0]
      exact hF_mono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0
    have hd := (G_deriv_corner_zero ht0 (by linarith)).1
    rw [htsq] at hd
    have hF_eq : t * phi1_kern t = F t := by unfold phi1_kern; dsimp [F]; ring
    linarith
  rcases le_or_gt p (1 / 16) with hle | hgt
  · exact hsmall hp0 hle
  · have h1 : deriv G_kern p < deriv G_kern (1 / 16) :=
      deriv_G_strictAntiOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨hp0, hp1⟩ hgt
    have h2 : deriv G_kern (1 / 16) < 4 * cL_real :=
      hsmall (by norm_num) le_rfl
    linarith

theorem G_deriv1_strictAntiOn : StrictAntiOn G_deriv1 (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy
  unfold G_deriv1
  rw [ite_eq_right hy_pos.ne']
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [ite_eq_left rfl]
    exact deriv_G_lt_fourL hy_pos hy.2
  · rw [ite_eq_right hx_pos.ne']
    exact deriv_G_strictAntiOn_Ioo ⟨hx_pos, hx.2⟩ ⟨hy_pos, hy.2⟩ hxy

theorem fSh_real_strictMonoOn : StrictMonoOn fSh_real (Set.Icc 0 1) := by
  have hcL_pos : (0 : ℝ) < 4 * cL_real := by unfold cL_real; norm_num
  have hcont : ContinuousOn fSh_real (Set.Icc 0 1) := by
    unfold fSh_real
    exact continuousOn_id.sub (G_kern_continuousOn.div_const (4 * cL_real))
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont
  intro p hp
  rw [interior_Icc] at hp
  have hj := GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) hp.1 hp.2
  have hd : HasDerivAt fSh_real (1 - deriv G_kern p / (4 * cL_real)) p :=
    (hasDerivAt_id p).fun_sub (hj.deriv1.self_of_nhds.div_const (4 * cL_real))
  rw [hd.deriv]
  have hlt : deriv G_kern p < 4 * cL_real := deriv_G_lt_fourL hp.1 hp.2
  have hdiv : deriv G_kern p / (4 * cL_real) < 1 := (div_lt_one hcL_pos).mpr hlt
  linarith

/-! ## 0c & 0d. Monotonicity of `gtilde_kern`, `KOde_real`, and `dOverS2_real` -/

private theorem checkGtildeDerivLoop_step (n : Nat) (h : checkGtildeDerivLoop n = true) :
    ∀ k < n,
      let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
      let pj := psiJet tk
      let sq := B.sqrt (B.sub B.one (B.sq tk))
      let gtp := B.add
        (B.sub (B.neg fourL) (B.div B.four (B.mul sq (B.add B.one sq))))
        (B.add (B.mul (B.mul B.two tk) pj.1) (B.mul (B.sq tk) pj.2.1))
      B.negPred gtp = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkGtildeDerivLoop] at h
    dsimp only at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · exact hstep

private theorem gtilde_hasDerivAt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 8) :
    let sq := Real.sqrt (1 - t ^ 2)
    HasDerivAt gtilde_kern
      ((-(4 * cL_real) - 4 / (sq * (1 + sq))) +
        ((2 * t) * psi_kern t + t ^ 2 * deriv psi_kern t)) t := by
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  set sq := Real.sqrt (1 - t ^ 2)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr h1mt2_pos
  have hsq_ne : sq ≠ 0 := hsq_pos.ne'
  have hden_ne : 1 + sq ≠ 0 := by positivity
  have hsq2 : sq ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt2_pos.le
  obtain ⟨hdPsi, _⟩ := psi_kern_derivs ht0 (by linarith)
  have hom : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * t)) t :=
    ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hd_sq : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) (-(2 * t) / (2 * sq)) t :=
    hom.sqrt h1mt2_pos.ne'
  have hd_den : HasDerivAt (fun y : ℝ => 1 + Real.sqrt (1 - y ^ 2)) (-(2 * t) / (2 * sq)) t :=
    hd_sq.const_add (1 : ℝ)
  have hd_4t : HasDerivAt (fun y : ℝ => 4 * y) 4 t :=
    ((hasDerivAt_id t).const_mul (4 : ℝ)).congr_deriv (by ring)
  have hd_frac : HasDerivAt (fun y : ℝ => 4 * y / (1 + Real.sqrt (1 - y ^ 2)))
      (4 / (sq * (1 + sq))) t := by
    have hraw := hd_4t.fun_div hd_den hden_ne
    have heq : (4 * (1 + sq) - 4 * t * (-(2 * t) / (2 * sq))) / (1 + sq) ^ 2 =
        4 / (sq * (1 + sq)) := by
      field_simp [hsq_ne, hden_ne]
      linear_combination hsq2
    exact hraw.congr_deriv heq
  have hd_lin : HasDerivAt (fun y : ℝ => 4 - 4 * cL_real * y) (-(4 * cL_real)) t :=
    (((hasDerivAt_id t).const_mul (4 * cL_real)).const_sub (4 : ℝ)).congr_deriv (by ring)
  have hd_prod : HasDerivAt (fun y : ℝ => y ^ 2 * psi_kern y)
      ((2 * t) * psi_kern t + t ^ 2 * deriv psi_kern t) t := by
    have hp2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    exact hp2.fun_mul hdPsi
  have hsum := (hd_lin.fun_sub hd_frac).fun_add hd_prod
  have hfun_eq : (fun y : ℝ => (4 - 4 * cL_real * y - 4 * y / (1 + Real.sqrt (1 - y ^ 2))) +
      y ^ 2 * psi_kern y) = gtilde_kern := by
    funext y; unfold gtilde_kern; ring
  dsimp only
  rwa [hfun_eq] at hsum

private theorem gtilde_strictAntiOn_aux : StrictAntiOn gtilde_kern (Set.Icc 0 (1 / 8)) := by
  have hloop := checkGtildeDerivLoop_step 8 check0_parts.2.2.2.1
  have hfourL : Bmem fourL (4 * cL_real) := Bmem_mul Bmem_four Bmem_cL
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 8))
  · exact fun t ht => (gtilde_hasDerivAt ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(gtilde_hasDerivAt ht.1.le ht.2.le).deriv]
    refine nat_grid_cover
      (fun x => (-(4 * cL_real) - 4 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))) +
        ((2 * x) * psi_kern x + x ^ 2 * deriv psi_kern x) < 0)
      (fun k => (k : ℝ) / 64) (n := 8) (by omega) ?_
      (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
    intro k hk x hx0 hx1
    have hx_nn : 0 ≤ x := le_trans (by positivity) hx0
    have hx_le34 : x ≤ 3 / 4 := by
      have hk1 : ((k + 1 : Nat) : ℝ) ≤ 8 := by exact_mod_cast hk
      linarith
    have htk := Bmem_hull_rat64 k hx0 hx1
    obtain ⟨hpj0, hpj1, _⟩ := psiJet_sound_proj htk hx_nn hx_le34
    have hsq := Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq htk))
    have hgtp := Bmem_add
      (Bmem_sub (Bmem_neg hfourL) (Bmem_div Bmem_four (Bmem_mul hsq (Bmem_add Bmem_one hsq))))
      (Bmem_add (Bmem_mul (Bmem_mul Bmem_two htk) hpj0) (Bmem_mul (Bmem_sq htk) hpj1))
    exact B.negPred_sound (hloop k hk) hgtp

theorem gtilde_pos_on {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 8) : 0 < gtilde_kern t := by
  have hpos_end : 0 < gtilde_kern (1 / 8) := by
    have hb18 : Bmem (B.ofRat 1 8) ((1 : ℝ) / 8) := by simpa using Bmem_ofRat 1 8
    exact B.pos_sound check0_parts.2.2.2.2.1
      (Bmem_gtildeVal hb18 (by norm_num) (by norm_num))
  rcases ht1.eq_or_lt with rfl | hlt
  · exact hpos_end
  · exact lt_trans hpos_end (gtilde_strictAntiOn_aux ⟨ht0, ht1⟩ ⟨by norm_num, le_rfl⟩ hlt)

theorem gtilde_strictAntiOn : StrictAntiOn gtilde_kern (Set.Icc 0 (1 / 8)) :=
  gtilde_strictAntiOn_aux

/-! ### 1-Jet Helpers for `checkKOdeLoop` -/

private structure HasJet1At (f : ℝ → ℝ) (f' : ℝ) (t : ℝ) (j : B × B) : Prop where
  deriv1 : HasDerivAt f f' t
  mem0   : Bmem j.1 (f t)
  mem1   : Bmem j.2 f'

private theorem j1Sqrt_sound {f : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (ha : HasJet1At f f' t a) (hf : 0 < f t) :
    HasJet1At (fun y => Real.sqrt (f y)) (f' / (2 * Real.sqrt (f t))) t (j1Sqrt a) :=
  ⟨ha.deriv1.sqrt hf.ne', Bmem_sqrt ha.mem0,
    Bmem_div ha.mem1 (Bmem_mul Bmem_two (Bmem_sqrt ha.mem0))⟩

private theorem j1Mul_sound {f g : ℝ → ℝ} {f' g' t : ℝ} {a b : B × B}
    (ha : HasJet1At f f' t a) (hb : HasJet1At g g' t b) :
    HasJet1At (fun y => f y * g y) (f' * g t + f t * g') t (j1Mul a b) :=
  ⟨ha.deriv1.fun_mul hb.deriv1, Bmem_mul ha.mem0 hb.mem0,
    Bmem_add (Bmem_mul ha.mem1 hb.mem0) (Bmem_mul ha.mem0 hb.mem1)⟩

private theorem j1Div_sound {f g : ℝ → ℝ} {f' g' t : ℝ} {a b : B × B}
    (ha : HasJet1At f f' t a) (hb : HasJet1At g g' t b) (hg : g t ≠ 0) :
    HasJet1At (fun y => f y / g y) ((f' * g t - f t * g') / (g t) ^ 2) t (j1Div a b) :=
  ⟨ha.deriv1.fun_div hb.deriv1 hg, Bmem_div ha.mem0 hb.mem0,
    Bmem_div (Bmem_sub (Bmem_mul ha.mem1 hb.mem0) (Bmem_mul ha.mem0 hb.mem1))
      (Bmem_sq hb.mem0)⟩

private theorem j1ConstAdd_sound {c : ℝ} {cB : B} {f : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (hc : Bmem cB c) (ha : HasJet1At f f' t a) :
    HasJet1At (fun y => c + f y) f' t (B.add cB a.1, a.2) :=
  ⟨ha.deriv1.const_add c, Bmem_add hc ha.mem0, ha.mem1⟩

private theorem j1ConstSub_sound {c : ℝ} {cB : B} {f : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (hc : Bmem cB c) (ha : HasJet1At f f' t a) :
    HasJet1At (fun y => c - f y) (-f') t (B.sub cB a.1, B.neg a.2) :=
  ⟨ha.deriv1.const_sub c, Bmem_sub hc ha.mem0, Bmem_neg ha.mem1⟩

private theorem j1Congr_fun {f₁ f₂ : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (ha : HasJet1At f₁ f' t a) (h : f₁ = f₂) :
    HasJet1At f₂ f' t a :=
  h ▸ ha

private theorem checkKOdeLoop_step (n : Nat) (h : checkKOdeLoop n = true) :
    ∀ k < n,
      let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
      let om : B × B := (B.sub B.one (B.sq tk), B.neg (B.mul B.two tk))
      let sq := j1Sqrt om
      let den1 : B × B := (B.add B.one sq.1, sq.2)
      let frac := j1Div (tk, B.one) den1
      let f : B × B := (B.sub B.one frac.1, B.neg frac.2)
      let kodeJ := j1Div om (j1Mul f f)
      B.pos f.1 = true ∧ B.negPred f.2 = true ∧ B.pos kodeJ.2 = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkKOdeLoop] at h
    dsimp only at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · obtain ⟨hf1, hrest'⟩ := band_eq_true_iff.mp hstep
      obtain ⟨hf2, hkode⟩ := band_eq_true_iff.mp hrest'
      exact ⟨hf1, hf2, hkode⟩

private noncomputable def f_kode (t : ℝ) : ℝ :=
  1 - t / (1 + Real.sqrt (1 - t ^ 2))

private noncomputable def K_kode_t (t : ℝ) : ℝ :=
  (1 - t ^ 2) / (f_kode t * f_kode t)

private theorem kode_aux_props :
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), 0 < f_kode t) ∧
    StrictAntiOn f_kode (Set.Icc 0 (1 / 4)) ∧
    StrictMonoOn K_kode_t (Set.Icc 0 (1 / 4)) := by
  have hf_pos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), 0 < f_kode t := by
    intro t ht
    unfold f_kode
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hden_gt1 : 1 < 1 + Real.sqrt (1 - t ^ 2) := by linarith [Real.sqrt_pos.mpr h1mt2]
    have hlt : t / (1 + Real.sqrt (1 - t ^ 2)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [ht.2])
    linarith
  have hjet_all : ∀ {tB : B} {t : ℝ}, Bmem tB t → 0 ≤ t → t ≤ 1 / 4 →
      let om : B × B := (B.sub B.one (B.sq tB), B.neg (B.mul B.two tB))
      let sq := j1Sqrt om
      let den1 : B × B := (B.add B.one sq.1, sq.2)
      let frac := j1Div (tB, B.one) den1
      let f : B × B := (B.sub B.one frac.1, B.neg frac.2)
      let kodeJ := j1Div om (j1Mul f f)
      ∃ f' k', HasJet1At f_kode f' t f ∧ HasJet1At K_kode_t k' t kodeJ := by
    intro tB t ht ht0 ht1 om sq den1 frac f kodeJ
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hom : HasJet1At (fun y => 1 - y ^ 2) (-(2 * t)) t om :=
      ⟨((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring),
        Bmem_sub Bmem_one (Bmem_sq ht), Bmem_neg (Bmem_mul Bmem_two ht)⟩
    have hsq := j1Sqrt_sound hom h1mt2
    have hden1 := j1ConstAdd_sound Bmem_one hsq
    have hvar : HasJet1At (fun y => y) 1 t (tB, B.one) :=
      ⟨hasDerivAt_id t, ht, Bmem_one⟩
    have hfrac := j1Div_sound hvar hden1 (by positivity)
    have hf := j1Congr_fun (j1ConstSub_sound Bmem_one hfrac) (rfl : _ = f_kode)
    have hff := j1Mul_sound hf hf
    have hff_ne : f_kode t * f_kode t ≠ 0 :=
      (mul_pos (hf_pos t ⟨ht0, ht1⟩) (hf_pos t ⟨ht0, ht1⟩)).ne'
    have hkode := j1Congr_fun (j1Div_sound hom hff hff_ne) (rfl : _ = K_kode_t)
    exact ⟨_, _, hf, hkode⟩
  have hloop := checkKOdeLoop_step 16 check0_parts.2.2.2.2.2.1
  have hsign : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 4 →
      deriv f_kode x < 0 ∧ 0 < deriv K_kode_t x := by
    intro x hx0 hx1
    refine nat_grid_cover (fun u => deriv f_kode u < 0 ∧ 0 < deriv K_kode_t u)
      (fun k => (k : ℝ) / 64) (n := 16) (by omega) ?_
      (by push_cast; linarith) (by push_cast; linarith)
    intro k hk u hu0 hu1
    have hu_nn : 0 ≤ u := le_trans (by positivity) hu0
    have hu_le14 : u ≤ 1 / 4 := by
      have hk1 : ((k + 1 : Nat) : ℝ) ≤ 16 := by exact_mod_cast hk
      linarith
    have htk := Bmem_hull_rat64 k hu0 hu1
    obtain ⟨f', k', hfJ, hkJ⟩ := hjet_all htk hu_nn hu_le14
    obtain ⟨_, hneg_f, hpos_k⟩ := hloop k hk
    rw [hfJ.deriv1.deriv, hkJ.deriv1.deriv]
    exact ⟨B.negPred_sound hneg_f hfJ.mem1, B.pos_sound hpos_k hkJ.mem1⟩
  have hf_cont : ContinuousOn f_kode (Set.Icc 0 (1 / 4)) := by
    intro t ht
    obtain ⟨_, _, hfJ, _⟩ :=
      hjet_all (tB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) ht.1 ht.2
    exact hfJ.deriv1.continuousAt.continuousWithinAt
  have hk_cont : ContinuousOn K_kode_t (Set.Icc 0 (1 / 4)) := by
    intro t ht
    obtain ⟨_, _, _, hkJ⟩ :=
      hjet_all (tB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) ht.1 ht.2
    exact hkJ.deriv1.continuousAt.continuousWithinAt
  refine ⟨hf_pos, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 4)) hf_cont
    intro t ht; rw [interior_Icc] at ht; exact (hsign t ht.1.le ht.2.le).1
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 4)) hk_cont
    intro t ht; rw [interior_Icc] at ht; exact (hsign t ht.1.le ht.2.le).2

theorem KOde_strictMonoOn : StrictMonoOn KOde_real (Set.Icc 0 (1 / 16)) := by
  intro d1 hd1 d2 hd2 hlt
  have hk_eq : ∀ {d : ℝ}, 0 ≤ d → KOde_real d = K_kode_t (Real.sqrt d) := by
    intro d hd0
    unfold KOde_real K_kode_t f_kode
    rw [Real.sq_sqrt hd0, sq]
    by_cases h0 : d = 0
    · subst h0; simp
    · rw [ite_eq_right h0]
  rw [hk_eq hd1.1, hk_eq hd2.1]
  have ht1_0 : 0 ≤ Real.sqrt d1 := Real.sqrt_nonneg d1
  have ht2_0 : 0 ≤ Real.sqrt d2 := Real.sqrt_nonneg d2
  have ht1_1 : Real.sqrt d1 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd1.1; nlinarith [hd1.2]
  have ht2_1 : Real.sqrt d2 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd2.1; nlinarith [hd2.2]
  exact kode_aux_props.2.2 ⟨ht1_0, ht1_1⟩ ⟨ht2_0, ht2_1⟩ (Real.sqrt_lt_sqrt hd1.1 hlt)

theorem KOde_ge_one {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 16) : 1 ≤ KOde_real d := by
  rcases hd0.eq_or_lt with rfl | hpos
  · simp [KOde_real]
  · have h0 : KOde_real 0 = 1 := by simp [KOde_real]
    rw [← h0]
    exact (KOde_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hd0, hd1⟩ hpos).le

theorem dOverS2_strictMonoOn : StrictMonoOn dOverS2_real (Set.Icc 0 (1 / 16)) := by
  intro d1 hd1 d2 hd2 hlt
  have hd_eq : ∀ {d : ℝ}, 0 ≤ d → dOverS2_real d = 1 / (4 * (f_kode (Real.sqrt d)) ^ 2) := by
    intro d hd0
    unfold dOverS2_real f_kode
    rw [Real.sq_sqrt hd0]
  rw [hd_eq hd1.1, hd_eq hd2.1]
  have ht1_0 : 0 ≤ Real.sqrt d1 := Real.sqrt_nonneg d1
  have ht2_0 : 0 ≤ Real.sqrt d2 := Real.sqrt_nonneg d2
  have ht1_1 : Real.sqrt d1 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd1.1; nlinarith [hd1.2]
  have ht2_1 : Real.sqrt d2 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd2.1; nlinarith [hd2.2]
  have hf_lt : f_kode (Real.sqrt d2) < f_kode (Real.sqrt d1) :=
    kode_aux_props.2.1 ⟨ht1_0, ht1_1⟩ ⟨ht2_0, ht2_1⟩ (Real.sqrt_lt_sqrt hd1.1 hlt)
  have hf2_pos : 0 < f_kode (Real.sqrt d2) := kode_aux_props.1 _ ⟨ht2_0, ht2_1⟩
  have hden_pos : 0 < 4 * (f_kode (Real.sqrt d2)) ^ 2 := by positivity
  have hden_lt : 4 * (f_kode (Real.sqrt d2)) ^ 2 < 4 * (f_kode (Real.sqrt d1)) ^ 2 := by nlinarith
  exact one_div_lt_one_div_of_lt hden_pos hden_lt

/-! ## Soundness of Concave/Monotone Kernel Enclosures & Corner Dictionaries -/

private theorem ok_of_add_left {a b : B} (h : (B.add a b).ok = true) : a.ok = true :=
  (band_eq_true_iff.mp h).1

private theorem ok_of_add_right {a b : B} (h : (B.add a b).ok = true) : b.ok = true :=
  (band_eq_true_iff.mp h).2

private theorem ok_of_mul_left {a b : B} (h : (B.mul a b).ok = true) : a.ok = true := by
  unfold B.mul at h; dsimp only at h
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [hnn, bsel_false] at h; exact (band_eq_true_iff.mp h).1
  · rw [hnn, bsel_true] at h
    unfold B.mulNonnegR at h; dsimp only at h
    cases hz : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [hz, bsel_false] at h; exact (band_eq_true_iff.mp h).1
    · rw [hz, bsel_true] at h; exact (band_eq_true_iff.mp h).1

private theorem ok_of_mul_right {a b : B} (h : (B.mul a b).ok = true) : b.ok = true := by
  unfold B.mul at h; dsimp only at h
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [hnn, bsel_false] at h; exact (band_eq_true_iff.mp h).2
  · rw [hnn, bsel_true] at h
    unfold B.mulNonnegR at h; dsimp only at h
    cases hz : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [hz, bsel_false] at h; exact (band_eq_true_iff.mp h).2
    · rw [hz, bsel_true] at h; exact (band_eq_true_iff.mp h).2

theorem Bmem_GDerivPt {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Bmem (GDerivPt pB) (G_deriv1 p) := by
  unfold GDerivPt
  have hfourL : Bmem fourL (4 * cL_real) := Bmem_mul Bmem_four Bmem_cL
  by_cases heq : B.exactEq pB B.zero = true
  · rw [ite_eq_left heq]
    have hp_zero : p = 0 := B.exactEq_sound heq hp Bmem_zero
    subst hp_zero
    unfold G_deriv1; rw [ite_eq_left rfl]
    exact hfourL
  · rw [ite_eq_right heq]
    by_cases hle : B.le pB (B.ofRat 1 16) = true
    · rw [ite_eq_left hle]
      have hp_le : p ≤ (1 : ℝ) / 16 :=
        B.le_sound hle hp (by simpa using Bmem_ofRat 1 16)
      set t := Real.sqrt p
      have ht0 : 0 ≤ t := Real.sqrt_nonneg p
      have htsq : t ^ 2 = p := Real.sq_sqrt hp0
      have ht1 : t ≤ 1 / 4 := by nlinarith
      have htB : Bmem (B.sqrtNonneg pB) t := Bmem_sqrtNonneg hp
      obtain ⟨hpj0, hpj1, _⟩ := psiJet_sound htB ht0 (by linarith)
      have hval_eq : G_deriv1 p =
          4 * cL_real - (t * (3 * psi_kern t + t * deriv psi_kern t)) / 2 := by
        unfold G_deriv1
        rcases hp0.eq_or_lt with rfl | hp_pos
        · rw [ite_eq_left rfl]; simp [t]
        · rw [ite_eq_right hp_pos.ne']
          have ht_pos : 0 < t := Real.sqrt_pos.mpr hp_pos
          have hd := (G_deriv_corner_zero ht_pos (by linarith)).1
          rw [htsq] at hd; rw [hd]; unfold phi1_kern; ring
      rw [hval_eq]
      exact Bmem_sub hfourL
        (Bmem_div
          (Bmem_mul htB (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul htB hpj1)))
          Bmem_two)
    · rw [ite_eq_right hle]
      rcases hp0.eq_or_lt with rfl | hp_pos
      · intro hok
        unfold GJet GTaylor2 Jet2.mul Jet2.scale Jet2.addConst Jet2.add Jet2.sqrt Jet2.var at hok
        dsimp only at hok
        have h1 := ok_of_mul_left (ok_of_add_left hok)
        have h2 := ok_of_add_left (ok_of_add_right (ok_of_mul_right h1))
        unfold B.sqrt B.sqrtR B.sqrtNonnegR B.fromNonnegBounds at h2
        dsimp only at h2
        obtain ⟨hpB_ok, hsqrtV⟩ := band_eq_true_iff.mp h2
        exact absurd (pos_of_sqrtV hsqrtV (hp hpB_ok)) (lt_irrefl 0)
      · unfold G_deriv1 GJet
        rw [ite_eq_right hp_pos.ne']
        exact (GTaylor2_sound hp hp_pos hp1).mem1

theorem Bmem_GDerivSafe {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi < 1) (hp : pLo ≤ p ∧ p ≤ pHi) :
    Bmem (GDerivSafe pLoB pHiB) (G_deriv1 p) := by
  unfold GDerivSafe
  have hdHi := Bmem_GDerivPt hhi (by linarith [hp.1, hp.2]) h1
  have hdLo := Bmem_GDerivPt hlo h0 (by linarith [hp.1, hp.2])
  have hanti := G_deriv1_strictAntiOn.antitoneOn
  have hle1 : G_deriv1 pHi ≤ G_deriv1 p :=
    hanti ⟨by linarith [hp.1], by linarith [hp.2]⟩ ⟨by linarith [hp.1, hp.2], h1⟩ hp.2
  have hle2 : G_deriv1 p ≤ G_deriv1 pLo :=
    hanti ⟨h0, by linarith [hp.1, hp.2]⟩ ⟨by linarith [hp.1], by linarith [hp.2]⟩ hp.1
  exact Bmem_hull hdHi hdLo
    ⟨le_trans (min_le_left _ _) hle1, le_trans hle2 (le_max_right _ _)⟩

private theorem G_kern_le_tangent {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    G_kern p ≤ G_kern q + G_deriv1 q * (p - q) := by
  have hdiff_Ioo : DifferentiableOn ℝ G_kern (Set.Ioo 0 1) := fun z hz =>
    (GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h)
      hz.1 hz.2).deriv1.self_of_nhds.differentiableAt.differentiableWithinAt
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · have hcont : ContinuousOn G_kern (Set.Icc p q) :=
      G_kern_continuousOn.mono (fun z hz => ⟨le_trans hp0 hz.1, le_trans hz.2 hq1.le⟩)
    have hdiff : DifferentiableOn ℝ G_kern (Set.Ioo p q) :=
      hdiff_Ioo.mono (fun z hz => ⟨lt_of_le_of_lt hp0 hz.1, lt_trans hz.2 hq1⟩)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope G_kern hlt hcont hdiff
    have hc_pos : 0 < c := lt_of_le_of_lt hp0 hc.1
    have hd_gt : G_deriv1 q < deriv G_kern c := by
      have := G_deriv1_strictAntiOn ⟨hc_pos.le, lt_trans hc.2 hq1⟩ ⟨hq0, hq1⟩ hc.2
      unfold G_deriv1 at this
      rwa [ite_eq_right hc_pos.ne'] at this
    have hqp_pos : 0 < q - p := sub_pos.mpr hlt
    have hdiff_eq : G_kern q - G_kern p = deriv G_kern c * (q - p) := by
      rw [hslope, div_mul_cancel₀ _ hqp_pos.ne']
    nlinarith
  · simp
  · have hcont : ContinuousOn G_kern (Set.Icc q p) :=
      G_kern_continuousOn.mono (fun z hz => ⟨le_trans hq0 hz.1, le_trans hz.2 hp1⟩)
    have hdiff : DifferentiableOn ℝ G_kern (Set.Ioo q p) :=
      hdiff_Ioo.mono (fun z hz => ⟨lt_of_le_of_lt hq0 hz.1, lt_of_lt_of_le hz.2 hp1⟩)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope G_kern hgt hcont hdiff
    have hc_pos : 0 < c := lt_of_le_of_lt hq0 hc.1
    have hd_lt : deriv G_kern c < G_deriv1 q := by
      have := G_deriv1_strictAntiOn ⟨hq0, hq1⟩ ⟨hc_pos.le, lt_of_lt_of_le hc.2 hp1⟩ hc.1
      unfold G_deriv1 at this
      rwa [ite_eq_right hc_pos.ne'] at this
    have hpq_pos : 0 < p - q := sub_pos.mpr hgt
    have hdiff_eq : G_kern p - G_kern q = deriv G_kern c * (p - q) := by
      rw [hslope, div_mul_cancel₀ _ hpq_pos.ne']
    nlinarith

private theorem G_kern_min_le {pLo pHi p : ℝ} (h0 : 0 ≤ pLo) (h1 : pHi ≤ 1)
    (hp : pLo ≤ p ∧ p ≤ pHi) :
    min (G_kern pLo) (G_kern pHi) ≤ G_kern p := by
  have hpLo_le_pHi : pLo ≤ pHi := le_trans hp.1 hp.2
  rcases hpLo_le_pHi.eq_or_lt with rfl | hlt
  · have : p = pLo := le_antisymm hp.2 hp.1
    subst this; exact min_le_left _ _
  · set θ := (p - pLo) / (pHi - pLo)
    have hden_pos : 0 < pHi - pLo := sub_pos.mpr hlt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hp.1) hden_pos.le
    have h1mθ0 : 0 ≤ 1 - θ := by
      have : 1 - θ = (pHi - p) / (pHi - pLo) := by
        dsimp [θ]; field_simp [hden_pos.ne']; ring
      rw [this]; exact div_nonneg (sub_nonneg.mpr hp.2) hden_pos.le
    have hcomb : (1 - θ) * pLo + θ * pHi = p := by
      dsimp [θ]; field_simp [hden_pos.ne']; ring
    have hconc := G_kern_strictConcaveOn.concaveOn.2
      ⟨h0, le_trans hpLo_le_pHi h1⟩ ⟨le_trans h0 hpLo_le_pHi, h1⟩
      h1mθ0 hθ0 (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    have hm1 : min (G_kern pLo) (G_kern pHi) ≤ G_kern pLo := min_le_left _ _
    have hm2 : min (G_kern pLo) (G_kern pHi) ≤ G_kern pHi := min_le_right _ _
    nlinarith

theorem Bmem_GValEncl {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi ≤ 1) (hp : pLo ≤ p ∧ p ≤ pHi) :
    Bmem (GValEncl pLoB pHiB) (G_kern p) := by
  unfold GValEncl
  by_cases hboth1 : band (B.exactEq pLoB B.one) (B.exactEq pHiB B.one) = true
  · rw [ite_eq_left hboth1]
    obtain ⟨he1, he2⟩ := band_eq_true_iff.mp hboth1
    have hpLo1 : pLo = 1 := B.exactEq_sound he1 hlo Bmem_one
    have hpHi1 : pHi = 1 := B.exactEq_sound he2 hhi Bmem_one
    have hp_eq1 : p = 1 := by linarith [hp.1, hp.2]
    rw [hp_eq1, G_kern_one]
    exact Bmem_zero
  · rw [ite_eq_right hboth1]
    by_cases hlt1 : B.lt pLoB B.one = true
    · rw [ite_eq_left hlt1]
      have hpLo_lt1 : pLo < 1 := B.lt_sound hlt1 hlo Bmem_one
      have hp0 : 0 ≤ p := le_trans h0 hp.1
      have hp1 : p ≤ 1 := le_trans hp.2 h1
      have hpHi0 : 0 ≤ pHi := le_trans hp0 hp.2
      have hga : Bmem (GArb pLoB) (G_kern pLo) := Bmem_GArb hlo h0 hpLo_lt1.le
      have hgb : Bmem (GArb pHiB) (G_kern pHi) := Bmem_GArb hhi hpHi0 h1
      have hglo : Bmem (B.min (GArb pLoB) (GArb pHiB)) (min (G_kern pLo) (G_kern pHi)) :=
        Bmem_min hga hgb
      have hmin_le : min (G_kern pLo) (G_kern pHi) ≤ G_kern p := G_kern_min_le h0 h1 hp
      have hgpLo : Bmem (GDerivPt pLoB) (G_deriv1 pLo) := Bmem_GDerivPt hlo h0 hpLo_lt1
      have htanLo : G_kern p ≤ G_kern pLo + G_deriv1 pLo * (p - pLo) :=
        G_kern_le_tangent h0 hpLo_lt1 hp0 hp1
      have hgiv : Bmem (GArb (B.hull pLoB pHiB)) (G_kern p) :=
        Bmem_GArb
          (Bmem_hull hlo hhi ⟨le_trans (min_le_left _ _) hp.1, le_trans hp.2 (le_max_right _ _)⟩)
          hp0 hp1
      have hfallback :
          ∃ hi_val : ℝ,
            Bmem (B.add (GArb pLoB) (B.mul (B.max B.zero (GDerivPt pLoB)) (B.sub pHiB pLoB)))
              hi_val ∧ G_kern p ≤ hi_val := by
        refine ⟨G_kern pLo + max 0 (G_deriv1 pLo) * (pHi - pLo),
          Bmem_add hga (Bmem_mul (Bmem_max Bmem_zero hgpLo) (Bmem_sub hhi hlo)), ?_⟩
        have hm0 : 0 ≤ max (0 : ℝ) (G_deriv1 pLo) := le_max_left _ _
        have hm1 : G_deriv1 pLo ≤ max (0 : ℝ) (G_deriv1 pLo) := le_max_right _ _
        nlinarith [hp.1, hp.2]
      suffices hghi : ∃ hi_val : ℝ,
          Bmem (if B.nonpos (GDerivPt pLoB) then GArb pLoB
            else if B.lt pHiB B.one then
              let gpHi := GDerivPt pHiB
              if B.nonneg gpHi then GArb pHiB
              else if band (B.pos (GDerivPt pLoB)) (B.negPred gpHi) then
                let num := B.add (B.sub (B.mul (GDerivPt pLoB) (GArb pHiB))
                                        (B.mul gpHi (GArb pLoB)))
                              (B.mul (B.mul (GDerivPt pLoB) (B.neg gpHi)) (B.sub pHiB pLoB))
                B.div num (B.sub (GDerivPt pLoB) gpHi)
              else
                B.add (GArb pLoB) (B.mul (B.max B.zero (GDerivPt pLoB)) (B.sub pHiB pLoB))
            else
              B.add (GArb pLoB) (B.mul (B.max B.zero (GDerivPt pLoB)) (B.sub pHiB pLoB)))
            hi_val ∧ G_kern p ≤ hi_val by
        obtain ⟨hi_val, hhi_mem, hle_hi⟩ := hghi
        refine Bmem_interOpt ?_ hgiv
        exact Bmem_hull hglo hhi_mem
          ⟨le_trans (min_le_left _ _) hmin_le, le_trans hle_hi (le_max_right _ _)⟩
      by_cases hnpLo : B.nonpos (GDerivPt pLoB) = true
      · rw [ite_eq_left hnpLo]
        have hdLo_np : G_deriv1 pLo ≤ 0 := B.nonpos_sound hnpLo hgpLo
        exact ⟨G_kern pLo, hga, by nlinarith [hp.1]⟩
      · rw [ite_eq_right hnpLo]
        by_cases hltHi : B.lt pHiB B.one = true
        · rw [ite_eq_left hltHi]
          have hpHi_lt1 : pHi < 1 := B.lt_sound hltHi hhi Bmem_one
          have hgpHi : Bmem (GDerivPt pHiB) (G_deriv1 pHi) := Bmem_GDerivPt hhi hpHi0 hpHi_lt1
          have htanHi : G_kern p ≤ G_kern pHi + G_deriv1 pHi * (p - pHi) :=
            G_kern_le_tangent hpHi0 hpHi_lt1 hp0 hp1
          dsimp only
          by_cases hnnHi : B.nonneg (GDerivPt pHiB) = true
          · rw [ite_eq_left hnnHi]
            have hdHi_nn : 0 ≤ G_deriv1 pHi := B.nonneg_sound hnnHi hgpHi
            exact ⟨G_kern pHi, hgb, by nlinarith [hp.2]⟩
          · rw [ite_eq_right hnnHi]
            by_cases hsec : band (B.pos (GDerivPt pLoB)) (B.negPred (GDerivPt pHiB)) = true
            · rw [ite_eq_left hsec]
              obtain ⟨hposLo, hnegHi⟩ := band_eq_true_iff.mp hsec
              have hdLo_pos : 0 < G_deriv1 pLo := B.pos_sound hposLo hgpLo
              have hdHi_neg : G_deriv1 pHi < 0 := B.negPred_sound hnegHi hgpHi
              set dLo := G_deriv1 pLo
              set dHi := G_deriv1 pHi
              have hnum_mem := Bmem_add
                (Bmem_sub (Bmem_mul hgpLo hgb) (Bmem_mul hgpHi hga))
                (Bmem_mul (Bmem_mul hgpLo (Bmem_neg hgpHi)) (Bmem_sub hhi hlo))
              have hdiv_mem := Bmem_div hnum_mem (Bmem_sub hgpLo hgpHi)
              refine ⟨((dLo * G_kern pHi - dHi * G_kern pLo) +
                  (dLo * (-dHi)) * (pHi - pLo)) / (dLo - dHi), hdiv_mem, ?_⟩
              have hden_pos : 0 < dLo - dHi := by linarith
              rw [le_div_iff₀ hden_pos]
              have hcomb_le :
                  G_kern p * (dLo - dHi) ≤
                    (-dHi) * (G_kern pLo + dLo * (p - pLo)) +
                      dLo * (G_kern pHi + dHi * (p - pHi)) := by
                nlinarith [htanLo, htanHi]
              linarith
            · rw [ite_eq_right hsec]
              exact hfallback
        · rw [ite_eq_right hltHi]
          exact hfallback
    · rw [ite_eq_right hlt1]
      exact fun h => Bool.noConfusion h

theorem Bmem_shEnclNonneg {p0LoB p0HiB p1LoB p1HiB : B} {p0Lo p0Hi p1Lo p1Hi p0 p1 : ℝ}
    (hp0l : Bmem p0LoB p0Lo) (hp0h : Bmem p0HiB p0Hi)
    (hp1l : Bmem p1LoB p1Lo) (hp1h : Bmem p1HiB p1Hi)
    (hdom : 0 ≤ p0Lo ∧ p0Hi ≤ 1 ∧ 0 ≤ p1Lo ∧ p1Hi ≤ 1)
    (hp0 : p0Lo ≤ p0 ∧ p0 ≤ p0Hi) (hp1 : p1Lo ≤ p1 ∧ p1 ≤ p1Hi) :
    Bmem (shEnclNonneg p0LoB p0HiB p1LoB p1HiB) (sh_twoPt p0 p1) := by
  unfold shEnclNonneg sh_twoPt
  have hfSh_mem : ∀ {qB : B} {q : ℝ}, Bmem qB q → 0 ≤ q → q ≤ 1 →
      Bmem (fSh qB) (fSh_real q) := fun hq hq0 hq1 =>
    Bmem_sub hq (Bmem_div (Bmem_GArb hq hq0 hq1) (Bmem_mul Bmem_four Bmem_cL))
  obtain ⟨hd0l, hd0h, hd1l, hd1h⟩ := hdom
  have hm0l := hfSh_mem hp0l hd0l (by linarith [hp0.1, hp0.2])
  have hm0h := hfSh_mem hp0h (by linarith [hp0.1, hp0.2]) hd0h
  have hm1l := hfSh_mem hp1l hd1l (by linarith [hp1.1, hp1.2])
  have hm1h := hfSh_mem hp1h (by linarith [hp1.1, hp1.2]) hd1h
  have hmono := fSh_real_strictMonoOn.monotoneOn
  have hf1_lo : fSh_real p1Lo ≤ fSh_real p1 :=
    hmono ⟨hd1l, by linarith [hp1.1, hp1.2]⟩ ⟨by linarith [hp1.1], by linarith [hp1.2]⟩ hp1.1
  have hf1_hi : fSh_real p1 ≤ fSh_real p1Hi :=
    hmono ⟨by linarith [hp1.1], by linarith [hp1.2]⟩ ⟨by linarith [hp1.1, hp1.2], hd1h⟩ hp1.2
  have hf0_lo : fSh_real p0Lo ≤ fSh_real p0 :=
    hmono ⟨hd0l, by linarith [hp0.1, hp0.2]⟩ ⟨by linarith [hp0.1], by linarith [hp0.2]⟩ hp0.1
  have hf0_hi : fSh_real p0 ≤ fSh_real p0Hi :=
    hmono ⟨by linarith [hp0.1], by linarith [hp0.2]⟩ ⟨by linarith [hp0.1, hp0.2], hd0h⟩ hp0.2
  exact Bmem_hull (Bmem_sub hm1l hm0h) (Bmem_sub hm1h hm0l)
    ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩

/-- Certified outer bounds on `[0, tMax]` returned by `precomputeCornerConsts`. -/
structure CornerConstsSound (cc : CornerConsts) (tMax : ℝ) : Prop where
  w0Lo_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.w0Lo v ∧ v ≤ w0_kern t
  w0Hi_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.w0Hi v ∧ w0_kern t ≤ v
  phi1Hi_bound : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.phi1Hi v ∧ phi1_kern t ≤ v
  psiHi_bound  : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.psiHi v ∧ psi_kern t ≤ v
  cgHi_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.cgHi v ∧ cg_kern t ≤ v
  cqLo_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.cqLo v ∧ v ≤ cq_kern t

private structure CornerAccValid (S : Set ℝ) (cc : CornerConsts) : Prop where
  inh_w0Lo : ∃ v, Bmem cc.w0Lo v
  inh_w0Hi : ∃ v, Bmem cc.w0Hi v
  inh_phi1 : ∃ v, Bmem cc.phi1Hi v
  inh_psi  : ∃ v, Bmem cc.psiHi v
  inh_cg   : ∃ v, Bmem cc.cgHi v
  inh_cq   : ∃ v, Bmem cc.cqLo v
  w0Lo_b   : ∀ t ∈ S, ∃ v, Bmem cc.w0Lo v ∧ v ≤ w0_kern t
  w0Hi_b   : ∀ t ∈ S, ∃ v, Bmem cc.w0Hi v ∧ w0_kern t ≤ v
  phi1Hi_b : ∀ t ∈ S, ∃ v, Bmem cc.phi1Hi v ∧ phi1_kern t ≤ v
  psiHi_b  : ∀ t ∈ S, ∃ v, Bmem cc.psiHi v ∧ psi_kern t ≤ v
  cgHi_b   : ∀ t ∈ S, ∃ v, Bmem cc.cgHi v ∧ cg_kern t ≤ v
  cqLo_b   : ∀ t ∈ S, ∃ v, Bmem cc.cqLo v ∧ v ≤ cq_kern t

private theorem brecOn_succ_apply {α : Type} (k : Nat)
    (F : (t : Nat) → Nat.below (motive := fun _ => α → α) t → α → α) (acc : α) :
    Nat.brecOn (motive := fun _ => α → α) (k + 1) F acc =
      F k.succ (Nat.brecOn.go k F) acc := rfl

private theorem loop_def (tMax : B) (nSub m : Nat) (acc : CornerConsts) :
    precomputeCornerLoop tMax nSub m acc =
      Nat.brecOn (motive := fun _ => CornerConsts → CornerConsts) m
        (precomputeCornerLoop._f tMax nSub) acc := by
  delta precomputeCornerLoop; rfl

private theorem loop_go_fst (tMax : B) (nSub k : Nat) (acc : CornerConsts) :
    (Nat.brecOn.go (motive := fun _ => CornerConsts → CornerConsts) k
      (precomputeCornerLoop._f tMax nSub)).1 acc =
      precomputeCornerLoop tMax nSub k acc := by
  delta precomputeCornerLoop; rfl

private theorem precomputeCornerLoop_zero (tMax : B) (nSub : Nat) (acc : CornerConsts) :
    precomputeCornerLoop tMax nSub 0 acc = acc := by
  rw [loop_def]; rfl

private theorem precomputeCornerLoop_succ_of_eq (tMax : B) (nSub k : Nat) (acc : CornerConsts)
    (pj0 pj1 pj2 : B)
    (hpj : psiJet (B.hull
      (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) (B.ofInt (Int.ofNat nSub)))
      (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) (B.ofInt (Int.ofNat nSub)))) =
        (pj0, pj1, pj2)) :
    precomputeCornerLoop tMax nSub (k + 1) acc =
      (let bN := B.ofInt (Int.ofNat nSub)
       let tk := B.hull
         (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) bN)
         (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) bN)
       let w0 := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five tk) pj1))
                         (B.mul (B.sq tk) pj2)) B.four
       let phi1 := B.div (B.add (B.mul B.three pj0) (B.mul tk pj1)) B.two
       let sq := B.sqrt (B.sub B.one (B.sq tk))
       let cg := B.sub (B.add cL (B.div B.one (B.add B.one sq))) (B.div (B.mul tk pj0) B.four)
       let cq := B.sub (B.div B.one sq) (B.div (B.mul tk phi1) B.two)
       precomputeCornerLoop tMax nSub k
         { w0Lo := B.min acc.w0Lo w0
           w0Hi := B.max acc.w0Hi w0
           phi1Hi := B.max acc.phi1Hi phi1
           psiHi := B.max acc.psiHi pj0
           cgHi := B.max acc.cgHi cg
           cqLo := B.min acc.cqLo cq }) := by
  rw [loop_def, brecOn_succ_apply]
  change (let bN := B.ofInt (Int.ofNat nSub)
          let tk := B.hull
            (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) bN)
            (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) bN)
          let (pj0', pj1', pj2') := psiJet tk
          let w0 := B.div (B.add (B.add (B.mul B.three pj0') (B.mul (B.mul B.five tk) pj1'))
                            (B.mul (B.sq tk) pj2')) B.four
          let phi1 := B.div (B.add (B.mul B.three pj0') (B.mul tk pj1')) B.two
          let sq := B.sqrt (B.sub B.one (B.sq tk))
          let cg := B.sub (B.add cL (B.div B.one (B.add B.one sq))) (B.div (B.mul tk pj0') B.four)
          let cq := B.sub (B.div B.one sq) (B.div (B.mul tk phi1) B.two)
          (Nat.brecOn.go (motive := fun _ => CornerConsts → CornerConsts) k
            (precomputeCornerLoop._f tMax nSub)).1
            { w0Lo := B.min acc.w0Lo w0
              w0Hi := B.max acc.w0Hi w0
              phi1Hi := B.max acc.phi1Hi phi1
              psiHi := B.max acc.psiHi pj0'
              cgHi := B.max acc.cgHi cg
              cqLo := B.min acc.cqLo cq }) = _
  dsimp only
  rw [hpj]
  dsimp only
  rw [loop_go_fst]

private theorem precomputeCornerLoop_sound {tMaxB : B} {tMax : ℝ} {nSub : Nat}
    (ht : Bmem tMaxB tMax) (ht0 : 0 < tMax) (ht1 : tMax ≤ 3 / 4) (hn : 0 < nSub) :
    ∀ (m : Nat), m ≤ nSub → ∀ (S : Set ℝ) (acc : CornerConsts),
      CornerAccValid S acc →
      CornerAccValid
        (S ∪ {t | ∃ k < m, tMax * (k : ℝ) / (nSub : ℝ) ≤ t ∧
                            t ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)})
        (precomputeCornerLoop tMaxB nSub m acc) := by
  intro m
  induction m with
  | zero =>
    intro _ S acc hacc
    rw [precomputeCornerLoop_zero]
    have hempty : {t : ℝ | ∃ k < (0 : Nat), tMax * (k : ℝ) / (nSub : ℝ) ≤ t ∧
        t ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)} = ∅ := by
      ext t; simp
    rw [hempty, Set.union_empty]
    exact hacc
  | succ k ih =>
    intro hk_le S acc hacc
    have hnR : (0 : ℝ) < (nSub : ℝ) := Nat.cast_pos.mpr hn
    let bN := B.ofInt (Int.ofNat nSub)
    have hbN : Bmem bN (nSub : ℝ) := by simpa [bN] using Bmem_ofInt (Int.ofNat nSub)
    let tk := B.hull
      (B.div (B.mul tMaxB (B.ofInt (Int.ofNat k))) bN)
      (B.div (B.mul tMaxB (B.ofInt (Int.ofNat (k + 1)))) bN)
    rcases hpj_eq : psiJet tk with ⟨pj0, pj1, pj2⟩
    let w0B := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five tk) pj1))
                      (B.mul (B.sq tk) pj2)) B.four
    let phi1B := B.div (B.add (B.mul B.three pj0) (B.mul tk pj1)) B.two
    let sqB := B.sqrt (B.sub B.one (B.sq tk))
    let cgB := B.sub (B.add cL (B.div B.one (B.add B.one sqB))) (B.div (B.mul tk pj0) B.four)
    let cqB := B.sub (B.div B.one sqB) (B.div (B.mul tk phi1B) B.two)
    have hloop_eq : precomputeCornerLoop tMaxB nSub (k + 1) acc =
        precomputeCornerLoop tMaxB nSub k
          { w0Lo := B.min acc.w0Lo w0B
            w0Hi := B.max acc.w0Hi w0B
            phi1Hi := B.max acc.phi1Hi phi1B
            psiHi := B.max acc.psiHi pj0
            cgHi := B.max acc.cgHi cgB
            cqLo := B.min acc.cqLo cqB } :=
      precomputeCornerLoop_succ_of_eq tMaxB nSub k acc pj0 pj1 pj2 hpj_eq
    rw [hloop_eq]
    set Ik : Set ℝ :=
      {t | tMax * (k : ℝ) / (nSub : ℝ) ≤ t ∧ t ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)}
    have hstep_mem : ∀ t ∈ Ik,
        Bmem w0B (w0_kern t) ∧ Bmem phi1B (phi1_kern t) ∧ Bmem pj0 (psi_kern t) ∧
        Bmem cgB (cg_kern t) ∧ Bmem cqB (cq_kern t) := by
      intro t ⟨ht_lo, ht_hi⟩
      have hloB : Bmem (B.div (B.mul tMaxB (B.ofInt (Int.ofNat k))) bN)
          (tMax * (k : ℝ) / (nSub : ℝ)) :=
        Bmem_div (Bmem_mul ht (by simpa using Bmem_ofInt (Int.ofNat k))) hbN
      have hhiB : Bmem (B.div (B.mul tMaxB (B.ofInt (Int.ofNat (k + 1)))) bN)
          (tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)) :=
        Bmem_div (Bmem_mul ht (by simpa using Bmem_ofInt (Int.ofNat (k + 1)))) hbN
      have htk : Bmem tk t :=
        Bmem_hull hloB hhiB ⟨le_trans (min_le_left _ _) ht_lo, le_trans ht_hi (le_max_right _ _)⟩
      have ht_nn : 0 ≤ t := le_trans (by positivity) ht_lo
      have ht_le_tMax : t ≤ tMax := by
        have hk1_le : ((k + 1 : Nat) : ℝ) ≤ (nSub : ℝ) := Nat.cast_le.mpr hk_le
        have hdiv_le : ((k + 1 : Nat) : ℝ) / (nSub : ℝ) ≤ 1 := (div_le_one hnR).mpr hk1_le
        have : tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ) =
            tMax * (((k + 1 : Nat) : ℝ) / (nSub : ℝ)) := by ring
        nlinarith
      have hpj_raw := psiJet_sound htk ht_nn (le_trans ht_le_tMax ht1)
      rw [hpj_eq] at hpj_raw
      obtain ⟨hpj0, hpj1, hpj2⟩ := hpj_raw
      have hw0 : Bmem w0B (w0_kern t) := by
        unfold w0_kern
        exact Bmem_div
          (Bmem_add
            (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul (Bmem_mul Bmem_five htk) hpj1))
            (Bmem_mul (Bmem_sq htk) hpj2))
          Bmem_four
      have hphi1 : Bmem phi1B (phi1_kern t) := by
        unfold phi1_kern
        exact Bmem_div (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul htk hpj1)) Bmem_two
      have hsq : Bmem sqB (Real.sqrt (1 - t ^ 2)) :=
        Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq htk))
      have hcg : Bmem cgB (cg_kern t) := by
        unfold cg_kern
        exact Bmem_sub
          (Bmem_add Bmem_cL (Bmem_div Bmem_one (Bmem_add Bmem_one hsq)))
          (Bmem_div (Bmem_mul htk hpj0) Bmem_four)
      have hcq : Bmem cqB (cq_kern t) := by
        unfold cq_kern
        exact Bmem_sub (Bmem_div Bmem_one hsq) (Bmem_div (Bmem_mul htk hphi1) Bmem_two)
      exact ⟨hw0, hphi1, hpj0, hcg, hcq⟩
    set ts := tMax * (k : ℝ) / (nSub : ℝ)
    have hts_mem : ts ∈ Ik := by
      refine ⟨le_rfl, ?_⟩
      dsimp [ts]
      have hk_lt : (k : ℝ) ≤ ((k + 1 : Nat) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_lt ht0.le) hnR.le
    obtain ⟨hw0_s, hphi1_s, hpj0_s, hcg_s, hcq_s⟩ := hstep_mem ts hts_mem
    obtain ⟨v_w0l, hv_w0l⟩ := hacc.inh_w0Lo
    obtain ⟨v_w0h, hv_w0h⟩ := hacc.inh_w0Hi
    obtain ⟨v_phi, hv_phi⟩ := hacc.inh_phi1
    obtain ⟨v_psi, hv_psi⟩ := hacc.inh_psi
    obtain ⟨v_cg,  hv_cg⟩ := hacc.inh_cg
    obtain ⟨v_cq,  hv_cq⟩ := hacc.inh_cq
    have hacc' : CornerAccValid (S ∪ Ik)
        { w0Lo := B.min acc.w0Lo w0B
          w0Hi := B.max acc.w0Hi w0B
          phi1Hi := B.max acc.phi1Hi phi1B
          psiHi := B.max acc.psiHi pj0
          cgHi := B.max acc.cgHi cgB
          cqLo := B.min acc.cqLo cqB } := by
      refine ⟨
        ⟨_, Bmem_min hv_w0l hw0_s⟩,
        ⟨_, Bmem_max hv_w0h hw0_s⟩,
        ⟨_, Bmem_max hv_phi hphi1_s⟩,
        ⟨_, Bmem_max hv_psi hpj0_s⟩,
        ⟨_, Bmem_max hv_cg hcg_s⟩,
        ⟨_, Bmem_min hv_cq hcq_s⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hle⟩ := hacc.w0Lo_b t htS
          exact ⟨_, Bmem_min hv hw0_s, le_trans (min_le_left _ _) hle⟩
        · exact ⟨_, Bmem_min hv_w0l (hstep_mem t htI).1, min_le_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.w0Hi_b t htS
          exact ⟨_, Bmem_max hv hw0_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_w0h (hstep_mem t htI).1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.phi1Hi_b t htS
          exact ⟨_, Bmem_max hv hphi1_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_phi (hstep_mem t htI).2.1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.psiHi_b t htS
          exact ⟨_, Bmem_max hv hpj0_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_psi (hstep_mem t htI).2.2.1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.cgHi_b t htS
          exact ⟨_, Bmem_max hv hcg_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_cg (hstep_mem t htI).2.2.2.1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hle⟩ := hacc.cqLo_b t htS
          exact ⟨_, Bmem_min hv hcq_s, le_trans (min_le_left _ _) hle⟩
        · exact ⟨_, Bmem_min hv_cq (hstep_mem t htI).2.2.2.2, min_le_right _ _⟩
    have hset_eq :
        (S ∪ Ik) ∪ {t | ∃ j < k, tMax * (j : ℝ) / (nSub : ℝ) ≤ t ∧
                                  t ≤ tMax * ((j + 1 : Nat) : ℝ) / (nSub : ℝ)} =
        S ∪ {t | ∃ j < k + 1, tMax * (j : ℝ) / (nSub : ℝ) ≤ t ∧
                               t ≤ tMax * ((j + 1 : Nat) : ℝ) / (nSub : ℝ)} := by
      ext t
      simp only [Set.mem_union]
      constructor
      · rintro ((htS | htIk) | ⟨j, hj, h1, h2⟩)
        · exact Or.inl htS
        · exact Or.inr ⟨k, Nat.lt_succ_self k, htIk.1, htIk.2⟩
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · rintro (htS | ⟨j, hj, h1, h2⟩)
        · exact Or.inl (Or.inl htS)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inr ⟨j, hlt, h1, h2⟩
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
    rw [← hset_eq]
    exact ih (Nat.le_of_succ_le hk_le) (S ∪ Ik) _ hacc'

theorem precomputeCornerConsts_sound {tMaxB : B} {tMax : ℝ} {nSub : Nat}
    (ht : Bmem tMaxB tMax) (ht0 : 0 < tMax) (ht1 : tMax ≤ 3 / 4) (hn : 0 < nSub) :
    CornerConstsSound (precomputeCornerConsts tMaxB nSub) tMax := by
  unfold precomputeCornerConsts
  have hinit : CornerAccValid ∅
      { w0Lo := B.ofInt 100
        w0Hi := B.ofInt (-100)
        phi1Hi := B.zero
        psiHi := B.ofInt (-100)
        cgHi := B.zero
        cqLo := B.ofInt 100 } :=
    ⟨⟨_, Bmem_ofInt 100⟩, ⟨_, Bmem_ofInt (-100)⟩, ⟨_, Bmem_zero⟩,
     ⟨_, Bmem_ofInt (-100)⟩, ⟨_, Bmem_zero⟩, ⟨_, Bmem_ofInt 100⟩,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h⟩
  have hres := precomputeCornerLoop_sound ht ht0 ht1 hn nSub le_rfl ∅ _ hinit
  have hcover : ∀ t ∈ Set.Icc 0 tMax,
      t ∈ (∅ : Set ℝ) ∪ {u | ∃ k < nSub, tMax * (k : ℝ) / (nSub : ℝ) ≤ u ∧
                                          u ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)} := by
    intro t ht_mem
    right
    have hnR : (0 : ℝ) < (nSub : ℝ) := Nat.cast_pos.mpr hn
    refine nat_grid_cover
      (fun u => ∃ k < nSub, tMax * (k : ℝ) / (nSub : ℝ) ≤ u ∧
                             u ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ))
      (fun k => tMax * (k : ℝ) / (nSub : ℝ)) hn
      (fun k hk u hu0 hu1 => ⟨k, hk, hu0, hu1⟩) ?_ ?_
    · simp [ht_mem.1]
    · rw [mul_div_cancel_right₀ tMax hnR.ne']
      exact ht_mem.2
  exact ⟨
    fun t ht_m => hres.w0Lo_b t (hcover t ht_m),
    fun t ht_m => hres.w0Hi_b t (hcover t ht_m),
    fun t ht_m => hres.phi1Hi_b t (hcover t ht_m),
    fun t ht_m => hres.psiHi_b t (hcover t ht_m),
    fun t ht_m => hres.cgHi_b t (hcover t ht_m),
    fun t ht_m => hres.cqLo_b t (hcover t ht_m)⟩

end YuHalf.Kernel
