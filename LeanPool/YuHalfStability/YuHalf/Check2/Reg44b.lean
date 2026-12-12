/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Check2.Reg4Common

/-!
# `YuHalf.Check2.Reg4_4b`: Leaf Soundness for Check 2 Region 4b (`checkReg4bLeaf`)

Proves `checkReg4bLeaf_sound` across all 4 tags of `checkReg4bLeaf`:
* `tag == 0`: below-diagonal pruning (`p₁_b ≤ p₀_a`, forcing `p₀ = p₁` on `p₀ ≤ p₁`).
* `tag == 1`: safe diagonal-strip pruning into Region 4a's 5 strips.
* `tag == 2`: 0th-order off-diagonal monotonicity bound (`D(p₀_b, p₁_a; d_hi) / d_hi`).
* `tag == 3`: 1st-order centered form on `P(x₀, x₁)` with adaptive minimum-radius selection
  between direct `G'` and MVT chord `G''` partial-derivative enclosures.
-/

@[expose] public section

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

private theorem lbOf_one_sub_nonneg {d : B} (hex : ExactPt d) (hle : d.ubOf ≤ 1) :
    0 ≤ (B.sub B.one d).lbOf := by
  rw [hex.ubOf_eq_mid] at hle
  unfold B.mid at hle
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hO_eq : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hS_eq : ((B.cS : ℕ) : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
  have hM_real : (d.M : ℝ) ≤ (B.cO : ℝ) + B.cS := by
    have := mul_le_mul_of_nonneg_right hle hS.le
    have eq : ((d.M : ℝ) - 2 ^ 192) / 2 ^ 96 * 2 ^ 96 = (d.M : ℝ) - 2 ^ 192 := by field_simp
    linarith
  have hM : d.M ≤ B.cO + B.cS := by exact_mod_cast hM_real
  have hcO2 : B.cO2 = 2 * B.cO := by unfold B.cO2 B.cO; omega
  have hcS_le : B.cS ≤ B.cO := by unfold B.cS B.cO; omega
  rw [lbOf_nonneg_iff]
  unfold B.sub B.subR B.addR B.negR B.one
  rw [hex.1]
  dsimp only [Nat.add_eq, Nat.sub_eq]
  omega

private theorem conv_mono {a a' b b' t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a ≤ a') (hb : b ≤ b') :
    (1 - t) * a + t * b ≤ (1 - t) * a' + t * b' :=
  add_le_add (mul_le_mul_of_nonneg_left ha (by linarith)) (mul_le_mul_of_nonneg_left hb ht0)

private theorem conv_in_Icc {lo hi a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    lo ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ hi := by
  constructor
  · calc lo = (1 - t) * lo + t * lo := by ring
      _ ≤ (1 - t) * a + t * b := conv_mono ht0 ht1 ha.1 hb.1
  · calc (1 - t) * a + t * b ≤ (1 - t) * hi + t * hi := conv_mono ht0 ht1 ha.2 hb.2
      _ = hi := by ring

private theorem conv_in_Ioo (a b : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    0 < (1 - t) * a + t * b ∧ (1 - t) * a + t * b < 1 := by
  have hc := conv_in_Icc ht0 ht1
    ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩
  exact ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hc.1, lt_of_le_of_lt hc.2 (max_lt ha.2 hb.2)⟩

private theorem step_in_Icc (a b : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (0 ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ 1) ∧
    (0 ≤ b - t * (b - a) ∧ b - t * (b - a) ≤ 1) := by
  have e1 : a + t * (b - a) = (1 - t) * a + t * b := by ring
  have e2 : b - t * (b - a) = (1 - (1 - t)) * a + (1 - t) * b := by ring
  rw [e1, e2]
  exact ⟨conv_in_Icc ht0 ht1 ha hb, conv_in_Icc (by linarith) (by linarith) ha hb⟩

private theorem conv_mono' {a a' b b' t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a ≤ a') (hb : b ≤ b') :
    t * a + (1 - t) * b ≤ t * a' + (1 - t) * b' :=
  add_le_add (mul_le_mul_of_nonneg_left ha ht0) (mul_le_mul_of_nonneg_left hb (by linarith))

private theorem conv_in_Ioo' (a b : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    0 < t * a + (1 - t) * b ∧ t * a + (1 - t) * b < 1 := by
  have e : t * a + (1 - t) * b = (1 - (1 - t)) * a + (1 - t) * b := by ring
  rw [e]; exact conv_in_Ioo a b (by linarith) (by linarith) ha hb

private theorem add_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.add a b).ok = true := band_eq_true_iff.mpr ⟨ha, hb⟩

private theorem sub_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.sub a b).ok = true := band_eq_true_iff.mpr ⟨ha, hb⟩

private theorem mk_ok_eq (m r : ℕ) (k : Bool) : (B.mk m r k).ok = k := rfl

private theorem fromNonnegBounds_eq_mk (lo hi : ℕ) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private theorem fromNonnegBounds_ok_eq (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq_mk lo hi k)).trans (mk_ok_eq _ _ _)

private theorem bsel_ok_same (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private theorem mulNonnegR_eq_bsel (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private theorem mul_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.mul a b).ok = true := by
  have hmn : (B.mulNonnegR a b (band a.ok b.ok)).ok = band a.ok b.ok :=
    (congrArg B.ok (mulNonnegR_eq_bsel a b _)).trans
      (bsel_ok_same _ _ _ _ rfl (fromNonnegBounds_ok_eq _ _ _))
  have heq : (B.mul a b).ok = band a.ok b.ok :=
    bsel_ok_same _ _ _ (band a.ok b.ok) hmn (mk_ok_eq _ _ _)
  exact heq.trans (band_eq_true_iff.mpr ⟨ha, hb⟩)

private theorem bsel_ok_or {c : Bool} {x y : B} (h : (bsel c x y).ok = true) :
    x.ok = true ∨ y.ok = true := by
  cases c
  · exact Or.inr h
  · exact Or.inl h

private theorem ite_true_else_false {c : Prop} [Decidable c] {t : Bool}
    (h : (if c then t else false) = true) : c ∧ t = true := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; cases h

private theorem exists_absMax_bound {a : B} (hok : a.ok = true) :
    ∃ M : ℝ, Bmem a.absMax M ∧ (∀ x, Bmem a x → 0 ≤ M ∧ |x| ≤ M) :=
  ⟨a.absMax.mid, Bmem_mid a.absMax, fun _ hx =>
    ⟨(B.absMax_spec (hx hok)).2.2.1, (B.absMax_spec (hx hok)).2.2.2⟩⟩

private theorem exists_lbOf {a : B} (hok : a.ok = true) :
    ∃ lo : ℝ, Bmem a.lowerBall lo ∧ (∀ x, Bmem a x → lo ≤ x) :=
  ⟨a.lbOf, Bmem_lowerBall_lbOf a, fun x hx => (Bin_iff_Icc a x).mp (hx hok) |>.1⟩

private theorem exists_ubOf {a : B} (hok : a.ok = true) :
    ∃ hi : ℝ, Bmem a.upperBall hi ∧ (∀ x, Bmem a x → x ≤ hi) :=
  ⟨a.ubOf, Bmem_upperBall_ubOf a, fun x hx => (Bin_iff_Icc a x).mp (hx hok) |>.2⟩

private theorem ok_of_pos_div_lowerBall {a b : B} (h : B.pos (B.div a.lowerBall b) = true) :
    a.ok = true :=
  B.lowerBall_ok (B.div_ok (B.pos_ok h)).1

private theorem unpack_tag2_ok
    {dHiPt dhB shEncl muB ds2 alB g0Encl g1Encl lamB dLoVal : B}
    (h1 : B.pos (B.div dHiPt.lowerBall dhB) = true)
    (h2 : B.pos shEncl.upperBall = true)
    (h3 : B.lt muB (B.div (B.mul (B.mul ds2 (B.div dHiPt.lowerBall dhB))
      (B.add (B.add (B.mul alB g1Encl.lowerBall) (B.mul (B.sub B.one alB) g0Encl.lowerBall))
        (B.mul lamB dLoVal))) (B.sq shEncl.upperBall)) = true) :
    dHiPt.ok = true ∧ shEncl.ok = true ∧ g0Encl.ok = true ∧ g1Encl.ok = true := by
  have hdHi := B.lowerBall_ok (B.div_ok (B.pos_ok h1)).1
  have hsh := B.upperBall_ok (B.pos_ok h2)
  have hsp := (B.add_ok (B.mul_ok (B.div_ok (B.lt_ok h3).2).1).2).1
  exact ⟨hdHi, hsh,
    B.lowerBall_ok (B.mul_ok (B.add_ok hsp).2).2,
    B.lowerBall_ok (B.mul_ok (B.add_ok hsp).1).2⟩

private theorem exists_conv_lbOf {w0 w1 x0 x1 : B} {w0R w1R x0R x1R : ℝ}
    (hw0_nn : 0 ≤ w0.lbOf) (hw1_nn : 0 ≤ w1.lbOf)
    (hx0_nn : 0 ≤ x0.lbOf) (hx1_nn : 0 ≤ x1.lbOf)
    (hw0 : Bmem w0 w0R) (hw1 : Bmem w1 w1R) (hx0 : Bmem x0 x0R) (hx1 : Bmem x1 x1R)
    (hok : (B.add (B.mul w0 x0) (B.mul w1 x1)).ok = true) :
    ∃ v : ℝ, Bmem (B.add (B.mul w0 x0) (B.mul w1 x1)).lowerBall v ∧
      0 ≤ v ∧ v ≤ w0R * x0R + w1R * x1R :=
  ⟨(B.add (B.mul w0 x0) (B.mul w1 x1)).lbOf,
   Bmem_lowerBall_lbOf _,
   lbOf_add_nonneg (lbOf_mul_nonneg hw0_nn hx0_nn) (lbOf_mul_nonneg hw1_nn hx1_nn),
   (Bin_iff_Icc _ _).mp (Bmem_add (Bmem_mul hw0 hx0) (Bmem_mul hw1 hx1) hok) |>.1⟩

private theorem unpack_tag3_subPos
    {pm ds2LoB zIv p0a p1b pdLo bPdHi p1dLo bP1dHi dhB gp0 gp1 ftFac term0a term0b h0 term1a term1b
      h1 : B}
    (h : B.pos (B.sub pm.lowerBall
      (B.add
        (B.mul (B.add (B.mul ds2LoB (B.add (B.mul
          (bsel
            (band
              (B.div (B.sub (B.add (B.mul zIv (GJet (B.hull p0a bPdHi.upperBall)).2.2) (GDerivSafe
                p1dLo bP1dHi.upperBall)) (GDerivSafe pdLo bPdHi.upperBall)) B.two).ok
              (B.lt
                (B.div (B.sub (B.add (B.mul zIv (GJet (B.hull p0a bPdHi.upperBall)).2.2)
                  (GDerivSafe p1dLo bP1dHi.upperBall)) (GDerivSafe pdLo bPdHi.upperBall))
                  B.two).absMax
                (B.div (B.sub (B.add (B.mul (B.sub B.one dhB) (GDerivSafe pdLo bPdHi.upperBall))
                  (B.mul dhB (GDerivSafe p1dLo bP1dHi.upperBall))) gp0) (B.mul B.two dhB)).absMax))
            (B.div (B.sub (B.add (B.mul zIv (GJet (B.hull p0a bPdHi.upperBall)).2.2) (GDerivSafe
              p1dLo bP1dHi.upperBall)) (GDerivSafe pdLo bPdHi.upperBall)) B.two)
            (B.div (B.sub (B.add (B.mul (B.sub B.one dhB) (GDerivSafe pdLo bPdHi.upperBall)) (B.mul
              dhB (GDerivSafe p1dLo bP1dHi.upperBall))) gp0) (B.mul B.two dhB)))
          ftFac) term0a)) term0b).absMax h0)
        (B.mul (B.sub (B.mul ds2LoB (B.add (B.mul
          (bsel
            (band
              (B.div (B.sub (B.add (B.mul (B.neg zIv) (GJet (B.hull p1dLo p1b)).2.2) (GDerivSafe
                pdLo bPdHi.upperBall)) (GDerivSafe p1dLo bP1dHi.upperBall)) B.two).ok
              (B.lt
                (B.div (B.sub (B.add (B.mul (B.neg zIv) (GJet (B.hull p1dLo p1b)).2.2) (GDerivSafe
                  pdLo bPdHi.upperBall)) (GDerivSafe p1dLo bP1dHi.upperBall)) B.two).absMax
                (B.div (B.sub (B.add (B.mul dhB (GDerivSafe pdLo bPdHi.upperBall)) (B.mul (B.sub
                  B.one dhB) (GDerivSafe p1dLo bP1dHi.upperBall))) gp1) (B.mul B.two dhB)).absMax))
            (B.div (B.sub (B.add (B.mul (B.neg zIv) (GJet (B.hull p1dLo p1b)).2.2) (GDerivSafe pdLo
              bPdHi.upperBall)) (GDerivSafe p1dLo bP1dHi.upperBall)) B.two)
            (B.div (B.sub (B.add (B.mul dhB (GDerivSafe pdLo bPdHi.upperBall)) (B.mul (B.sub B.one
              dhB) (GDerivSafe p1dLo bP1dHi.upperBall))) gp1) (B.mul B.two dhB)))
          ftFac) term1a)) term1b).absMax h1))) = true) :
    ∃ gpp0 gpp1 dF0 dF1 : B,
      (∃ pdHiR : ℝ, Bmem bPdHi.upperBall pdHiR ∧ pdHiR < 1 ∧ (∀ v : ℝ, Bin bPdHi v → v ≤ pdHiR)) ∧
      (∃ p1dHiR : ℝ, Bmem bP1dHi.upperBall p1dHiR ∧ p1dHiR < 1 ∧ (∀ v : ℝ, Bin bP1dHi v → v ≤
        p1dHiR)) ∧
      (∀ ξ : ℝ, Bmem (B.hull p0a bPdHi.upperBall) ξ → 0 < ξ → ξ < 1 → Bmem gpp0 (deriv (deriv
        G_kern) ξ)) ∧
      (∀ ξ : ℝ, Bmem (B.hull p1dLo p1b) ξ → 0 < ξ → ξ < 1 → Bmem gpp1 (deriv (deriv G_kern) ξ)) ∧
      (∀ x : ℝ,
        Bmem (B.div (B.sub (B.add (B.mul zIv gpp0) (GDerivSafe p1dLo bP1dHi.upperBall)) (GDerivSafe
          pdLo bPdHi.upperBall)) B.two) x →
        Bmem (B.div (B.sub (B.add (B.mul (B.sub B.one dhB) (GDerivSafe pdLo bPdHi.upperBall))
          (B.mul dhB (GDerivSafe p1dLo bP1dHi.upperBall))) gp0) (B.mul B.two dhB)) x →
        Bmem dF0 x) ∧
      (∀ x : ℝ,
        Bmem (B.div (B.sub (B.add (B.mul (B.neg zIv) gpp1) (GDerivSafe pdLo bPdHi.upperBall))
          (GDerivSafe p1dLo bP1dHi.upperBall)) B.two) x →
        Bmem (B.div (B.sub (B.add (B.mul dhB (GDerivSafe pdLo bPdHi.upperBall)) (B.mul (B.sub B.one
          dhB) (GDerivSafe p1dLo bP1dHi.upperBall))) gp1) (B.mul B.two dhB)) x →
        Bmem dF1 x) ∧
      B.pos (B.sub pm.lowerBall
        (B.add
          (B.mul (B.add (B.mul ds2LoB (B.add (B.mul dF0 ftFac) term0a)) term0b).absMax h0)
          (B.mul (B.sub (B.mul ds2LoB (B.add (B.mul dF1 ftFac) term1a)) term1b).absMax h1))) = true
            := by
  have hradOk := (B.sub_ok (B.pos_ok h)).2
  have hdP0Ok := B.absMax_ok (B.mul_ok (B.add_ok hradOk).1).1
  have hdF0Ok := (B.mul_ok (B.add_ok (B.mul_ok (B.add_ok hdP0Ok).1).2).1).1
  have hgpOk : (GDerivSafe pdLo bPdHi.upperBall).ok = true ∧
      (GDerivSafe p1dLo bP1dHi.upperBall).ok = true := by
    rcases bsel_ok_or hdF0Ok with hMvtOk | hDirOk
    · have hsub := (B.div_ok hMvtOk).1
      exact ⟨(B.sub_ok hsub).2, (B.add_ok (B.sub_ok hsub).1).2⟩
    · have hadd := (B.sub_ok (B.div_ok hDirOk).1).1
      exact ⟨(B.mul_ok (B.add_ok hadd).1).2, (B.mul_ok (B.add_ok hadd).2).2⟩
  have hlt1 : bPdHi.ubOf < 1 :=
    lt_of_eq_of_lt (B.upperBall_spec bPdHi).2.2.symm (ubOf_lt_one_of_GDerivSafe_ok hgpOk.1)
  have hlt2 : bP1dHi.ubOf < 1 :=
    lt_of_eq_of_lt (B.upperBall_spec bP1dHi).2.2.symm (ubOf_lt_one_of_GDerivSafe_ok hgpOk.2)
  exact ⟨_, _, _, _,
    ⟨bPdHi.ubOf, Bmem_upperBall_ubOf bPdHi, hlt1, fun v hv => ((Bin_iff_Icc bPdHi v).mp hv).2⟩,
    ⟨bP1dHi.ubOf, Bmem_upperBall_ubOf bP1dHi, hlt2, fun v hv => ((Bin_iff_Icc bP1dHi v).mp hv).2⟩,
    fun _ h1 h2 h3 => Bmem_GJet_d2 h1 h2 h3,
    fun _ h1 h2 h3 => Bmem_GJet_d2 h1 h2 h3,
    fun _ hm hd => Bmem_bsel hm hd,
    fun _ hm hd => Bmem_bsel hm hd,
    h⟩

private theorem offDiagonalDifferenceLowerBound (p0a p0b p1a p1b dlB dhB : B) (p0 p1 d : ℝ)
    (hd0 : 0 < d) (hp01 : p0 ≤ p1) (hD : LeafDBounds dlB dhB d) :
    let p0aR : ℝ := p0a.lbOf;
    let p0bR : ℝ := p0b.ubOf;
    let p1aR : ℝ := p1a.lbOf;
    let p1bR : ℝ := p1b.ubOf;
    let dhR : ℝ := dhB.ubOf;
    ∀ (_hp0_box : p0aR ≤ p0 ∧ p0 ≤ p0bR),
    ∀ (_hp1_box : p1aR ≤ p1 ∧ p1 ≤ p1bR),
    let zPt : B := p1a.sub p0b;
    let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
              (GArb p0b)).sub
          (GArb p1a)).div
      B.two;
    ∀ (_hp_sep : p0bR < p1aR),
    ∀ (_hp0a_nn : 0 ≤ p0aR),
    ∀ (_hp1b_le : p1bR ≤ 1),
    ∀ (_hdh_pos : 0 < dhR),
    ∀ (_hdh_le1 : dhR ≤ 1),
    ∀ (_hdHiPt_mem : Bmem dHiPt (D_twoPt p0bR p1aR dhR)),
    ∀ (dHiLo : ℝ),
    ∀ (_hdHiLo_le : ∀ (x : ℝ), Bmem dHiPt x → dHiLo ≤ x),
    let dOverDR : ℝ := dHiLo / dhR;
    dOverDR ≤ D_twoPt p0 p1 d / d := by
  intro p0aR p0bR p1aR p1bR dhR hp0_box hp1_box zPt dHiPt hp_sep hp0a_nn hp1b_le hdh_pos hdh_le1
    hdHiPt_mem dHiLo hdHiLo_le dOverDR
  have hlb : dHiLo ≤ D_twoPt p0bR p1aR dhR := hdHiLo_le _ hdHiPt_mem
  have h1 : dOverDR ≤ D_twoPt p0bR p1aR dhR / dhR := div_le_div_of_nonneg_right hlb hdh_pos.le
  have h2 : D_twoPt p0bR p1aR dhR ≤ D_twoPt p0 p1 dhR :=
    (D_twoPt_anti_left (by linarith [hp0_box.1]) hp0_box.2 hp_sep.le (by linarith [hp1_box.2])
      hdh_pos.le hdh_le1).trans
    (D_twoPt_mono_right (by linarith [hp0_box.1]) (hp0_box.2.trans hp_sep.le) hp1_box.1
      (by linarith [hp1_box.2]) hdh_pos.le hdh_le1)
  have h3 : D_twoPt p0bR p1aR dhR / dhR ≤ D_twoPt p0 p1 dhR / dhR :=
    div_le_div_of_nonneg_right h2 hdh_pos.le
  have h4 : D_twoPt p0 p1 dhR / dhR ≤ D_twoPt p0 p1 d / d :=
    D_twoPt_div_d_anti_one (by linarith [hp0_box.1]) hp01 (by linarith [hp1_box.2])
      hd0 hD.d_le_dh hdh_le1
  exact h1.trans (h3.trans h4)

private theorem offDiagonalPairLowerBound (b : BandSpec) (p0a p0b p1a p1b : B) (p0 p1 : ℝ)
    (hal0 : 0 < b.alR) (hal1 : 0 < 1 - b.alR) :
    let p0aR : ℝ := p0a.lbOf;
    let p0bR : ℝ := p0b.ubOf;
    let p1aR : ℝ := p1a.lbOf;
    let p1bR : ℝ := p1b.ubOf;
    ∀ (_hp0_box : p0aR ≤ p0 ∧ p0 ≤ p0bR),
    ∀ (_hp1_box : p1aR ≤ p1 ∧ p1 ≤ p1bR),
    ∀ (_hp0a_mem : Bmem p0a p0aR),
    ∀ (_hp0b_mem : Bmem p0b p0bR),
    ∀ (_hp1a_mem : Bmem p1a p1aR),
    ∀ (_hp1b_mem : Bmem p1b p1bR),
    ∀ (_hp_sep : p0bR < p1aR),
    ∀ (_hp0a_nn : 0 ≤ p0aR),
    ∀ (_hp1b_le : p1bR ≤ 1),
    ∀ (g0LoR : ℝ),
    ∀ (_hg0Lo_le : ∀ (x : ℝ), Bmem (GValEncl p0a p0b) x → g0LoR ≤ x),
    ∀ (g1LoR : ℝ),
    ∀ (_hg1Lo_le : ∀ (x : ℝ), Bmem (GValEncl p1a p1b) x → g1LoR ≤ x),
    let spLoR : ℝ := b.alR * g1LoR + (1 - b.alR) * g0LoR;
    spLoR ≤ Spair_twoPt b.alR p0 p1 := by
  intro p0aR p0bR p1aR p1bR hp0_box hp1_box hp0a_mem hp0b_mem hp1a_mem hp1b_mem hp_sep hp0a_nn
    hp1b_le g0LoR hg0Lo_le g1LoR hg1Lo_le spLoR
  have hg0 := hg0Lo_le _
    (Bmem_GValEncl hp0a_mem hp0b_mem hp0a_nn (by linarith [hp1_box.1, hp1_box.2]) hp0_box)
  have hg1 := hg1Lo_le _
    (Bmem_GValEncl hp1a_mem hp1b_mem (by linarith [hp0_box.1, hp0_box.2]) hp1b_le hp1_box)
  unfold Spair_twoPt
  dsimp only [spLoR]
  exact add_le_add (mul_le_mul_of_nonneg_left hg1 hal0.le) (mul_le_mul_of_nonneg_left hg0
    hal1.le)

private theorem offDiagonalShiftBound (p0a p0b p1a p1b : B) (p0 p1 : ℝ) (hp01 : p0 ≤ p1) :
    let p0aR : ℝ := p0a.lbOf;
    let p0bR : ℝ := p0b.ubOf;
    let p1aR : ℝ := p1a.lbOf;
    let p1bR : ℝ := p1b.ubOf;
    ∀ (_hp0_box : p0aR ≤ p0 ∧ p0 ≤ p0bR),
    ∀ (_hp1_box : p1aR ≤ p1 ∧ p1 ≤ p1bR),
    ∀ (_hp0a_mem : Bmem p0a p0aR),
    ∀ (_hp0b_mem : Bmem p0b p0bR),
    ∀ (_hp1a_mem : Bmem p1a p1aR),
    ∀ (_hp1b_mem : Bmem p1b p1bR),
    ∀ (_hp_sep : p0bR < p1aR),
    ∀ (_hp0a_nn : 0 ≤ p0aR),
    ∀ (_hp1b_le : p1bR ≤ 1),
    ∀ (shHiR : ℝ),
    ∀ (_hshHi_ge : ∀ (x : ℝ), Bmem (shEnclNonneg p0a p0b p1a p1b) x → x ≤ shHiR),
    sh_twoPt p0 p1 ^ 2 ≤ shHiR ^ 2 := by
  intro p0aR p0bR p1aR p1bR hp0_box hp1_box hp0a_mem hp0b_mem hp1a_mem hp1b_mem hp_sep hp0a_nn
    hp1b_le shHiR hshHi_ge
  have hsh_nn : 0 ≤ sh_twoPt p0 p1 := by
    have := fSh_real_strictMonoOn.monotoneOn
      ⟨by linarith [hp0_box.1], by linarith [hp1_box.2]⟩
      ⟨by linarith [hp0_box.1], by linarith [hp1_box.2]⟩ hp01
    unfold sh_twoPt; linarith
  have hsh_ub : sh_twoPt p0 p1 ≤ shHiR :=
    hshHi_ge _ (Bmem_shEnclNonneg hp0a_mem hp0b_mem hp1a_mem hp1b_mem
      ⟨hp0a_nn, by linarith [hp1_box.1, hp1_box.2],
       by linarith [hp0_box.1, hp0_box.2], hp1b_le⟩
      hp0_box hp1_box)
  exact pow_le_pow_left₀ hsh_nn hsh_ub 2

private theorem centeredMidpointEnclosure
    (b : BandSpec)
    (p0a : B)
    (p0b : B)
    (p1a : B)
    (p1b : B)
    (dlB : B)
    (dhB : B)
    (p0 : ℝ)
    (p1 : ℝ)
    (hal_mem :
      let alB : B := b.al.toB;
      Bmem alB b.alR)
    (hmu_mem :
      let muB : B := b.mu.toB;
      Bmem muB b.muR)
    (hp0_box :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      p0aR ≤ p0 ∧ p0 ≤ p0bR)
    (hp1_box :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      p1aR ≤ p1 ∧ p1 ≤ p1bR)
    (hdh_mem :
      let dhR : ℝ := dhB.ubOf;
      Bmem dhB dhR)
    (hp_sep :
      let p0bR : ℝ := p0b.ubOf;
      let p1aR : ℝ := p1a.lbOf;
      p0bR < p1aR)
    (hp0a_pos :
      let p0aR : ℝ := p0a.lbOf;
      0 < p0aR)
    (hp1b_lt :
      let p1bR : ℝ := p1b.ubOf;
      p1bR < 1)
    (hdh_pos :
      let dhR : ℝ := dhB.ubOf;
      0 < dhR)
    (hdh_le1 :
      let dhR : ℝ := dhB.ubOf;
      dhR ≤ 1)
    (ds2 : ℝ)
    (hds2_mem : Bmem (dOverS2Arb dlB) ds2)
    (hp0m_mem :
      let p0m : B := p0a.midPt p0b;
      let p0mR : ℝ := p0m.mid;
      Bmem p0m p0mR)
    (hp1m_mem :
      let p1m : B := p1a.midPt p1b;
      let p1mR : ℝ := p1m.mid;
      Bmem p1m p1mR)
    (hp0m_bds :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let p0m : B := p0a.midPt p0b;
      let p0mR : ℝ := p0m.mid;
      p0aR ≤ p0mR ∧ p0mR ≤ p0bR)
    (hp1m_bds :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let p1m : B := p1a.midPt p1b;
      let p1mR : ℝ := p1m.mid;
      p1aR ≤ p1mR ∧ p1mR ≤ p1bR)
    (hcLam_mem :
      let lamB : B := b.lam.toB;
      let dlR : ℝ := dlB.lbOf;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
      Bmem cLam cLamR) :
    let alB : B := b.al.toB;
    let muB : B := b.mu.toB;
    let lamB : B := b.lam.toB;
    let dlR : ℝ := dlB.lbOf;
    let dhR : ℝ := dhB.ubOf;
    let p0m : B := p0a.midPt p0b;
    let p1m : B := p1a.midPt p1b;
    let zm : B := p1m.sub p0m;
    let g0m : B := GArb p0m;
    let g1m : B := GArb p1m;
    let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
              g0m).sub
          g1m).div
      (B.two.mul dhB);
    let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
    let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m);
    let tm : B := spm.add (cLam.mul fm);
    let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL));
    let ds2LoB : B := dOverS2Arb dlB;
    let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq);
    let p0mR : ℝ := p0m.mid;
    let p1mR : ℝ := p1m.mid;
    let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
    let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
      (G_kern ((1 - dhR) * x0 + dhR * x1) +
              G_kern (dhR * x0 + (1 - dhR) * x1) -
            G_kern x0 -
          G_kern x1) /
        (2 * dhR);
    let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0;
    let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1;
    let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0;
    let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * shR x0 x1 ^ 2;
    Bmem pm (PR p0mR p1mR) := by
  let alB : B := b.al.toB
  let muB : B := b.mu.toB
  let lamB : B := b.lam.toB
  let p0aR : ℝ := p0a.lbOf
  let p0bR : ℝ := p0b.ubOf
  let p1aR : ℝ := p1a.lbOf
  let p1bR : ℝ := p1b.ubOf
  let dlR : ℝ := dlB.lbOf
  let dhR : ℝ := dhB.ubOf
  let p0m : B := p0a.midPt p0b
  let p1m : B := p1a.midPt p1b
  let zm : B := p1m.sub p0m
  let g0m : B := GArb p0m
  let g1m : B := GArb p1m
  let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
            g0m).sub
        g1m).div
    (B.two.mul dhB)
  let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB)
  let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m)
  let tm : B := spm.add (cLam.mul fm)
  let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL))
  let ds2LoB : B := dOverS2Arb dlB
  let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq)
  let p0mR : ℝ := p0m.mid
  let p1mR : ℝ := p1m.mid
  let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR
  let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
    (G_kern ((1 - dhR) * x0 + dhR * x1) +
            G_kern (dhR * x0 + (1 - dhR) * x1) -
          G_kern x0 -
        G_kern x1) /
      (2 * dhR)
  let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0
  let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1
  let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0
  let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * shR x0 x1 ^ 2
  change Bmem alB b.alR at hal_mem
  change Bmem muB b.muR at hmu_mem
  change p0aR ≤ p0 ∧ p0 ≤ p0bR at hp0_box
  change p1aR ≤ p1 ∧ p1 ≤ p1bR at hp1_box
  change Bmem dhB dhR at hdh_mem
  change p0bR < p1aR at hp_sep
  change 0 < p0aR at hp0a_pos
  change p1bR < 1 at hp1b_lt
  change 0 < dhR at hdh_pos
  change dhR ≤ 1 at hdh_le1
  change Bmem p0m p0mR at hp0m_mem
  change Bmem p1m p1mR at hp1m_mem
  change p0aR ≤ p0mR ∧ p0mR ≤ p0bR at hp0m_bds
  change p1aR ≤ p1mR ∧ p1mR ≤ p1bR at hp1m_bds
  change Bmem cLam cLamR at hcLam_mem
  change Bmem pm (PR p0mR p1mR)
  have hzm_mem : Bmem zm (p1mR - p0mR) := Bmem_sub hp1m_mem hp0m_mem
  have hg0m_mem : Bmem g0m (G_kern p0mR) :=
    Bmem_GArb hp0m_mem (by linarith [hp0m_bds.1]) (by linarith [hp0m_bds.2])
  have hg1m_mem : Bmem g1m (G_kern p1mR) :=
    Bmem_GArb hp1m_mem (by linarith [hp1m_bds.1]) (by linarith [hp1m_bds.2])
  have hst := step_in_Icc p0mR p1mR hdh_pos.le hdh_le1
    ⟨by linarith [hp0m_bds.1], by linarith [hp1m_bds.2]⟩
    ⟨by linarith [hp0m_bds.1], by linarith [hp1m_bds.2]⟩
  have hq0m_mem : Bmem (GArb (B.add p0m (B.mul dhB zm)))
      (G_kern ((1 - dhR) * p0mR + dhR * p1mR)) := by
    have eq : p0mR + dhR * (p1mR - p0mR) = (1 - dhR) * p0mR + dhR * p1mR := by ring
    exact eq ▸ Bmem_GArb (Bmem_add hp0m_mem (Bmem_mul hdh_mem hzm_mem)) hst.1.1 hst.1.2
  have hq1m_mem : Bmem (GArb (B.sub p1m (B.mul dhB zm)))
      (G_kern (dhR * p0mR + (1 - dhR) * p1mR)) := by
    have eq : p1mR - dhR * (p1mR - p0mR) = dhR * p0mR + (1 - dhR) * p1mR := by ring
    exact eq ▸ Bmem_GArb (Bmem_sub hp1m_mem (Bmem_mul hdh_mem hzm_mem)) hst.2.1 hst.2.2
  have hfm_mem : Bmem fm (FR p0mR p1mR) :=
    Bmem_div (Bmem_sub (Bmem_sub (Bmem_add hq0m_mem hq1m_mem) hg0m_mem) hg1m_mem)
      (Bmem_mul Bmem_two hdh_mem)
  have hspm_mem : Bmem spm (SpR p0mR p1mR) :=
    Bmem_add (Bmem_mul hal_mem hg1m_mem) (Bmem_mul (Bmem_sub Bmem_one hal_mem) hg0m_mem)
  have htm_mem : Bmem tm (TR p0mR p1mR) :=
    Bmem_add hspm_mem (Bmem_mul hcLam_mem hfm_mem)
  have hshm_mem : Bmem shm (shR p0mR p1mR) :=
    Bmem_sub (Bmem_sub hp1m_mem (Bmem_div hg1m_mem Bmem_fourL))
      (Bmem_sub hp0m_mem (Bmem_div hg0m_mem Bmem_fourL))
  exact Bmem_sub (Bmem_mul hds2_mem (Bmem_mul hfm_mem htm_mem))
    (Bmem_mul hmu_mem (Bmem_sq hshm_mem))

private theorem centeredBoxEnclosures
    (b : BandSpec)
    (p0a : B)
    (p0b : B)
    (p1a : B)
    (p1b : B)
    (dlB : B)
    (dhB : B)
    (p0 : ℝ)
    (p1 : ℝ)
    (hal_mem :
      let alB : B := b.al.toB;
      Bmem alB b.alR)
    (hp0_box :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      p0aR ≤ p0 ∧ p0 ≤ p0bR)
    (hp1_box :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      p1aR ≤ p1 ∧ p1 ≤ p1bR)
    (hp0a_mem :
      let p0aR : ℝ := p0a.lbOf;
      Bmem p0a p0aR)
    (hp0b_mem :
      let p0bR : ℝ := p0b.ubOf;
      Bmem p0b p0bR)
    (hp1a_mem :
      let p1aR : ℝ := p1a.lbOf;
      Bmem p1a p1aR)
    (hp1b_mem :
      let p1bR : ℝ := p1b.ubOf;
      Bmem p1b p1bR)
    (pdHiR : ℝ)
    (hpdHi_lt1 : pdHiR < 1)
    (p1dHiR : ℝ)
    (hp1dHi_lt1 : p1dHiR < 1)
    (hpdHi_mem :
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let pdHi : B := bPdHi.upperBall;
      Bmem pdHi pdHiR)
    (hp1dHi_mem :
      let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b);
      let p1dHi : B := bP1dHi.upperBall;
      Bmem p1dHi p1dHiR)
    (hp_sep :
      let p0bR : ℝ := p0b.ubOf;
      let p1aR : ℝ := p1a.lbOf;
      p0bR < p1aR)
    (hp0a_pos :
      let p0aR : ℝ := p0a.lbOf;
      0 < p0aR)
    (hp1b_lt :
      let p1bR : ℝ := p1b.ubOf;
      p1bR < 1)
    (hdh_pos :
      let dhR : ℝ := dhB.ubOf;
      0 < dhR)
    (hdh_le1 :
      let dhR : ℝ := dhB.ubOf;
      dhR ≤ 1)
    (pdLoR : ℝ)
    (hpdLo_nn : 0 ≤ pdLoR)
    (hpd_lo_val :
      let p0aR : ℝ := p0a.lbOf;
      let p1aR : ℝ := p1a.lbOf;
      let dhR : ℝ := dhB.ubOf;
      pdLoR ≤ (1 - dhR) * p0aR + dhR * p1aR)
    (hpdLo_mem :
      let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a);
      let pdLo : B := bPdLo.lowerBall;
      Bmem pdLo pdLoR)
    (p1dLoR : ℝ)
    (hp1dLo_nn : 0 ≤ p1dLoR)
    (hp1d_lo_val :
      let p0aR : ℝ := p0a.lbOf;
      let p1aR : ℝ := p1a.lbOf;
      let dhR : ℝ := dhB.ubOf;
      p1dLoR ≤ dhR * p0aR + (1 - dhR) * p1aR)
    (hp1dLo_mem :
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let p1dLo : B := bP1dLo.lowerBall;
      Bmem p1dLo p1dLoR)
    (hpd_hi_val :
      let p0bR : ℝ := p0b.ubOf;
      let p1bR : ℝ := p1b.ubOf;
      let dhR : ℝ := dhB.ubOf;
      (1 - dhR) * p0bR + dhR * p1bR ≤ pdHiR)
    (hp1d_hi_val :
      let p0bR : ℝ := p0b.ubOf;
      let p1bR : ℝ := p1b.ubOf;
      let dhR : ℝ := dhB.ubOf;
      dhR * p0bR + (1 - dhR) * p1bR ≤ p1dHiR)
    (dHiLo : ℝ)
    (fHiUb : ℝ)
    (hfHiUb_mem :
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      Bmem fHi.upperBall fHiUb)
    (hcLam_mem :
      let lamB : B := b.lam.toB;
      let dlR : ℝ := dlB.lbOf;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
      Bmem cLam cLamR)
    (hFR_eq_D :
      let dhR : ℝ := dhB.ubOf;
      let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
        (G_kern ((1 - dhR) * x0 + dhR * x1) +
                G_kern (dhR * x0 + (1 - dhR) * x1) -
              G_kern x0 -
            G_kern x1) /
          (2 * dhR);
      ∀ (x0 x1 : ℝ), FR x0 x1 = D_twoPt x0 x1 dhR / dhR)
    (hdOverD_mem :
      let dhR : ℝ := dhB.ubOf;
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let dOverDR : ℝ := dHiLo / dhR;
      Bmem dOverD dOverDR)
    (hdHiPt_lb :
      let p0bR : ℝ := p0b.ubOf;
      let p1aR : ℝ := p1a.lbOf;
      let dhR : ℝ := dhB.ubOf;
      dHiLo ≤ D_twoPt p0bR p1aR dhR)
    (hfHi_ub :
      let p0aR : ℝ := p0a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let dhR : ℝ := dhB.ubOf;
      D_twoPt p0aR p1bR dhR / dhR ≤ fHiUb) :
    let alB : B := b.al.toB;
    let lamB : B := b.lam.toB;
    let p0aR : ℝ := p0a.lbOf;
    let p0bR : ℝ := p0b.ubOf;
    let p1aR : ℝ := p1a.lbOf;
    let p1bR : ℝ := p1b.ubOf;
    let dlR : ℝ := dlB.lbOf;
    let dhR : ℝ := dhB.ubOf;
    let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
    let zPt : B := p1a.sub p0b;
    let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
              (GArb p0b)).sub
          (GArb p1a)).div
      B.two;
    let dOverD : B := dHiPt.lowerBall.div dhB;
    let zHiB : B := p1b.sub p0a;
    let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                  (GArb (p1b.sub (dhB.mul zHiB)))).sub
              (GArb p0a)).sub
          (GArb p1b)).div
      (B.two.mul dhB);
    let fIv : B := dOverD.hull fHi.upperBall;
    let g0Iv : B := GValEncl p0a p0b;
    let g1Iv : B := GValEncl p1a p1b;
    let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
    let shIv : B := shEnclNonneg p0a p0b p1a p1b;
    let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a);
    let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
    let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
    let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b);
    let pdLo : B := bPdLo.lowerBall;
    let pdHi : B := bPdHi.upperBall;
    let p1dLo : B := bP1dLo.lowerBall;
    let p1dHi : B := bP1dHi.upperBall;
    let gpPd : B := GDerivSafe pdLo pdHi;
    let gpP1d : B := GDerivSafe p1dLo p1dHi;
    let gp0 : B := GDerivSafe p0a p0b;
    let gp1 : B := GDerivSafe p1a p1b;
    let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
    let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
    let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
      (G_kern ((1 - dhR) * x0 + dhR * x1) +
              G_kern (dhR * x0 + (1 - dhR) * x1) -
            G_kern x0 -
          G_kern x1) /
        (2 * dhR);
    let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0;
    let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0;
    let dOverDR : ℝ := dHiLo / dhR;
    ∀ (x0 x1 : ℝ),
      p0aR ≤ x0 →
        x0 ≤ p0bR →
          p1aR ≤ x1 →
            x1 ≤ p1bR →
              dOverDR ≤ FR x0 x1 ∧
                Bmem fIv (FR x0 x1) ∧
                  Bmem ftFac (SpR x0 x1 + 2 * cLamR * FR x0 x1) ∧
                    Bmem shIv (shR x0 x1) ∧
                      Bmem gp0 (deriv G_kern x0) ∧
                        Bmem gp1 (deriv G_kern x1) ∧
                          Bmem gpPd
                              (deriv G_kern ((1 - dhR) * x0 + dhR * x1)) ∧
                            Bmem gpP1d
                              (deriv G_kern (dhR * x0 + (1 - dhR) * x1)) := by
  let alB : B := b.al.toB
  let lamB : B := b.lam.toB
  let p0aR : ℝ := p0a.lbOf
  let p0bR : ℝ := p0b.ubOf
  let p1aR : ℝ := p1a.lbOf
  let p1bR : ℝ := p1b.ubOf
  let dlR : ℝ := dlB.lbOf
  let dhR : ℝ := dhB.ubOf
  let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB)
  let zPt : B := p1a.sub p0b
  let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
            (GArb p0b)).sub
        (GArb p1a)).div
    B.two
  let dOverD : B := dHiPt.lowerBall.div dhB
  let zHiB : B := p1b.sub p0a
  let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                (GArb (p1b.sub (dhB.mul zHiB)))).sub
            (GArb p0a)).sub
        (GArb p1b)).div
    (B.two.mul dhB)
  let fIv : B := dOverD.hull fHi.upperBall
  let g0Iv : B := GValEncl p0a p0b
  let g1Iv : B := GValEncl p1a p1b
  let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv)
  let shIv : B := shEnclNonneg p0a p0b p1a p1b
  let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a)
  let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b)
  let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a)
  let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b)
  let pdLo : B := bPdLo.lowerBall
  let pdHi : B := bPdHi.upperBall
  let p1dLo : B := bP1dLo.lowerBall
  let p1dHi : B := bP1dHi.upperBall
  let gpPd : B := GDerivSafe pdLo pdHi
  let gpP1d : B := GDerivSafe p1dLo p1dHi
  let gp0 : B := GDerivSafe p0a p0b
  let gp1 : B := GDerivSafe p1a p1b
  let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv)
  let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR
  let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
    (G_kern ((1 - dhR) * x0 + dhR * x1) +
            G_kern (dhR * x0 + (1 - dhR) * x1) -
          G_kern x0 -
        G_kern x1) /
      (2 * dhR)
  let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0
  let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0
  let dOverDR : ℝ := dHiLo / dhR
  change Bmem alB b.alR at hal_mem
  change p0aR ≤ p0 ∧ p0 ≤ p0bR at hp0_box
  change p1aR ≤ p1 ∧ p1 ≤ p1bR at hp1_box
  change Bmem p0a p0aR at hp0a_mem
  change Bmem p0b p0bR at hp0b_mem
  change Bmem p1a p1aR at hp1a_mem
  change Bmem p1b p1bR at hp1b_mem
  change Bmem pdHi pdHiR at hpdHi_mem
  change Bmem p1dHi p1dHiR at hp1dHi_mem
  change p0bR < p1aR at hp_sep
  change 0 < p0aR at hp0a_pos
  change p1bR < 1 at hp1b_lt
  change 0 < dhR at hdh_pos
  change dhR ≤ 1 at hdh_le1
  change pdLoR ≤ (1 - dhR) * p0aR + dhR * p1aR at hpd_lo_val
  change Bmem pdLo pdLoR at hpdLo_mem
  change p1dLoR ≤ dhR * p0aR + (1 - dhR) * p1aR at hp1d_lo_val
  change Bmem p1dLo p1dLoR at hp1dLo_mem
  change (1 - dhR) * p0bR + dhR * p1bR ≤ pdHiR at hpd_hi_val
  change dhR * p0bR + (1 - dhR) * p1bR ≤ p1dHiR at hp1d_hi_val
  change Bmem fHi.upperBall fHiUb at hfHiUb_mem
  change Bmem cLam cLamR at hcLam_mem
  change ∀ (x0 x1 : ℝ), FR x0 x1 = D_twoPt x0 x1 dhR / dhR at hFR_eq_D
  change Bmem dOverD dOverDR at hdOverD_mem
  change dHiLo ≤ D_twoPt p0bR p1aR dhR at hdHiPt_lb
  change D_twoPt p0aR p1bR dhR / dhR ≤ fHiUb at hfHi_ub
  change ∀ (x0 x1 : ℝ),
    p0aR ≤ x0 →
      x0 ≤ p0bR →
        p1aR ≤ x1 →
          x1 ≤ p1bR →
            dOverDR ≤ FR x0 x1 ∧
              Bmem fIv (FR x0 x1) ∧
                Bmem ftFac (SpR x0 x1 + 2 * cLamR * FR x0 x1) ∧
                  Bmem shIv (shR x0 x1) ∧
                    Bmem gp0 (deriv G_kern x0) ∧
                      Bmem gp1 (deriv G_kern x1) ∧
                        Bmem gpPd
                            (deriv G_kern ((1 - dhR) * x0 + dhR * x1)) ∧
                          Bmem gpP1d
                            (deriv G_kern (dhR * x0 + (1 - dhR) * x1))
  intro x0 x1 hx0a hx0b hx1a hx1b
  have hF_lo : dOverDR ≤ FR x0 x1 := by
    rw [hFR_eq_D]
    have hmono : D_twoPt p0bR p1aR dhR ≤ D_twoPt x0 x1 dhR :=
      (D_twoPt_anti_left (by linarith) hx0b hp_sep.le (by linarith) hdh_pos.le hdh_le1).trans
      (D_twoPt_mono_right (by linarith) (hx0b.trans hp_sep.le) hx1a (by linarith) hdh_pos.le
        hdh_le1)
    exact (div_le_div_of_nonneg_right hdHiPt_lb hdh_pos.le).trans
      (div_le_div_of_nonneg_right hmono hdh_pos.le)
  have hF_hi : FR x0 x1 ≤ fHiUb := by
    rw [hFR_eq_D]
    have hmono : D_twoPt x0 x1 dhR ≤ D_twoPt p0aR p1bR dhR :=
      (D_twoPt_anti_left hp0a_pos.le hx0a (hx0b.trans (hp_sep.le.trans hx1a)) (by linarith)
        hdh_pos.le hdh_le1).trans
      (D_twoPt_mono_right hp0a_pos.le (by linarith : p0aR ≤ x1) hx1b hp1b_lt.le hdh_pos.le
        hdh_le1)
    exact (div_le_div_of_nonneg_right hmono hdh_pos.le).trans hfHi_ub
  have hfIv_v : Bmem fIv (FR x0 x1) :=
    Bmem_hull hdOverD_mem hfHiUb_mem
      ⟨(min_le_left _ _).trans hF_lo, hF_hi.trans (le_max_right _ _)⟩
  have hspIv_v : Bmem spIv (SpR x0 x1) :=
    Bmem_add (Bmem_mul hal_mem (Bmem_GValEncl hp1a_mem hp1b_mem (by linarith) hp1b_lt.le ⟨hx1a,
      hx1b⟩))
      (Bmem_mul (Bmem_sub Bmem_one hal_mem)
        (Bmem_GValEncl hp0a_mem hp0b_mem hp0a_pos.le (by linarith) ⟨hx0a, hx0b⟩))
  have hftFac_v : Bmem ftFac (SpR x0 x1 + 2 * cLamR * FR x0 x1) :=
    Bmem_add hspIv_v (Bmem_mul (Bmem_mul Bmem_two hcLam_mem) hfIv_v)
  have hshIv_v : Bmem shIv (shR x0 x1) :=
    Bmem_shEnclNonneg hp0a_mem hp0b_mem hp1a_mem hp1b_mem
      ⟨hp0a_pos.le, by linarith, by linarith, hp1b_lt.le⟩ ⟨hx0a, hx0b⟩ ⟨hx1a, hx1b⟩
  have hgp0_v : Bmem gp0 (deriv G_kern x0) := by
    rw [← G_deriv1_eq_deriv (by linarith)]
    exact Bmem_GDerivSafe hp0a_mem hp0b_mem hp0a_pos.le (by linarith) ⟨hx0a, hx0b⟩
  have hgp1_v : Bmem gp1 (deriv G_kern x1) := by
    rw [← G_deriv1_eq_deriv (by linarith)]
    exact Bmem_GDerivSafe hp1a_mem hp1b_mem (by linarith) hp1b_lt ⟨hx1a, hx1b⟩
  have hq0_pos : 0 < (1 - dhR) * x0 + dhR * x1 :=
    (conv_in_Ioo x0 x1 hdh_pos.le hdh_le1 ⟨by linarith, by linarith⟩ ⟨by linarith, by
      linarith⟩).1
  have hq1_pos : 0 < dhR * x0 + (1 - dhR) * x1 :=
    (conv_in_Ioo' x0 x1 hdh_pos.le hdh_le1 ⟨by linarith, by linarith⟩ ⟨by linarith, by
      linarith⟩).1
  have hgpPd_v : Bmem gpPd (deriv G_kern ((1 - dhR) * x0 + dhR * x1)) := by
    rw [← G_deriv1_eq_deriv hq0_pos]
    exact Bmem_GDerivSafe hpdLo_mem hpdHi_mem hpdLo_nn hpdHi_lt1
      ⟨hpd_lo_val.trans (conv_mono hdh_pos.le hdh_le1 hx0a hx1a),
       (conv_mono hdh_pos.le hdh_le1 hx0b hx1b).trans hpd_hi_val⟩
  have hgpP1d_v : Bmem gpP1d (deriv G_kern (dhR * x0 + (1 - dhR) * x1)) := by
    rw [← G_deriv1_eq_deriv hq1_pos]
    exact Bmem_GDerivSafe hp1dLo_mem hp1dHi_mem hp1dLo_nn hp1dHi_lt1
      ⟨hp1d_lo_val.trans (conv_mono' hdh_pos.le hdh_le1 hx0a hx1a),
       (conv_mono' hdh_pos.le hdh_le1 hx0b hx1b).trans hp1d_hi_val⟩
  exact ⟨hF_lo, hfIv_v, hftFac_v, hshIv_v, hgp0_v, hgp1_v, hgpPd_v, hgpP1d_v⟩

private theorem centeredFirstDerivativeBound
    (b : BandSpec)
    (p0a : B)
    (p0b : B)
    (p1a : B)
    (p1b : B)
    (dlB : B)
    (dhB : B)
    (p0 : ℝ)
    (p1 : ℝ)
    (hal_mem :
      let alB : B := b.al.toB;
      Bmem alB b.alR)
    (hmu_mem :
      let muB : B := b.mu.toB;
      Bmem muB b.muR)
    (hp0_box :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      p0aR ≤ p0 ∧ p0 ≤ p0bR)
    (hp1_box :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      p1aR ≤ p1 ∧ p1 ≤ p1bR)
    (hp0a_mem :
      let p0aR : ℝ := p0a.lbOf;
      Bmem p0a p0aR)
    (hp0b_mem :
      let p0bR : ℝ := p0b.ubOf;
      Bmem p0b p0bR)
    (hp1a_mem :
      let p1aR : ℝ := p1a.lbOf;
      Bmem p1a p1aR)
    (hp1b_mem :
      let p1bR : ℝ := p1b.ubOf;
      Bmem p1b p1bR)
    (hdh_mem :
      let dhR : ℝ := dhB.ubOf;
      Bmem dhB dhR)
    (gpp0 : B)
    (dF0 : B)
    (pdHiR : ℝ)
    (hpdHi_mem :
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let pdHi : B := bPdHi.upperBall;
      Bmem pdHi pdHiR)
    (hgpp0_mem :
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let pdHi : B := bPdHi.upperBall;
      ∀ (ξ : ℝ),
        Bmem (p0a.hull pdHi) ξ →
          0 < ξ → ξ < 1 → Bmem gpp0 (deriv (deriv G_kern) ξ))
    (hdF0_mem_of :
      let zPt : B := p1a.sub p0b;
      let zHiB : B := p1b.sub p0a;
      let zIv : B := zPt.hull zHiB;
      let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a);
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b);
      let pdLo : B := bPdLo.lowerBall;
      let pdHi : B := bPdHi.upperBall;
      let p1dLo : B := bP1dLo.lowerBall;
      let p1dHi : B := bP1dHi.upperBall;
      let gpPd : B := GDerivSafe pdLo pdHi;
      let gpP1d : B := GDerivSafe p1dLo p1dHi;
      let gp0 : B := GDerivSafe p0a p0b;
      let dF0Direct : B := ((((B.one.sub dhB).mul gpPd).add (dhB.mul gpP1d)).sub gp0).div
        (B.two.mul dhB);
      let dF0Mvt : B := (((zIv.mul gpp0).add gpP1d).sub gpPd).div B.two;
      ∀ (x : ℝ), Bmem dF0Mvt x → Bmem dF0Direct x → Bmem dF0 x)
    (hp_sep :
      let p0bR : ℝ := p0b.ubOf;
      let p1aR : ℝ := p1a.lbOf;
      p0bR < p1aR)
    (hp0a_pos :
      let p0aR : ℝ := p0a.lbOf;
      0 < p0aR)
    (hp1b_lt :
      let p1bR : ℝ := p1b.ubOf;
      p1bR < 1)
    (hdh_pos :
      let dhR : ℝ := dhB.ubOf;
      0 < dhR)
    (hdh_le1 :
      let dhR : ℝ := dhB.ubOf;
      dhR ≤ 1)
    (ds2 : ℝ)
    (hds2_mem : Bmem (dOverS2Arb dlB) ds2)
    (hp1m_bds :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let p1m : B := p1a.midPt p1b;
      let p1mR : ℝ := p1m.mid;
      p1aR ≤ p1mR ∧ p1mR ≤ p1bR)
    (hpd_hi_val :
      let p0bR : ℝ := p0b.ubOf;
      let p1bR : ℝ := p1b.ubOf;
      let dhR : ℝ := dhB.ubOf;
      (1 - dhR) * p0bR + dhR * p1bR ≤ pdHiR)
    (dHiLo : ℝ)
    (dP0M : ℝ)
    (hdP0M_spec :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let ds2LoB : B := dOverS2Arb dlB;
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let gp0 : B := GDerivSafe p0a p0b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let dP0 : B := (ds2LoB.mul ((dF0.mul ftFac).add (fIv.mul ((B.one.sub alB).mul gp0)))).add
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp0.div fourL))));
      ∀ (x : ℝ), Bmem dP0 x → 0 ≤ dP0M ∧ |x| ≤ dP0M)
    (hBoxEncl :
      let alB : B := b.al.toB;
      let lamB : B := b.lam.toB;
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let dlR : ℝ := dlB.lbOf;
      let dhR : ℝ := dhB.ubOf;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a);
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b);
      let pdLo : B := bPdLo.lowerBall;
      let pdHi : B := bPdHi.upperBall;
      let p1dLo : B := bP1dLo.lowerBall;
      let p1dHi : B := bP1dHi.upperBall;
      let gpPd : B := GDerivSafe pdLo pdHi;
      let gpP1d : B := GDerivSafe p1dLo p1dHi;
      let gp0 : B := GDerivSafe p0a p0b;
      let gp1 : B := GDerivSafe p1a p1b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
      let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
        (G_kern ((1 - dhR) * x0 + dhR * x1) +
                G_kern (dhR * x0 + (1 - dhR) * x1) -
              G_kern x0 -
            G_kern x1) /
          (2 * dhR);
      let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0;
      let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0;
      let dOverDR : ℝ := dHiLo / dhR;
      ∀ (x0 x1 : ℝ),
        p0aR ≤ x0 →
          x0 ≤ p0bR →
            p1aR ≤ x1 →
              x1 ≤ p1bR →
                dOverDR ≤ FR x0 x1 ∧
                  Bmem fIv (FR x0 x1) ∧
                    Bmem ftFac (SpR x0 x1 + 2 * cLamR * FR x0 x1) ∧
                      Bmem shIv (shR x0 x1) ∧
                        Bmem gp0 (deriv G_kern x0) ∧
                          Bmem gp1 (deriv G_kern x1) ∧
                            Bmem gpPd
                                (deriv G_kern ((1 - dhR) * x0 + dhR * x1)) ∧
                              Bmem gpP1d
                                (deriv G_kern (dhR * x0 + (1 - dhR) * x1))) :
    let p0aR : ℝ := p0a.lbOf;
    let p0bR : ℝ := p0b.ubOf;
    let dlR : ℝ := dlB.lbOf;
    let dhR : ℝ := dhB.ubOf;
    let p1m : B := p1a.midPt p1b;
    let p1mR : ℝ := p1m.mid;
    let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
    let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
      (G_kern ((1 - dhR) * x0 + dhR * x1) +
              G_kern (dhR * x0 + (1 - dhR) * x1) -
            G_kern x0 -
          G_kern x1) /
        (2 * dhR);
    let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0;
    let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1;
    let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0;
    let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * shR x0 x1 ^ 2;
    ∀ (x0 : ℝ),
      p0aR ≤ x0 →
        x0 ≤ p0bR →
          ∃ dPx0, HasDerivAt (fun t => PR t p1mR) dPx0 x0 ∧ |dPx0| ≤ dP0M := by
  let alB : B := b.al.toB
  let muB : B := b.mu.toB
  let lamB : B := b.lam.toB
  let p0aR : ℝ := p0a.lbOf
  let p0bR : ℝ := p0b.ubOf
  let p1aR : ℝ := p1a.lbOf
  let p1bR : ℝ := p1b.ubOf
  let dlR : ℝ := dlB.lbOf
  let dhR : ℝ := dhB.ubOf
  let p1m : B := p1a.midPt p1b
  let h1 : B := (p1b.sub p1m).max (p1m.sub p1a)
  let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB)
  let ds2LoB : B := dOverS2Arb dlB
  let zPt : B := p1a.sub p0b
  let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
            (GArb p0b)).sub
        (GArb p1a)).div
    B.two
  let dOverD : B := dHiPt.lowerBall.div dhB
  let zHiB : B := p1b.sub p0a
  let zIv : B := zPt.hull zHiB
  let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                (GArb (p1b.sub (dhB.mul zHiB)))).sub
            (GArb p0a)).sub
        (GArb p1b)).div
    (B.two.mul dhB)
  let fIv : B := dOverD.hull fHi.upperBall
  let g0Iv : B := GValEncl p0a p0b
  let g1Iv : B := GValEncl p1a p1b
  let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv)
  let shIv : B := shEnclNonneg p0a p0b p1a p1b
  let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a)
  let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b)
  let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a)
  let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b)
  let pdLo : B := bPdLo.lowerBall
  let pdHi : B := bPdHi.upperBall
  let p1dLo : B := bP1dLo.lowerBall
  let p1dHi : B := bP1dHi.upperBall
  let gpPd : B := GDerivSafe pdLo pdHi
  let gpP1d : B := GDerivSafe p1dLo p1dHi
  let gp0 : B := GDerivSafe p0a p0b
  let gp1 : B := GDerivSafe p1a p1b
  let dF0Direct : B := ((((B.one.sub dhB).mul gpPd).add (dhB.mul gpP1d)).sub gp0).div
    (B.two.mul dhB)
  let dF0Mvt : B := (((zIv.mul gpp0).add gpP1d).sub gpPd).div B.two
  let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv)
  let dP0 : B := (ds2LoB.mul ((dF0.mul ftFac).add (fIv.mul ((B.one.sub alB).mul gp0)))).add
    ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp0.div fourL))))
  let p1mR : ℝ := p1m.mid
  let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR
  let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
    (G_kern ((1 - dhR) * x0 + dhR * x1) +
            G_kern (dhR * x0 + (1 - dhR) * x1) -
          G_kern x0 -
        G_kern x1) /
      (2 * dhR)
  let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0
  let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1
  let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0
  let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * shR x0 x1 ^ 2
  let dOverDR : ℝ := dHiLo / dhR
  change 0 < dhR at hdh_pos
  change Bmem alB b.alR at hal_mem
  change Bmem muB b.muR at hmu_mem
  change p0aR ≤ p0 ∧ p0 ≤ p0bR at hp0_box
  change p1aR ≤ p1 ∧ p1 ≤ p1bR at hp1_box
  change Bmem p0a p0aR at hp0a_mem
  change Bmem p0b p0bR at hp0b_mem
  change Bmem p1a p1aR at hp1a_mem
  change Bmem p1b p1bR at hp1b_mem
  change Bmem dhB dhR at hdh_mem
  change Bmem pdHi pdHiR at hpdHi_mem
  change ∀ (ξ : ℝ),
    Bmem (p0a.hull pdHi) ξ →
      0 < ξ → ξ < 1 → Bmem gpp0 (deriv (deriv G_kern) ξ) at hgpp0_mem
  change ∀ (x : ℝ), Bmem dF0Mvt x → Bmem dF0Direct x → Bmem dF0 x at hdF0_mem_of
  change p0bR < p1aR at hp_sep
  change 0 < p0aR at hp0a_pos
  change p1bR < 1 at hp1b_lt
  change dhR ≤ 1 at hdh_le1
  change p1aR ≤ p1mR ∧ p1mR ≤ p1bR at hp1m_bds
  change (1 - dhR) * p0bR + dhR * p1bR ≤ pdHiR at hpd_hi_val
  change ∀ (x : ℝ), Bmem dP0 x → 0 ≤ dP0M ∧ |x| ≤ dP0M at hdP0M_spec
  change ∀ (x0 x1 : ℝ),
    p0aR ≤ x0 →
      x0 ≤ p0bR →
        p1aR ≤ x1 →
          x1 ≤ p1bR →
            dOverDR ≤ FR x0 x1 ∧
              Bmem fIv (FR x0 x1) ∧
                Bmem ftFac (SpR x0 x1 + 2 * cLamR * FR x0 x1) ∧
                  Bmem shIv (shR x0 x1) ∧
                    Bmem gp0 (deriv G_kern x0) ∧
                      Bmem gp1 (deriv G_kern x1) ∧
                        Bmem gpPd
                            (deriv G_kern ((1 - dhR) * x0 + dhR * x1)) ∧
                          Bmem gpP1d
                            (deriv G_kern (dhR * x0 + (1 - dhR) * x1)) at hBoxEncl
  change ∀ (x0 : ℝ),
    p0aR ≤ x0 →
      x0 ≤ p0bR →
        ∃ dPx0, HasDerivAt (fun t => PR t p1mR) dPx0 x0 ∧ |dPx0| ≤ dP0M
  intro x0 hx0a hx0b
  obtain ⟨_, hfIv_v, hft_v, hsh_v, hgp0_v, _, hgpPd_v, hgpP1d_v⟩ :=
    hBoxEncl x0 p1mR hx0a hx0b hp1m_bds.1 hp1m_bds.2
  set q0 := (1 - dhR) * x0 + dhR * p1mR
  set q1 := dhR * x0 + (1 - dhR) * p1mR
  have hq0_Ioo : 0 < q0 ∧ q0 < 1 :=
    conv_in_Ioo x0 p1mR hdh_pos.le hdh_le1
      ⟨by linarith, by linarith⟩ ⟨by linarith [hp1m_bds.1], by linarith [hp1m_bds.2]⟩
  have hq1_Ioo : 0 < q1 ∧ q1 < 1 :=
    conv_in_Ioo' x0 p1mR hdh_pos.le hdh_le1
      ⟨by linarith, by linarith⟩ ⟨by linarith [hp1m_bds.1], by linarith [hp1m_bds.2]⟩
  have hq0_le_pdHi : q0 ≤ pdHiR :=
    (conv_mono hdh_pos.le hdh_le1 hx0b hp1m_bds.2).trans hpd_hi_val
  have hdhx_pos : 0 < dhR * (p1mR - x0) := mul_pos hdh_pos (by linarith [hp1m_bds.1])
  set dFx0 := ((1 - dhR) * deriv G_kern q0 + dhR * deriv G_kern q1 - deriv G_kern x0) / (2 *
    dhR)
  have hdF_deriv : HasDerivAt (fun t => FR t p1mR) dFx0 x0 := by
    have hg1 : HasDerivAt (fun t => (1 - dhR) * t + dhR * p1mR) ((1 - dhR) * 1) x0 :=
      ((hasDerivAt_id x0).const_mul (1 - dhR)).add_const (dhR * p1mR)
    have h1 : HasDerivAt (fun t => G_kern ((1 - dhR) * t + dhR * p1mR))
        (deriv G_kern q0 * ((1 - dhR) * 1)) x0 :=
      (hasDerivAt_G_kern hq0_Ioo.1 hq0_Ioo.2).comp_of_eq x0 hg1 rfl
    have hg2 : HasDerivAt (fun t => dhR * t + (1 - dhR) * p1mR) (dhR * 1) x0 :=
      ((hasDerivAt_id x0).const_mul dhR).add_const ((1 - dhR) * p1mR)
    have h2 : HasDerivAt (fun t => G_kern (dhR * t + (1 - dhR) * p1mR))
        (deriv G_kern q1 * (dhR * 1)) x0 :=
      (hasDerivAt_G_kern hq1_Ioo.1 hq1_Ioo.2).comp_of_eq x0 hg2 rfl
    have h3 : HasDerivAt G_kern (deriv G_kern x0) x0 :=
      hasDerivAt_G_kern (by linarith) (by linarith)
    have h4 : HasDerivAt (fun _ : ℝ => G_kern p1mR) 0 x0 := hasDerivAt_const x0 _
    exact ((((h1.add h2).sub h3).sub h4).div_const (2 * dhR)).congr_deriv
      (by unfold dFx0; ring)
  have hdF_dir_mem : Bmem dF0Direct dFx0 :=
    Bmem_div (Bmem_sub (Bmem_add (Bmem_mul (Bmem_sub Bmem_one hdh_mem) hgpPd_v)
      (Bmem_mul hdh_mem hgpP1d_v)) hgp0_v) (Bmem_mul Bmem_two hdh_mem)
  have hdF_mvt_mem : Bmem dF0Mvt dFx0 := by
    have hlen : q0 - x0 = dhR * (p1mR - x0) := by unfold q0; ring
    have hq0_gt : x0 < q0 := by linarith
    have hGp_cont : ContinuousOn (deriv G_kern) (Set.Icc x0 q0) := fun y hy =>
      (hasDerivAt_G_d1 (by linarith [hy.1]) (by linarith [hy.2,
        hq0_Ioo.2])).continuousAt.continuousWithinAt
    obtain ⟨ξ0, hξ0, hslope⟩ := exists_hasDerivAt_eq_slope (deriv G_kern) (deriv (deriv G_kern))
      hq0_gt hGp_cont (fun y hy => hasDerivAt_G_d1 (by linarith [hy.1]) (by linarith [hy.2,
        hq0_Ioo.2]))
    rw [hlen] at hslope
    have hdiff : deriv G_kern q0 - deriv G_kern x0 =
        deriv (deriv G_kern) ξ0 * (dhR * (p1mR - x0)) := by
      rw [hslope, div_mul_cancel₀ _ hdhx_pos.ne']
    have heq : dFx0 = ((p1mR - x0) * deriv (deriv G_kern) ξ0 + deriv G_kern q1 - deriv G_kern
      q0) / 2 := by
      unfold dFx0
      have hnum : (1 - dhR) * deriv G_kern q0 + dhR * deriv G_kern q1 - deriv G_kern x0 =
          (deriv G_kern q0 - deriv G_kern x0) + dhR * (deriv G_kern q1 - deriv G_kern q0) := by
            ring
      rw [hnum, hdiff]; field_simp [hdh_pos.ne']; ring
    rw [heq]
    have hzIv_v : Bmem zIv (p1mR - x0) :=
      Bmem_hull (Bmem_sub hp1a_mem hp0b_mem) (Bmem_sub hp1b_mem hp0a_mem)
        ⟨(min_le_left _ _).trans (by linarith [hp1m_bds.1]),
         (by linarith [hp1m_bds.2] : p1mR - x0 ≤ p1bR - p0aR).trans (le_max_right _ _)⟩
    have hξ0_hull : Bmem (B.hull p0a pdHi) ξ0 :=
      Bmem_hull hp0a_mem hpdHi_mem
        ⟨(min_le_left _ _).trans (by linarith [hξ0.1]),
         (by linarith [hξ0.2, hq0_le_pdHi] : ξ0 ≤ pdHiR).trans (le_max_right _ _)⟩
    exact Bmem_div (Bmem_sub (Bmem_add (Bmem_mul hzIv_v
      (hgpp0_mem ξ0 hξ0_hull (by linarith [hξ0.1]) (by linarith [hξ0.2, hq0_Ioo.2])))
      hgpP1d_v) hgpPd_v) Bmem_two
  have hdF0_v : Bmem dF0 dFx0 := hdF0_mem_of dFx0 hdF_mvt_mem hdF_dir_mem
  set dPx0 := ds2 * (dFx0 * (SpR x0 p1mR + 2 * cLamR * FR x0 p1mR) +
    FR x0 p1mR * ((1 - b.alR) * deriv G_kern x0)) +
    2 * b.muR * (shR x0 p1mR * (1 - deriv G_kern x0 / (4 * cL_real)))
  refine ⟨dPx0, ?_, ?_⟩
  · have hdSp : HasDerivAt (fun t => SpR t p1mR) (0 + (1 - b.alR) * deriv G_kern x0) x0 :=
      (hasDerivAt_const x0 _).add ((hasDerivAt_G_kern (by linarith) (by linarith)).const_mul (1
        - b.alR))
    have hdT : HasDerivAt (fun t => TR t p1mR)
        ((0 + (1 - b.alR) * deriv G_kern x0) + cLamR * dFx0) x0 :=
      hdSp.add (hdF_deriv.const_mul cLamR)
    have hdsh : HasDerivAt (fun t => shR t p1mR)
        (-(1 - deriv G_kern x0 / (4 * cL_real))) x0 :=
      ((hasDerivAt_const x0 (fSh_real p1mR)).sub
        ((hasDerivAt_id x0).sub
          ((hasDerivAt_G_kern (by linarith) (by linarith)).div_const (4 *
            cL_real)))).congr_deriv (by ring)
    have hprod := (hdF_deriv.mul hdT).const_mul ds2
    have hsq : HasDerivAt (fun t => (shR t p1mR) ^ 2)
        (2 * (shR x0 p1mR) ^ (2 - 1) * (-(1 - deriv G_kern x0 / (4 * cL_real)))) x0 :=
      hdsh.pow 2
    exact (hprod.sub (hsq.const_mul b.muR)).congr_deriv
      (by simp only [Nat.reduceSub, pow_one]; unfold dPx0 TR; ring)
  · have hdP0_v : Bmem dP0 dPx0 :=
      Bmem_add (Bmem_mul hds2_mem (Bmem_add (Bmem_mul hdF0_v hft_v)
        (Bmem_mul hfIv_v (Bmem_mul (Bmem_sub Bmem_one hal_mem) hgp0_v))))
        (Bmem_mul (Bmem_mul Bmem_two hmu_mem)
          (Bmem_mul hsh_v (Bmem_sub Bmem_one (Bmem_div hgp0_v Bmem_fourL))))
    exact (hdP0M_spec _ hdP0_v).2

private theorem centeredSecondDerivativeBound
    (b : BandSpec)
    (p0a : B)
    (p0b : B)
    (p1a : B)
    (p1b : B)
    (dlB : B)
    (dhB : B)
    (p0 : ℝ)
    (p1 : ℝ)
    (hal_mem :
      let alB : B := b.al.toB;
      Bmem alB b.alR)
    (hmu_mem :
      let muB : B := b.mu.toB;
      Bmem muB b.muR)
    (hp0_box :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      p0aR ≤ p0 ∧ p0 ≤ p0bR)
    (hp1_box :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      p1aR ≤ p1 ∧ p1 ≤ p1bR)
    (hp0a_mem :
      let p0aR : ℝ := p0a.lbOf;
      Bmem p0a p0aR)
    (hp0b_mem :
      let p0bR : ℝ := p0b.ubOf;
      Bmem p0b p0bR)
    (hp1a_mem :
      let p1aR : ℝ := p1a.lbOf;
      Bmem p1a p1aR)
    (hp1b_mem :
      let p1bR : ℝ := p1b.ubOf;
      Bmem p1b p1bR)
    (hdh_mem :
      let dhR : ℝ := dhB.ubOf;
      Bmem dhB dhR)
    (gpp1 : B)
    (dF1 : B)
    (hgpp1_mem :
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let p1dLo : B := bP1dLo.lowerBall;
      ∀ (ξ : ℝ),
        Bmem (p1dLo.hull p1b) ξ →
          0 < ξ → ξ < 1 → Bmem gpp1 (deriv (deriv G_kern) ξ))
    (hdF1_mem_of :
      let zPt : B := p1a.sub p0b;
      let zHiB : B := p1b.sub p0a;
      let zIv : B := zPt.hull zHiB;
      let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a);
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b);
      let pdLo : B := bPdLo.lowerBall;
      let pdHi : B := bPdHi.upperBall;
      let p1dLo : B := bP1dLo.lowerBall;
      let p1dHi : B := bP1dHi.upperBall;
      let gpPd : B := GDerivSafe pdLo pdHi;
      let gpP1d : B := GDerivSafe p1dLo p1dHi;
      let gp1 : B := GDerivSafe p1a p1b;
      let dF1Direct : B := (((dhB.mul gpPd).add ((B.one.sub dhB).mul gpP1d)).sub gp1).div
        (B.two.mul dhB);
      let dF1Mvt : B := (((zIv.neg.mul gpp1).add gpPd).sub gpP1d).div B.two;
      ∀ (x : ℝ), Bmem dF1Mvt x → Bmem dF1Direct x → Bmem dF1 x)
    (hp_sep :
      let p0bR : ℝ := p0b.ubOf;
      let p1aR : ℝ := p1a.lbOf;
      p0bR < p1aR)
    (hp0a_pos :
      let p0aR : ℝ := p0a.lbOf;
      0 < p0aR)
    (hp1b_lt :
      let p1bR : ℝ := p1b.ubOf;
      p1bR < 1)
    (hdh_pos :
      let dhR : ℝ := dhB.ubOf;
      0 < dhR)
    (hdh_le1 :
      let dhR : ℝ := dhB.ubOf;
      dhR ≤ 1)
    (ds2 : ℝ)
    (hds2_mem : Bmem (dOverS2Arb dlB) ds2)
    (p1dLoR : ℝ)
    (hp1d_lo_val :
      let p0aR : ℝ := p0a.lbOf;
      let p1aR : ℝ := p1a.lbOf;
      let dhR : ℝ := dhB.ubOf;
      p1dLoR ≤ dhR * p0aR + (1 - dhR) * p1aR)
    (hp1dLo_mem :
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let p1dLo : B := bP1dLo.lowerBall;
      Bmem p1dLo p1dLoR)
    (dHiLo : ℝ)
    (dP1M : ℝ)
    (hdP1M_spec :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let ds2LoB : B := dOverS2Arb dlB;
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let gp1 : B := GDerivSafe p1a p1b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let dP1 : B := (ds2LoB.mul ((dF1.mul ftFac).add (fIv.mul (alB.mul gp1)))).sub
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp1.div fourL))));
      ∀ (x : ℝ), Bmem dP1 x → 0 ≤ dP1M ∧ |x| ≤ dP1M)
    (hBoxEncl :
      let alB : B := b.al.toB;
      let lamB : B := b.lam.toB;
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let dlR : ℝ := dlB.lbOf;
      let dhR : ℝ := dhB.ubOf;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a);
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b);
      let pdLo : B := bPdLo.lowerBall;
      let pdHi : B := bPdHi.upperBall;
      let p1dLo : B := bP1dLo.lowerBall;
      let p1dHi : B := bP1dHi.upperBall;
      let gpPd : B := GDerivSafe pdLo pdHi;
      let gpP1d : B := GDerivSafe p1dLo p1dHi;
      let gp0 : B := GDerivSafe p0a p0b;
      let gp1 : B := GDerivSafe p1a p1b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
      let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
        (G_kern ((1 - dhR) * x0 + dhR * x1) +
                G_kern (dhR * x0 + (1 - dhR) * x1) -
              G_kern x0 -
            G_kern x1) /
          (2 * dhR);
      let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0;
      let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0;
      let dOverDR : ℝ := dHiLo / dhR;
      ∀ (x0 x1 : ℝ),
        p0aR ≤ x0 →
          x0 ≤ p0bR →
            p1aR ≤ x1 →
              x1 ≤ p1bR →
                dOverDR ≤ FR x0 x1 ∧
                  Bmem fIv (FR x0 x1) ∧
                    Bmem ftFac (SpR x0 x1 + 2 * cLamR * FR x0 x1) ∧
                      Bmem shIv (shR x0 x1) ∧
                        Bmem gp0 (deriv G_kern x0) ∧
                          Bmem gp1 (deriv G_kern x1) ∧
                            Bmem gpPd
                                (deriv G_kern ((1 - dhR) * x0 + dhR * x1)) ∧
                              Bmem gpP1d
                                (deriv G_kern (dhR * x0 + (1 - dhR) * x1))) :
    let p1aR : ℝ := p1a.lbOf;
    let p1bR : ℝ := p1b.ubOf;
    let dlR : ℝ := dlB.lbOf;
    let dhR : ℝ := dhB.ubOf;
    let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
    let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
      (G_kern ((1 - dhR) * x0 + dhR * x1) +
              G_kern (dhR * x0 + (1 - dhR) * x1) -
            G_kern x0 -
          G_kern x1) /
        (2 * dhR);
    let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0;
    let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1;
    let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0;
    let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * shR x0 x1 ^ 2;
    ∀ (x1 : ℝ),
      p1aR ≤ x1 →
        x1 ≤ p1bR →
          ∃ dPx1, HasDerivAt (fun t => PR p0 t) dPx1 x1 ∧ |dPx1| ≤ dP1M := by
  let alB : B := b.al.toB
  let muB : B := b.mu.toB
  let lamB : B := b.lam.toB
  let p0aR : ℝ := p0a.lbOf
  let p0bR : ℝ := p0b.ubOf
  let p1aR : ℝ := p1a.lbOf
  let p1bR : ℝ := p1b.ubOf
  let dlR : ℝ := dlB.lbOf
  let dhR : ℝ := dhB.ubOf
  let p1m : B := p1a.midPt p1b
  let h1 : B := (p1b.sub p1m).max (p1m.sub p1a)
  let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB)
  let ds2LoB : B := dOverS2Arb dlB
  let zPt : B := p1a.sub p0b
  let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
            (GArb p0b)).sub
        (GArb p1a)).div
    B.two
  let dOverD : B := dHiPt.lowerBall.div dhB
  let zHiB : B := p1b.sub p0a
  let zIv : B := zPt.hull zHiB
  let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                (GArb (p1b.sub (dhB.mul zHiB)))).sub
            (GArb p0a)).sub
        (GArb p1b)).div
    (B.two.mul dhB)
  let fIv : B := dOverD.hull fHi.upperBall
  let g0Iv : B := GValEncl p0a p0b
  let g1Iv : B := GValEncl p1a p1b
  let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv)
  let shIv : B := shEnclNonneg p0a p0b p1a p1b
  let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a)
  let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b)
  let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a)
  let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b)
  let pdLo : B := bPdLo.lowerBall
  let pdHi : B := bPdHi.upperBall
  let p1dLo : B := bP1dLo.lowerBall
  let p1dHi : B := bP1dHi.upperBall
  let gpPd : B := GDerivSafe pdLo pdHi
  let gpP1d : B := GDerivSafe p1dLo p1dHi
  let gp0 : B := GDerivSafe p0a p0b
  let gp1 : B := GDerivSafe p1a p1b
  let dF1Direct : B := (((dhB.mul gpPd).add ((B.one.sub dhB).mul gpP1d)).sub gp1).div
    (B.two.mul dhB)
  let dF1Mvt : B := (((zIv.neg.mul gpp1).add gpPd).sub gpP1d).div B.two
  let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv)
  let dP1 : B := (ds2LoB.mul ((dF1.mul ftFac).add (fIv.mul (alB.mul gp1)))).sub
    ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp1.div fourL))))
  let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR
  let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
    (G_kern ((1 - dhR) * x0 + dhR * x1) +
            G_kern (dhR * x0 + (1 - dhR) * x1) -
          G_kern x0 -
        G_kern x1) /
      (2 * dhR)
  let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0
  let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1
  let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0
  let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * shR x0 x1 ^ 2
  let dOverDR : ℝ := dHiLo / dhR
  change Bmem alB b.alR at hal_mem
  change Bmem muB b.muR at hmu_mem
  change p0aR ≤ p0 ∧ p0 ≤ p0bR at hp0_box
  change p1aR ≤ p1 ∧ p1 ≤ p1bR at hp1_box
  change Bmem p0a p0aR at hp0a_mem
  change Bmem p0b p0bR at hp0b_mem
  change Bmem p1a p1aR at hp1a_mem
  change Bmem p1b p1bR at hp1b_mem
  change Bmem dhB dhR at hdh_mem
  change ∀ (ξ : ℝ),
    Bmem (p1dLo.hull p1b) ξ →
      0 < ξ → ξ < 1 → Bmem gpp1 (deriv (deriv G_kern) ξ) at hgpp1_mem
  change ∀ (x : ℝ), Bmem dF1Mvt x → Bmem dF1Direct x → Bmem dF1 x at hdF1_mem_of
  change p0bR < p1aR at hp_sep
  change 0 < p0aR at hp0a_pos
  change p1bR < 1 at hp1b_lt
  change 0 < dhR at hdh_pos
  change dhR ≤ 1 at hdh_le1
  change p1dLoR ≤ dhR * p0aR + (1 - dhR) * p1aR at hp1d_lo_val
  change Bmem p1dLo p1dLoR at hp1dLo_mem
  change ∀ (x : ℝ), Bmem dP1 x → 0 ≤ dP1M ∧ |x| ≤ dP1M at hdP1M_spec
  change ∀ (x0 x1 : ℝ),
    p0aR ≤ x0 →
      x0 ≤ p0bR →
        p1aR ≤ x1 →
          x1 ≤ p1bR →
            dOverDR ≤ FR x0 x1 ∧
              Bmem fIv (FR x0 x1) ∧
                Bmem ftFac (SpR x0 x1 + 2 * cLamR * FR x0 x1) ∧
                  Bmem shIv (shR x0 x1) ∧
                    Bmem gp0 (deriv G_kern x0) ∧
                      Bmem gp1 (deriv G_kern x1) ∧
                        Bmem gpPd
                            (deriv G_kern ((1 - dhR) * x0 + dhR * x1)) ∧
                          Bmem gpP1d
                            (deriv G_kern (dhR * x0 + (1 - dhR) * x1)) at hBoxEncl
  change ∀ (x1 : ℝ),
    p1aR ≤ x1 →
      x1 ≤ p1bR →
        ∃ dPx1, HasDerivAt (fun t => PR p0 t) dPx1 x1 ∧ |dPx1| ≤ dP1M
  intro x1 hx1a hx1b
  obtain ⟨_, hfIv_v, hft_v, hsh_v, _, hgp1_v, hgpPd_v, hgpP1d_v⟩ :=
    hBoxEncl p0 x1 hp0_box.1 hp0_box.2 hx1a hx1b
  set q0 := (1 - dhR) * p0 + dhR * x1
  set q1 := dhR * p0 + (1 - dhR) * x1
  have hq0_Ioo : 0 < q0 ∧ q0 < 1 :=
    conv_in_Ioo p0 x1 hdh_pos.le hdh_le1
      ⟨by linarith [hp0_box.1], by linarith [hp0_box.2]⟩ ⟨by linarith, by linarith⟩
  have hq1_Ioo : 0 < q1 ∧ q1 < 1 :=
    conv_in_Ioo' p0 x1 hdh_pos.le hdh_le1
      ⟨by linarith [hp0_box.1], by linarith [hp0_box.2]⟩ ⟨by linarith, by linarith⟩
  have hp1dLo_le_q1 : p1dLoR ≤ q1 :=
    hp1d_lo_val.trans (conv_mono' hdh_pos.le hdh_le1 hp0_box.1 hx1a)
  have hdhx_pos : 0 < dhR * (x1 - p0) := mul_pos hdh_pos (by linarith [hp0_box.2])
  set dFx1 := (dhR * deriv G_kern q0 + (1 - dhR) * deriv G_kern q1 - deriv G_kern x1) / (2 *
    dhR)
  have hdF_deriv : HasDerivAt (fun t => FR p0 t) dFx1 x1 := by
    have hg1 : HasDerivAt (fun t => (1 - dhR) * p0 + dhR * t) (0 + dhR * 1) x1 :=
      (hasDerivAt_const x1 ((1 - dhR) * p0)).add ((hasDerivAt_id x1).const_mul dhR)
    have h1 : HasDerivAt (fun t => G_kern ((1 - dhR) * p0 + dhR * t))
        (deriv G_kern q0 * (0 + dhR * 1)) x1 :=
      (hasDerivAt_G_kern hq0_Ioo.1 hq0_Ioo.2).comp_of_eq x1 hg1 rfl
    have hg2 : HasDerivAt (fun t => dhR * p0 + (1 - dhR) * t) (0 + (1 - dhR) * 1) x1 :=
      (hasDerivAt_const x1 (dhR * p0)).add ((hasDerivAt_id x1).const_mul (1 - dhR))
    have h2 : HasDerivAt (fun t => G_kern (dhR * p0 + (1 - dhR) * t))
        (deriv G_kern q1 * (0 + (1 - dhR) * 1)) x1 :=
      (hasDerivAt_G_kern hq1_Ioo.1 hq1_Ioo.2).comp_of_eq x1 hg2 rfl
    have h3 : HasDerivAt (fun _ : ℝ => G_kern p0) 0 x1 := hasDerivAt_const x1 _
    have h4 : HasDerivAt G_kern (deriv G_kern x1) x1 :=
      hasDerivAt_G_kern (by linarith) (by linarith)
    exact ((((h1.add h2).sub h3).sub h4).div_const (2 * dhR)).congr_deriv
      (by unfold dFx1; ring)
  have hdF_dir_mem : Bmem dF1Direct dFx1 :=
    Bmem_div (Bmem_sub (Bmem_add (Bmem_mul hdh_mem hgpPd_v)
      (Bmem_mul (Bmem_sub Bmem_one hdh_mem) hgpP1d_v)) hgp1_v) (Bmem_mul Bmem_two hdh_mem)
  have hdF_mvt_mem : Bmem dF1Mvt dFx1 := by
    have hlen : x1 - q1 = dhR * (x1 - p0) := by unfold q1; ring
    have hq1_lt : q1 < x1 := by linarith
    have hGp_cont : ContinuousOn (deriv G_kern) (Set.Icc q1 x1) := fun y hy =>
      (hasDerivAt_G_d1 (by linarith [hy.1, hq1_Ioo.1]) (by linarith
        [hy.2])).continuousAt.continuousWithinAt
    obtain ⟨ξ1, hξ1, hslope⟩ := exists_hasDerivAt_eq_slope (deriv G_kern) (deriv (deriv G_kern))
      hq1_lt hGp_cont (fun y hy => hasDerivAt_G_d1 (by linarith [hy.1, hq1_Ioo.1]) (by linarith
        [hy.2]))
    rw [hlen] at hslope
    have hdiff : deriv G_kern x1 - deriv G_kern q1 =
        deriv (deriv G_kern) ξ1 * (dhR * (x1 - p0)) := by
      rw [hslope, div_mul_cancel₀ _ hdhx_pos.ne']
    have heq : dFx1 = (-(x1 - p0) * deriv (deriv G_kern) ξ1 + deriv G_kern q0 - deriv G_kern
      q1) / 2 := by
      unfold dFx1
      have hnum : dhR * deriv G_kern q0 + (1 - dhR) * deriv G_kern q1 - deriv G_kern x1 =
          -(deriv G_kern x1 - deriv G_kern q1) + dhR * (deriv G_kern q0 - deriv G_kern q1) :=
            by ring
      rw [hnum, hdiff]; field_simp [hdh_pos.ne']; ring
    rw [heq]
    have hzIv_v : Bmem zIv (x1 - p0) :=
      Bmem_hull (Bmem_sub hp1a_mem hp0b_mem) (Bmem_sub hp1b_mem hp0a_mem)
        ⟨(min_le_left _ _).trans (by linarith [hp0_box.2]),
         (by linarith [hp0_box.1] : x1 - p0 ≤ p1bR - p0aR).trans (le_max_right _ _)⟩
    have hξ1_hull : Bmem (B.hull p1dLo p1b) ξ1 :=
      Bmem_hull hp1dLo_mem hp1b_mem
        ⟨(min_le_left _ _).trans (by linarith [hξ1.1, hp1dLo_le_q1]),
         (by linarith [hξ1.2] : ξ1 ≤ p1bR).trans (le_max_right _ _)⟩
    exact Bmem_div (Bmem_sub (Bmem_add (Bmem_mul (Bmem_neg hzIv_v)
      (hgpp1_mem ξ1 hξ1_hull (by linarith [hξ1.1, hq1_Ioo.1]) (by linarith [hξ1.2])))
      hgpPd_v) hgpP1d_v) Bmem_two
  have hdF1_v : Bmem dF1 dFx1 := hdF1_mem_of dFx1 hdF_mvt_mem hdF_dir_mem
  set dPx1 := ds2 * (dFx1 * (SpR p0 x1 + 2 * cLamR * FR p0 x1) +
    FR p0 x1 * (b.alR * deriv G_kern x1)) -
    2 * b.muR * (shR p0 x1 * (1 - deriv G_kern x1 / (4 * cL_real)))
  refine ⟨dPx1, ?_, ?_⟩
  · have hdSp : HasDerivAt (fun t => SpR p0 t) (b.alR * deriv G_kern x1 + 0) x1 :=
      ((hasDerivAt_G_kern (by linarith) (by linarith)).const_mul b.alR).add (hasDerivAt_const
        x1 _)
    have hdT : HasDerivAt (fun t => TR p0 t)
        ((b.alR * deriv G_kern x1 + 0) + cLamR * dFx1) x1 :=
      hdSp.add (hdF_deriv.const_mul cLamR)
    have hdsh : HasDerivAt (fun t => shR p0 t)
        (1 - deriv G_kern x1 / (4 * cL_real)) x1 :=
      (((hasDerivAt_id x1).sub
        ((hasDerivAt_G_kern (by linarith) (by linarith)).div_const (4 * cL_real))).sub
        (hasDerivAt_const x1 (fSh_real p0))).congr_deriv (by ring)
    have hprod := (hdF_deriv.mul hdT).const_mul ds2
    have hsq : HasDerivAt (fun t => (shR p0 t) ^ 2)
        (2 * (shR p0 x1) ^ (2 - 1) * (1 - deriv G_kern x1 / (4 * cL_real))) x1 :=
      hdsh.pow 2
    exact (hprod.sub (hsq.const_mul b.muR)).congr_deriv
      (by simp only [Nat.reduceSub, pow_one]; unfold dPx1 TR; ring)
  · have hdP1_v : Bmem dP1 dPx1 :=
      Bmem_sub (Bmem_mul hds2_mem (Bmem_add (Bmem_mul hdF1_v hft_v)
        (Bmem_mul hfIv_v (Bmem_mul hal_mem hgp1_v))))
        (Bmem_mul (Bmem_mul Bmem_two hmu_mem)
          (Bmem_mul hsh_v (Bmem_sub Bmem_one (Bmem_div hgp1_v Bmem_fourL))))
    exact (hdP1M_spec _ hdP1_v).2

private theorem offDiagonalLeafComparison (b : BandSpec) (p0a p0b p1a p1b dlB dhB : B)
    (p0 p1 d : ℝ) (hd0 : 0 < d) (hp01 : p0 ≤ p1) (hD : LeafDBounds dlB dhB d) :
    let alB : B := b.al.toB;
    let muB : B := b.mu.toB;
    let lamB : B := b.lam.toB;
    ∀ (_hal_mem : Bmem alB b.alR),
    ∀ (_hmu_mem : Bmem muB b.muR),
    ∀ (_hlam_mem : Bmem lamB b.lamR),
    ∀ (_hal0 : 0 < b.alR),
    ∀ (_hal1 : 0 < 1 - b.alR),
    ∀ (_hmu0 : 0 < b.muR),
    ∀ (_hlam0 : 0 < b.lamR),
    ∀ (_hs_pos : 0 < s_real d),
    let p0aR : ℝ := p0a.lbOf;
    let p0bR : ℝ := p0b.ubOf;
    let p1aR : ℝ := p1a.lbOf;
    let p1bR : ℝ := p1b.ubOf;
    let dlR : ℝ := dlB.lbOf;
    let dhR : ℝ := dhB.ubOf;
    ∀ (_hp0_box : p0aR ≤ p0 ∧ p0 ≤ p0bR),
    ∀ (_hp1_box : p1aR ≤ p1 ∧ p1 ≤ p1bR),
    ∀ (_hp0a_mem : Bmem p0a p0aR),
    ∀ (_hp0b_mem : Bmem p0b p0bR),
    ∀ (_hp1a_mem : Bmem p1a p1aR),
    ∀ (_hp1b_mem : Bmem p1b p1bR),
    ∀ (_hdl_mem : Bmem dlB dlR),
    ∀ (_hdh_mem : Bmem dhB dhR),
    ∀ (_hEval : checkReg4bLeaf alB muB lamB p0a p0b p1a p1b dlB dhB 2 = true),
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  intro alB muB lamB hal_mem hmu_mem hlam_mem hal0 hal1 hmu0 hlam0 hs_pos p0aR p0bR p1aR p1bR dlR
    dhR hp0_box hp1_box hp0a_mem hp0b_mem hp1a_mem hp1b_mem hdl_mem hdh_mem hEval
  -- `tag == 2`: 0th-order off-diagonal monotonicity bound
  let zPt := B.sub p1a p0b
  let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
    (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
  let dOverD := B.div dHiPt.lowerBall dhB
  let g0Lo := (GValEncl p0a p0b).lowerBall
  let g1Lo := (GValEncl p1a p1b).lowerBall
  let spLo := B.add (B.mul alB g1Lo) (B.mul (B.sub B.one alB) g0Lo)
  let dLoVal := bsel (B.exactEq dlB B.zero) B.zero (B.mul dlB dOverD)
  let shHi := (shEnclNonneg p0a p0b p1a p1b).upperBall
  let lbOff := B.div (B.mul (B.mul (dOverS2Arb dlB) dOverD)
    (B.add spLo (B.mul lamB dLoVal))) (B.sq shHi)
  change (if band (B.lt p0b p1a) (band (B.nonneg p0a) (band (B.le p1b B.one) (B.pos dhB))) then
      band (B.pos dOverD) (band (B.pos shHi) (B.lt muB lbOff))
    else false) = true at hEval
  obtain ⟨hGuard, hEval2⟩ := ite_true_else_false hEval
  clear hEval
  obtain ⟨hp_sepB, hG1⟩ := band_eq_true_iff.mp hGuard
  obtain ⟨hp0a_nnB, hG2⟩ := band_eq_true_iff.mp hG1
  obtain ⟨hp1b_leB, hdh_posB⟩ := band_eq_true_iff.mp hG2
  have hp_sep : p0bR < p1aR := B.lt_sound hp_sepB hp0b_mem hp1a_mem
  have hp0a_nn : 0 ≤ p0aR := B.nonneg_sound hp0a_nnB hp0a_mem
  have hp1b_le : p1bR ≤ 1 := B.le_sound hp1b_leB hp1b_mem Bmem_one
  have hdh_pos : 0 < dhR := hD.dh_pos
  have hdh_le1 : dhR ≤ 1 := by linarith [hD.dh_le]
  obtain ⟨ds2, hds2_mem, hds2_nn, hds2_le⟩ := hD.mem_dOverS2
  obtain ⟨hdOverD_posB, hE1⟩ := band_eq_true_iff.mp hEval2
  obtain ⟨hshHi_posB, hmu_ltB⟩ := band_eq_true_iff.mp hE1
  clear hEval2
  obtain ⟨hdHiPt_ok, hshEncl_ok, hg0Encl_ok, hg1Encl_ok⟩ :=
    unpack_tag2_ok hdOverD_posB hshHi_posB hmu_ltB
  have hdHiPt_mem : Bmem dHiPt (D_twoPt p0bR p1aR dhR) := by
    have hzPt_mem : Bmem zPt (p1aR - p0bR) := Bmem_sub hp1a_mem hp0b_mem
    have hst := step_in_Icc p0bR p1aR hdh_pos.le hdh_le1
      ⟨by linarith [hp0_box.1, hp0_box.2], by linarith [hp1_box.1, hp1_box.2]⟩
      ⟨by linarith [hp0_box.1, hp0_box.2], by linarith [hp1_box.1, hp1_box.2]⟩
    have hq0_mem : Bmem (GArb (B.add p0b (B.mul dhB zPt))) (G_kern (p0bR + dhR * (p1aR - p0bR)))
      :=
      Bmem_GArb (Bmem_add hp0b_mem (Bmem_mul hdh_mem hzPt_mem)) hst.1.1 hst.1.2
    have hq1_mem : Bmem (GArb (B.sub p1a (B.mul dhB zPt))) (G_kern (p1aR - dhR * (p1aR - p0bR)))
      :=
      Bmem_GArb (Bmem_sub hp1a_mem (Bmem_mul hdh_mem hzPt_mem)) hst.2.1 hst.2.2
    have hg0_mem : Bmem (GArb p0b) (G_kern p0bR) :=
      Bmem_GArb hp0b_mem (by linarith [hp0_box.1, hp0_box.2]) (by linarith [hp1_box.1, hp1_box.2])
    have hg1_mem : Bmem (GArb p1a) (G_kern p1aR) :=
      Bmem_GArb hp1a_mem (by linarith [hp0_box.1, hp0_box.2]) (by linarith [hp1_box.1, hp1_box.2])
    exact Bmem_div (Bmem_sub (Bmem_sub (Bmem_add hq0_mem hq1_mem) hg0_mem) hg1_mem) Bmem_two
  obtain ⟨dHiLo, hdHiLo_mem, hdHiLo_le⟩ := exists_lbOf hdHiPt_ok
  let dOverDR := dHiLo / dhR
  have hdOverD_mem : Bmem dOverD dOverDR := Bmem_div hdHiLo_mem hdh_mem
  have hdOverD_pos : 0 < dOverDR := B.pos_sound hdOverD_posB hdOverD_mem
  have hdOverD_le : dOverDR ≤ D_twoPt p0 p1 d / d := by
    exact offDiagonalDifferenceLowerBound p0a p0b p1a p1b dlB dhB p0 p1 d hd0 hp01 hD hp0_box
      hp1_box hp_sep hp0a_nn hp1b_le hdh_pos hdh_le1 hdHiPt_mem dHiLo hdHiLo_le
  have hD_pos : 0 < D_twoPt p0 p1 d := by
    have := mul_lt_mul_of_pos_right hdOverD_pos hd0
    have hmul := mul_le_mul_of_nonneg_right hdOverD_le hd0.le
    rw [div_mul_cancel₀ _ hd0.ne'] at hmul
    linarith
  obtain ⟨g0LoR, hg0Lo_mem, hg0Lo_le⟩ := exists_lbOf hg0Encl_ok
  obtain ⟨g1LoR, hg1Lo_mem, hg1Lo_le⟩ := exists_lbOf hg1Encl_ok
  let spLoR := b.alR * g1LoR + (1 - b.alR) * g0LoR
  have hspLo_mem : Bmem spLo spLoR :=
    Bmem_add (Bmem_mul hal_mem hg1Lo_mem) (Bmem_mul (Bmem_sub Bmem_one hal_mem) hg0Lo_mem)
  have hspLo_le : spLoR ≤ Spair_twoPt b.alR p0 p1 := by
    exact offDiagonalPairLowerBound b p0a p0b p1a p1b p0 p1 hal0 hal1 hp0_box hp1_box hp0a_mem
      hp0b_mem hp1a_mem hp1b_mem hp_sep hp0a_nn hp1b_le g0LoR hg0Lo_le g1LoR hg1Lo_le
  let dLoValR : ℝ := if B.exactEq dlB B.zero then 0 else dlR * dOverDR
  have hdLoVal_mem : Bmem dLoVal dLoValR := by
    dsimp only [dLoVal, dLoValR]
    cases hEq : B.exactEq dlB B.zero
    · rw [bsel_false, ite_eq_right Bool.false_ne_true]
      exact Bmem_mul hdl_mem hdOverD_mem
    · rw [bsel_true, ite_eq_left rfl]
      exact Bmem_zero
  have hdLoVal_le : dLoValR ≤ D_twoPt p0 p1 d := by
    have hdd : d * dOverDR ≤ D_twoPt p0 p1 d := by
      have := mul_le_mul_of_nonneg_left hdOverD_le hd0.le
      rwa [mul_div_cancel₀ _ hd0.ne'] at this
    dsimp only [dLoValR]
    split_ifs
    · exact hD_pos.le
    · exact (mul_le_mul_of_nonneg_right hD.dl_le_d hdOverD_pos.le).trans hdd
  obtain ⟨shHiR, hshHi_mem, hshHi_ge⟩ := exists_ubOf hshEncl_ok
  have hshHi_pos : 0 < shHiR := B.pos_sound hshHi_posB hshHi_mem
  have hsh_sq_le : (sh_twoPt p0 p1) ^ 2 ≤ shHiR ^ 2 := by
    exact offDiagonalShiftBound p0a p0b p1a p1b p0 p1 hp01 hp0_box hp1_box hp0a_mem hp0b_mem
      hp1a_mem hp1b_mem hp_sep hp0a_nn hp1b_le shHiR hshHi_ge
  have hlbOff_mem : Bmem lbOff
      (((ds2 * dOverDR) * (spLoR + b.lamR * dLoValR)) / shHiR ^ 2) :=
    Bmem_div (Bmem_mul (Bmem_mul hds2_mem hdOverD_mem)
      (Bmem_add hspLo_mem (Bmem_mul hlam_mem hdLoVal_mem))) (Bmem_sq hshHi_mem)
  have hmu_lt := B.lt_sound hmu_ltB hmu_mem hlbOff_mem
  refine ⟨hD_pos.le, ?_⟩
  have h1 : b.muR * shHiR ^ 2 < (ds2 * dOverDR) * (spLoR + b.lamR * dLoValR) :=
    (lt_div_iff₀ (sq_pos_of_pos hshHi_pos)).mp hmu_lt
  have hfac_pos : 0 < (ds2 * dOverDR) * (spLoR + b.lamR * dLoValR) :=
    lt_trans (by positivity) h1
  have hsp_nn : 0 ≤ spLoR + b.lamR * dLoValR := by
    by_contra hneg
    push Not at hneg
    have : (ds2 * dOverDR) * (spLoR + b.lamR * dLoValR) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hds2_nn hdOverD_pos.le) hneg.le
    linarith
  have h2 : (ds2 * dOverDR) * (spLoR + b.lamR * dLoValR) ≤
      ((d / (s_real d) ^ 2) * (D_twoPt p0 p1 d / d)) *
        (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) := by
    have hleft : ds2 * dOverDR ≤ (d / (s_real d) ^ 2) * (D_twoPt p0 p1 d / d) :=
      mul_le_mul hds2_le hdOverD_le hdOverD_pos.le (by positivity)
    have hright : spLoR + b.lamR * dLoValR ≤
        Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d := by
      linarith [mul_le_mul_of_nonneg_left hdLoVal_le hlam0.le]
    exact mul_le_mul hleft hright hsp_nn (by positivity)
  have h3 : b.muR * (sh_twoPt p0 p1) ^ 2 ≤
      ((d / (s_real d) ^ 2) * (D_twoPt p0 p1 d / d)) *
        (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) :=
    (mul_le_mul_of_nonneg_left hsh_sq_le hmu0.le).trans (h1.le.trans h2)
  have hmul := mul_le_mul_of_nonneg_right h3 (sq_nonneg (s_real d))
  have hlhs : b.muR * (sh_twoPt p0 p1) ^ 2 * (s_real d) ^ 2 =
      b.muR * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 := by ring
  have hrhs : ((d / (s_real d) ^ 2) * (D_twoPt p0 p1 d / d)) *
      (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) * (s_real d) ^ 2 =
      D_twoPt p0 p1 d * (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) := by
    field_simp [hs_pos.ne', hd0.ne']
  rwa [hlhs, hrhs] at hmul

private theorem centeredLeafFinalComparison
    (b : BandSpec)
    (p0a : B)
    (p0b : B)
    (p1a : B)
    (p1b : B)
    (dlB : B)
    (dhB : B)
    (p0 : ℝ)
    (p1 : ℝ)
    (d : ℝ)
    (hd0 : 0 < d)
    (hp01 : p0 ≤ p1)
    (hD : LeafDBounds dlB dhB d)
    (hmu0 : 0 < b.muR)
    (hlam0 : 0 < b.lamR)
    (hs_pos : 0 < s_real d)
    (hp0_box :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      p0aR ≤ p0 ∧ p0 ≤ p0bR)
    (hp1_box :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      p1aR ≤ p1 ∧ p1 ≤ p1bR)
    (dF0 : B)
    (dF1 : B)
    (hSubPos :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let p0m : B := p0a.midPt p0b;
      let p1m : B := p1a.midPt p1b;
      let h0 : B := (p0b.sub p0m).max (p0m.sub p0a);
      let h1 : B := (p1b.sub p1m).max (p1m.sub p1a);
      let zm : B := p1m.sub p0m;
      let g0m : B := GArb p0m;
      let g1m : B := GArb p1m;
      let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
                g0m).sub
            g1m).div
        (B.two.mul dhB);
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m);
      let tm : B := spm.add (cLam.mul fm);
      let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL));
      let ds2LoB : B := dOverS2Arb dlB;
      let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq);
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let gp0 : B := GDerivSafe p0a p0b;
      let gp1 : B := GDerivSafe p1a p1b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let dP0 : B := (ds2LoB.mul ((dF0.mul ftFac).add (fIv.mul ((B.one.sub alB).mul gp0)))).add
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp0.div fourL))));
      let dP1 : B := (ds2LoB.mul ((dF1.mul ftFac).add (fIv.mul (alB.mul gp1)))).sub
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp1.div fourL))));
      let rad : B := (dP0.absMax.mul h0).add (dP1.absMax.mul h1);
      (pm.lowerBall.sub rad).pos = true)
    (hp0a_pos :
      let p0aR : ℝ := p0a.lbOf;
      0 < p0aR)
    (hp1b_lt :
      let p1bR : ℝ := p1b.ubOf;
      p1bR < 1)
    (hdh_le1 :
      let dhR : ℝ := dhB.ubOf;
      dhR ≤ 1)
    (ds2 : ℝ)
    (hds2_nn : 0 ≤ ds2)
    (hds2_le : ds2 ≤ d / s_real d ^ 2)
    (hp0m_bds :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let p0m : B := p0a.midPt p0b;
      let p0mR : ℝ := p0m.mid;
      p0aR ≤ p0mR ∧ p0mR ≤ p0bR)
    (hp1m_bds :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let p1m : B := p1a.midPt p1b;
      let p1mR : ℝ := p1m.mid;
      p1aR ≤ p1mR ∧ p1mR ≤ p1bR)
    (hh0_mem :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let p0m : B := p0a.midPt p0b;
      let h0 : B := (p0b.sub p0m).max (p0m.sub p0a);
      let p0mR : ℝ := p0m.mid;
      let h0R : ℝ := max (p0bR - p0mR) (p0mR - p0aR);
      Bmem h0 h0R)
    (hh1_mem :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let p1m : B := p1a.midPt p1b;
      let h1 : B := (p1b.sub p1m).max (p1m.sub p1a);
      let p1mR : ℝ := p1m.mid;
      let h1R : ℝ := max (p1bR - p1mR) (p1mR - p1aR);
      Bmem h1 h1R)
    (hp0_dist :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let p0m : B := p0a.midPt p0b;
      let p0mR : ℝ := p0m.mid;
      let h0R : ℝ := max (p0bR - p0mR) (p0mR - p0aR);
      |p0 - p0mR| ≤ h0R)
    (hp1_dist :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let p1m : B := p1a.midPt p1b;
      let p1mR : ℝ := p1m.mid;
      let h1R : ℝ := max (p1bR - p1mR) (p1mR - p1aR);
      |p1 - p1mR| ≤ h1R)
    (dHiLo : ℝ)
    (pmLo : ℝ)
    (hpmLo_mem :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let p0m : B := p0a.midPt p0b;
      let p1m : B := p1a.midPt p1b;
      let zm : B := p1m.sub p0m;
      let g0m : B := GArb p0m;
      let g1m : B := GArb p1m;
      let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
                g0m).sub
            g1m).div
        (B.two.mul dhB);
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m);
      let tm : B := spm.add (cLam.mul fm);
      let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL));
      let ds2LoB : B := dOverS2Arb dlB;
      let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq);
      Bmem pm.lowerBall pmLo)
    (hpmLo_le :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let p0m : B := p0a.midPt p0b;
      let p1m : B := p1a.midPt p1b;
      let zm : B := p1m.sub p0m;
      let g0m : B := GArb p0m;
      let g1m : B := GArb p1m;
      let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
                g0m).sub
            g1m).div
        (B.two.mul dhB);
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m);
      let tm : B := spm.add (cLam.mul fm);
      let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL));
      let ds2LoB : B := dOverS2Arb dlB;
      let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq);
      ∀ (x : ℝ), Bmem pm x → pmLo ≤ x)
    (dP0M : ℝ)
    (hdP0M_mem :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let ds2LoB : B := dOverS2Arb dlB;
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let gp0 : B := GDerivSafe p0a p0b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let dP0 : B := (ds2LoB.mul ((dF0.mul ftFac).add (fIv.mul ((B.one.sub alB).mul gp0)))).add
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp0.div fourL))));
      Bmem dP0.absMax dP0M)
    (dP1M : ℝ)
    (hdP1M_mem :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let ds2LoB : B := dOverS2Arb dlB;
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let gp1 : B := GDerivSafe p1a p1b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let dP1 : B := (ds2LoB.mul ((dF1.mul ftFac).add (fIv.mul (alB.mul gp1)))).sub
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp1.div fourL))));
      Bmem dP1.absMax dP1M)
    (hcLamR_def :
      let dlR : ℝ := dlB.lbOf;
      let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
      cLamR = if dlB.exactEq B.zero = true then 0 else b.lamR * dlR)
    (hFR_eq_D :
      let dhR : ℝ := dhB.ubOf;
      let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
        (G_kern ((1 - dhR) * x0 + dhR * x1) +
                G_kern (dhR * x0 + (1 - dhR) * x1) -
              G_kern x0 -
            G_kern x1) /
          (2 * dhR);
      ∀ (x0 x1 : ℝ), FR x0 x1 = D_twoPt x0 x1 dhR / dhR)
    (hpm_mem :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let dlR : ℝ := dlB.lbOf;
      let dhR : ℝ := dhB.ubOf;
      let p0m : B := p0a.midPt p0b;
      let p1m : B := p1a.midPt p1b;
      let zm : B := p1m.sub p0m;
      let g0m : B := GArb p0m;
      let g1m : B := GArb p1m;
      let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
                g0m).sub
            g1m).div
        (B.two.mul dhB);
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m);
      let tm : B := spm.add (cLam.mul fm);
      let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL));
      let ds2LoB : B := dOverS2Arb dlB;
      let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq);
      let p0mR : ℝ := p0m.mid;
      let p1mR : ℝ := p1m.mid;
      let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
      let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
        (G_kern ((1 - dhR) * x0 + dhR * x1) +
                G_kern (dhR * x0 + (1 - dhR) * x1) -
              G_kern x0 -
            G_kern x1) /
          (2 * dhR);
      let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0;
      let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1;
      let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0;
      let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * shR x0 x1 ^ 2;
      Bmem pm (PR p0mR p1mR))
    (hdOverD_pos :
      let dhR : ℝ := dhB.ubOf;
      let dOverDR : ℝ := dHiLo / dhR;
      0 < dOverDR)
    (hBoxEncl :
      let alB : B := b.al.toB;
      let lamB : B := b.lam.toB;
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let dlR : ℝ := dlB.lbOf;
      let dhR : ℝ := dhB.ubOf;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a);
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b);
      let pdLo : B := bPdLo.lowerBall;
      let pdHi : B := bPdHi.upperBall;
      let p1dLo : B := bP1dLo.lowerBall;
      let p1dHi : B := bP1dHi.upperBall;
      let gpPd : B := GDerivSafe pdLo pdHi;
      let gpP1d : B := GDerivSafe p1dLo p1dHi;
      let gp0 : B := GDerivSafe p0a p0b;
      let gp1 : B := GDerivSafe p1a p1b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
      let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
        (G_kern ((1 - dhR) * x0 + dhR * x1) +
                G_kern (dhR * x0 + (1 - dhR) * x1) -
              G_kern x0 -
            G_kern x1) /
          (2 * dhR);
      let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0;
      let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0;
      let dOverDR : ℝ := dHiLo / dhR;
      ∀ (x0 x1 : ℝ),
        p0aR ≤ x0 →
          x0 ≤ p0bR →
            p1aR ≤ x1 →
              x1 ≤ p1bR →
                dOverDR ≤ FR x0 x1 ∧
                  Bmem fIv (FR x0 x1) ∧
                    Bmem ftFac (SpR x0 x1 + 2 * cLamR * FR x0 x1) ∧
                      Bmem shIv (shR x0 x1) ∧
                        Bmem gp0 (deriv G_kern x0) ∧
                          Bmem gp1 (deriv G_kern x1) ∧
                            Bmem gpPd
                                (deriv G_kern ((1 - dhR) * x0 + dhR * x1)) ∧
                              Bmem gpP1d
                                (deriv G_kern (dhR * x0 + (1 - dhR) * x1)))
    (hx0_partial :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let dlR : ℝ := dlB.lbOf;
      let dhR : ℝ := dhB.ubOf;
      let p1m : B := p1a.midPt p1b;
      let p1mR : ℝ := p1m.mid;
      let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
      let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
        (G_kern ((1 - dhR) * x0 + dhR * x1) +
                G_kern (dhR * x0 + (1 - dhR) * x1) -
              G_kern x0 -
            G_kern x1) /
          (2 * dhR);
      let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0;
      let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1;
      let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0;
      let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * shR x0 x1 ^ 2;
      ∀ (x0 : ℝ),
        p0aR ≤ x0 →
          x0 ≤ p0bR →
            ∃ dPx0, HasDerivAt (fun t => PR t p1mR) dPx0 x0 ∧ |dPx0| ≤ dP0M)
    (hx1_partial :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let dlR : ℝ := dlB.lbOf;
      let dhR : ℝ := dhB.ubOf;
      let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR;
      let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
        (G_kern ((1 - dhR) * x0 + dhR * x1) +
                G_kern (dhR * x0 + (1 - dhR) * x1) -
              G_kern x0 -
            G_kern x1) /
          (2 * dhR);
      let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0;
      let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1;
      let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0;
      let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * shR x0 x1 ^ 2;
      ∀ (x1 : ℝ),
        p1aR ≤ x1 →
          x1 ≤ p1bR →
            ∃ dPx1, HasDerivAt (fun t => PR p0 t) dPx1 x1 ∧ |dPx1| ≤ dP1M) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  let alB : B := b.al.toB
  let muB : B := b.mu.toB
  let lamB : B := b.lam.toB
  let p0aR : ℝ := p0a.lbOf
  let p0bR : ℝ := p0b.ubOf
  let p1aR : ℝ := p1a.lbOf
  let p1bR : ℝ := p1b.ubOf
  let dlR : ℝ := dlB.lbOf
  let dhR : ℝ := dhB.ubOf
  let p0m : B := p0a.midPt p0b
  let p1m : B := p1a.midPt p1b
  let h0 : B := (p0b.sub p0m).max (p0m.sub p0a)
  let h1 : B := (p1b.sub p1m).max (p1m.sub p1a)
  let zm : B := p1m.sub p0m
  let g0m : B := GArb p0m
  let g1m : B := GArb p1m
  let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
            g0m).sub
        g1m).div
    (B.two.mul dhB)
  let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB)
  let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m)
  let tm : B := spm.add (cLam.mul fm)
  let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL))
  let ds2LoB : B := dOverS2Arb dlB
  let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq)
  let zPt : B := p1a.sub p0b
  let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
            (GArb p0b)).sub
        (GArb p1a)).div
    B.two
  let dOverD : B := dHiPt.lowerBall.div dhB
  let zHiB : B := p1b.sub p0a
  let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                (GArb (p1b.sub (dhB.mul zHiB)))).sub
            (GArb p0a)).sub
        (GArb p1b)).div
    (B.two.mul dhB)
  let fIv : B := dOverD.hull fHi.upperBall
  let g0Iv : B := GValEncl p0a p0b
  let g1Iv : B := GValEncl p1a p1b
  let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv)
  let shIv : B := shEnclNonneg p0a p0b p1a p1b
  let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a)
  let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b)
  let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a)
  let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b)
  let pdLo : B := bPdLo.lowerBall
  let pdHi : B := bPdHi.upperBall
  let p1dLo : B := bP1dLo.lowerBall
  let p1dHi : B := bP1dHi.upperBall
  let gpPd : B := GDerivSafe pdLo pdHi
  let gpP1d : B := GDerivSafe p1dLo p1dHi
  let gp0 : B := GDerivSafe p0a p0b
  let gp1 : B := GDerivSafe p1a p1b
  let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv)
  let dP0 : B := (ds2LoB.mul ((dF0.mul ftFac).add (fIv.mul ((B.one.sub alB).mul gp0)))).add
    ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp0.div fourL))))
  let dP1 : B := (ds2LoB.mul ((dF1.mul ftFac).add (fIv.mul (alB.mul gp1)))).sub
    ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp1.div fourL))))
  let rad : B := (dP0.absMax.mul h0).add (dP1.absMax.mul h1)
  let p0mR : ℝ := p0m.mid
  let p1mR : ℝ := p1m.mid
  let h0R : ℝ := max (p0bR - p0mR) (p0mR - p0aR)
  let h1R : ℝ := max (p1bR - p1mR) (p1mR - p1aR)
  let cLamR : ℝ := if dlB.exactEq B.zero = true then 0 else b.lamR * dlR
  let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
    (G_kern ((1 - dhR) * x0 + dhR * x1) +
            G_kern (dhR * x0 + (1 - dhR) * x1) -
          G_kern x0 -
        G_kern x1) /
      (2 * dhR)
  let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0
  let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1
  let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0
  let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * shR x0 x1 ^ 2
  let dOverDR : ℝ := dHiLo / dhR
  change p0aR ≤ p0 ∧ p0 ≤ p0bR at hp0_box
  change p1aR ≤ p1 ∧ p1 ≤ p1bR at hp1_box
  change (pm.lowerBall.sub rad).pos = true at hSubPos
  change 0 < p0aR at hp0a_pos
  change p1bR < 1 at hp1b_lt
  change dhR ≤ 1 at hdh_le1
  change p0aR ≤ p0mR ∧ p0mR ≤ p0bR at hp0m_bds
  change p1aR ≤ p1mR ∧ p1mR ≤ p1bR at hp1m_bds
  change Bmem h0 h0R at hh0_mem
  change Bmem h1 h1R at hh1_mem
  change |p0 - p0mR| ≤ h0R at hp0_dist
  change |p1 - p1mR| ≤ h1R at hp1_dist
  change Bmem pm.lowerBall pmLo at hpmLo_mem
  change ∀ (x : ℝ), Bmem pm x → pmLo ≤ x at hpmLo_le
  change cLamR = if dlB.exactEq B.zero = true then 0 else b.lamR * dlR at hcLamR_def
  change ∀ (x0 x1 : ℝ), FR x0 x1 = D_twoPt x0 x1 dhR / dhR at hFR_eq_D
  change Bmem pm (PR p0mR p1mR) at hpm_mem
  change 0 < dOverDR at hdOverD_pos
  change ∀ (x0 x1 : ℝ),
    p0aR ≤ x0 →
      x0 ≤ p0bR →
        p1aR ≤ x1 →
          x1 ≤ p1bR →
            dOverDR ≤ FR x0 x1 ∧
              Bmem fIv (FR x0 x1) ∧
                Bmem ftFac (SpR x0 x1 + 2 * cLamR * FR x0 x1) ∧
                  Bmem shIv (shR x0 x1) ∧
                    Bmem gp0 (deriv G_kern x0) ∧
                      Bmem gp1 (deriv G_kern x1) ∧
                        Bmem gpPd
                            (deriv G_kern ((1 - dhR) * x0 + dhR * x1)) ∧
                          Bmem gpP1d
                            (deriv G_kern (dhR * x0 + (1 - dhR) * x1)) at hBoxEncl
  change ∀ (x0 : ℝ),
    p0aR ≤ x0 →
      x0 ≤ p0bR →
        ∃ dPx0, HasDerivAt (fun t => PR t p1mR) dPx0 x0 ∧ |dPx0| ≤ dP0M at hx0_partial
  change ∀ (x1 : ℝ),
    p1aR ≤ x1 →
      x1 ≤ p1bR →
        ∃ dPx1, HasDerivAt (fun t => PR p0 t) dPx1 x1 ∧ |dPx1| ≤ dP1M at hx1_partial
  -- Combine both 1D MVT steps with `B.pos (B.sub pm.lowerBall rad) = true`
  have hdP0_nn : 0 ≤ dP0M := by
    obtain ⟨_, _, hbnd⟩ := hx0_partial p0mR hp0m_bds.1 hp0m_bds.2
    exact (abs_nonneg _).trans hbnd
  have hdP1_nn : 0 ≤ dP1M := by
    obtain ⟨_, _, hbnd⟩ := hx1_partial p1mR hp1m_bds.1 hp1m_bds.2
    exact (abs_nonneg _).trans hbnd
  have hstep0 : |PR p0 p1mR - PR p0mR p1mR| ≤ dP0M * h0R :=
    (abs_sub_le_of_exists_hasDerivAt_Icc hp0m_bds hp0_box hdP0_nn hx0_partial).trans
      (mul_le_mul_of_nonneg_left hp0_dist hdP0_nn)
  have hstep1 : |PR p0 p1 - PR p0 p1mR| ≤ dP1M * h1R :=
    (abs_sub_le_of_exists_hasDerivAt_Icc hp1m_bds hp1_box hdP1_nn hx1_partial).trans
      (mul_le_mul_of_nonneg_left hp1_dist hdP1_nn)
  have hpm_lb : pmLo ≤ PR p0mR p1mR := hpmLo_le _ hpm_mem
  have hrad_mem : Bmem rad (dP0M * h0R + dP1M * h1R) :=
    Bmem_add (Bmem_mul hdP0M_mem hh0_mem)
      (Bmem_mul hdP1M_mem hh1_mem)
  have hP_pos : 0 < PR p0 p1 := by
    have hpos := B.pos_sound hSubPos (Bmem_sub hpmLo_mem hrad_mem)
    have htri : PR p0mR p1mR - PR p0 p1 ≤ |PR p0 p1mR - PR p0mR p1mR| + |PR p0 p1 - PR p0 p1mR|
      := by
      linarith [neg_abs_le (PR p0 p1mR - PR p0mR p1mR), neg_abs_le (PR p0 p1 - PR p0 p1mR)]
    linarith
  -- Conclude `TwoPtIneq` from `0 < PR p0 p1`
  have hF_pos : 0 < FR p0 p1 :=
    lt_of_lt_of_le hdOverD_pos (hBoxEncl p0 p1 hp0_box.1 hp0_box.2 hp1_box.1 hp1_box.2).1
  have hF_le : FR p0 p1 ≤ D_twoPt p0 p1 d / d := by
    rw [hFR_eq_D]
    exact D_twoPt_div_d_anti_one (by linarith [hp0_box.1]) hp01 (by linarith [hp1_box.2])
      hd0 hD.d_le_dh hdh_le1
  have hD_pos : 0 < D_twoPt p0 p1 d := by
    have := mul_lt_mul_of_pos_right hF_pos hd0
    have hmul := mul_le_mul_of_nonneg_right hF_le hd0.le
    rw [div_mul_cancel₀ _ hd0.ne'] at hmul
    linarith
  refine ⟨hD_pos.le, ?_⟩
  have hcLam_le : cLamR * FR p0 p1 ≤ b.lamR * D_twoPt p0 p1 d := by
    rw [hcLamR_def]
    split_ifs
    · rw [zero_mul]; positivity
    · by_cases hdl0 : 0 ≤ dlR
      · have h1 : b.lamR * dlR ≤ b.lamR * d := mul_le_mul_of_nonneg_left hD.dl_le_d hlam0.le
        have h2 : (b.lamR * dlR) * FR p0 p1 ≤ (b.lamR * d) * (D_twoPt p0 p1 d / d) :=
          mul_le_mul h1 hF_le hF_pos.le (by positivity)
        have eq : (b.lamR * d) * (D_twoPt p0 p1 d / d) = b.lamR * D_twoPt p0 p1 d := by
          field_simp [hd0.ne']
        rwa [eq] at h2
      · push Not at hdl0
        have hneg : (b.lamR * dlR) * FR p0 p1 < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hlam0 hdl0) hF_pos
        linarith [mul_pos hlam0 hD_pos]
  have hT_le : TR p0 p1 ≤ Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d := by
    unfold TR SpR Spair_twoPt; linarith
  have hprod_pos : 0 < ds2 * (FR p0 p1 * TR p0 p1) := by
    unfold PR at hP_pos
    have : 0 ≤ b.muR * (shR p0 p1) ^ 2 := by positivity
    linarith
  have hT_nn : 0 ≤ TR p0 p1 := by
    by_contra hneg
    push Not at hneg
    have : ds2 * (FR p0 p1 * TR p0 p1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hds2_nn (mul_nonpos_of_nonneg_of_nonpos hF_pos.le hneg.le)
    linarith
  have hupper : ds2 * (FR p0 p1 * TR p0 p1) ≤
      (d / (s_real d) ^ 2) * ((D_twoPt p0 p1 d / d) *
        (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d)) :=
    mul_le_mul hds2_le (mul_le_mul hF_le hT_le hT_nn (by positivity))
      (mul_nonneg hF_pos.le hT_nn) (by positivity)
  have hsh_eq : shR p0 p1 = sh_twoPt p0 p1 := rfl
  have h1 : b.muR * (sh_twoPt p0 p1) ^ 2 ≤
      (d / (s_real d) ^ 2) * ((D_twoPt p0 p1 d / d) *
        (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d)) := by
    unfold PR at hP_pos
    rw [hsh_eq] at hP_pos
    linarith
  have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (s_real d))
  have hlhs : b.muR * (sh_twoPt p0 p1) ^ 2 * (s_real d) ^ 2 =
      b.muR * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 := by ring
  have hrhs : (d / (s_real d) ^ 2) * ((D_twoPt p0 p1 d / d) *
      (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d)) * (s_real d) ^ 2 =
      D_twoPt p0 p1 d * (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) := by
    field_simp [hs_pos.ne', hd0.ne']
  rwa [hlhs, hrhs] at hmul

private theorem centeredBoxValueAndDerivativeBounds
    (b : BandSpec)
    (p0a : B)
    (p0b : B)
    (p1a : B)
    (p1b : B)
    (dlB : B)
    (dhB : B)
    (p0 : ℝ)
    (p1 : ℝ)
    (d : ℝ)
    (hd0 : 0 < d)
    (hp01 : p0 ≤ p1)
    (hD : LeafDBounds dlB dhB d)
    (hal_mem :
      let alB : B := b.al.toB;
      Bmem alB b.alR)
    (hmu_mem :
      let muB : B := b.mu.toB;
      Bmem muB b.muR)
    (hlam_mem :
      let lamB : B := b.lam.toB;
      Bmem lamB b.lamR)
    (hmu0 : 0 < b.muR)
    (hlam0 : 0 < b.lamR)
    (hs_pos : 0 < s_real d)
    (hp0_box :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      p0aR ≤ p0 ∧ p0 ≤ p0bR)
    (hp1_box :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      p1aR ≤ p1 ∧ p1 ≤ p1bR)
    (hp0a_mem :
      let p0aR : ℝ := p0a.lbOf;
      Bmem p0a p0aR)
    (hp0b_mem :
      let p0bR : ℝ := p0b.ubOf;
      Bmem p0b p0bR)
    (hp1a_mem :
      let p1aR : ℝ := p1a.lbOf;
      Bmem p1a p1aR)
    (hp1b_mem :
      let p1bR : ℝ := p1b.ubOf;
      Bmem p1b p1bR)
    (hdl_mem :
      let dlR : ℝ := dlB.lbOf;
      Bmem dlB dlR)
    (hdh_mem :
      let dhR : ℝ := dhB.ubOf;
      Bmem dhB dhR)
    (gpp0 : B)
    (gpp1 : B)
    (dF0 : B)
    (dF1 : B)
    (pdHiR : ℝ)
    (hpdHi_lt1 : pdHiR < 1)
    (p1dHiR : ℝ)
    (hp1dHi_lt1 : p1dHiR < 1)
    (hdOverD_posB :
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      dOverD.pos = true)
    (hpdHi_mem :
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let pdHi : B := bPdHi.upperBall;
      Bmem pdHi pdHiR)
    (hp1dHi_mem :
      let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b);
      let p1dHi : B := bP1dHi.upperBall;
      Bmem p1dHi p1dHiR)
    (hgpp0_mem :
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let pdHi : B := bPdHi.upperBall;
      ∀ (ξ : ℝ),
        Bmem (p0a.hull pdHi) ξ →
          0 < ξ → ξ < 1 → Bmem gpp0 (deriv (deriv G_kern) ξ))
    (hgpp1_mem :
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let p1dLo : B := bP1dLo.lowerBall;
      ∀ (ξ : ℝ),
        Bmem (p1dLo.hull p1b) ξ →
          0 < ξ → ξ < 1 → Bmem gpp1 (deriv (deriv G_kern) ξ))
    (hdF0_mem_of :
      let zPt : B := p1a.sub p0b;
      let zHiB : B := p1b.sub p0a;
      let zIv : B := zPt.hull zHiB;
      let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a);
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b);
      let pdLo : B := bPdLo.lowerBall;
      let pdHi : B := bPdHi.upperBall;
      let p1dLo : B := bP1dLo.lowerBall;
      let p1dHi : B := bP1dHi.upperBall;
      let gpPd : B := GDerivSafe pdLo pdHi;
      let gpP1d : B := GDerivSafe p1dLo p1dHi;
      let gp0 : B := GDerivSafe p0a p0b;
      let dF0Direct : B := ((((B.one.sub dhB).mul gpPd).add (dhB.mul gpP1d)).sub gp0).div
        (B.two.mul dhB);
      let dF0Mvt : B := (((zIv.mul gpp0).add gpP1d).sub gpPd).div B.two;
      ∀ (x : ℝ), Bmem dF0Mvt x → Bmem dF0Direct x → Bmem dF0 x)
    (hdF1_mem_of :
      let zPt : B := p1a.sub p0b;
      let zHiB : B := p1b.sub p0a;
      let zIv : B := zPt.hull zHiB;
      let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a);
      let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b);
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b);
      let pdLo : B := bPdLo.lowerBall;
      let pdHi : B := bPdHi.upperBall;
      let p1dLo : B := bP1dLo.lowerBall;
      let p1dHi : B := bP1dHi.upperBall;
      let gpPd : B := GDerivSafe pdLo pdHi;
      let gpP1d : B := GDerivSafe p1dLo p1dHi;
      let gp1 : B := GDerivSafe p1a p1b;
      let dF1Direct : B := (((dhB.mul gpPd).add ((B.one.sub dhB).mul gpP1d)).sub gp1).div
        (B.two.mul dhB);
      let dF1Mvt : B := (((zIv.neg.mul gpp1).add gpPd).sub gpP1d).div B.two;
      ∀ (x : ℝ), Bmem dF1Mvt x → Bmem dF1Direct x → Bmem dF1 x)
    (hSubPos :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let p0m : B := p0a.midPt p0b;
      let p1m : B := p1a.midPt p1b;
      let h0 : B := (p0b.sub p0m).max (p0m.sub p0a);
      let h1 : B := (p1b.sub p1m).max (p1m.sub p1a);
      let zm : B := p1m.sub p0m;
      let g0m : B := GArb p0m;
      let g1m : B := GArb p1m;
      let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
                g0m).sub
            g1m).div
        (B.two.mul dhB);
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m);
      let tm : B := spm.add (cLam.mul fm);
      let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL));
      let ds2LoB : B := dOverS2Arb dlB;
      let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq);
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let gp0 : B := GDerivSafe p0a p0b;
      let gp1 : B := GDerivSafe p1a p1b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let dP0 : B := (ds2LoB.mul ((dF0.mul ftFac).add (fIv.mul ((B.one.sub alB).mul gp0)))).add
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp0.div fourL))));
      let dP1 : B := (ds2LoB.mul ((dF1.mul ftFac).add (fIv.mul (alB.mul gp1)))).sub
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp1.div fourL))));
      let rad : B := (dP0.absMax.mul h0).add (dP1.absMax.mul h1);
      (pm.lowerBall.sub rad).pos = true)
    (hp_sep :
      let p0bR : ℝ := p0b.ubOf;
      let p1aR : ℝ := p1a.lbOf;
      p0bR < p1aR)
    (hp0a_pos :
      let p0aR : ℝ := p0a.lbOf;
      0 < p0aR)
    (hp1b_lt :
      let p1bR : ℝ := p1b.ubOf;
      p1bR < 1)
    (hdh_pos :
      let dhR : ℝ := dhB.ubOf;
      0 < dhR)
    (hdh_le1 :
      let dhR : ℝ := dhB.ubOf;
      dhR ≤ 1)
    (ds2 : ℝ)
    (hds2_mem : Bmem (dOverS2Arb dlB) ds2)
    (hds2_nn : 0 ≤ ds2)
    (hds2_le : ds2 ≤ d / s_real d ^ 2)
    (hp0m_mem :
      let p0m : B := p0a.midPt p0b;
      let p0mR : ℝ := p0m.mid;
      Bmem p0m p0mR)
    (hp1m_mem :
      let p1m : B := p1a.midPt p1b;
      let p1mR : ℝ := p1m.mid;
      Bmem p1m p1mR)
    (hp0m_bds :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let p0m : B := p0a.midPt p0b;
      let p0mR : ℝ := p0m.mid;
      p0aR ≤ p0mR ∧ p0mR ≤ p0bR)
    (hp1m_bds :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let p1m : B := p1a.midPt p1b;
      let p1mR : ℝ := p1m.mid;
      p1aR ≤ p1mR ∧ p1mR ≤ p1bR)
    (hh0_mem :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let p0m : B := p0a.midPt p0b;
      let h0 : B := (p0b.sub p0m).max (p0m.sub p0a);
      let p0mR : ℝ := p0m.mid;
      let h0R : ℝ := max (p0bR - p0mR) (p0mR - p0aR);
      Bmem h0 h0R)
    (hh1_mem :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let p1m : B := p1a.midPt p1b;
      let h1 : B := (p1b.sub p1m).max (p1m.sub p1a);
      let p1mR : ℝ := p1m.mid;
      let h1R : ℝ := max (p1bR - p1mR) (p1mR - p1aR);
      Bmem h1 h1R)
    (hp0_dist :
      let p0aR : ℝ := p0a.lbOf;
      let p0bR : ℝ := p0b.ubOf;
      let p0m : B := p0a.midPt p0b;
      let p0mR : ℝ := p0m.mid;
      let h0R : ℝ := max (p0bR - p0mR) (p0mR - p0aR);
      |p0 - p0mR| ≤ h0R)
    (hp1_dist :
      let p1aR : ℝ := p1a.lbOf;
      let p1bR : ℝ := p1b.ubOf;
      let p1m : B := p1a.midPt p1b;
      let p1mR : ℝ := p1m.mid;
      let h1R : ℝ := max (p1bR - p1mR) (p1mR - p1aR);
      |p1 - p1mR| ≤ h1R)
    (pdLoR : ℝ)
    (hpdLo_nn : 0 ≤ pdLoR)
    (hpd_lo_val :
      let p0aR : ℝ := p0a.lbOf;
      let p1aR : ℝ := p1a.lbOf;
      let dhR : ℝ := dhB.ubOf;
      pdLoR ≤ (1 - dhR) * p0aR + dhR * p1aR)
    (hpdLo_mem :
      let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a);
      let pdLo : B := bPdLo.lowerBall;
      Bmem pdLo pdLoR)
    (p1dLoR : ℝ)
    (hp1dLo_nn : 0 ≤ p1dLoR)
    (hp1d_lo_val :
      let p0aR : ℝ := p0a.lbOf;
      let p1aR : ℝ := p1a.lbOf;
      let dhR : ℝ := dhB.ubOf;
      p1dLoR ≤ dhR * p0aR + (1 - dhR) * p1aR)
    (hp1dLo_mem :
      let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a);
      let p1dLo : B := bP1dLo.lowerBall;
      Bmem p1dLo p1dLoR)
    (hpd_hi_val :
      let p0bR : ℝ := p0b.ubOf;
      let p1bR : ℝ := p1b.ubOf;
      let dhR : ℝ := dhB.ubOf;
      (1 - dhR) * p0bR + dhR * p1bR ≤ pdHiR)
    (hp1d_hi_val :
      let p0bR : ℝ := p0b.ubOf;
      let p1bR : ℝ := p1b.ubOf;
      let dhR : ℝ := dhB.ubOf;
      dhR * p0bR + (1 - dhR) * p1bR ≤ p1dHiR)
    (dHiLo : ℝ)
    (hdHiLo_mem :
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      Bmem dHiPt.lowerBall dHiLo)
    (hdHiLo_le :
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      ∀ (x : ℝ), Bmem dHiPt x → dHiLo ≤ x)
    (fHiUb : ℝ)
    (hfHiUb_mem :
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      Bmem fHi.upperBall fHiUb)
    (hfHiUb_ge :
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      ∀ (x : ℝ), Bmem fHi x → x ≤ fHiUb)
    (pmLo : ℝ)
    (hpmLo_mem :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let p0m : B := p0a.midPt p0b;
      let p1m : B := p1a.midPt p1b;
      let zm : B := p1m.sub p0m;
      let g0m : B := GArb p0m;
      let g1m : B := GArb p1m;
      let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
                g0m).sub
            g1m).div
        (B.two.mul dhB);
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m);
      let tm : B := spm.add (cLam.mul fm);
      let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL));
      let ds2LoB : B := dOverS2Arb dlB;
      let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq);
      Bmem pm.lowerBall pmLo)
    (hpmLo_le :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let p0m : B := p0a.midPt p0b;
      let p1m : B := p1a.midPt p1b;
      let zm : B := p1m.sub p0m;
      let g0m : B := GArb p0m;
      let g1m : B := GArb p1m;
      let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
                g0m).sub
            g1m).div
        (B.two.mul dhB);
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m);
      let tm : B := spm.add (cLam.mul fm);
      let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL));
      let ds2LoB : B := dOverS2Arb dlB;
      let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq);
      ∀ (x : ℝ), Bmem pm x → pmLo ≤ x)
    (dP0M : ℝ)
    (hdP0M_mem :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let ds2LoB : B := dOverS2Arb dlB;
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let gp0 : B := GDerivSafe p0a p0b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let dP0 : B := (ds2LoB.mul ((dF0.mul ftFac).add (fIv.mul ((B.one.sub alB).mul gp0)))).add
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp0.div fourL))));
      Bmem dP0.absMax dP0M)
    (hdP0M_spec :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let ds2LoB : B := dOverS2Arb dlB;
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let gp0 : B := GDerivSafe p0a p0b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let dP0 : B := (ds2LoB.mul ((dF0.mul ftFac).add (fIv.mul ((B.one.sub alB).mul gp0)))).add
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp0.div fourL))));
      ∀ (x : ℝ), Bmem dP0 x → 0 ≤ dP0M ∧ |x| ≤ dP0M)
    (dP1M : ℝ)
    (hdP1M_mem :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let ds2LoB : B := dOverS2Arb dlB;
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let gp1 : B := GDerivSafe p1a p1b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let dP1 : B := (ds2LoB.mul ((dF1.mul ftFac).add (fIv.mul (alB.mul gp1)))).sub
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp1.div fourL))));
      Bmem dP1.absMax dP1M)
    (hdP1M_spec :
      let alB : B := b.al.toB;
      let muB : B := b.mu.toB;
      let lamB : B := b.lam.toB;
      let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB);
      let ds2LoB : B := dOverS2Arb dlB;
      let zPt : B := p1a.sub p0b;
      let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
                (GArb p0b)).sub
            (GArb p1a)).div
        B.two;
      let dOverD : B := dHiPt.lowerBall.div dhB;
      let zHiB : B := p1b.sub p0a;
      let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                    (GArb (p1b.sub (dhB.mul zHiB)))).sub
                (GArb p0a)).sub
            (GArb p1b)).div
        (B.two.mul dhB);
      let fIv : B := dOverD.hull fHi.upperBall;
      let g0Iv : B := GValEncl p0a p0b;
      let g1Iv : B := GValEncl p1a p1b;
      let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv);
      let shIv : B := shEnclNonneg p0a p0b p1a p1b;
      let gp1 : B := GDerivSafe p1a p1b;
      let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv);
      let dP1 : B := (ds2LoB.mul ((dF1.mul ftFac).add (fIv.mul (alB.mul gp1)))).sub
        ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp1.div fourL))));
      ∀ (x : ℝ), Bmem dP1 x → 0 ≤ dP1M ∧ |x| ≤ dP1M) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  let alB : B := b.al.toB
  let muB : B := b.mu.toB
  let lamB : B := b.lam.toB
  let p0aR : ℝ := p0a.lbOf
  let p0bR : ℝ := p0b.ubOf
  let p1aR : ℝ := p1a.lbOf
  let p1bR : ℝ := p1b.ubOf
  let dlR : ℝ := dlB.lbOf
  let dhR : ℝ := dhB.ubOf
  let p0m : B := p0a.midPt p0b
  let p1m : B := p1a.midPt p1b
  let h0 : B := (p0b.sub p0m).max (p0m.sub p0a)
  let h1 : B := (p1b.sub p1m).max (p1m.sub p1a)
  let zm : B := p1m.sub p0m
  let g0m : B := GArb p0m
  let g1m : B := GArb p1m
  let fm : B := ((((GArb (p0m.add (dhB.mul zm))).add (GArb (p1m.sub (dhB.mul zm)))).sub
            g0m).sub
        g1m).div
    (B.two.mul dhB)
  let cLam : B := bsel (dlB.exactEq B.zero) B.zero (lamB.mul dlB)
  let spm : B := (alB.mul g1m).add ((B.one.sub alB).mul g0m)
  let tm : B := spm.add (cLam.mul fm)
  let shm : B := (p1m.sub (g1m.div fourL)).sub (p0m.sub (g0m.div fourL))
  let ds2LoB : B := dOverS2Arb dlB
  let pm : B := (ds2LoB.mul (fm.mul tm)).sub (muB.mul shm.sq)
  let zPt : B := p1a.sub p0b
  let dHiPt : B := ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
            (GArb p0b)).sub
        (GArb p1a)).div
    B.two
  let dOverD : B := dHiPt.lowerBall.div dhB
  let zHiB : B := p1b.sub p0a
  let zIv : B := zPt.hull zHiB
  let fHi : B := ((((GArb (p0a.add (dhB.mul zHiB))).add
                (GArb (p1b.sub (dhB.mul zHiB)))).sub
            (GArb p0a)).sub
        (GArb p1b)).div
    (B.two.mul dhB)
  let fIv : B := dOverD.hull fHi.upperBall
  let g0Iv : B := GValEncl p0a p0b
  let g1Iv : B := GValEncl p1a p1b
  let spIv : B := (alB.mul g1Iv).add ((B.one.sub alB).mul g0Iv)
  let shIv : B := shEnclNonneg p0a p0b p1a p1b
  let bPdLo : B := ((B.one.sub dhB).mul p0a).add (dhB.mul p1a)
  let bPdHi : B := ((B.one.sub dhB).mul p0b).add (dhB.mul p1b)
  let bP1dLo : B := (dhB.mul p0a).add ((B.one.sub dhB).mul p1a)
  let bP1dHi : B := (dhB.mul p0b).add ((B.one.sub dhB).mul p1b)
  let pdLo : B := bPdLo.lowerBall
  let pdHi : B := bPdHi.upperBall
  let p1dLo : B := bP1dLo.lowerBall
  let p1dHi : B := bP1dHi.upperBall
  let gpPd : B := GDerivSafe pdLo pdHi
  let gpP1d : B := GDerivSafe p1dLo p1dHi
  let gp0 : B := GDerivSafe p0a p0b
  let gp1 : B := GDerivSafe p1a p1b
  let dF0Direct : B := ((((B.one.sub dhB).mul gpPd).add (dhB.mul gpP1d)).sub gp0).div
    (B.two.mul dhB)
  let dF1Direct : B := (((dhB.mul gpPd).add ((B.one.sub dhB).mul gpP1d)).sub gp1).div
    (B.two.mul dhB)
  let dF0Mvt : B := (((zIv.mul gpp0).add gpP1d).sub gpPd).div B.two
  let dF1Mvt : B := (((zIv.neg.mul gpp1).add gpPd).sub gpP1d).div B.two
  let ftFac : B := spIv.add ((B.two.mul cLam).mul fIv)
  let dP0 : B := (ds2LoB.mul ((dF0.mul ftFac).add (fIv.mul ((B.one.sub alB).mul gp0)))).add
    ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp0.div fourL))))
  let dP1 : B := (ds2LoB.mul ((dF1.mul ftFac).add (fIv.mul (alB.mul gp1)))).sub
    ((B.two.mul muB).mul (shIv.mul (B.one.sub (gp1.div fourL))))
  let rad : B := (dP0.absMax.mul h0).add (dP1.absMax.mul h1)
  let p0mR : ℝ := p0m.mid
  let p1mR : ℝ := p1m.mid
  let h0R : ℝ := max (p0bR - p0mR) (p0mR - p0aR)
  let h1R : ℝ := max (p1bR - p1mR) (p1mR - p1aR)
  change p0aR ≤ p0 ∧ p0 ≤ p0bR at hp0_box
  change p1aR ≤ p1 ∧ p1 ≤ p1bR at hp1_box
  change dOverD.pos = true at hdOverD_posB
  change ∀ (ξ : ℝ),
    Bmem (p0a.hull pdHi) ξ →
      0 < ξ → ξ < 1 → Bmem gpp0 (deriv (deriv G_kern) ξ) at hgpp0_mem
  change ∀ (ξ : ℝ),
    Bmem (p1dLo.hull p1b) ξ →
      0 < ξ → ξ < 1 → Bmem gpp1 (deriv (deriv G_kern) ξ) at hgpp1_mem
  change ∀ (x : ℝ), Bmem dF0Mvt x → Bmem dF0Direct x → Bmem dF0 x at hdF0_mem_of
  change ∀ (x : ℝ), Bmem dF1Mvt x → Bmem dF1Direct x → Bmem dF1 x at hdF1_mem_of
  change (pm.lowerBall.sub rad).pos = true at hSubPos
  change p0bR < p1aR at hp_sep
  change 0 < p0aR at hp0a_pos
  change p1bR < 1 at hp1b_lt
  change 0 < dhR at hdh_pos
  change dhR ≤ 1 at hdh_le1
  change p0aR ≤ p0mR ∧ p0mR ≤ p0bR at hp0m_bds
  change p1aR ≤ p1mR ∧ p1mR ≤ p1bR at hp1m_bds
  change |p0 - p0mR| ≤ h0R at hp0_dist
  change |p1 - p1mR| ≤ h1R at hp1_dist
  change pdLoR ≤ (1 - dhR) * p0aR + dhR * p1aR at hpd_lo_val
  change p1dLoR ≤ dhR * p0aR + (1 - dhR) * p1aR at hp1d_lo_val
  change (1 - dhR) * p0bR + dhR * p1bR ≤ pdHiR at hpd_hi_val
  change dhR * p0bR + (1 - dhR) * p1bR ≤ p1dHiR at hp1d_hi_val
  change ∀ (x : ℝ), Bmem dHiPt x → dHiLo ≤ x at hdHiLo_le
  change ∀ (x : ℝ), Bmem fHi x → x ≤ fHiUb at hfHiUb_ge
  change ∀ (x : ℝ), Bmem pm x → pmLo ≤ x at hpmLo_le
  change ∀ (x : ℝ), Bmem dP0 x → 0 ≤ dP0M ∧ |x| ≤ dP0M at hdP0M_spec
  change ∀ (x : ℝ), Bmem dP1 x → 0 ≤ dP1M ∧ |x| ≤ dP1M at hdP1M_spec
  -- Real centered-form functions `FR, SpR, TR, shR, PR` on `[p0aR, p0bR] × [p1aR, p1bR]`
  set cLamR : ℝ := if B.exactEq dlB B.zero then 0 else b.lamR * dlR with hcLamR_def
  have hcLam_mem : Bmem cLam cLamR := by
    dsimp only [cLam, cLamR]
    cases hEq : B.exactEq dlB B.zero
    · rw [bsel_false, ite_eq_right Bool.false_ne_true]
      exact Bmem_mul hlam_mem hdl_mem
    · rw [bsel_true, ite_eq_left rfl]
      exact Bmem_zero
  let FR : ℝ → ℝ → ℝ := fun x0 x1 =>
    (G_kern ((1 - dhR) * x0 + dhR * x1) + G_kern (dhR * x0 + (1 - dhR) * x1) -
      G_kern x0 - G_kern x1) / (2 * dhR)
  let SpR : ℝ → ℝ → ℝ := fun x0 x1 => b.alR * G_kern x1 + (1 - b.alR) * G_kern x0
  let TR : ℝ → ℝ → ℝ := fun x0 x1 => SpR x0 x1 + cLamR * FR x0 x1
  let shR : ℝ → ℝ → ℝ := fun x0 x1 => fSh_real x1 - fSh_real x0
  let PR : ℝ → ℝ → ℝ := fun x0 x1 => ds2 * (FR x0 x1 * TR x0 x1) - b.muR * (shR x0 x1) ^ 2
  have hFR_eq_D : ∀ x0 x1, FR x0 x1 = D_twoPt x0 x1 dhR / dhR := by
    intro x0 x1
    unfold FR D_twoPt
    have a1 : (1 - dhR) * x0 + dhR * x1 = x0 + dhR * (x1 - x0) := by ring
    have a2 : dhR * x0 + (1 - dhR) * x1 = x1 - dhR * (x1 - x0) := by ring
    rw [a1, a2]
    field_simp [hdh_pos.ne']
  -- Midpoint evaluation `Bmem pm (PR p0mR p1mR)`
  have hpm_mem : Bmem pm (PR p0mR p1mR) := by
    exact centeredMidpointEnclosure b p0a p0b p1a p1b dlB dhB p0 p1 hal_mem hmu_mem hp0_box
      hp1_box hdh_mem hp_sep hp0a_pos hp1b_lt hdh_pos hdh_le1 ds2 hds2_mem hp0m_mem hp1m_mem
      hp0m_bds hp1m_bds hcLam_mem
  -- Corner enclosures `dOverD` and `fHi` for `fIv`
  have hdHiPt_mem : Bmem dHiPt (D_twoPt p0bR p1aR dhR) := by
    have hzPt_mem : Bmem zPt (p1aR - p0bR) := Bmem_sub hp1a_mem hp0b_mem
    have hst := step_in_Icc p0bR p1aR hdh_pos.le hdh_le1
      ⟨by linarith [hp0_box.1, hp0_box.2], by linarith [hp1_box.1, hp1_box.2]⟩
      ⟨by linarith [hp0_box.1, hp0_box.2], by linarith [hp1_box.1, hp1_box.2]⟩
    have hq0_mem : Bmem (GArb (B.add p0b (B.mul dhB zPt))) (G_kern (p0bR + dhR * (p1aR - p0bR)))
      :=
      Bmem_GArb (Bmem_add hp0b_mem (Bmem_mul hdh_mem hzPt_mem)) hst.1.1 hst.1.2
    have hq1_mem : Bmem (GArb (B.sub p1a (B.mul dhB zPt))) (G_kern (p1aR - dhR * (p1aR - p0bR)))
      :=
      Bmem_GArb (Bmem_sub hp1a_mem (Bmem_mul hdh_mem hzPt_mem)) hst.2.1 hst.2.2
    exact Bmem_div (Bmem_sub (Bmem_sub (Bmem_add hq0_mem hq1_mem)
      (Bmem_GArb hp0b_mem (by linarith [hp0_box.1, hp0_box.2]) (by linarith [hp1_box.1,
        hp1_box.2])))
      (Bmem_GArb hp1a_mem (by linarith [hp0_box.1, hp0_box.2]) (by linarith [hp1_box.1,
        hp1_box.2]))) Bmem_two
  set dOverDR := dHiLo / dhR
  have hdOverD_mem : Bmem dOverD dOverDR := Bmem_div hdHiLo_mem hdh_mem
  have hdOverD_pos : 0 < dOverDR := B.pos_sound hdOverD_posB hdOverD_mem
  have hdHiPt_lb : dHiLo ≤ D_twoPt p0bR p1aR dhR := hdHiLo_le _ hdHiPt_mem
  have hfHi_mem : Bmem fHi (D_twoPt p0aR p1bR dhR / dhR) := by
    have hzHi_mem : Bmem zHiB (p1bR - p0aR) := Bmem_sub hp1b_mem hp0a_mem
    have hst := step_in_Icc p0aR p1bR hdh_pos.le hdh_le1
      ⟨hp0a_pos.le, by linarith [hp0_box.1, hp0_box.2]⟩
      ⟨by linarith [hp1_box.1, hp1_box.2], hp1b_lt.le⟩
    have hq0_mem : Bmem (GArb (B.add p0a (B.mul dhB zHiB))) (G_kern (p0aR + dhR * (p1bR - p0aR)))
      :=
      Bmem_GArb (Bmem_add hp0a_mem (Bmem_mul hdh_mem hzHi_mem)) hst.1.1 hst.1.2
    have hq1_mem : Bmem (GArb (B.sub p1b (B.mul dhB zHiB))) (G_kern (p1bR - dhR * (p1bR - p0aR)))
      :=
      Bmem_GArb (Bmem_sub hp1b_mem (Bmem_mul hdh_mem hzHi_mem)) hst.2.1 hst.2.2
    have eq : (G_kern (p0aR + dhR * (p1bR - p0aR)) + G_kern (p1bR - dhR * (p1bR - p0aR)) -
        G_kern p0aR - G_kern p1bR) / (2 * dhR) = D_twoPt p0aR p1bR dhR / dhR := by
      unfold D_twoPt; field_simp [hdh_pos.ne']
    exact eq ▸ Bmem_div (Bmem_sub (Bmem_sub (Bmem_add hq0_mem hq1_mem)
      (Bmem_GArb hp0a_mem hp0a_pos.le (by linarith [hp0_box.1, hp0_box.2])))
      (Bmem_GArb hp1b_mem (by linarith [hp1_box.1, hp1_box.2]) hp1b_lt.le))
      (Bmem_mul Bmem_two hdh_mem)
  have hfHi_ub : D_twoPt p0aR p1bR dhR / dhR ≤ fHiUb := hfHiUb_ge _ hfHi_mem
  -- Uniform enclosures over `(x0, x1) ∈ [p0aR, p0bR] × [p1aR, p1bR]`
  have hBoxEncl : ∀ x0 x1, p0aR ≤ x0 → x0 ≤ p0bR → p1aR ≤ x1 → x1 ≤ p1bR →
      dOverDR ≤ FR x0 x1 ∧
      Bmem fIv (FR x0 x1) ∧
      Bmem ftFac (SpR x0 x1 + 2 * cLamR * FR x0 x1) ∧
      Bmem shIv (shR x0 x1) ∧
      Bmem gp0 (deriv G_kern x0) ∧
      Bmem gp1 (deriv G_kern x1) ∧
      Bmem gpPd (deriv G_kern ((1 - dhR) * x0 + dhR * x1)) ∧
      Bmem gpP1d (deriv G_kern (dhR * x0 + (1 - dhR) * x1)) := by
    exact centeredBoxEnclosures b p0a p0b p1a p1b dlB dhB p0 p1 hal_mem hp0_box hp1_box hp0a_mem
      hp0b_mem hp1a_mem hp1b_mem pdHiR hpdHi_lt1 p1dHiR hp1dHi_lt1 hpdHi_mem hp1dHi_mem hp_sep
      hp0a_pos hp1b_lt hdh_pos hdh_le1 pdLoR hpdLo_nn hpd_lo_val hpdLo_mem p1dLoR hp1dLo_nn
      hp1d_lo_val hp1dLo_mem hpd_hi_val hp1d_hi_val dHiLo fHiUb hfHiUb_mem hcLam_mem hFR_eq_D
      hdOverD_mem hdHiPt_lb hfHi_ub
  -- Step 1: 1D MVT in `x0` from `p0mR` to `p0` at fixed `p1mR`
  have hx0_partial : ∀ x0, p0aR ≤ x0 → x0 ≤ p0bR →
      ∃ dPx0 : ℝ, HasDerivAt (fun t => PR t p1mR) dPx0 x0 ∧ |dPx0| ≤ dP0M := by
    exact centeredFirstDerivativeBound b p0a p0b p1a p1b dlB dhB p0 p1 hal_mem hmu_mem hp0_box
      hp1_box hp0a_mem hp0b_mem hp1a_mem hp1b_mem hdh_mem gpp0 dF0 pdHiR hpdHi_mem hgpp0_mem
      hdF0_mem_of hp_sep hp0a_pos hp1b_lt hdh_pos hdh_le1 ds2 hds2_mem hp1m_bds hpd_hi_val dHiLo
      dP0M hdP0M_spec hBoxEncl
  -- Step 2: 1D MVT in `x1` from `p1mR` to `p1` at fixed `p0`
  have hx1_partial : ∀ x1, p1aR ≤ x1 → x1 ≤ p1bR →
      ∃ dPx1 : ℝ, HasDerivAt (fun t => PR p0 t) dPx1 x1 ∧ |dPx1| ≤ dP1M := by
    exact centeredSecondDerivativeBound b p0a p0b p1a p1b dlB dhB p0 p1 hal_mem hmu_mem hp0_box
      hp1_box hp0a_mem hp0b_mem hp1a_mem hp1b_mem hdh_mem gpp1 dF1 hgpp1_mem hdF1_mem_of hp_sep
      hp0a_pos hp1b_lt hdh_pos hdh_le1 ds2 hds2_mem p1dLoR hp1d_lo_val hp1dLo_mem dHiLo dP1M
      hdP1M_spec hBoxEncl
  exact centeredLeafFinalComparison b p0a p0b p1a p1b dlB dhB p0 p1 d hd0 hp01 hD hmu0 hlam0
    hs_pos hp0_box hp1_box dF0 dF1 hSubPos hp0a_pos hp1b_lt hdh_le1 ds2 hds2_nn hds2_le hp0m_bds
    hp1m_bds hh0_mem hh1_mem hp0_dist hp1_dist dHiLo pmLo hpmLo_mem hpmLo_le dP0M hdP0M_mem dP1M
    hdP1M_mem hcLamR_def hFR_eq_D hpm_mem hdOverD_pos hBoxEncl hx0_partial hx1_partial

private theorem centeredLeafComparisonFromChecker (b : BandSpec) (p0a p0b p1a p1b dlB dhB : B)
    (p0 p1 d : ℝ) (hd0 : 0 < d) (hp01 : p0 ≤ p1) (hEx0 : ExactPt p0a ∧ ExactPt p0b)
    (hEx1 : ExactPt p1a ∧ ExactPt p1b) (hD : LeafDBounds dlB dhB d) :
    let alB : B := b.al.toB;
    let muB : B := b.mu.toB;
    let lamB : B := b.lam.toB;
    ∀ (_hal_mem : Bmem alB b.alR),
    ∀ (_hmu_mem : Bmem muB b.muR),
    ∀ (_hlam_mem : Bmem lamB b.lamR),
    ∀ (_hmu0 : 0 < b.muR),
    ∀ (_hlam0 : 0 < b.lamR),
    ∀ (_hs_pos : 0 < s_real d),
    let p0aR : ℝ := p0a.lbOf;
    let p0bR : ℝ := p0b.ubOf;
    let p1aR : ℝ := p1a.lbOf;
    let p1bR : ℝ := p1b.ubOf;
    let dlR : ℝ := dlB.lbOf;
    let dhR : ℝ := dhB.ubOf;
    ∀ (_hp0_box : p0aR ≤ p0 ∧ p0 ≤ p0bR),
    ∀ (_hp1_box : p1aR ≤ p1 ∧ p1 ≤ p1bR),
    ∀ (_hp0a_mem : Bmem p0a p0aR),
    ∀ (_hp0b_mem : Bmem p0b p0bR),
    ∀ (_hp1a_mem : Bmem p1a p1aR),
    ∀ (_hp1b_mem : Bmem p1b p1bR),
    ∀ (_hdl_mem : Bmem dlB dlR),
    ∀ (_hdh_mem : Bmem dhB dhR),
    ∀ (_hEval : checkReg4bLeaf alB muB lamB p0a p0b p1a p1b dlB dhB 3 = true),
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  intro alB muB lamB hal_mem hmu_mem hlam_mem hmu0 hlam0 hs_pos p0aR p0bR p1aR p1bR dlR dhR
    hp0_box hp1_box hp0a_mem hp0b_mem hp1a_mem hp1b_mem hdl_mem hdh_mem hEval
  -- `tag == 3`: 1st-order centered form on `P(x0, x1)`
  obtain ⟨hGuard, hEval1⟩ := ite_true_else_false hEval
  clear hEval
  obtain ⟨hPmPos, hEval2⟩ := ite_true_else_false hEval1
  clear hEval1
  obtain ⟨hdOverD_posB, hSubPos0⟩ := band_eq_true_iff.mp hEval2
  clear hEval2
  obtain ⟨gpp0, gpp1, dF0, dF1,
    ⟨pdHiR, hpdHi_mem, hpdHi_lt1, hpdHi_ge⟩,
    ⟨p1dHiR, hp1dHi_mem, hp1dHi_lt1, hp1dHi_ge⟩,
    hgpp0_mem, hgpp1_mem, hdF0_mem_of, hdF1_mem_of, hSubPos⟩ :=
    unpack_tag3_subPos hSubPos0
  clear hSubPos0
  let p0m := B.midPt p0a p0b
  let p1m := B.midPt p1a p1b
  let h0 := B.max (B.sub p0b p0m) (B.sub p0m p0a)
  let h1 := B.max (B.sub p1b p1m) (B.sub p1m p1a)
  let zm := B.sub p1m p0m
  let g0m := GArb p0m
  let g1m := GArb p1m
  let fm := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dhB zm)))
    (GArb (B.sub p1m (B.mul dhB zm)))) g0m) g1m) (B.mul B.two dhB)
  let cLam := bsel (B.exactEq dlB B.zero) B.zero (B.mul lamB dlB)
  let spm := B.add (B.mul alB g1m) (B.mul (B.sub B.one alB) g0m)
  let tm := B.add spm (B.mul cLam fm)
  let shm := B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))
  let ds2LoB := dOverS2Arb dlB
  let pm := B.sub (B.mul ds2LoB (B.mul fm tm)) (B.mul muB (B.sq shm))
  let zPt := B.sub p1a p0b
  let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
    (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
  let dOverD := B.div dHiPt.lowerBall dhB
  let zHiB := B.sub p1b p0a
  let zIv := B.hull zPt zHiB
  let fHi := B.div (B.sub (B.sub (B.add (GArb (B.add p0a (B.mul dhB zHiB)))
    (GArb (B.sub p1b (B.mul dhB zHiB)))) (GArb p0a)) (GArb p1b)) (B.mul B.two dhB)
  let fIv := B.hull dOverD fHi.upperBall
  let g0Iv := GValEncl p0a p0b
  let g1Iv := GValEncl p1a p1b
  let spIv := B.add (B.mul alB g1Iv) (B.mul (B.sub B.one alB) g0Iv)
  let shIv := shEnclNonneg p0a p0b p1a p1b
  let bPdLo := B.add (B.mul (B.sub B.one dhB) p0a) (B.mul dhB p1a)
  let bPdHi := B.add (B.mul (B.sub B.one dhB) p0b) (B.mul dhB p1b)
  let bP1dLo := B.add (B.mul dhB p0a) (B.mul (B.sub B.one dhB) p1a)
  let bP1dHi := B.add (B.mul dhB p0b) (B.mul (B.sub B.one dhB) p1b)
  let pdLo := bPdLo.lowerBall
  let pdHi := bPdHi.upperBall
  let p1dLo := bP1dLo.lowerBall
  let p1dHi := bP1dHi.upperBall
  let gpPd := GDerivSafe pdLo pdHi
  let gpP1d := GDerivSafe p1dLo p1dHi
  let gp0 := GDerivSafe p0a p0b
  let gp1 := GDerivSafe p1a p1b
  let dF0Direct := B.div (B.sub (B.add (B.mul (B.sub B.one dhB) gpPd) (B.mul dhB gpP1d)) gp0)
    (B.mul B.two dhB)
  let dF1Direct := B.div (B.sub (B.add (B.mul dhB gpPd) (B.mul (B.sub B.one dhB) gpP1d)) gp1)
    (B.mul B.two dhB)
  let dF0Mvt := B.div (B.sub (B.add (B.mul zIv gpp0) gpP1d) gpPd) B.two
  let dF1Mvt := B.div (B.sub (B.add (B.mul (B.neg zIv) gpp1) gpPd) gpP1d) B.two
  let ftFac := B.add spIv (B.mul (B.mul B.two cLam) fIv)
  let dP0 := B.add (B.mul ds2LoB (B.add (B.mul dF0 ftFac) (B.mul fIv (B.mul (B.sub B.one alB)
    gp0))))
    (B.mul (B.mul B.two muB) (B.mul shIv (B.sub B.one (B.div gp0 fourL))))
  let dP1 := B.sub (B.mul ds2LoB (B.add (B.mul dF1 ftFac) (B.mul fIv (B.mul alB gp1))))
    (B.mul (B.mul B.two muB) (B.mul shIv (B.sub B.one (B.div gp1 fourL))))
  let rad := B.add (B.mul dP0.absMax h0) (B.mul dP1.absMax h1)
  change B.pos pm = true at hPmPos
  change B.pos dOverD = true at hdOverD_posB
  change Bmem pdHi pdHiR at hpdHi_mem
  change ∀ v : ℝ, Bin bPdHi v → v ≤ pdHiR at hpdHi_ge
  change Bmem p1dHi p1dHiR at hp1dHi_mem
  change ∀ v : ℝ, Bin bP1dHi v → v ≤ p1dHiR at hp1dHi_ge
  change ∀ ξ : ℝ, Bmem (B.hull p0a pdHi) ξ → 0 < ξ → ξ < 1 → Bmem gpp0 (deriv (deriv G_kern) ξ)
    at hgpp0_mem
  change ∀ ξ : ℝ, Bmem (B.hull p1dLo p1b) ξ → 0 < ξ → ξ < 1 → Bmem gpp1 (deriv (deriv G_kern) ξ)
    at hgpp1_mem
  change ∀ x : ℝ, Bmem dF0Mvt x → Bmem dF0Direct x → Bmem dF0 x at hdF0_mem_of
  change ∀ x : ℝ, Bmem dF1Mvt x → Bmem dF1Direct x → Bmem dF1 x at hdF1_mem_of
  change B.pos (B.sub pm.lowerBall rad) = true at hSubPos
  obtain ⟨hp_sepB, hG1⟩ := band_eq_true_iff.mp hGuard
  obtain ⟨hp0a_posB, hG2⟩ := band_eq_true_iff.mp hG1
  obtain ⟨hp1b_ltB, hdh_posB⟩ := band_eq_true_iff.mp hG2
  have hp_sep : p0bR < p1aR := B.lt_sound hp_sepB hp0b_mem hp1a_mem
  have hp0a_pos : 0 < p0aR := B.pos_sound hp0a_posB hp0a_mem
  have hp1b_lt : p1bR < 1 := B.lt_sound hp1b_ltB hp1b_mem Bmem_one
  have hdh_pos : 0 < dhR := hD.dh_pos
  have hdh_le1 : dhR ≤ 1 := by linarith [hD.dh_le]
  obtain ⟨ds2, hds2_mem, hds2_nn, hds2_le⟩ := hD.mem_dOverS2
  set p0mR := p0m.mid
  set p1mR := p1m.mid
  have hp0m_mem : Bmem p0m p0mR := Bmem_mid p0m
  have hp1m_mem : Bmem p1m p1mR := Bmem_mid p1m
  have hp0m_bds : p0aR ≤ p0mR ∧ p0mR ≤ p0bR := hEx0.1.midPt_bounds hEx0.2 hp0_box.1 hp0_box.2
  have hp1m_bds : p1aR ≤ p1mR ∧ p1mR ≤ p1bR := hEx1.1.midPt_bounds hEx1.2 hp1_box.1 hp1_box.2
  set h0R := max (p0bR - p0mR) (p0mR - p0aR)
  set h1R := max (p1bR - p1mR) (p1mR - p1aR)
  have hh0_mem : Bmem h0 h0R := Bmem_max (Bmem_sub hp0b_mem hp0m_mem) (Bmem_sub hp0m_mem hp0a_mem)
  have hh1_mem : Bmem h1 h1R := Bmem_max (Bmem_sub hp1b_mem hp1m_mem) (Bmem_sub hp1m_mem hp1a_mem)
  have hp0_dist : |p0 - p0mR| ≤ h0R := by
    rw [abs_le]
    exact ⟨by linarith [hp0_box.1, le_max_right (p0bR - p0mR) (p0mR - p0aR)],
           by linarith [hp0_box.2, le_max_left (p0bR - p0mR) (p0mR - p0aR)]⟩
  have hp1_dist : |p1 - p1mR| ≤ h1R := by
    rw [abs_le]
    exact ⟨by linarith [hp1_box.1, le_max_right (p1bR - p1mR) (p1mR - p1aR)],
           by linarith [hp1_box.2, le_max_left (p1bR - p1mR) (p1mR - p1aR)]⟩
  -- Extract `.ok = true` flags
  have hdHiPt_ok : dHiPt.ok = true := ok_of_pos_div_lowerBall hdOverD_posB
  obtain ⟨hpmLbOk, hradOk⟩ := B.sub_ok (B.pos_ok hSubPos)
  have hpmOk : pm.ok = true := B.lowerBall_ok hpmLbOk
  obtain ⟨hc0Ok, hc1Ok⟩ := B.add_ok hradOk
  have hdP0Ok : dP0.ok = true := B.absMax_ok (B.mul_ok hc0Ok).1
  have hdP1Ok : dP1.ok = true := B.absMax_ok (B.mul_ok hc1Ok).1
  have hfIvOk : fIv.ok = true :=
    (B.mul_ok (B.add_ok (B.mul_ok (B.add_ok hdP0Ok).1).2).2).1
  have hfHiOk : fHi.ok = true := B.upperBall_ok (B.hull_ok hfIvOk).2
  have hbPdLo_ok :=
    add_ok_of (mul_ok_of (sub_ok_of (a := B.one) rfl hD.exact_dh.2) hEx0.1.2) (mul_ok_of
      hD.exact_dh.2 hEx1.1.2)
  have hbPdHi_ok :=
    add_ok_of (mul_ok_of (sub_ok_of (a := B.one) rfl hD.exact_dh.2) hEx0.2.2) (mul_ok_of
      hD.exact_dh.2 hEx1.2.2)
  have hbP1dLo_ok :=
    add_ok_of (mul_ok_of hD.exact_dh.2 hEx0.1.2) (mul_ok_of (sub_ok_of (a := B.one) rfl
      hD.exact_dh.2) hEx1.1.2)
  have hbP1dHi_ok :=
    add_ok_of (mul_ok_of hD.exact_dh.2 hEx0.2.2) (mul_ok_of (sub_ok_of (a := B.one) rfl
      hD.exact_dh.2) hEx1.2.2)
  -- Wrap all `B` endpoints into opaque `ℝ` witnesses so `linarith` never unfolds `B` terms
  have hdh_lb_nn : 0 ≤ dhB.lbOf := by rw [hD.exact_dh.lbOf_eq_ubOf]; exact hdh_pos.le
  have hom_dh_nn : 0 ≤ (B.sub B.one dhB).lbOf := lbOf_one_sub_nonneg hD.exact_dh hdh_le1
  have hp0a_lb_nn : 0 ≤ p0a.lbOf := hp0a_pos.le
  have hp1a_lb_nn : 0 ≤ p1a.lbOf := by change 0 ≤ p1aR; linarith
  obtain ⟨pdLoR, hpdLo_mem, hpdLo_nn, hpd_lo_val⟩ :=
    exists_conv_lbOf hom_dh_nn hdh_lb_nn hp0a_lb_nn hp1a_lb_nn
      (Bmem_sub Bmem_one hdh_mem) hdh_mem hp0a_mem hp1a_mem hbPdLo_ok
  change Bmem pdLo pdLoR at hpdLo_mem
  obtain ⟨p1dLoR, hp1dLo_mem, hp1dLo_nn, hp1d_lo_val⟩ :=
    exists_conv_lbOf hdh_lb_nn hom_dh_nn hp0a_lb_nn hp1a_lb_nn
      hdh_mem (Bmem_sub Bmem_one hdh_mem) hp0a_mem hp1a_mem hbP1dLo_ok
  change Bmem p1dLo p1dLoR at hp1dLo_mem
  have hpd_hi_val : (1 - dhR) * p0bR + dhR * p1bR ≤ pdHiR :=
    hpdHi_ge _ (Bmem_add (Bmem_mul (Bmem_sub Bmem_one hdh_mem) hp0b_mem) (Bmem_mul hdh_mem
      hp1b_mem) hbPdHi_ok)
  have hp1d_hi_val : dhR * p0bR + (1 - dhR) * p1bR ≤ p1dHiR :=
    hp1dHi_ge _ (Bmem_add (Bmem_mul hdh_mem hp0b_mem) (Bmem_mul (Bmem_sub Bmem_one hdh_mem)
      hp1b_mem) hbP1dHi_ok)
  obtain ⟨dHiLo, hdHiLo_mem, hdHiLo_le⟩ := exists_lbOf hdHiPt_ok
  obtain ⟨fHiUb, hfHiUb_mem, hfHiUb_ge⟩ := exists_ubOf hfHiOk
  obtain ⟨pmLo, hpmLo_mem, hpmLo_le⟩ := exists_lbOf hpmOk
  obtain ⟨dP0M, hdP0M_mem, hdP0M_spec⟩ := exists_absMax_bound hdP0Ok
  obtain ⟨dP1M, hdP1M_mem, hdP1M_spec⟩ := exists_absMax_bound hdP1Ok
  exact centeredBoxValueAndDerivativeBounds b p0a p0b p1a p1b dlB dhB p0 p1 d hd0 hp01 hD hal_mem
    hmu_mem hlam_mem hmu0 hlam0 hs_pos hp0_box hp1_box hp0a_mem hp0b_mem hp1a_mem hp1b_mem
    hdl_mem hdh_mem gpp0 gpp1 dF0 dF1 pdHiR hpdHi_lt1 p1dHiR hp1dHi_lt1 hdOverD_posB hpdHi_mem
    hp1dHi_mem hgpp0_mem hgpp1_mem hdF0_mem_of hdF1_mem_of hSubPos hp_sep hp0a_pos hp1b_lt
    hdh_pos hdh_le1 ds2 hds2_mem hds2_nn hds2_le hp0m_mem hp1m_mem hp0m_bds hp1m_bds hh0_mem
    hh1_mem hp0_dist hp1_dist pdLoR hpdLo_nn hpd_lo_val hpdLo_mem p1dLoR hp1dLo_nn hp1d_lo_val
    hp1dLo_mem hpd_hi_val hp1d_hi_val dHiLo hdHiLo_mem hdHiLo_le fHiUb hfHiUb_mem hfHiUb_ge pmLo
    hpmLo_mem hpmLo_le dP0M hdP0M_mem hdP0M_spec dP1M hdP1M_mem hdP1M_spec

theorem checkReg4bLeaf_sound {b : BandSpec} (hb : b.Valid)
    {p0a p0b p1a p1b dlB dhB : B} {tag : Nat} {p0 p1 d : ℝ}
    (hd0 : 0 < d) (hp01 : p0 ≤ p1)
    (h4a_done : ∀ q0 q1 : ℝ,
      (let m := (q0 + q1) / 2
       let z := q1 - q0
       0 ≤ z ∧ (
         (3 / 1024 ≤ m ∧ m ≤ 1 / 32 ∧ z ≤ 1 / 512) ∨
         (1 / 32 ≤ m ∧ m ≤ 1 / 8 ∧ z ≤ 1 / 128) ∨
         (1 / 8 ≤ m ∧ m ≤ 7 / 8 ∧ z ≤ 1 / 16) ∨
         (7 / 8 ≤ m ∧ m ≤ 31 / 32 ∧ z ≤ 1 / 128) ∨
         (31 / 32 ≤ m ∧ m ≤ 1009 / 1024 ∧ z ≤ 1 / 512))) →
      TwoPtIneq b.alR b.muR b.lamR q0 q1 d)
    (hEx0 : ExactPt p0a ∧ ExactPt p0b)
    (hEx1 : ExactPt p1a ∧ ExactPt p1b)
    (hD : LeafDBounds dlB dhB d)
    (hEval : checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB p0a p0b p1a p1b dlB dhB tag = true)
    (hBox : Box3 p0a p0b p1a p1b dlB dhB p0 p1 d) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  set alB := b.al.toB
  set muB := b.mu.toB
  set lamB := b.lam.toB
  have hal_mem : Bmem alB b.alR := Bmem_RatPair_toB b.al
  have hmu_mem : Bmem muB b.muR := Bmem_RatPair_toB b.mu
  have hlam_mem : Bmem lamB b.lamR := Bmem_RatPair_toB b.lam
  have hal0 : 0 < b.alR := by linarith [hb.al_gt_half]
  have hal1 : 0 < 1 - b.alR := by linarith [hb.al_lt_one]
  have hmu0 : 0 < b.muR := hb.mu_pos
  have hlam0 : 0 < b.lamR := lt_trans hb.mu_pos hb.mu_lt_lam
  have h4cL_pos : 0 < 4 * cL_real := by unfold cL_real; norm_num
  have hs_pos : 0 < s_real d := s_real_pos hd0 (by linarith [hD.d_le_dh, hD.dh_le])
  set p0aR := p0a.lbOf
  set p0bR := p0b.ubOf
  set p1aR := p1a.lbOf
  set p1bR := p1b.ubOf
  set dlR := dlB.lbOf
  set dhR := dhB.ubOf
  have hp0_box : p0aR ≤ p0 ∧ p0 ≤ p0bR := hBox.1
  have hp1_box : p1aR ≤ p1 ∧ p1 ≤ p1bR := hBox.2.1
  have hp0a_mem : Bmem p0a p0aR := Bmem_lbOf p0a
  have hp0b_mem : Bmem p0b p0bR := Bmem_ubOf p0b
  have hp1a_mem : Bmem p1a p1aR := Bmem_lbOf p1a
  have hp1b_mem : Bmem p1b p1bR := Bmem_ubOf p1b
  have hdl_mem : Bmem dlB dlR := Bmem_lbOf dlB
  have hdh_mem : Bmem dhB dhR := Bmem_ubOf dhB
  match tag with
  | 0 =>
    -- `tag == 0`: `B.le p1b p0a = true` -> `p0 = p1`
    change B.le p1b p0a = true at hEval
    have hle : p1bR ≤ p0aR := B.le_sound hEval hp1b_mem hp0a_mem
    have heq : p1 = p0 := by linarith [hp0_box.1, hp1_box.2]
    exact heq ▸ twoPtIneq_diag b.alR b.muR b.lamR p0 d
  | 1 =>
    -- `tag == 1`: pruned into Region 4a's 5 strips
    let zMaxBox := B.sub p1b p0a
    let mMinBox := B.div (B.add p0a p1a) B.two
    let mMaxBox := B.div (B.add p0b p1b) B.two
    have hzMax_mem : Bmem zMaxBox (p1bR - p0aR) := Bmem_sub hp1b_mem hp0a_mem
    have hmMin_mem : Bmem mMinBox ((p0aR + p1aR) / 2) :=
      Bmem_div (Bmem_add hp0a_mem hp1a_mem) Bmem_two
    have hmMax_mem : Bmem mMaxBox ((p0bR + p1bR) / 2) :=
      Bmem_div (Bmem_add hp0b_mem hp1b_mem) Bmem_two
    set m := (p0 + p1) / 2 with hm_def
    set z := p1 - p0 with hz_def
    have hz_nn : 0 ≤ z := by linarith
    have hm_lo : (p0aR + p1aR) / 2 ≤ m := by linarith [hp0_box.1, hp1_box.1]
    have hm_hi : m ≤ (p0bR + p1bR) / 2 := by linarith [hp0_box.2, hp1_box.2]
    have hz_hi : z ≤ p1bR - p0aR := by linarith [hp0_box.1, hp1_box.2]
    apply h4a_done p0 p1
    refine ⟨hz_nn, ?_⟩
    change bor (band (B.le (B.ofRat 1 8) mMinBox) (band (B.le mMaxBox (B.ofRat 7 8)) (B.le zMaxBox
      (B.ofRat 1 16))))
      (bor (band (B.le (B.ofRat 1 32) mMinBox) (band (B.le mMaxBox (B.ofRat 31 32)) (B.le zMaxBox
        (B.ofRat 1 128))))
        (band (B.le (B.ofRat 3 1024) mMinBox) (band (B.le mMaxBox (B.ofRat 1009 1024)) (B.le
          zMaxBox (B.ofRat 1 512))))) = true at hEval
    have hBor := hEval
    clear hEval
    rcases bor_eq_true_iff.mp hBor with hMid | hRest
    · obtain ⟨h1, h23⟩ := band_eq_true_iff.mp hMid
      obtain ⟨h2, h3⟩ := band_eq_true_iff.mp h23
      have hm1 : 1 / 8 ≤ (p0aR + p1aR) / 2 := B.le_sound h1 (by simpa using Bmem_ofRat 1 8)
        hmMin_mem
      have hm2 : (p0bR + p1bR) / 2 ≤ 7 / 8 :=
        B.le_sound h2 hmMax_mem (by simpa using Bmem_ofRat 7 8)
      have hz1 : p1bR - p0aR ≤ 1 / 16 := B.le_sound h3 hzMax_mem (by simpa using Bmem_ofRat 1 16)
      exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    · rcases bor_eq_true_iff.mp hRest with hHi | hSm
      · obtain ⟨h1, h23⟩ := band_eq_true_iff.mp hHi
        obtain ⟨h2, h3⟩ := band_eq_true_iff.mp h23
        have hm1 : 1 / 32 ≤ (p0aR + p1aR) / 2 := B.le_sound h1 (by simpa using Bmem_ofRat 1 32)
          hmMin_mem
        have hm2 : (p0bR + p1bR) / 2 ≤ 31 / 32 :=
          B.le_sound h2 hmMax_mem (by simpa using Bmem_ofRat 31 32)
        have hz1 : p1bR - p0aR ≤ 1 / 128 :=
          B.le_sound h3 hzMax_mem (by simpa using Bmem_ofRat 1 128)
        by_cases hc1 : m ≤ 1 / 8
        · exact Or.inr (Or.inl ⟨by linarith, hc1, by linarith⟩)
        · by_cases hc2 : m ≤ 7 / 8
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hc2, by linarith⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
      · obtain ⟨h1, h23⟩ := band_eq_true_iff.mp hSm
        obtain ⟨h2, h3⟩ := band_eq_true_iff.mp h23
        have hm1 : 3 / 1024 ≤ (p0aR + p1aR) / 2 := B.le_sound h1 (by simpa using Bmem_ofRat 3 1024)
          hmMin_mem
        have hm2 : (p0bR + p1bR) / 2 ≤ 1009 / 1024 :=
          B.le_sound h2 hmMax_mem (by simpa using Bmem_ofRat 1009 1024)
        have hz1 : p1bR - p0aR ≤ 1 / 512 :=
          B.le_sound h3 hzMax_mem (by simpa using Bmem_ofRat 1 512)
        by_cases hc0 : m ≤ 1 / 32
        · exact Or.inl ⟨by linarith, hc0, by linarith⟩
        · by_cases hc1 : m ≤ 1 / 8
          · exact Or.inr (Or.inl ⟨by linarith, hc1, by linarith⟩)
          · by_cases hc2 : m ≤ 7 / 8
            · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hc2, by linarith⟩))
            · by_cases hc3 : m ≤ 31 / 32
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, hc3, by linarith⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
  | 2 =>
    exact offDiagonalLeafComparison b p0a p0b p1a p1b dlB dhB p0 p1 d hd0 hp01 hD hal_mem hmu_mem
      hlam_mem hal0 hal1 hmu0 hlam0 hs_pos hp0_box hp1_box hp0a_mem hp0b_mem hp1a_mem hp1b_mem
      hdl_mem hdh_mem hEval
  | 3 =>
    exact centeredLeafComparisonFromChecker b p0a p0b p1a p1b dlB dhB p0 p1 d hd0 hp01 hEx0 hEx1 hD
      hal_mem hmu_mem hlam_mem hmu0 hlam0 hs_pos hp0_box hp1_box hp0a_mem hp0b_mem hp1a_mem
      hp1b_mem hdl_mem hdh_mem hEval
  | _ + 4 =>
    cases hEval

end YuHalf.Check2
