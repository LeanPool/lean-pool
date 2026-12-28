/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.RelativeCharge

/-! # Physical-space coercivity of the C19 error energy -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset LeanDirac Stage1Native.SharedAction
open LeanGauge.Matter (cross)
noncomputable section

/-- Total directed C19 bond energy of a scalar profile. -/
def totalBondSq (q : Profile CubicSite) : ℝ :=
  ∑' i, bondPair infiniteC19 q q i

private theorem neighbor_sum_sq_le (q : Profile CubicSite)
    (hq : Summable (fun i => ‖q i‖ ^ 2)) (s : Finset CubicSite) (d : C19Neighbor) :
    (∑ i ∈ s, ‖q (infiniteC19.neighbor i d)‖ ^ 2) ≤ ∑' i, ‖q i‖ ^ 2 := by
  classical
  let e : CubicSite ↪ CubicSite :=
    ⟨fun i => infiniteC19.neighbor i d, fun _ _ he => by
      simpa only [infiniteC19.neighbor_reverse] using
        congrArg (fun j => infiniteC19.neighbor j (c19Reverse d)) he⟩
  have hs := hq.sum_le_tsum (s.map e) (fun i _ => sq_nonneg ‖q i‖)
  rw [sum_map] at hs
  exact hs

/-- The directed bond energy of an L² field is at most 96 times its
    squared norm. In the centered energy this is applied to an increment,
    so the regulator displacement can have a long-range tail. -/
theorem total_bond_sq_le_l2 (q : Profile CubicSite)
    (hq : Summable (fun i => ‖q i‖ ^ 2)) :
    Summable (fun i => bondPair infiniteC19 q q i) ∧
      totalBondSq q ≤ 96 * (∑' i, ‖q i‖ ^ 2) := by
  let E := ∑' i, ‖q i‖ ^ 2
  have hweight : ∑ d : C19Neighbor, c19Weight d = 24 := by
    norm_num [Fin.sum_univ_succ, c19Weight]
  have hlocal (i : CubicSite) (d : C19Neighbor) :
      c19Weight d * ‖edgeDifference infiniteC19 q i d‖ ^ 2 ≤
      (2 * c19Weight d) * (‖q (infiniteC19.neighbor i d)‖ ^ 2 + ‖q i‖ ^ 2) := by
    unfold edgeDifference
    have hn := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (q (infiniteC19.neighbor i d)) (q i)) 2
    have hs := sq_nonneg (‖q (infiniteC19.neighbor i d)‖ - ‖q i‖)
    have hh := mul_le_mul_of_nonneg_left (show
      ‖q (infiniteC19.neighbor i d) - q i‖ ^ 2 ≤
        2 * (‖q (infiniteC19.neighbor i d)‖ ^ 2 + ‖q i‖ ^ 2) by nlinarith only [hn, hs])
      (c19_weight_positive d).le
    simpa only [mul_assoc, mul_left_comm (c19Weight d)] using hh
  have hb (s : Finset CubicSite) : (∑ i ∈ s, bondPair infiniteC19 q q i) ≤ 96 * E := by
    simp only [bondPair_self]
    calc
      _ ≤ ∑ i ∈ s, ∑ d : C19Neighbor,
        (2 * c19Weight d) * (‖q (infiniteC19.neighbor i d)‖ ^ 2 + ‖q i‖ ^ 2) :=
        sum_le_sum fun i _ => sum_le_sum fun d _ => hlocal i d
      _ = ∑ d : C19Neighbor, (2 * c19Weight d) *
          ((∑ i ∈ s, ‖q (infiniteC19.neighbor i d)‖ ^ 2) + ∑ i ∈ s, ‖q i‖ ^ 2) := by
        rw [sum_comm]
        simp only [← mul_sum, sum_add_distrib]
      _ ≤ ∑ d : C19Neighbor, (2 * c19Weight d) * (E + E) :=
        sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
          (add_le_add (neighbor_sum_sq_le q hq s d) (hq.sum_le_tsum s fun _ _ => sq_nonneg _))
          (by have := (c19_weight_positive d).le; positivity)
      _ = _ := by
        rw [← sum_mul, ← mul_sum, hweight]
        ring
  exact ⟨summable_of_sum_le (native_bond_energy_nonneg q) hb,
    Real.tsum_le_of_sum_le (native_bond_energy_nonneg q) hb⟩

/-- Cauchy–Schwarz for the entire directed C19 cross term. -/
theorem total_bond_cross (f g : Profile CubicSite)
    (hf : Summable (fun i => bondPair infiniteC19 f f i))
    (hg : Summable (fun i => bondPair infiniteC19 g g i)) :
    Summable (fun i => |bondPair infiniteC19 f g i|) ∧
      (∑' i, |bondPair infiniteC19 f g i|) ≤ Real.sqrt (totalBondSq f) * Real.sqrt (totalBondSq g)
        := by
  let F (e : CubicSite × C19Neighbor) :=
    Real.sqrt (c19Weight e.2) * ‖edgeDifference infiniteC19 f e.1 e.2‖
  let G (e : CubicSite × C19Neighbor) :=
    Real.sqrt (c19Weight e.2) * ‖edgeDifference infiniteC19 g e.1 e.2‖
  have hsqrt (d : C19Neighbor) : Real.sqrt (c19Weight d) ^ 2 = c19Weight d :=
    Real.sq_sqrt (c19_weight_positive d).le
  have hFG (i : CubicSite) (d : C19Neighbor) : F (i, d) * G (i, d) =
      c19Weight d * (‖edgeDifference infiniteC19 f i d‖ * ‖edgeDifference infiniteC19 g i d‖) := by
    dsimp [F, G]
    calc
      _ = Real.sqrt (c19Weight d) ^ 2 *
          (‖edgeDifference infiniteC19 f i d‖ * ‖edgeDifference infiniteC19 g i d‖) := by ring
      _ = _ := by rw [hsqrt]
  have hs (s : Finset CubicSite) : (∑ i ∈ s, |bondPair infiniteC19 f g i|) ≤
      Real.sqrt (totalBondSq f) * Real.sqrt (totalBondSq g) := by
    have hk := Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ (univ : Finset C19Neighbor)) F G
    have hF : (∑ e ∈ s ×ˢ (univ : Finset C19Neighbor), F e ^ 2) =
        ∑ i ∈ s, bondPair infiniteC19 f f i := by
      simp only [F, sum_product, mul_pow, hsqrt, bondPair_self]
    have hG : (∑ e ∈ s ×ˢ (univ : Finset C19Neighbor), G e ^ 2) =
        ∑ i ∈ s, bondPair infiniteC19 g g i := by
      simp only [G, sum_product, mul_pow, hsqrt, bondPair_self]
    rw [hF, hG] at hk
    calc
      _ ≤ ∑ e ∈ s ×ˢ (univ : Finset C19Neighbor), F e * G e := by
        simp only [sum_product, hFG]
        refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
        exact sum_le_sum fun d _ => by
          rw [abs_mul, abs_of_pos (c19_weight_positive d)]
          exact mul_le_mul_of_nonneg_left (abs_realPair_le _ _) (c19_weight_positive d).le
      _ ≤ _ := hk.trans (mul_le_mul
        (Real.sqrt_le_sqrt (hf.sum_le_tsum s fun i _ => native_bond_energy_nonneg f i))
        (Real.sqrt_le_sqrt (hg.sum_le_tsum s fun i _ => native_bond_energy_nonneg g i))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) hs, Real.tsum_le_of_sum_le (fun _ =>
    abs_nonneg _) hs⟩

private theorem pair_staggered_split (z : ℂ) (a b : Profile CubicSite) (i : CubicSite) :
    bondPair infiniteC19 a b i = z.re * bondPair infiniteC19 a a i +
      bondPair infiniteC19 a (fun j => b j - z * a j) i := by
  have hr (x y : ℂ) : realPair x y = z.re * realPair x x + realPair x (y - z * x) := by
    simp only [realPair, star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  unfold bondPair
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [hr (edgeDifference infiniteC19 a i d) (edgeDifference infiniteC19 b i d)]
  have hp : edgeDifference infiniteC19 b i d - z * edgeDifference infiniteC19 a i d =
      edgeDifference infiniteC19 (fun j => b j - z * a j) i d := by
    unfold edgeDifference
    ring
  rw [hp]
  ring

private theorem link_energy_sum (h : ℝ) (z : ℂ) (a b : Profile CubicSite)
    (ha : Summable (fun i => bondPair infiniteC19 a a i))
    (hd : Summable (fun i => ‖b i - z * a i‖ ^ 2))
    (hcross : Summable (fun i => bondPair infiniteC19 a (fun j => b j - z * a j) i)) :
    Summable (linkEnergy infiniteC19 h z a b) ∧
      (∑' i, linkEnergy infiniteC19 h z a b i) =
        ((∑' i, ‖b i - z * a i‖ ^ 2) / h ^ 2) + z.re * totalBondSq a +
        ∑' i, bondPair infiniteC19 a (fun j => b j - z * a j) i := by
  let d := fun i => b i - z * a i
  have hpoint : linkEnergy infiniteC19 h z a b =
      fun i => ‖d i‖ ^ 2 / h ^ 2 + z.re * bondPair infiniteC19 a a i + bondPair infiniteC19 a d i
        := by
    funext i
    change normSq (d i) / h ^ 2 + bondPair infiniteC19 a b i = _
    rw [normSq_eq_norm_sq, pair_staggered_split z a b i]
    ring
  have hQ : Summable (fun i => ‖d i‖ ^ 2 / h ^ 2) := hd.div_const _
  have hZ : Summable (fun i => z.re * bondPair infiniteC19 a a i) := ha.mul_left _
  rw [hpoint]
  refine ⟨(hQ.add hZ).add hcross, ?_⟩
  rw [(hQ.add hZ).tsum_add hcross, hQ.tsum_add hZ, tsum_div_const, tsum_mul_left]
  rfl

/-- Complete the scalar Young inequality without unfolding the profiles. -/
private theorem link_lower_arithmetic {D A z C : ℝ} (hz : 1 / 2 ≤ z) (ha : 0 ≤ A)
    (hc : -(A + D) / 4 ≤ C) :
    (3 / 4) * D + (1 / 4) * A ≤ D + z * A + C := by
  have hza := mul_le_mul_of_nonneg_right hz ha
  linarith only [hza, hc]

/-- A physical-space lower bound for the native carrier-adjusted link
    energy. Unlike modal positivity, this applies directly to the live
    regulator error with a nonsquare-summable displacement. -/
theorem physical_link_energy_coercive (h : ℝ) (hh : 0 < h) (hstep : h ≤ 1 / 32)
    (z : ℂ) (hphase : 1 / 2 ≤ z.re) (a b : Profile CubicSite)
    (ha : Summable (fun i => bondPair infiniteC19 a a i))
    (hd : Summable (fun i => ‖b i - z * a i‖ ^ 2)) :
    Summable (linkEnergy infiniteC19 h z a b) ∧
      3 / 4 * ((∑' i, ‖b i - z * a i‖ ^ 2) / h ^ 2) + 1 / 4 * totalBondSq a ≤
        ∑' i, linkEnergy infiniteC19 h z a b i := by
  let d := fun i => b i - z * a i
  let D := ∑' i, ‖d i‖ ^ 2
  let A := totalBondSq a
  have hD : 0 ≤ D := tsum_nonneg fun _ => sq_nonneg _
  have hA : 0 ≤ A := tsum_nonneg (native_bond_energy_nonneg a)
  have hdB := total_bond_sq_le_l2 d hd
  have hc := total_bond_cross a d ha hdB.1
  have hcross : Summable (fun i => bondPair infiniteC19 a d i) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hc.1)
  have hneg : -(Real.sqrt A * Real.sqrt (totalBondSq d)) ≤ ∑' i, bondPair infiniteC19 a d i := by
    have he := Summable.tsum_le_tsum (fun i => neg_abs_le (bondPair infiniteC19 a d i)) hc.1.neg
      hcross
    rw [tsum_neg] at he
    linarith only [he, hc.2]
  have hDroot : Real.sqrt (totalBondSq d) ≤ 10 * Real.sqrt D := by
    apply le_of_sq_le_sq _ (by positivity)
    have hE : 0 ≤ totalBondSq d := tsum_nonneg (native_bond_energy_nonneg d)
    rw [Real.sq_sqrt hE, mul_pow, Real.sq_sqrt hD]
    exact hdB.2.trans (by nlinarith only [hD])
  have hprod : Real.sqrt A * Real.sqrt (totalBondSq d) ≤ (A + D / h ^ 2) / 4 := by
    refine (mul_le_mul_of_nonneg_left hDroot (Real.sqrt_nonneg _)).trans ?_
    have he : Real.sqrt A * (10 * Real.sqrt D) =
        (10 * h) * (Real.sqrt A * (Real.sqrt D / h)) := by
      field_simp
    rw [he]
    have ht : 10 * h ≤ 1 / 2 := by linarith only [hstep]
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    have hs := sq_nonneg (Real.sqrt A - Real.sqrt D / h)
    rw [sub_sq, Real.sq_sqrt hA, div_pow, Real.sq_sqrt hD] at hs
    linarith only [hs]
  have hsum := link_energy_sum h z a b ha hd hcross
  refine ⟨hsum.1, ?_⟩
  rw [hsum.2]
  have hbound : -(A + D / h ^ 2) / 4 ≤ ∑' i, bondPair infiniteC19 a d i := by linarith only [hneg,
    hprod]
  exact link_lower_arithmetic hphase hA hbound

/-- The carrier charge supplies the missing matter-amplitude term in
    physical space. The positive sum controls the adjusted increment,
    all C19 matter bonds, and the slow-scale squared matter norm. -/
theorem physical_link_charge_coercive (h eps : ℝ) (hh : 0 < h) (hstep : h ≤ 1 / 32)
    (he : 0 ≤ eps) (he₁ : eps ≤ 1) (z : ℂ) (hphase : 1 / 2 ≤ z.re)
    (hgap : 4 * h ≤ |z.im|) (p : ℕ → Profile CubicSite) (n : ℕ)
    (hp : Summable (fun i => ‖p n i‖ ^ 2))
    (ha : Summable (fun i => bondPair infiniteC19 (p n) (p n) i))
    (hd : Summable (fun i => ‖carrierMismatch p z n i‖ ^ 2)) :
    Summable (carrierDensity p z n) ∧
      (1 / 2) * ((∑' i, ‖carrierMismatch p z n i‖ ^ 2) / h ^ 2) +
        (1 / 4) * totalBondSq (p n) + 2 * eps ^ 2 * (∑' i, ‖p n i‖ ^ 2) ≤
      (∑' i, linkEnergy infiniteC19 h z (p n) (p (n + 1)) i) + 4 * eps ^ 2 * (∑' i,
        carrierDensity p z n i) := by
  let D := ∑' i, ‖carrierMismatch p z n i‖ ^ 2
  let U := ∑' i, ‖p n i‖ ^ 2
  let Q := ∑' i, carrierDensity p z n i
  have hpos : 0 < |z.im| := lt_of_lt_of_le (by positivity : 0 < 4 * h) hgap
  have hne := abs_pos.mp hpos
  have hD : 0 ≤ D := tsum_nonneg fun _ => sq_nonneg _
  have heq (i : CubicSite) : carrierDensity p z n i =
      ‖p n i‖ ^ 2 + cross (p n i) (carrierMismatch p z n i) / z.im := by
    have hs := carrier_density_split p z hne n i
    rw [normSq_eq_norm_sq] at hs
    linarith only [hs]
  have hcross : Summable (fun i => cross (p n i) (carrierMismatch p z n i)) := by
    refine ((hp.add hd).div_const 2).of_norm_bounded ?_
    intro i
    rw [Real.norm_eq_abs]
    unfold cross
    have hm := (Complex.abs_im_le_norm (star (p n i) * carrierMismatch p z n i)).trans_eq
      (by rw [norm_mul, norm_star])
    exact hm.trans (by nlinarith only [sq_nonneg (‖p n i‖ - ‖carrierMismatch p z n i‖)])
  have hQ : Summable (carrierDensity p z n) := by
    -- Use the absolute bound on the interference term.
    change Summable fun i => carrierDensity p z n i
    simp_rw [heq]
    exact hp.add (hcross.div_const _)
  have hDM : Summable (fun i => (‖carrierMismatch p z n i‖ / |z.im|) ^ 2) := by
    simp_rw [div_pow]
    exact hd.div_const _
  have hm := Summable.tsum_le_tsum (carrier_density_coercive p z hne n) hp
    ((hQ.mul_left 2).add hDM)
  rw [(hQ.mul_left 2).tsum_add hDM, tsum_mul_left] at hm
  simp_rw [div_pow] at hm
  rw [tsum_div_const] at hm
  change U ≤ 2 * Q + D/|z.im| ^ 2 at hm
  have hfrac : D / |z.im| ^ 2 ≤ (D / h ^ 2) / 16 := by
    calc
      _ ≤ D / (4 * h) ^ 2 := div_le_div_of_nonneg_left hD (by positivity)
        (pow_le_pow_left₀ (by positivity) hgap 2)
      _ = _ := by ring
  have hcharge : 2 * eps ^ 2 * U ≤ 4 * eps ^ 2 * Q + (D / h ^ 2) / 8 := by
    have hbal : U ≤ 2 * Q + (D / h ^ 2) / 16 := hm.trans (add_le_add le_rfl hfrac)
    have hm := mul_le_mul_of_nonneg_left hbal (by positivity : 0 ≤ 2 * eps ^ 2)
    have he₂ : eps ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ he he₁ 2
    have hb := mul_le_mul_of_nonneg_right he₂ (by positivity : 0 ≤ D / h ^ 2)
    linarith only [hm, hb]
  have hfree := (physical_link_energy_coercive h hh hstep z hphase (p n) (p (n + 1)) ha hd).2
  change 3 / 4 * (D / h ^ 2) + 1 / 4 * totalBondSq (p n) ≤
    (∑' i, linkEnergy infiniteC19 h z (p n) (p (n + 1)) i) at hfree
  refine ⟨hQ, ?_⟩
  change (1 / 2) * (D / h ^ 2) + (1 / 4) * totalBondSq (p n) + 2 * eps ^ 2 * U ≤
    (∑' i, linkEnergy infiniteC19 h z (p n) (p (n + 1)) i) + 4 * eps ^ 2 * Q
  have hd₀ : 0 ≤ D / h ^ 2 := by positivity
  linarith only [hfree, hcharge, hd₀]

end
end C19SchrodingerPoisson
