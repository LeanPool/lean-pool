/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PullF
public import LeanPool.MandelbrotLocalConnectivity.NontrivA
public import LeanPool.MandelbrotLocalConnectivity.PlaneRestD
public import LeanPool.MandelbrotLocalConnectivity.OrbitA
public import LeanPool.MandelbrotLocalConnectivity.RootPD

/-!
# Satellite parabolic points, I: rays land, and their period

The hypotheses on rays and on the plane are bundled in `Itf`; all of them are theorems for
`Btt.Phi`, `Btt.Yb`, `Btt.Rb`.
* `fixed_card`: a parabolic cycle of period `p` whose multiplier is a primitive `q`-th root of
  unity takes `p q` of the `2^(pq)` fixed points of `f^(pq)` away;
* `Itf.two`: **at least two rays land at each parabolic point**, if `2 ≤ pq` ([Mil00b, Theorem
  1.4]; the existence of one ray is a part of it): the count of `NontrivA`, for every multiplier;
* `Itf.period`: the rays have the exact period `pq` ([Mil00b, Lemma 2.3(3) and Section 4]):
  `Orbit.Mil00bL.period`.
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics

namespace MLC.MilS
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts
open MLC.Crossing (rayG cut)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

/-- the maps and rays, with their properties -/
structure Itf (Φ : ℂ → ℂ) (Y : ℂ → ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  riem : Ident.RiemannMapping
  jan : Fib.Janiszewski
  rays : Pseudo.Rays R
  boe : Boe Y
  eq : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = rayG (fun w => Y w c) θ t
  land : Centers.RaysLand
  flower : RootMap.Flower
  ext : Crossing.ExtMap Φ
  dh : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c y l : ℂ} {p q : ℕ}

lemma Itf.hypN (I : Itf Φ Y R) : HypN Y R :=
  ⟨I.jan, I.rays, I.boe, I.eq, I.land, pull_of I.riem I.jan I.rays I.boe I.eq I.land⟩

lemma Itf.dyn (I : Itf Φ Y R) (hc : c ∈ M) : Dyn (R c) (fill c) (f c) (Gr c) :=
  StarRot.dyn I.rays I.boe I.eq hc

/-- a parabolic parameter is in `M` -/
lemma mem_M (hF : RootMap.Flower) (D : IsCycle c p y l) (hl : IsPrimitiveRoot l q)
    (hq : 0 < q) : c ∈ M :=
  by
  obtain ⟨j, hj⟩ :=
    PlaneRest.crit_lim hF D.pos hq D.per (D.hasDerivAt (hl.ne_zero hq.ne') (D.mem 0)) hl
  have h1 : (f c)^[p * q] ((f c)^[j] y) = (f c)^[j] y := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed (SatRoot.isCycle_shift D j).fix q
  have hG : Gr c ((f c)^[j] y) = 0 :=
    by
    have h2 := Gr_iter c ((f c)^[j] y) (p * q)
    rw [h1] at h2
    have h3 : (1 : ℝ) < 2 ^ (p * q) := one_lt_pow₀ one_lt_two (Nat.mul_pos D.pos hq).ne'
    nlinarith [Gr_nonneg c ((f c)^[j] y)]
  refine Btt.mem_M_of_Gr (le_antisymm ?_ (Gr_nonneg c 0))
  have h2 := ((Delay.Gr_continuous c).tendsto _).comp hj
  rw [hG] at h2
  refine ge_of_tendsto h2 (Eventually.of_forall fun i => ?_)
  simp only [Function.comp]
  rw [Gr_iter]
  exact le_mul_of_one_le_left (Gr_nonneg c 0) (one_le_pow₀ one_le_two)

/-- the multiplier of the `q`-th iterate -/
lemma mult_one (D : IsCycle c p y l) (hl : IsPrimitiveRoot l q) :
    (f c)^[p * q] y = y ∧ deriv (f c)^[p * q] y = 1 :=
  by
  refine ⟨by rw [Function.iterate_mul]; exact Function.iterate_fixed D.fix q, ?_⟩
  rw [RootP.mult_pow D.fix, D.mult, hl.pow_eq_one]

/-- **At most `2^n - n` fixed points of `f^n`**, `n = p q`, if there is a parabolic cycle of
period `p` with multiplier a primitive `q`-th root of unity. -/
theorem fixed_card (hF : RootMap.Flower) (D : IsCycle c p y l) (hl : IsPrimitiveRoot l q)
    (hq : 0 < q) : ∃ S : Finset ℂ, (∀ z, (f c)^[p * q] z = z → z ∈ S) ∧ S.card + p * q ≤ 2 ^ (p *
    q) := by
  classical
  have hn : 0 < p * q := Nat.mul_pos D.pos hq
  set n := p * q with hnn
  let S : Polynomial ℂ := RootP.Pn c 0 n - Polynomial.X
  have hSe : ∀ z, S.eval z = (f c)^[n] z - z := fun z => by
    simp only [S]; rw [Polynomial.eval_sub, RootP.pn_eval, Polynomial.eval_X, zero_add, sub_zero]
  have hdeg : S.natDegree ≤ 2 ^ n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (RootP.pn_deg _ _ _) ?_)
    rw [Polynomial.natDegree_X]; exact Nat.one_le_two_pow
  -- the multiplicity at the points of the cycle
  have hmul : ∀ z ∈ Finset.image (fun i => (f c)^[i] y) (Finset.range p), ∃ a : ℂ,
      a ≠ 0 ∧ (Polynomial.X - Polynomial.C z) ^ (q + 1) ∣ S ∧ ∃ u, S.eval u ≠ 0 := fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    have Di := SatRoot.isCycle_shift D i
    obtain ⟨a, ha, hO⟩ := hF.leauFatou.nondeg D.pos hq Di.per hl (Di.hasDerivAt (hl.ne_zero
        hq.ne') (Di.mem 0))
    set z := (f c)^[i] y
    have e : ∀ u, (S.comp (Polynomial.X + Polynomial.C z)).eval u = (f c)^[n] (z + u) - z - u :=
        fun u => by
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hSe,
          add_comm u z]; ring
    have h1 : Polynomial.X ^ (q + 1) ∣ S.comp (Polynomial.X + Polynomial.C z) := by
      refine Polynomial.X_pow_dvd_iff.2 (RootP.coeff_of_bigO ?_)
      have h2 : (fun u : ℂ => u ^ (q + 2)) =O[𝓝 0] fun u => u ^ (q + 1) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with u hu
        rw [mem_ball_zero_iff] at hu
        rw [one_mul, norm_pow, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg _) hu.le (by omega)
      have h3 : (fun u : ℂ => a * u ^ (q + 1)) =O[𝓝 0] fun u => u ^ (q + 1) := (isBigO_refl _
          _).const_mul_left a
      refine ((hO.trans h2).add h3).congr_left fun u => ?_
      rw [e]; ring
    refine ⟨a, ha, ?_, ?_⟩
    · have h2 := map_dvd (Polynomial.compRingHom (Polynomial.X - Polynomial.C z)) h1
      simp only [Polynomial.coe_compRingHom_apply] at h2
      rwa [Polynomial.X_pow_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
          Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X] at h2
    · by_contra! h0
      have h2 := RootP.coeff_q (q := q) (a := a) hq hO
      have h3 := RootP.coeff_of_bigO (P := RootP.Pn c z n - Polynomial.X) (m := q + 2)
          ((isBigO_zero _ _).congr_left fun u => by
        rw [Polynomial.eval_sub, RootP.pn_eval, Polynomial.eval_X, ← e, Polynomial.eval_comp, h0])
            (q + 1) (by omega)
      rw [Polynomial.coeff_sub, h2, Polynomial.coeff_X_of_ne_one (by omega), sub_zero] at h3
      exact ha h3
  have hS0 : S ≠ 0 := fun h => by
    obtain ⟨-, -, -, u, hu⟩ := hmul y (Finset.mem_image.2 ⟨0, Finset.mem_range.2 D.pos, rfl⟩)
    exact hu (by rw [h, Polynomial.eval_zero])
  have hmem : ∀ z, z ∈ S.roots.toFinset ↔ (f c)^[n] z = z := fun z => by rw
      [Multiset.mem_toFinset, Polynomial.mem_roots hS0, Polynomial.IsRoot.def, hSe, sub_eq_zero]
  refine ⟨S.roots.toFinset, fun z hz => (hmem z).2 hz, ?_⟩
  set O := Finset.image (fun i => (f c)^[i] y) (Finset.range p) with hO
  have hOc : O.card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := f c) (x := y)
        (by rw [D.per]; simpa using hi) (by rw [D.per]; simpa using hj)).1 he
  have hOS : O ⊆ S.roots.toFinset := fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    refine (hmem _).2 ?_
    rw [hnn, Function.iterate_mul]; exact Function.iterate_fixed (SatRoot.isCycle_shift D i).fix q
  have hcount : ∀ z ∈ S.roots.toFinset, (1 + if z ∈ O then q else 0) ≤ S.roots.count z :=
      fun z hz => by
    split_ifs with h
    · obtain ⟨-, -, h1, -⟩ := hmul z h
      rw [Polynomial.count_roots, add_comm]
      exact (Polynomial.le_rootMultiplicity_iff hS0).2 h1
    · exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 hz)
  have h1 := Finset.sum_le_sum hcount
  rw [Multiset.toFinset_sum_count_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.sum_ite_mem, Finset.inter_eq_right.2 hOS, Finset.sum_const, smul_eq_mul,
      hOc] at h1
  exact h1.trans ((Polynomial.card_roots' S).trans hdeg)

/-- **At least two rays land at a parabolic point** ([Mil00b, Theorem 1.4]), for every multiplier;
only the parabolic fixed point with multiplier `1` is excluded. -/
theorem Itf.two (I : Itf Φ Y R) (D : IsCycle c p y l) (hl : IsPrimitiveRoot l q) (hq : 0 < q)
    (h2 : 2 ≤ p * q) : ∃ θ θ' : ℝ, Lands R c θ y ∧ Lands R c θ' y ∧ ∀ m : ℤ, θ' ≠ θ + m := by
  classical
  by_contra! hcon
  have H := I.hypN
  have hc := mem_M I.flower D hl hq
  have X := I.dyn hc
  set n := p * q with hn
  -- the critical value sectors have repelling base points
  have hs : ∀ d, 0 < d → d ∣ n → RepB R c d := fun d hd hdn x t t' C => by
    by_contra! hle
    obtain ⟨i, hi⟩ := RootMap.oneCycle I.flower c y l p q D hq hl x d hd C.fix hle
    have C1 := C.land; have C2 := C.land'
    rw [hi] at C1 C2
    have h1 := X.ld_iter C1 (p * i - i); have h2 := X.ld_iter C2 (p * i - i)
    rw [back D.pos D.fix] at h1 h2
    obtain ⟨m, hm⟩ := hcon _ _ h1 h2
    have hc0 := (orbit_data H.jan H.rays H.boe H.eq H.land hc hd C.per C.land).2.2.1
    have h3 := X.order_iter H.jan C.mem (m := p * i - i) (fun j _ => hc0 j) C.land C.land C.land'
        (by
      rw [sub_self, Int.fract_zero, Int.fract_eq_self.2 ⟨by linarith [C.lt], by linarith [C.pos,
          C.lt_one]⟩]; linarith [C.lt])
    rw [sub_self, Int.fract_zero] at h3
    exact fr_zero.2 ⟨m, hm⟩ h3
  have hn0 : 0 < n := by omega
  have h2n : (0 : ℝ) < 2 ^ n - 1 := by
    have : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn0.ne'
    linarith
  have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = 2 ^ n - 1 :=
    by rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  let θ : ℕ → ℝ := fun k => k / (2 ^ n - 1)
  have hθ : ∀ k, ∃ m : ℤ, 2 ^ n * θ k = θ k + m := fun k => ⟨k,
      by simp only [θ]; push_cast; field_simp; ring⟩
  have hθinj : ∀ k < 2 ^ n - 1, ∀ l < 2 ^ n - 1, (∃ m : ℤ, θ l = θ k + m) → k = l := by
    rintro k hk l hl ⟨m, hm⟩
    have hk' : (k : ℝ) < 2 ^ n - 1 := by rw [← hcast]; exact_mod_cast hk
    have hl' : (l : ℝ) < 2 ^ n - 1 := by rw [← hcast]; exact_mod_cast hl
    have b1 : θ k < 1 := (div_lt_one h2n).2 hk'
    have b2 : θ l < 1 := (div_lt_one h2n).2 hl'
    have b3 : 0 ≤ θ k := div_nonneg (Nat.cast_nonneg k) h2n.le
    have b4 : 0 ≤ θ l := div_nonneg (Nat.cast_nonneg l) h2n.le
    have c1 : (-1 : ℝ) < m := by linarith
    have c2 : (m : ℝ) < 1 := by linarith
    have : (-1 : ℤ) < m := by exact_mod_cast c1
    have : m < (1 : ℤ) := by exact_mod_cast c2
    obtain rfl : m = 0 := by omega
    simp only [θ, Int.cast_zero, add_zero] at hm
    rw [div_left_inj₀ h2n.ne'] at hm
    exact_mod_cast hm.symm
  have hex : ∀ k, ∃ d w, 0 < d ∧ d ∣ n ∧ PerAng d (θ k) ∧ Asg R c d (θ k) w := fun k => by
    obtain ⟨d, h1, h2, h3⟩ := exists_perAng hn0 (hθ k)
    obtain ⟨w, hw⟩ := H.asg_ex hc h1 h3
    exact ⟨d, w, h1, h2, h3, hw⟩
  choose d w hd hdn hper hasg using hex
  have hwp : ∀ k, Function.minimalPeriod (f c) (w k) = d k := fun k => H.asg_per hc (hd k)
      (hs _ (hd k) (hdn k)) (hper k) (hasg k)
  have hinj : ∀ k < 2 ^ n - 1, ∀ l < 2 ^ n - 1, w k = w l → k = l := fun k hk l hl he => by
    have h1 : d k = d l := by rw [← hwp k, ← hwp l, he]
    refine hθinj k hk l hl (H.asg_inj hc (hd k) (hs _ (hd k) (hdn k)) (hper k) (h1 ▸ hper l)
        (hasg k) ?_)
    rw [h1, he]; exact hasg l
  have hfix : ∀ k, (f c)^[n] (w k) = w k := fun k => (Function.isPeriodicPt_iff_minimalPeriod_dvd
      (f := f c) (n := n) (x := w k)).2 (by rw [hwp]; exact hdn k)
  obtain ⟨S, h1, h4⟩ := fixed_card I.flower D hl hq
  have h3 := Finset.card_le_card_of_injOn (s := Finset.range (2 ^ n - 1)) (t := S)
      w (fun k _ => h1 _ (hfix k)) fun k hk l hl he => hinj k (by simpa using hk)
      l (by simpa using hl) he
  rw [Finset.card_range] at h3
  have := Nat.one_lt_two_pow hn0.ne'
  rw [← hn] at h4
  omega

/-- **The rays that land on a parabolic cycle have the exact period `p q`.** -/
theorem Itf.period (I : Itf Φ Y R) (D : IsCycle c p y l) (hl : IsPrimitiveRoot l q)
    (hq : 0 < q) {θ : ℝ} (hθ : Lands R c θ y) : PerAng (p * q) θ :=
  by
  have hc := mem_M I.flower D hl hq
  have hn : 0 < p * q := Nat.mul_pos D.pos hq
  obtain ⟨h1, h2⟩ := mult_one D hl
  refine ⟨?_, fun k hk hkn m hm => ?_⟩
  · obtain ⟨m, hm⟩ :=
      RootMap.rays_fixed I.flower I.land (ext_of_boe I.boe) (Gr_eq_zero hc) hn h1
        (by have := iter_hd (p * q) c y; rwa [h2] at this) (StarRot.lands_iff I.eq hc hθ)
    exact ⟨m, by linarith⟩
  · obtain ⟨x, hx, a1, a2⟩ := DynR.lands I.boe (def_conn I.boe (Gr_eq_zero hc) θ) hk ⟨m, hm⟩
    obtain rfl : x = y := tendsto_nhds_unique hx ((lands_M I.boe I.eq hc).2 hθ)
    obtain ⟨j, rfl⟩ : p ∣ k := by rw [← D.per]; exact Function.IsPeriodicPt.minimalPeriod_dvd a1
    rw [RootP.mult_pow D.fix, D.mult] at a2
    have h3 : l ^ j = 1 := by
      rcases a2 with h | h
      · rw [norm_pow, hl.norm'_eq_one hq.ne', one_pow] at h; exact absurd h (lt_irrefl _)
      · exact h
    have hj : 0 < j := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
    have := Nat.le_of_dvd hj (hl.dvd_of_pow_eq_one _ h3)
    exact absurd hkn (not_lt.2 (Nat.mul_le_mul_left p this))

/-- the multiplier of `SatPar` -/
lemma satPar_prim {a : ℕ} (S : SatPar c p q y a) : IsPrimitiveRoot (Chart.e ((a : ℝ) / q)) q := by
  have h1 := S.two_le
  have := Complex.isPrimitiveRoot_exp_of_coprime a q (by omega) S.cop
  convert this using 2
  rw [Chart.e]; congr 1; push_cast; ring

/-- the field `period` of `Orbit.Mil00bL` -/
theorem Itf.mil_period (I : Itf Φ Y R) {z : ℂ} {a : ℕ} (S : SatPar c p q z a) (j : ℕ)
    (θ : ℝ) (h : Lands R c θ ((f c)^[j] z)) :
    (∃ m : ℤ, 2 ^ (p * q) * θ = θ + m) ∧
      ∀ k, 0 < k → k < p * q → ∀ m : ℤ, 2 ^ k * θ ≠ θ + m :=
  I.period (SatRoot.isCycle_shift S.cyc j) (satPar_prim S) (by have := S.two_le; omega) h

end MLC.MilS
