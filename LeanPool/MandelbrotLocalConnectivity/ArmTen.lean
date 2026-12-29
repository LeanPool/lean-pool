/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import LeanPool.MandelbrotLocalConnectivity.ArmWire
public import LeanPool.MandelbrotLocalConnectivity.Centers
public import LeanPool.MandelbrotLocalConnectivity.Thick

/-! # The bridge between Sections 9 and 10 of [Jas26b]

Section 9 (`MLC/Shorten.lean`) measures the length `l(d)` of a pair by the variation of the lifted
path in `ℍ` (`Short.Dyn.len`); Section 10 (`MLC/Centers.lean`) by the integral of the hyperbolic
density of `ℂ \ W` over the
locally Lipschitz paths that are homotopic to the path of the pair (`Centers.LenLE`,
`Centers.Bound`). This file proves that the two lengths are equal, for the same pairs, and carries
over the results.

* Components of a chain are satellite components (`exists_satComp`).
* The internal coordinates agree (`coord_eq`).
* Definition 9.1 gives the same pairs. Section 9 uses the angle `φ - round φ`
  (`isPair_iff`, `pair_round`).
* The lengths of Definition 9.1 agree (`len_le_of_lenLE`, `lenLE_of_len_le`, `len_of_bound`,
  `bound_of_len`).
* Section 10 uses Proposition 9.5(b) as `prop_9_5_b`.
* Section 11 uses Proposition 10.7 as `prop107_of`, `prop_107` and `prop_107'`.
* Section 11 uses `ell_word` for the loop at centers of satellite words.

**Quantifiers.** The constants `B₀`, `C₁₄` of `prop_9_5_b` depend on `κ`, `C₁` and on the
constants `κ₀`, `εF` of `exists_satComp`; they are chosen before `p`, the chain, the component,
`K` and `d`.

**Hypotheses.** NEW: `RootExt` ([Jas26b, Theorem A.1]; it enters only through `exists_satComp`);
`Centers.L103` in `prop_107`, `Centers.RootFacts` in `prop_107'` (Section 10.2); `Prop107` in
`ell_word`. ACCEPTED: all others, with the citations at their
definitions; `CenterConj` is defined here. -/

public section

section
open Set Filter Topology Metric Complex
open scoped Real UpperHalfPlane ENNReal

namespace MLC.ArmTen
open MLC.FinOrb MLC.SatRoot MLC.SatFam MLC.SatAll MLC.SatConf MLC.AMap MLC.ArmWire

/-! ## 1. Every component in a chain is a `SatComp` -/

lemma eq_circle {κ κ' : ℝ} {ψ ψ' : ℂ → ℂ} {n n' : ℕ} (hκ : 0 < κ) (hκ' : 0 < κ')
    (h : Comp κ ψ n) (h' : Comp κ' ψ' n') (e : EqOn ψ ψ' (ball 0 1)) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) : ψ ξ = ψ' ξ :=
  by
  have hm : (𝓝[ball (0 : ℂ) 1] ξ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero,
      mem_closedBall_zero_iff];
    exact hξ.le
  have h1 :=
    (h.analytic (μ := ξ) (by linarith)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
  have h2 :=
    (h'.analytic (μ := ξ) (by linarith)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
  exact
    tendsto_nhds_unique h1
      (h2.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (e hz).symm))

/--
**The components in a chain (`Delay.Chain`) are satellite components in the sense of `SatComp`**,
up to the values of the chart outside the unit disk: `Delay.Sat` determines the component, by the
uniqueness of the component attached at a point
(`SatRoot.exists_attached`). `κ₀`, `εF` do not depend on `κ`, `C₁`, `p` or the chain. NEW: `hA`,
[Jas26b, Theorem A.1]; the other hypotheses are ACCEPTED.
-/
theorem exists_satComp (hU : _root_.MLC.Cusp.Uniformization) (hU' : CuspUniformization)
    (hGB : GaussBonnet) (hS : Near.Schottky) (hP : LeauFatou) (hDH : Quad.Charts)
    (hF : PortraitFacts) {r₁ : ℝ} (hr₁ : 0 < r₁) (hA : RootExt r₁) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ εF : ℝ,
        0 < εF ∧
          εF ≤ κ₀ ∧
            ∀ (κ C₁ : ℝ) (p : ℕ) (ψ : ℂ → ℂ) (n : ℕ),
              0 < κ →
                Delay.Chain κ C₁ p ψ n →
                  ∃ ψ' : ℂ → ℂ,
                    Comp κ₀ ψ' n ∧
                      EqOn ψ ψ' (ball 0 1) ∧
                        SatChain κ₀ εF p ψ' n ∧
                          (1 < n →
                            ∃ X : SatComp κ₀ εF,
                              X.ψ = ψ' ∧
                                X.k * X.nm = n ∧ X.k ≤ p ∧ SatChain κ₀ εF p X.ψp X.nm) :=
  by
  obtain ⟨κ₀, hκ₀, εF, h1, h2, H⟩ := exists_core hU hU' hGB hS hP hDH hr₁ hA
  refine ⟨κ₀, hκ₀, εF, h1, h2, fun κ C₁ p ψ n hκ hch => ?_⟩
  induction hch with
  | cardioid =>
    exact ⟨_, comp_cardioid κ₀, fun _ _ => rfl, .card, fun h => absurd h (lt_irrefl 1)⟩
  | @sat ψp ψ nm k hch S hkp
    ih =>
    obtain ⟨ψp', c1, c2, c3, -⟩ := ih
    obtain ⟨ξ, Z, m, W, A⟩ := S.att
    have hk := A.two_le
    have : NeZero (nm * k) := ⟨mul_ne_zero c1.n_pos.ne' (by omega)⟩
    obtain ⟨ψ', V, T, D⟩ := H nm ψp' c1 k ξ hk A.prim
    obtain ⟨b1, b2, b3, b4⟩ := parent_data hκ₀.1 c1 hk A.prim
    have hroot : ψ 1 = ψp' ξ := A.root.trans (eq_circle hκ hκ₀.1 S.par c1 c2 b1)
    have hcomp : Comp κ ψ (nm * k) := by rw [mul_comm]; exact S.comp
    have hatt : SatRoot.Attached nm k (ψp' ξ) ψ :=
      by
      refine ⟨multChart_of_comp hκ hcomp A.chart.inj, ?_⟩
      rw [← hroot]
      exact
        ((hcomp.analytic (μ := 1)
                (by rw [norm_one]; linarith)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).mapClusterPt
    have he := (exists_attached hP hDH hk A.prim b2 b3 b4).2 ψ ψ' hatt T.att
    obtain ⟨P, hR⟩ := hF.rays D hκ₀
    obtain ⟨Q⟩ := hF.portrait D hκ₀
    let X : SatComp κ₀ εF := ⟨ψp', ψ', nm, k, ξ, V, P, D, c1, T.comp, hF.wake D hκ₀, hR, Q⟩
    exact ⟨ψ', T.comp, he, .sat X c3 hkp, fun _ => ⟨X, rfl, rfl, hkp, c3⟩⟩

end MLC.ArmTen
end

section
open Set Filter Topology Metric Complex
open scoped Real UpperHalfPlane ENNReal

namespace MLC.ArmTen
open MLC.FinOrb MLC.Short MLC.ArmWire MLC.ArcOrder

/-! ## 2. The coordinates of the basins and the pairs of Sections 9 and 10 agree -/

/--
a holomorphic self-map `T` of the disk with `T 0 = 0`, `T' 0 ≠ 0`, `T (b²) = T(b)²` is the identity
-/
lemma eq_id_of_sq {T : ℂ → ℂ} (hd : DifferentiableOn ℂ T (ball 0 1))
    (hm : MapsTo T (ball 0 1) (ball 0 1)) (h0 : T 0 = 0) (h1 : deriv T 0 ≠ 0)
    (h2 : ∀ b ∈ ball (0 : ℂ) 1, T (b ^ 2) = T b ^ 2) : ∀ b ∈ ball (0 : ℂ) 1, T b = b :=
  by
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) with hz
  have hz1 : ‖z‖ = 1 / 2 := by rw [hz, norm_real]; norm_num
  have hzb : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz1]; norm_num
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz1]; norm_num)
  set g := dslope T 0 with hg
  have hgT : ∀ b : ℂ, b ≠ 0 → g b = T b / b := fun b hb => by
    rw [hg, dslope_of_ne _ hb, slope_def_field, h0, sub_zero, sub_zero]
  have hgc : ContinuousAt g 0 :=
    continuousAt_dslope_same.2 (hd.differentiableAt (ball_mem_nhds _ one_pos))
  have hpow : ∀ m : ℕ, z ^ 2 ^ m ∈ ball (0 : ℂ) 1 ∧ g (z ^ 2 ^ m) = g z ^ 2 ^ m := fun m =>
    by
    induction m with
    | zero => simpa using hzb
    | succ m ih =>
      have hne : z ^ 2 ^ m ≠ 0 := pow_ne_zero _ hz0
      have e : z ^ 2 ^ (m + 1) = (z ^ 2 ^ m) ^ 2 := by rw [← pow_mul, pow_succ]
      constructor
      · rw [e, mem_ball_zero_iff, norm_pow];
        exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 ih.1) two_ne_zero
      · rw [e, hgT _ (pow_ne_zero _ hne), h2 _ ih.1, ← div_pow, ← hgT _ hne, ih.2, ←
          pow_mul, pow_succ]
  have hz2 : Tendsto (fun m : ℕ => z ^ 2 ^ m) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_ball_zero_iff.1 hzb)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hlim : Tendsto (fun m : ℕ => ‖g z‖ ^ 2 ^ m) atTop (𝓝 ‖g 0‖) :=
    ((hgc.tendsto.comp hz2).norm).congr fun m => by
      rw [Function.comp_apply, (hpow m).2, norm_pow]
  have hle : ‖g z‖ ≤ 1 :=
    by
    have :=
      Complex.norm_dslope_le_div_of_mapsTo_ball hd
        (by rw [h0]; exact hm.mono_right ball_subset_closedBall) hzb
    simpa using this
  have hgz : ‖g z‖ = 1 :=
    by
    refine hle.antisymm (not_lt.1 fun h => ?_)
    have h3 :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).comp
        (tendsto_pow_atTop_atTop_of_one_lt (r := 2) one_lt_two)
    have h4 := tendsto_nhds_unique hlim h3
    rw [hg, dslope_same] at h4; exact h1 (norm_eq_zero.1 h4)
  have h6 :=
    Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd
      (by rw [h0]; exact hm.mono_right ball_subset_closedBall) hzb
      (by rw [← hg, hgz, div_one])
  have h7 : ∀ b ∈ ball (0 : ℂ) 1, T b = b * g z := fun b hb => by simpa [h0] using h6 hb
  have hgz0 : g z ≠ 0 := norm_pos_iff.1 (by rw [hgz]; exact one_pos)
  have h8 := h2 z hzb
  rw [h7 _ hzb, h7 _ (by simpa using (hpow 1).1)] at h8
  have h9 : g z = 1 :=
    by
    have : z ^ 2 * g z * (g z - 1) = 0 := by linear_combination -h8
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero _ hz0) hgz0)
    · exact sub_eq_zero.1 h
  intro b hb; rw [h7 b hb, h9, mul_one]

variable {C : ℝ} {D : Center.Data C} (Z : Short.Dyn D)

lemma B_mem_basin (i : ℕ) {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) : Z.B i b ∈ Delay.basin Z.c i :=
  by
  have hop : ∀ x ∈ ball (0 : ℂ) 1, Z.B i '' ball 0 1 ∈ 𝓝 (Z.B i x) := fun x hx =>
    by
    have h1 := MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball (Z.B_diff i) (Z.B_inj i) hx
    have h2 : HasStrictDerivAt (Z.B i) (deriv (Z.B i) x) x :=
      ((Z.B_diff i).analyticAt (isOpen_ball.mem_nhds hx)).hasStrictDerivAt
    rw [← h2.map_nhds_eq h1]; exact image_mem_map (isOpen_ball.mem_nhds hx)
  have hsub : Z.B i '' ball 0 1 ⊆ interior {z | Gr Z.c z = 0} :=
    by
    refine interior_maximal ?_ (isOpen_iff_mem_nhds.2 ?_)
    · rintro _ ⟨x, hx, rfl⟩; exact Z.B_Gr i x (mem_ball_zero_iff.1 hx)
    · rintro _ ⟨x, hx, rfl⟩; exact hop x hx
  have h0 : (MLC.f Z.c)^[i] 0 = Z.B i 0 :=
    by
    rw [Z.B_zero]
    have : ∀ m : ℕ, (MLC.f Z.c)^[m] 0 = Z.w m := fun m => by
      induction m with
      | zero => exact Z.w_zero.symm
      | succ m ih => rw [Function.iterate_succ_apply', ih, ← Z.w_succ]; push_cast; rfl
    exact this i
  exact
    (((convex_ball (0 : ℂ) 1).isPreconnected.image _
            (Z.B_diff i).continuousOn).subset_connectedComponentIn
        (by rw [h0]; exact ⟨0, by simp, rfl⟩) hsub)
      ⟨b, hb, rfl⟩

/-- **The internal coordinates are unique**: the coordinates of Section 10 (`Centers.Coord`) are
those of Section 9 -/
theorem coord_eq {B : ℕ → ℂ → ℂ} (hB : Centers.Coord Z.c (D.k * D.nm) B) : ∀ i < D.k * D.nm,
    EqOn (Z.B i) (B i) (ball 0 1) := by
  set n := D.k * D.nm with hn
  have hn2 : 1 < n := by have := D.two_le; have := D.nm_pos; rw [hn]; nlinarith
  have hRM : ∀ i < n, Delay.RiemannMap (B i) (Delay.basin Z.c i) ((MLC.f Z.c)^[i] 0) :=
      fun i hi => ⟨(hB.chart i hi).diff, (hB.chart i hi).inj', hB.img i hi, hB.zero i hi⟩
  have hw : ∀ m : ℕ, (MLC.f Z.c)^[m] 0 = Z.w m := fun m => by
    induction m with
    | zero => exact Z.w_zero.symm
    | succ m ih => rw [Function.iterate_succ_apply', ih, ← Z.w_succ]; push_cast; rfl
  have hT : ∀ i : ℕ, ∃ T : ℂ → ℂ, i < n → DifferentiableOn ℂ T (ball 0 1) ∧ MapsTo T (ball 0 1)
      (ball 0 1) ∧ T 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) 1, B i (T z) = Z.B i z := fun i => by
    by_cases hi : i < n
    · obtain ⟨T, h⟩ := (hRM i hi).lift (Z.B_diff i) (fun b hb => B_mem_basin Z i hb)
        (by rw [Z.B_zero, hw])
      exact ⟨T, fun _ => h⟩
    · exact ⟨id, fun h => absurd h hi⟩
  choose T hT using hT
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hsq : ∀ b ∈ ball (0 : ℂ) 1, b ^ 2 ∈ ball (0 : ℂ) 1 := fun b hb => by
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hb)
        two_ne_zero
  -- one step
  have hstep : ∀ i < n, ∀ b ∈ ball (0 : ℂ) 1, T ((i + 1) % n) (if i = 0 then b ^ 2 else b) =
      if i = 0 then T i b ^ 2 else T i b := fun i hi b hb => by
    obtain ⟨-, a2, -, a4⟩ := hT i hi
    have hj : (i + 1) % n < n := Nat.mod_lt _ (by omega)
    obtain ⟨-, b2, -, b4⟩ := hT _ hj
    have hb' : (if i = 0 then b ^ 2 else b) ∈ ball (0 : ℂ) 1 := by split_ifs; exacts [hsq b hb, hb]
    have hb'' : (if i = 0 then T i b ^ 2 else T i b) ∈ ball (0 : ℂ) 1 :=
        by split_ifs; exacts [hsq _ (a2 hb), a2 hb]
    refine (hB.chart _ hj).inj' (b2 hb') hb'' ?_
    rw [b4 _ hb', ← hB.dyn i hi _ (ball_subset_closedBall (a2 hb)), a4 b hb, Z.B_dyn i b
        (mem_ball_zero_iff.1 hb)]
    have e1 : (((D.k * D.nm : ℕ) : ℤ) ∣ (i : ℤ)) ↔ i = 0 := by
      rw [Int.natCast_dvd_natCast]; exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hi,
          fun h => h ▸ dvd_zero _⟩
    have e2 : Z.B (((i + 1) % n : ℕ) : ℤ) = Z.B ((i : ℤ) + 1) := by
      refine Z.B_congr ?_
      have := Nat.mod_modEq (i + 1) n
      have h3 := (Nat.modEq_iff_dvd.1 this)
      rw [← dvd_neg, neg_sub]; push_cast at h3 ⊢; exact_mod_cast h3
    rw [e2]; simp only [e1]
  have hT0 : ∀ j : ℕ, ∀ i, i + j = n → 0 < i → ∀ b ∈ ball (0 : ℂ) 1, T (i % n) b = T 0 b :=
      fun j => by
    induction j with
    | zero => intro i hi _ b _; rw [show i = n by omega, Nat.mod_self]
    | succ j ih =>
      intro i hi hi0 b hb
      have hin : i < n := by omega
      have h3 := hstep i hin b hb
      rw [ite_eq_right hi0.ne', ite_eq_right hi0.ne'] at h3
      rw [Nat.mod_eq_of_lt hin, ← h3]; exact ih (i + 1) (by omega) (by omega) b hb
  obtain ⟨t1, t2, t3, t4⟩ := hT 0 (by omega)
  have hid : ∀ b ∈ ball (0 : ℂ) 1, T 0 b = b := by
    refine eq_id_of_sq t1 t2 t3 (fun h => ?_) fun b hb => ?_
    · have h1 : HasDerivAt (Z.B 0) (deriv (B 0) 0 * deriv (T 0) 0) 0 := by
        have g1 := ((hB.chart 0 (by omega)).diff.differentiableAt (isOpen_ball.mem_nhds
            h00)).hasDerivAt
        rw [← t3] at g1
        have g2 := g1.comp 0 (t1.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
        rw [t3] at g2
        exact g2.congr_of_eventuallyEq (by filter_upwards [isOpen_ball.mem_nhds h00] with z hz
            using (t4 z hz).symm)
      exact MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball (Z.B_diff 0) (Z.B_inj 0)
          h00 (by rw [h1.deriv, h, mul_zero])
    · have h3 := hstep 0 (by omega) b hb
      rw [ite_eq_left rfl, ite_eq_left rfl, zero_add] at h3
      rw [← h3]; exact (hT0 (n - 1) 1 (by omega) one_pos _ (hsq b hb)).symm
  intro i hi b hb
  have h5 : T i b = b := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact hid b hb
    · have h6 := hT0 (n - i) i (by omega) h b hb
      rwa [Nat.mod_eq_of_lt hi, hid b hb] at h6
  rw [← (hT i hi).2.2.2 b hb, h5]

end MLC.ArmTen
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real UpperHalfPlane ENNReal NNReal unitInterval

namespace MLC.ArmTen
open MLC.FinOrb MLC.Short

/-! ## 3. Lengths in a covering

Section 9 measures a path by the variation of its lift in `ℍ`, Section 10 by the integral of the
hyperbolic density along a locally Lipschitz path.
-/

/--
a path of finite variation has a parametrization that is Lipschitz with constant close to its length
-/
lemma exists_repar {E : Type*} [MetricSpace E] {a b : E} (γ : Path a b) {K L : ℝ}
    (hK : 0 ≤ K) (hKL : K < L) (hv : eVariationOn γ univ ≤ ENNReal.ofReal K) :
    ∃ γ' : Path a b,
      (∀ s t : I, dist (γ' s) (γ' t) ≤ L * |(s : ℝ) - t|) ∧ ∀ t, γ' t ∈ range γ :=
  by
  have hb : LocallyBoundedVariationOn γ univ :=
    BoundedVariationOn.locallyBoundedVariationOn
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv)
  set V : I → ℝ := variationOnFromTo γ univ 0 with hV
  have hVd : ∀ u v : I, u ≤ v → dist (γ u) (γ v) ≤ V v - V u ∧ 0 ≤ V v - V u :=
    fun u v huv =>
    by
    have h1 : V v - V u = variationOnFromTo γ univ u v := by
      rw [hV, ← variationOnFromTo.add hb (mem_univ 0) (mem_univ u) (mem_univ v)]; ring
    have h2 : 0 ≤ variationOnFromTo γ univ u v := variationOnFromTo.nonneg_of_le _ _ huv
    refine ⟨?_, by rw [h1]; exact h2⟩
    rw [h1, variationOnFromTo.eq_of_le _ _ huv, dist_edist]
    refine ENNReal.toReal_mono (hb u v (mem_univ _) (mem_univ _)) ?_
    exact eVariationOn.edist_le _ ⟨mem_univ _, le_rfl, huv⟩ ⟨mem_univ _, huv, le_rfl⟩
  have hV0 : V 0 = 0 := variationOnFromTo.self _ _ _
  have hV1 : V 1 ≤ K :=
    by
    rw [hV, variationOnFromTo.eq_of_le _ _ zero_le_one]
    exact
      ENNReal.toReal_le_of_le_ofReal hK ((eVariationOn.mono _ inter_subset_left).trans hv)
  set η := L - K with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set φ : I → ℝ := fun t => V t + η * t with hφ
  have hφm : ∀ u v : I, u ≤ v → V v - V u ≤ φ v - φ u := fun u v huv =>
    by
    have : (u : ℝ) ≤ v := huv
    simp only [hφ]; nlinarith
  have hφm' : Monotone φ := fun u v huv => by linarith [hφm u v huv, (hVd u v huv).2]
  set sg : ℝ → I := fun x => sSup {t | φ t ≤ x} with hsg
  have h1 : ∀ x u, sg x < u → x < φ u := fun x u hu =>
    not_le.1 fun h => not_lt.2 (le_sSup h) hu
  have h2 : ∀ x v, v < sg x → φ v ≤ x := fun x v hv' =>
    by
    obtain ⟨w, hw, hvw⟩ := lt_sSup_iff.1 hv'
    exact (hφm' hvw.le).trans hw
  have key : ∀ x y, x ≤ y → dist (γ (sg x)) (γ (sg y)) ≤ y - x := fun x y hxy =>
    by
    have hle : sg x ≤ sg y := sSup_le_sSup fun t ht => le_trans ht hxy
    rcases hle.eq_or_lt with h | h
    · rw [h, dist_self]; linarith
    have hn1 : (𝓝[>] (sg x)).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, h⟩
    have hn2 : (𝓝[<] (sg y)).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, h⟩
    have g1 : ∀ v ∈ Ioo (sg x) (sg y), dist (γ (sg x)) (γ v) ≤ y - x := fun v hv' =>
      by
      have hT :
        Tendsto (fun u => dist (γ u) (γ v)) (𝓝[>] (sg x)) (𝓝 (dist (γ (sg x)) (γ v))) :=
        ((γ.continuous.tendsto _).mono_left nhdsWithin_le_nhds).dist tendsto_const_nhds
      refine le_of_tendsto hT ?_
      filter_upwards [Ioo_mem_nhdsGT hv'.1] with u hu
      have := (hVd u v hu.2.le).1; have := hφm u v hu.2.le
      linarith [h1 x u hu.1, h2 y v hv'.2]
    have hT :
      Tendsto (fun v => dist (γ (sg x)) (γ v)) (𝓝[<] (sg y))
        (𝓝 (dist (γ (sg x)) (γ (sg y)))) :=
      tendsto_const_nhds.dist ((γ.continuous.tendsto _).mono_left nhdsWithin_le_nhds)
    refine le_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsLT h] with v hv' using g1 v hv'
  have hL0 : 0 ≤ L := by linarith
  have hlip : ∀ s t : I, dist (γ (sg (L * s))) (γ (sg (L * t))) ≤ L * |(s : ℝ) - t| :=
    fun s t => by
    rcases le_total (s : ℝ) t with h | h
    · refine (key _ _ (mul_le_mul_of_nonneg_left h hL0)).trans (le_of_eq ?_)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    · rw [dist_comm]
      refine (key _ _ (mul_le_mul_of_nonneg_left h hL0)).trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith)]; ring
  have hs0 : sg (L * (0 : I)) = 0 :=
    by
    refine le_antisymm (sSup_le fun t ht => ?_) bot_le
    have h3 : φ t ≤ 0 := by simpa using ht
    have h4 := (hVd 0 t bot_le).2
    rw [hV0, sub_zero] at h4
    have h5 : (t : ℝ) ≤ 0 := by simp only [hφ] at h3; nlinarith
    exact h5
  have hs1 : sg (L * (1 : I)) = 1 :=
    by
    refine le_antisymm le_top (le_sSup ?_)
    change φ 1 ≤ L * ((1 : I) : ℝ)
    simp only [hφ, Icc.coe_one, mul_one]; linarith
  refine
    ⟨⟨⟨fun t => γ (sg (L * t)), ?_⟩, by simp only [hs0, γ.source], by
        simp only [hs1, γ.target]⟩,
      hlip, fun t => ⟨_, rfl⟩⟩
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun s t => hlip s t).continuous

variable {X : Set ℂ} {q : ℍ → ℂ}

/-- `λ (q z) |g'(0)| = 2` for `g` the covering read in the disk centered at `z` -/
lemma lam_disk (h : Cov X q) (hX : IsOpen X) (z : ℍ) :
    Cusp.lam X (q z) * ‖deriv (disk q z) 0‖ = 2 ∧
      0 < ‖deriv (disk q z) 0‖ ∧ 0 < Cusp.lam X (q z) :=
  by
  have h1 := (Cov.univ h z).lam_mul hX (mem_ball_self one_pos)
  rw [disk_zero, norm_zero] at h1
  have h2 : 0 < ‖deriv (disk q z) 0‖ :=
    norm_pos_iff.2 ((Cov.univ h z).deriv_ne 0 (mem_ball_self one_pos))
  have h3 : Cusp.lam X (q z) * ‖deriv (disk q z) 0‖ = 2 := by linarith
  exact ⟨h3, h2, by by_contra! h4; linarith [mul_nonpos_of_nonpos_of_nonneg h4 h2.le]⟩

lemma norm_ycay_le (z w : ℍ) :
    ‖ycay z w‖ ≤ dist w z / 2 ∧ dist w z / 2 ≤ Real.cosh (dist w z / 2) * ‖ycay z w‖ :=
  by
  have h0 : 0 ≤ dist w z / 2 := by positivity
  have hc := Real.cosh_pos (dist w z / 2)
  have h1 := Real.self_le_sinh_iff.2 h0
  rw [norm_ycay, Real.tanh_eq_sinh_div_cosh]
  refine ⟨?_, by rw [mul_div_cancel₀ _ hc.ne']; exact h1⟩
  rw [← Real.tanh_eq_sinh_div_cosh]; exact tanh_le h0

lemma ycay_tendsto (z : ℍ) : Tendsto (fun w => ycay z w) (𝓝 z) (𝓝 0) :=
  by
  refine squeeze_zero_norm (fun w => (norm_ycay_le z w).1) ?_
  have : Tendsto (fun w : ℍ => dist w z / 2) (𝓝 z) (𝓝 (dist z z / 2)) :=
    ((continuous_id.dist continuous_const).div_const 2).tendsto z
  simpa using this

lemma disk_near (h : Cov X q) (z : ℍ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ‖q w - q z - ycay z w * deriv (disk q z) 0‖ ≤ ε * ‖ycay z w‖ :=
  by
  have h1 : HasDerivAt (disk q z) (deriv (disk q z) 0) 0 :=
    ((Cov.univ h z).diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have h2 := (hasDerivAt_iff_isLittleO.1 h1).def hε
  filter_upwards [(ycay_tendsto z).eventually h2] with w hw
  simpa [disk_ycay, disk_zero] using hw

/-- the covering is infinitesimally an isometry: upper bound for the image -/
lemma near_le (h : Cov X q) (hX : IsOpen X) (z : ℍ) {c : ℝ}
    (hc : 1 < Cusp.lam X (q z) * c) : ∀ᶠ w in 𝓝 z, ‖q w - q z‖ ≤ c * dist w z :=
  by
  obtain ⟨h1, h2, h3⟩ := lam_disk h hX z
  set A := ‖deriv (disk q z) 0‖
  have h4 : A < 2 * c := by by_contra! h5; nlinarith
  filter_upwards [disk_near h z (ε := 2 * c - A) (by linarith)] with w hw
  have h5 := norm_sub_norm_le (q w - q z) (ycay z w * deriv (disk q z) 0)
  rw [norm_mul] at h5
  have h6 := (norm_ycay_le z w).1
  have h7 := norm_nonneg (ycay z w)
  nlinarith

/-- the covering is infinitesimally an isometry: lower bound for the image -/
lemma near_ge (h : Cov X q) (hX : IsOpen X) (z : ℍ) {c : ℝ} (hc : Cusp.lam X (q z) < c) :
    ∀ᶠ w in 𝓝 z, dist w z ≤ c * ‖q w - q z‖ :=
  by
  obtain ⟨h1, h2, h3⟩ := lam_disk h hX z
  set A := ‖deriv (disk q z) 0‖
  have hc0 : 0 < c := h3.trans hc
  have h4 : 2 < c * A := by nlinarith
  set δ := (A - 2 / c) / 2 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; have : 2 / c < A := by rw [div_lt_iff₀ hc0]; linarith
    linarith
  have hδc : c * (A - δ) = c * A / 2 + 1 := by rw [hδ]; field_simp; ring
  have hch : ∀ᶠ w in 𝓝 z, 2 * Real.cosh (dist w z / 2) < c * (A - δ) :=
    by
    have :
      Tendsto (fun w : ℍ => 2 * Real.cosh (dist w z / 2)) (𝓝 z)
        (𝓝 (2 * Real.cosh (dist z z / 2))) :=
      (continuous_const.mul
            (Real.continuous_cosh.comp
              ((continuous_id.dist continuous_const).div_const 2))).tendsto
        z
    refine this.eventually_lt_const ?_
    rw [dist_self, zero_div, Real.cosh_zero, hδc]; linarith
  filter_upwards [disk_near h z hδ0, hch] with w hw hw'
  have h5 := norm_sub_norm_le (ycay z w * deriv (disk q z) 0) (q w - q z)
  rw [norm_mul, norm_sub_rev (ycay z w * deriv (disk q z) 0)] at h5
  have h6 := (norm_ycay_le z w).2
  have h7 := norm_nonneg (ycay z w)
  have h8 : (A - δ) * ‖ycay z w‖ ≤ ‖q w - q z‖ := by nlinarith
  calc
    dist w z ≤ 2 * Real.cosh (dist w z / 2) * ‖ycay z w‖ := by linarith
    _ ≤ c * (A - δ) * ‖ycay z w‖ := by gcongr
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- the covering is locally bi-Lipschitz -/
lemma near_pair (h : Cov X q) (z : ℍ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 z, ∀ w ∈ U, ∀ w' ∈ U,
    dist w w' ≤ C * ‖q w - q w'‖ ∧ ‖q w - q w'‖ ≤ C * dist w w' := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h1 : HasStrictDerivAt (q ∘ UpperHalfPlane.ofComplex) (dh q z) z :=
    ((DifferentiableOn.analyticOnNhd (fun z hz => (h.hol ⟨z, hz⟩).differentiableWithinAt) hU)
        _ z.im_pos).hasStrictDerivAt
  set A := ‖dh q z‖ with hA
  have hA0 : 0 < A := norm_pos_iff.2 (h.dh_ne z)
  have h2 := h1.hasStrictFDerivAt.isLittleO.def (half_pos hA0)
  have h3 : Tendsto (fun p : ℍ × ℍ => ((p.1 : ℂ), (p.2 : ℂ))) (𝓝 (z, z)) (𝓝 ((z : ℂ), (z : ℂ))) :=
    ((UpperHalfPlane.continuous_coe.comp continuous_fst).prodMk
        (UpperHalfPlane.continuous_coe.comp continuous_snd)).tendsto (z, z)
  have h4 := h3.eventually h2
  rw [nhds_prod_eq, eventually_iff, mem_prod_same_iff] at h4
  obtain ⟨U, hU1, hU2⟩ := h4
  replace hU2 : ∀ w ∈ U, ∀ w' ∈ U, ‖q w - q w' - ((w : ℂ) - w') * dh q z‖ ≤ A / 2 * ‖(w : ℂ)
      - w'‖ := fun w hw w' hw' => by
    simpa using hU2 (mk_mem_prod hw hw')
  have hy := z.im_pos
  have hV : {w : ℍ | z.im / 2 < w.im ∧ w.im < 2 * z.im} ∈ 𝓝 z :=
    ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter (isOpen_lt
        UpperHalfPlane.continuous_im continuous_const)).mem_nhds ⟨show z.im / 2 < z.im by
        linarith, show z.im < 2 * z.im by linarith⟩
  refine ⟨2 / (z.im / 2) / A + 2 * A * (4 * z.im), by positivity, U ∩ ({w | z.im / 2 < w.im ∧ w.im
      < 2 * z.im} ∩ ball z (1 / 2)),
    inter_mem hU1 (inter_mem hV (ball_mem_nhds _ (by norm_num))), fun w hw w' hw' => ?_⟩
  have h5 := hU2 w hw.1 w' hw'.1
  set e := ‖(w : ℂ) - w'‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have h6 := norm_sub_norm_le (((w : ℂ) - w') * dh q z) (q w - q w')
  have h7 := norm_sub_norm_le (q w - q w') (((w : ℂ) - w') * dh q z)
  rw [norm_mul, norm_sub_rev (((w : ℂ) - w') * dh q z)] at h6
  rw [norm_mul] at h7
  have hd1 : dist w w' < 1 := by
    have := dist_triangle_right w w' z
    linarith [mem_ball.1 hw.2.2, mem_ball.1 hw'.2.2]
  have hd0 := dist_nonneg (x := w) (y := w')
  -- the euclidean and the hyperbolic distance
  have h8 : e ≤ 4 * z.im * dist w w' := by
    have h9 := UpperHalfPlane.dist_coe_le w w'
    rw [dist_eq_norm] at h9
    have h10 : Real.exp (dist w w') - 1 ≤ 2 * dist w w' := by
      have := Real.abs_exp_sub_one_le (x := dist w w') (by rw [abs_of_nonneg hd0]; exact hd1.le)
      rw [abs_of_nonneg hd0] at this; exact (le_abs_self _).trans this
    calc e ≤ w'.im * (Real.exp (dist w w') - 1) := h9
      _ ≤ 2 * z.im * (2 * dist w w') := mul_le_mul hw'.2.1.2.le h10 (by
          linarith [Real.add_one_le_exp (dist w w')]) (by linarith)
      _ = _ := by ring
  have h11 : dist w w' ≤ e / (z.im / 2) := by
    have hs : z.im / 2 ≤ √(w.im * w'.im) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [hw.2.1.1, hw'.2.1.1]
    rw [UpperHalfPlane.dist_eq, dist_eq_norm, ← he]
    have h12 : Real.arsinh (e / (2 * √(w.im * w'.im))) ≤ e / (2 * √(w.im * w'.im)) := by
      rw [← Real.sinh_le_sinh, Real.sinh_arsinh]; exact Real.self_le_sinh_iff.2 (by positivity)
    calc _ ≤ 2 * (e / (2 * √(w.im * w'.im))) := by gcongr
      _ = e / √(w.im * w'.im) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left he0 (by linarith) hs
  have h13 : e * A ≤ 2 * ‖q w - q w'‖ := by linarith
  have h14 : ‖q w - q w'‖ ≤ 2 * A * e := by nlinarith
  have hqn := norm_nonneg (q w - q w')
  rw [add_mul, add_mul]
  constructor
  · have h15 : dist w w' ≤ 2 / (z.im / 2) / A * ‖q w - q w'‖ := by
      refine h11.trans ?_
      rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have : 0 ≤ 2 * A * (4 * z.im) * ‖q w - q w'‖ := by positivity
    linarith
  · have h16 : ‖q w - q w'‖ ≤ 2 * A * (4 * z.im) * dist w w' := by
      refine h14.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left h8 (by positivity)) (by ring))
    have : 0 ≤ 2 / (z.im / 2) / A * dist w w' := by positivity
    linarith

/-- **from Section 9 to Section 10**: the projection of a path of `ℍ` of variation at most `K` is
homotopic to a locally Lipschitz path of
hyperbolic length less than `L`, for every `L > K` -/
lemma project (h : Cov X q) (hX : IsOpen X) {a b : ℍ} (γ : Path a b) {K L : ℝ} (hK : 0 ≤ K)
    (hKL : K < L)
    (hv : eVariationOn γ univ ≤ ENNReal.ofReal K) :
    ∃ γ' : Path a b, (∀ t, γ' t ∈ range γ) ∧ LocallyLipschitz (γ'.map h.hol.continuous).extend ∧
      Centers.len (Cusp.lam X) (γ'.map h.hol.continuous).extend 0 1 ≤ ENNReal.ofReal L := by
  obtain ⟨γ', h1, h2⟩ := exists_repar γ hK hKL hv
  have hL : 0 ≤ L := by linarith
  have e0 : ∀ t : ℝ, (γ'.map h.hol.continuous).extend t = q (γ'.extend t) := fun t => rfl
  have h1' : ∀ s t : ℝ, dist (γ'.extend s) (γ'.extend t) ≤ L * |s - t| := fun s t => by
    refine (h1 _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    have := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul s t
    simpa [Subtype.dist_eq, Real.dist_eq] using this
  refine ⟨γ', h2, fun t => ?_, ?_⟩
  · obtain ⟨C, hC, U, hU, hU'⟩ := near_pair h (γ'.extend t)
    refine ⟨⟨C * L, by positivity⟩, γ'.extend ⁻¹' U,
        γ'.continuous_extend.continuousAt.preimage_mem_nhds hU, LipschitzOnWith.of_dist_le_mul fun
        x hx y hy => ?_⟩
    rw [e0, e0, dist_eq_norm, Real.dist_eq]
    refine (hU' _ hx _ hy).2.trans ?_
    change _ ≤ C * L * |x - y|
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h1' x y) hC
  · have key : ∀ t : ℝ, ENNReal.ofReal (Cusp.lam X ((γ'.map h.hol.continuous).extend t))
      * ‖deriv (γ'.map h.hol.continuous).extend t‖ₑ ≤ ENNReal.ofReal L := fun t => by
      obtain ⟨-, -, hl⟩ := lam_disk h hX (γ'.extend t)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (Cusp.lam_nonneg _ _), e0]
      refine ENNReal.ofReal_le_ofReal (le_of_forall_gt_imp_ge_of_dense fun M hM => ?_)
      set l := Cusp.lam X (q (γ'.extend t)) with hl'
      have hM0 : 0 < M := hL.trans_lt hM
      -- a constant `c` with `l c > 1` and `l c L ≤ M`
      obtain ⟨m, hm1, hm2⟩ : ∃ m : ℝ, 1 < m ∧ m * L ≤ M := by
        rcases hL.eq_or_lt with h0 | h0
        · exact ⟨2, by norm_num, by rw [← h0]; linarith⟩
        · exact ⟨M / L, by rwa [one_lt_div h0], by rw [div_mul_cancel₀ _ h0.ne']⟩
      have h3 := near_le h hX (γ'.extend t) (c := m / l)
        (by rw [← hl', mul_div_cancel₀ _ hl.ne']; exact hm1)
      have hc0 : 0 ≤ m / l := by positivity
      have h4 : ‖deriv (γ'.map h.hol.continuous).extend t‖ ≤ m / l * L := by
        refine norm_deriv_le_of_lip' (by positivity) ?_
        filter_upwards [γ'.continuous_extend.continuousAt.eventually h3] with x hx
        rw [e0, e0, Real.norm_eq_abs, mul_assoc]
        exact hx.trans (mul_le_mul_of_nonneg_left (h1' x t) hc0)
      calc l * _ ≤ l * (m / l * L) := by gcongr
        _ = m * L := by field_simp
        _ ≤ M := hm2
    calc _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal L := lintegral_mono fun t => key t
      _ = _ := by simp

/-- two paths of `ℍ` with the same ends have homotopic projections -/
lemma project_hom (h : Cov X q) {a b : ℍ} (γ γ' : Path a b) {x y : ℂ} {β β' : Path x y}
    (h1 : ∀ t, β t = q (γ t)) (h2 : ∀ t, β' t = q (γ' t)) : Centers.HomIn X β β' :=
  by
  have hU : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  have hm :
    ∀ p : I × I, 0 < ((1 - (p.1 : ℝ)) • (γ p.2 : ℂ) + (p.1 : ℝ) • (γ' p.2 : ℂ)).im :=
    fun p => hU (γ p.2).im_pos (γ' p.2).im_pos (by linarith [p.1.property.2]) p.1.property.1
        (by ring)
  let G : I × I → ℍ := fun p =>
    ⟨(1 - (p.1 : ℝ)) • (γ p.2 : ℂ) + (p.1 : ℝ) • (γ' p.2 : ℂ), hm p⟩
  have hG : Continuous G :=
    by
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
    have c1 : Continuous fun p : I × I => (γ p.2 : ℂ) :=
      UpperHalfPlane.continuous_coe.comp (γ.continuous.comp continuous_snd)
    have c2 : Continuous fun p : I × I => (γ' p.2 : ℂ) :=
      UpperHalfPlane.continuous_coe.comp (γ'.continuous.comp continuous_snd)
    have c3 : Continuous fun p : I × I => (p.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub c3).smul c1).add (c3.smul c2)
  have e : ∀ s : I, ∀ z : ℂ, (1 - (s : ℝ)) • z + (s : ℝ) • z = z := fun s z => by
    rw [← add_smul, sub_add_cancel, one_smul]
  refine
    Centers.HomIn.of_family (fun p => q (G p)) (h.hol.continuous.comp hG) (fun t => ?_)
      (fun t => ?_) (fun s => ?_) (fun s => ?_) fun p => h.maps _
  · rw [h1]; congr 1; apply UpperHalfPlane.ext; simp [G]
  · rw [h2]; congr 1; apply UpperHalfPlane.ext; simp [G]
  · rw [← β.source, h1]; congr 1; apply UpperHalfPlane.ext;
    simp only [G, γ.source, γ'.source]; exact e s _
  · rw [← β.target, h1]; congr 1; apply UpperHalfPlane.ext;
    simp only [G, γ.target, γ'.target]; exact e s _

/-- **from Section 10 to Section 9**: the variation of a lift is at most the hyperbolic length -/
lemma var_le_len (h : Cov X q) (hX : IsOpen X) {a b : ℍ} (γ : Path a b) {x y : ℂ} {β : Path x y}
    (h1 : ∀ t, β t = q (γ t)) (hβ : LocallyLipschitz β.extend) :
    eVariationOn γ univ ≤ Centers.len (Cusp.lam X) β.extend 0 1 := by
  have e0 : ∀ t : ℝ, β.extend t = q (γ.extend t) := fun t => h1 _
  have hγ : LocallyLipschitz γ.extend := fun t => by
    obtain ⟨C, hC, U, hU, hU'⟩ := near_pair h (γ.extend t)
    obtain ⟨M, s, hs, hs'⟩ := hβ t
    refine ⟨⟨C, hC⟩ * M, s ∩ γ.extend ⁻¹' U, inter_mem hs
        (γ.continuous_extend.continuousAt.preimage_mem_nhds hU), LipschitzOnWith.of_dist_le_mul
        fun x hx y hy => ?_⟩
    refine (hU' _ hx.2 _ hy.2).1.trans ?_
    rw [← e0, ← e0, ← dist_eq_norm]
    change _ ≤ C * M * dist x y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs'.dist_le_mul x hx.1 y hy.1) hC
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Cusp.lam X (β.extend t)) * ‖deriv β.extend t‖ₑ with
      hg
  have key : ∀ s t : ℝ, s ≤ t → edist (γ.extend t) (γ.extend s) ≤ ∫⁻ r in Ioc s t, g r := fun s t
      hst => by
    have hu : LocallyLipschitz fun r => dist (γ.extend r) (γ.extend s) :=
      (LipschitzWith.dist_left (γ.extend s)).locallyLipschitz.comp hγ
    have h2 := Centers.ftc hu hst (g := g) ?_
    · rw [dist_self, sub_zero, ← edist_dist, ← setLIntegral_congr Ioc_ae_eq_Icc] at h2; exact h2
    filter_upwards [Centers.ae_diff hβ] with r hr _ hd
    rw [hg]; dsimp only
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Cusp.lam_nonneg _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ∀ ε > 0, deriv (fun r => dist (γ.extend r) (γ.extend s)) r ≤ (Cusp.lam X (β.extend
        r) + ε) * (‖deriv β.extend r‖ + ε) := fun ε hε => by
      have hl := Cusp.lam_nonneg X (β.extend r)
      refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_deriv_le_of_lip' (by
          positivity) ?_))
      have h4 := γ.continuous_extend.continuousAt.eventually (near_ge h hX (γ.extend r) (c :=
          Cusp.lam X (β.extend r) + ε) (by rw [← e0]; linarith))
      have h5 := (hasDerivAt_iff_isLittleO.1 hr.hasDerivAt).def hε
      filter_upwards [h4, h5] with v hv hv'
      rw [← e0, ← e0] at hv
      have h6 := norm_sub_norm_le (β.extend v - β.extend r) ((v - r) • deriv β.extend r)
      rw [norm_smul] at h6
      have h7 : ‖β.extend v - β.extend r‖ ≤ (‖deriv β.extend r‖ + ε) * ‖v - r‖ := by linarith
      rw [Real.norm_eq_abs, mul_assoc]
      refine (abs_dist_sub_le _ _ _).trans (hv.trans (mul_le_mul_of_nonneg_left h7 (by positivity)))
    have h4 : Tendsto (fun ε : ℝ => (Cusp.lam X (β.extend r) + ε) * (‖deriv β.extend r‖ + ε))
        (𝓝[>] 0) (𝓝 (Cusp.lam X (β.extend r) * ‖deriv β.extend r‖)) := by
      have : Continuous fun ε : ℝ => (Cusp.lam X (β.extend r) + ε) * (‖deriv β.extend r‖ + ε) :=
          by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h4 (by filter_upwards [self_mem_nhdsWithin] with ε hε using h3 ε hε)
  refine iSup_le fun p => ?_
  obtain ⟨n, ⟨u, hu, -⟩⟩ := p
  have hu' : ∀ i, ((u i : I) : ℝ) ≤ u (i + 1) := fun i => hu (Nat.le_succ i)
  have h5 : ∀ n, ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) ≤ ∫⁻ r in Ioc ((u 0 : I) :
      ℝ) (u n), g r := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h6 : ((u 0 : I) : ℝ) ≤ u n := hu (Nat.zero_le n)
      rw [← Ioc_union_Ioc_eq_Ioc h6 (hu' n), lintegral_union measurableSet_Ioc
          (Ioc_disjoint_Ioc_of_le le_rfl)]
      refine add_le_add ih ?_
      have := key _ _ (hu' n)
      rwa [γ.extend_apply (u (n + 1)).property, γ.extend_apply (u n).property] at this
  exact (h5 n).trans (lintegral_mono_set fun r hr => ⟨(u 0).property.1.trans hr.1.le, hr.2.trans (u
      n).property.2⟩)

/-- the lift of a homotopy with fixed ends -/
lemma lift_hom (h : Cov X q) {a b : ℍ} (Λ : Path a b) {x y : ℂ} {β β' : Path x y} (h1 : ∀ t, β t =
    q (Λ t)) (hh : Centers.HomIn X β β') :
    ∃ γ : Path a b, ∀ t, β' t = q (γ t) := by
  obtain ⟨F, hF⟩ := hh
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (isQuotientMap_projIcc (h := zero_le_one'
      ℝ)).locallyPathConnectedSpace
  -- two lifts of a path that start at the same point are equal
  have huniq : ∀ g₁ g₂ : I → ℍ, Continuous g₁ → Continuous g₂ → (∀ t, q (g₁ t) = q (g₂ t))
      → g₁ 0 = g₂ 0 → g₁ = g₂ := fun g₁ g₂ c1 c2 he h0 => by
    obtain ⟨G, -, hG⟩ := h.cov.existsUnique_continuousMap_lifts (⟨fun t => q (g₂ t),
        h.hol.continuous.comp c2⟩ : C(I, ℂ))
      (a₀ := 0) (e₀ := g₂ 0) rfl fun t => h.maps _
    have e1 := hG ⟨g₁, c1⟩ ⟨h0, funext he⟩
    have e2 := hG ⟨g₂, c2⟩ ⟨rfl, rfl⟩
    exact congrArg (fun f : C(I, ℍ) => (f : I → ℍ)) (e1.trans e2.symm)
  obtain ⟨G, ⟨hG0, hG1⟩, -⟩ := h.cov.existsUnique_continuousMap_lifts (F.toContinuousMap : C(I ×
      I, ℂ))
      (a₀ := (0, 0)) (e₀ := a) (by change q a = F (0, 0); rw [F.apply_zero]; change q a = β 0; rw
          [h1, Λ.source]) hF
  have hG2 : ∀ p, q (G p) = F p := fun p => congrFun hG1 p
  have g1 : (fun t => G (0, t)) = Λ := huniq _ _ (by fun_prop) Λ.continuous (fun t => by
      rw [hG2, F.apply_zero, ← h1]; rfl) (by rw [hG0, Λ.source])
  have g2 : (fun s => G (s, 0)) = fun _ => a := huniq _ _ (by fun_prop) continuous_const (fun s =>
      by rw [hG2, F.source, ← β.source, h1, Λ.source]) hG0
  have g3 : (fun s => G (s, 1)) = fun _ => b := by
    have e : G (0, 1) = b := by rw [congrFun g1 1, Λ.target]
    exact huniq _ _ (by fun_prop) continuous_const (fun s => by rw [hG2, F.target, ← β.target, h1,
        Λ.target]) e
  exact ⟨⟨⟨fun t => G (1, t), by fun_prop⟩, congrFun g2 1, congrFun g3 1⟩, fun t => by
    change β' t = q (G (1, t)); rw [hG2, F.apply_one]; rfl⟩

end MLC.ArmTen
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real UpperHalfPlane ENNReal NNReal unitInterval

namespace MLC.ArmTen
open MLC.FinOrb MLC.Short MLC.Center

/-! ## 4. Pairs and their lengths -/

lemma glue_cont {E : Type*} [TopologicalSpace E] {g : ℝ → E} {v : E}
    (hg : ContinuousOn g (Ioi 0)) (h : Tendsto g (𝓝[>] 0) (𝓝 v)) :
    Continuous fun x : ℝ => if 0 < x then g x else v :=
  by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (continuousAt_const (y := v)).congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [ite_eq_right (not_lt.2 (le_of_lt hy))]
  · rw [ContinuousAt, ite_eq_right (lt_irrefl _), ← nhdsLE_sup_nhdsGT]
    refine Tendsto.sup ?_ ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [ite_eq_right (not_lt.2 hy)]
    · refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [ite_eq_left (mem_Ioi.1 hy)]
  · refine (hg.continuousAt (Ioi_mem_nhds hx)).congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [ite_eq_left (mem_Ioi.1 hy)]

lemma ee_pt (φ : ℝ) {s : ℝ} (hs : 0 < s) :
    ee (pt φ s) = ((Real.exp (-(2 * π * s)) : ℝ) : ℂ) * Centers.uc φ :=
  by
  rw [ee, Centers.uc, ofReal_exp, ← Complex.exp_add, pt_coe hs, ←
    Complex.re_add_im (⟨φ, s⟩ : ℂ)]
  congr 1; push_cast; linear_combination (2 * π * s : ℂ) * I_sq

variable {C : ℝ} {D : Data C} {Z : Dyn D} {B : ℕ → ℂ → ℂ} {Y : ℂ → ℂ → ℂ}

lemma marks_eq (hB : Centers.Coord Z.c (D.k * D.nm) B) :
    Centers.Sys.marks (D.k * D.nm) B = range Z.w :=
  by
  have h0 : ∀ i < D.k * D.nm, B i 0 = Z.w i := fun i hi => by
    rw [← coord_eq Z hB i hi (mem_ball_self one_pos), Z.B_zero]
  ext z; constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, (h0 i hi).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi, h⟩ := Dyn.exists_rep D j
    exact ⟨i, hi, by rw [h0 i hi, Z.w_congr h]⟩

lemma adm_iff (hB : Centers.Coord Z.c (D.k * D.nm) B) (z : ℂ) :
    z ∈ Centers.Adm Z.c (D.k * D.nm) B ↔ Z.Adm z :=
  by
  refine and_congr_right fun _ => ⟨fun h j b hb hz => ?_, fun h i hi b hb hz => ?_⟩
  · obtain ⟨i, hi, hij⟩ := Dyn.exists_rep D j
    by_contra! hc
    exact
      h i hi b hc
        (by rw [← coord_eq Z hB i hi (mem_ball_zero_iff.2 hb), ← Z.B_congr hij, hz])
  · have hb1 : ‖b‖ < 1 := by linarith
    have := h i b hb1 (by rw [coord_eq Z hB i hi (mem_ball_zero_iff.2 hb1), hz])
    linarith

/-- the internal ray lands at the boundary value of the closed coordinate -/
lemma lim_B (hB : Centers.Coord Z.c (D.k * D.nm) B) {i : ℕ} (hi : i < D.k * D.nm) (φ : ℝ) :
    Tendsto (fun s : ℝ => Z.B i (ee (pt φ s))) (𝓝[>] 0) (𝓝 (B i (Centers.uc φ))) :=
  by
  have h1 :
    Tendsto (fun s : ℝ => ((Real.exp (-(2 * π * s)) : ℝ) : ℂ) * Centers.uc φ) (𝓝[>] 0)
      (𝓝 (Centers.uc φ)) :=
    by
    have : Continuous fun s : ℝ => ((Real.exp (-(2 * π * s)) : ℝ) : ℂ) * Centers.uc φ := by
      fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 :
    ∀ s : ℝ, 0 < s → ((Real.exp (-(2 * π * s)) : ℝ) : ℂ) * Centers.uc φ ∈ ball (0 : ℂ) 1 :=
    fun s hs =>
    by
    rw [mem_ball_zero_iff, norm_mul, Centers.norm_uc, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    have : 0 < 2 * π * s := by positivity
    linarith
  have h3 :=
    ((hB.chart i hi).cont (Centers.uc φ) (by simp [Centers.norm_uc])).tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨h1, by
          filter_upwards [self_mem_nhdsWithin] with s hs using
            ball_subset_closedBall (h2 s hs)⟩)
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, ee_pt φ hs, coord_eq Z hB i hi (h2 s hs)]

lemma uc_round (φ : ℝ) : Centers.uc (φ - round φ) = Centers.uc φ := by
  rw [Centers.uc, Centers.uc, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-round φ, by push_cast; ring⟩

/--
the two notions of a pair agree for the representative of the internal angle in `(-1/2, 1/2)`
-/
theorem isPair_iff (hr : ∀ ϑ d, Z.ray ϑ d = Centers.ray Y Z.c ϑ d)
    (hB : Centers.Coord Z.c (D.k * D.nm) B) {i : ℕ} (hi : i < D.k * D.nm) {φ ϑ : ℝ}
    (h1 : -(1 / 2) < φ) (h2 : φ < 1 / 2) :
    Centers.IsPair Y Z.c (D.k * D.nm) B i φ ϑ ↔ Z.IsPair i φ ϑ :=
  by
  have hray : Z.ray ϑ = Centers.ray Y Z.c ϑ := funext (hr ϑ)
  constructor
  · intro h
    exact
      ⟨h1, h2, by simpa using h.ne 0, h.per, _, lim_B hB hi φ, by rw [hray]; exact h.land⟩
  · intro h
    obtain ⟨z₀, h3, h4⟩ := h.land
    refine ⟨hi, fun m hm => ?_, h.per, ?_⟩
    · have h5 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have h6 : m = 0 := by have := h5.1; have := h5.2; norm_cast at *; omega
      exact h.ne (by rw [hm, h6]; simp)
    · rw [Centers.Lands, ← hray, ← tendsto_nhds_unique h3 (lim_B hB hi φ)]; exact h4

/-- the representative of the internal angle of a pair of Section 10 -/
lemma pair_round {n i : ℕ} {φ ϑ : ℝ} {c : ℂ} (h : Centers.IsPair Y c n B i φ ϑ) :
    φ - round φ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ Centers.IsPair Y c n B i (φ - round φ) ϑ := by
  obtain ⟨l, hl, m, hm⟩ := h.per
  obtain ⟨φ', h1, h2, h3⟩ := (show MLC.ArmLoop.Per φ from ⟨⟨l, hl, m, by linarith⟩, h.ne⟩).repr
  obtain ⟨m', hm'⟩ := MLC.ArmLoop.ex_eq.1 h3
  have h4 : φ - round φ = φ' := by
    have h5 := MLC.ArmWire.round_zero h1
    rw [hm', round_add_intCast] at h5
    have h6 : (round φ : ℝ) = -m' := by exact_mod_cast (show round φ = -m' by omega)
    rw [h6, hm']; ring
  rw [h4]
  refine ⟨h1, h.lt, h2.2, ?_, by rw [← h4, uc_round]; exact h.land⟩
  obtain ⟨⟨q, hq, r, hr⟩, -⟩ := h2
  exact ⟨q, hq, r, by linarith⟩

/--
the path of a pair of Section 10 lifts to the path of Section 9, from `Φ_i(φ + i sh)` to the end
`u d`
-/
theorem exists_path (hr : ∀ ϑ d, Z.ray ϑ d = Centers.ray Y Z.c ϑ d)
    (hB : Centers.Coord Z.c (D.k * D.nm) B) {i : ℕ} (hi : i < D.k * D.nm) {φ ϑ : ℝ}
    {u : ℝ → ℍ} (hu : Z.IsEnd i φ ϑ u) (d : ℝ) :
    ∃ Λ : Path (Z.Φ i (pt φ sh)) (u d),
      ∀ t, Z.p i (Λ t) = Centers.bf Y Z.c ϑ d (B i) (Centers.uc φ) t :=
  by
  obtain ⟨v, h1, h2⟩ := hu.lim
  have hv : Z.p i v = B i (Centers.uc φ) :=
    by
    have h3 := ((Z.p_cov i).hol.continuous.tendsto v).comp h1
    refine tendsto_nhds_unique (h3.congr fun s => ?_) (lim_B hB hi φ)
    rw [Function.comp_apply, Z.Φ_p]
  have hπ := Real.pi_pos
  set s : ℝ → ℝ := fun x => -Real.log (1 - min x (1 / 2)) / (2 * π) with hs
  have hm : ∀ x, 1 / 2 ≤ 1 - min x (1 / 2 : ℝ) := fun x => by
    linarith [min_le_right x (1 / 2 : ℝ)]
  have hsc : Continuous s :=
    ((Continuous.log (by fun_prop) fun x => by linarith [hm x]).neg).div_const _
  have hs0 : ∀ x, 0 < x → 0 < s x := fun x hx =>
    by
    have : 0 < min x (1 / 2 : ℝ) := lt_min hx (by norm_num)
    exact
      div_pos (neg_pos.2 (Real.log_neg (by linarith [hm x]) (by linarith))) (by positivity)
  have hse : ∀ x, Real.exp (-(2 * π * s x)) = 1 - min x (1 / 2) := fun x =>
    by
    rw [hs]; dsimp only
    rw [mul_div_cancel₀ _ (by positivity), neg_neg, Real.exp_log (by linarith [hm x])]
  have ha :=
    glue_cont (g := fun x => Z.Φ i (pt φ (s x))) (v := v)
      (((Z.Φ_cont i).comp_continuousOn (continuousOn_pt φ)).comp hsc.continuousOn
        fun x hx => hs0 x hx)
      (h1.comp
        (tendsto_nhdsWithin_iff.2
          ⟨by simpa [hs] using (hsc.tendsto 0).mono_left nhdsWithin_le_nhds, by
            filter_upwards [self_mem_nhdsWithin] with x hx using hs0 x hx⟩))
  have hb :=
    glue_cont (g := fun x : ℝ => u (d + (1 / x - 1))) (v := v)
      (hu.cont.comp_continuousOn
        (by
          refine
            continuousOn_const.add
              ((continuousOn_const.div continuousOn_id fun x hx => (ne_of_gt hx)).sub
                continuousOn_const)))
      (h2.comp
        (tendsto_atTop_add_const_left _ _
          (tendsto_atTop_add_const_right _ _
            (by simpa using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))))
  set a : ℝ → ℍ := fun x => if 0 < x then Z.Φ i (pt φ (s x)) else v
  set b : ℝ → ℍ := fun x => if 0 < x then u (d + (1 / x - 1)) else v
  have hL :
    Continuous fun t : I => if (t : ℝ) ≤ 1 / 2 then a (1 / 2 - t) else b (2 * t - 1) :=
    Continuous.if_le (ha.comp (by fun_prop)) (hb.comp (by fun_prop)) continuous_subtypeVal
      continuous_const fun t ht => by rw [ht]; simp [a, b]
  refine ⟨⟨⟨_, hL⟩, ?_, ?_⟩, fun t => ?_⟩
  · have : s (1 / 2) = sh := by
      rw [hs]; dsimp only
      rw [min_self, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg, sh]
    simp only [Icc.coe_zero, sub_zero, a]
    rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num), this]
  · simp only [Icc.coe_one, b]
    rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]; norm_num
  · change Z.p i (if (t : ℝ) ≤ 1 / 2 then a (1 / 2 - t) else b (2 * t - 1)) = _
    rw [Centers.bf]
    split_ifs with ht
    · have hrd :
        Centers.rd (1 / 2) (Centers.uc φ) (2 * t) = ((1 / 2 + t : ℝ) : ℂ) * Centers.uc φ :=
        by rw [Centers.rd]; congr 2; ring
      rw [hrd]
      rcases ht.eq_or_lt with h | h
      · simp only [a]; rw [h, ite_eq_right (by norm_num), hv]; norm_num
      · have h0 := t.property.1
        simp only [a]
        rw [ite_eq_left (by linarith), Z.Φ_p, ee_pt φ (hs0 _ (by linarith)), hse,
          min_eq_left (by linarith), show 1 - (1 / 2 - (t : ℝ)) = 1 / 2 + t by ring]
        refine coord_eq Z hB i hi ?_
        rw [mem_ball_zero_iff, norm_mul, Centers.norm_uc, mul_one, norm_real,
          Real.norm_of_nonneg (by linarith)];
        linarith
    · have h0 : 0 < 2 * (t : ℝ) - 1 := by linarith [not_le.1 ht]
      simp only [b, Centers.rfun]
      rw [ite_eq_left h0, ite_eq_right (not_le.2 h0), hu.lift, hr]

lemma cov_marks (hB : Centers.Coord Z.c (D.k * D.nm) B) (i : ℤ) :
    Cov (Centers.Sys.marks (D.k * D.nm) B)ᶜ (Z.p i) := by rw [marks_eq hB]; exact Z.p_cov i

lemma open_marks (n : ℕ) (B : ℕ → ℂ → ℂ) : IsOpen (Centers.Sys.marks n B)ᶜ :=
  (Centers.marks_finite n B).isClosed.isOpen_compl

/-- **the length of Section 9 is at most the length of Section 10** -/
theorem len_le_of_lenLE (hr : ∀ ϑ d, Z.ray ϑ d = Centers.ray Y Z.c ϑ d)
    (hB : Centers.Coord Z.c (D.k * D.nm) B) {i : ℕ} (hi : i < D.k * D.nm) {φ ϑ : ℝ}
    {u : ℝ → ℍ} (hu : Z.IsEnd i φ ϑ u) {d K : ℝ}
    (h : Centers.LenLE Y Z.c (D.k * D.nm) B i φ ϑ d K) : Z.len i φ u d ≤ ENNReal.ofReal K :=
  by
  obtain ⟨Λ, hΛ⟩ := exists_path hr hB hi hu d
  have key : ∀ K' > K, Z.len i φ u d ≤ ENNReal.ofReal K' := fun K' hK' =>
    by
    obtain ⟨x, y, β, h1, γ', h2, h3, h4, h5⟩ := h K' hK'
    obtain ⟨γ, hγ⟩ := lift_hom (cov_marks hB i) Λ (fun t => by rw [h1, hΛ]) h3
    refine
      (iInf₂_le γ fun t => ?_).trans
        ((var_le_len (cov_marks hB i) (open_marks _ _) γ hγ h2).trans h5)
    rw [← hγ, ← adm_iff hB]; exact h4 t
  have h1 : Tendsto (fun K' : ℝ => ENNReal.ofReal K') (𝓝[>] K) (𝓝 (ENNReal.ofReal K)) :=
    (ENNReal.continuous_ofReal.tendsto K).mono_left nhdsWithin_le_nhds
  exact
    ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with K' hK' using key K' hK')

/-- **the length of Section 10 is at most the length of Section 9** -/
theorem lenLE_of_len_le (hr : ∀ ϑ d, Z.ray ϑ d = Centers.ray Y Z.c ϑ d)
    (hB : Centers.Coord Z.c (D.k * D.nm) B) {i : ℕ} (hi : i < D.k * D.nm) {φ ϑ : ℝ}
    {u : ℝ → ℍ} (hu : Z.IsEnd i φ ϑ u) {d K : ℝ} (hK : 0 ≤ K)
    (h : Z.len i φ u d ≤ ENNReal.ofReal K) : Centers.LenLE Y Z.c (D.k * D.nm) B i φ ϑ d K :=
  by
  intro K' hK'
  obtain ⟨Λ, hΛ⟩ := exists_path hr hB hi hu d
  have hc := cov_marks hB i
  have h1 : Z.len i φ u d < ENNReal.ofReal ((K + K') / 2) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  rw [Dyn.len, iInf_lt_iff] at h1
  obtain ⟨γ, h2⟩ := h1
  rw [iInf_lt_iff] at h2
  obtain ⟨h3, h4⟩ := h2
  obtain ⟨γ', k1, k2, k3⟩ :=
    project hc (open_marks _ _) γ (K := (K + K') / 2) (L := K') (by linarith) (by linarith)
      h4.le
  refine
    ⟨_, _, Λ.map hc.hol.continuous, fun t => hΛ t, γ'.map hc.hol.continuous, k2,
      project_hom hc Λ γ' (fun _ => rfl) (fun _ => rfl), fun t => ?_, k3⟩
  rw [adm_iff hB]
  obtain ⟨t', ht'⟩ := k1 t
  change Z.Adm (Z.p i (γ' t))
  rw [← ht']; exact h3 t'

/-- the lengths of Section 9 depend only on `i` modulo `n` -/
lemma len_congr {i j : ℤ} (h : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) (φ : ℝ) (u : ℝ → ℍ) (d : ℝ) :
    Z.len j φ u d = Z.len i φ u d :=
  by
  have h1 : Z.p j = Z.p i :=
    Z.p_congr ((Dvd.intro_left (D.k : ℤ) (by push_cast; rfl)).trans h)
  have h2 : Z.Φ j = Z.Φ i := funext (Z.Φ_congr h)
  unfold Dyn.len; rw [h1, h2]

/-- **the bound of Section 10 for the lengths of Section 9** -/
theorem len_of_bound (hr : ∀ ϑ d, Z.ray ϑ d = Centers.ray Y Z.c ϑ d)
    (hB : Centers.Coord Z.c (D.k * D.nm) B) {d K : ℝ}
    (h : Centers.Bound Y Z.c (D.k * D.nm) d K) {i : ℤ} {φ ϑ : ℝ} {u : ℝ → ℍ}
    (hP : Z.IsPair i φ ϑ) (hu : Z.IsEnd i φ ϑ u) : Z.len i φ u d ≤ ENNReal.ofReal K :=
  by
  obtain ⟨j, hj, hij⟩ := Dyn.exists_rep D i
  have hji : ((D.k * D.nm : ℕ) : ℤ) ∣ (j : ℤ) - i := by rw [← neg_sub]; exact (dvd_neg).2 hij
  have hP' := hP.congr Z hji
  rw [len_congr hij]
  exact
    len_le_of_lenLE hr hB hj (hu.congr Z hji)
      (h B hB j φ ϑ ((isPair_iff hr hB hj hP.lo hP.hi).2 hP'))

/-- **the bound of Section 9 for the lengths of Section 10** -/
theorem bound_of_len (hr : ∀ ϑ d, Z.ray ϑ d = Centers.ray Y Z.c ϑ d) {d K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i φ ϑ u, Z.IsPair i φ ϑ → Z.IsEnd i φ ϑ u → Z.len i φ u d ≤ ENNReal.ofReal K) :
    Centers.Bound Y Z.c (D.k * D.nm) d K :=
  by
  intro B hB i φ ϑ hP
  obtain ⟨h1, h2⟩ := pair_round hP
  have h3 := (isPair_iff hr hB hP.lt h1.1 h1.2).1 h2
  obtain ⟨u, hu⟩ := h3.exists_end Z
  have h4 := lenLE_of_len_le hr hB hP.lt hu hK (h _ _ _ _ h3 hu)
  unfold Centers.LenLE at h4 ⊢
  rwa [uc_round] at h4

end MLC.ArmTen
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real UpperHalfPlane ENNReal

namespace MLC.ArmTen
open MLC.FinOrb MLC.SatRoot MLC.SatFam MLC.SatAll MLC.SatConf MLC.AMap MLC.ArmWire
open MLC.Center MLC.ArcOrder MLC.Vertex MLC.Short

/-! ## 5. Proposition 9.5(b) and Proposition 10.7 -/

lemma ext_boettcher {Y : ℂ → ℂ → ℂ} (hY : Centers.Ext Y) {c : ℂ} (h0 : Gr c 0 = 0) :
    Boettcher c fun w => Y w c :=
  by
  have hg : ∀ {w : ℂ}, 1 < ‖w‖ → Gr c 0 < Real.log ‖w‖ := fun hw => by
    rw [h0]
    exact Real.log_pos hw
  exact
    ⟨fun w hw => (hY.diffw w c hw (hg hw)).differentiableWithinAt, fun w hw w' hw' h =>
      hY.inj w w' c hw (hg hw) hw' (hg hw') h, fun w hw => hY.dyn w c hw (hg hw), hY.norm c⟩

/-- the external rays of the two sections are the same -/
lemma ray_eq_ext {Y : ℂ → ℂ → ℂ} (hY : Centers.Ext Y) {c : ℂ} (h0 : Gr c 0 = 0) {Φ : ℂ → ℂ}
    (hΦ : Boettcher c Φ) (ϑ d : ℝ) : eray Φ ϑ d = Centers.ray Y c ϑ d :=
  by
  have h1 : exp ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * ϑ * Complex.I) = Centers.wd ϑ d := by
    rw [Centers.wd, Centers.uc, ofReal_exp, ← Complex.exp_add]; congr 2; ring
  rw [eray, Centers.ray, h1]
  exact boettcher_unique hΦ (ext_boettcher hY h0) (Centers.one_lt_wd ϑ d)

lemma chain_Gr {κ C₁ : ℝ} {p n : ℕ} {ψ : ℂ → ℂ} (h : Delay.Chain κ C₁ p ψ n) :
    Gr (ψ 0) 0 = 0 :=
  Delay.orbit_bdd (Delay.center_cycle h.comp)

/--
**[Jas26b, Proposition 9.5(b)] in the form used in Section 10**, for every component of a chain
with more than one element. NEW: `hA`, [Jas26b, Theorem A.1], through `exists_satComp`. ACCEPTED:
all other
hypotheses. The constants are chosen before `p`, the chain, the component, `K` and `d`. -/
theorem prop_9_5_b (hS : Near.Schottky) (hB : BasinFact) (hPar : ParabolicFact)
    (hJ : AMap.JordanFact) (hU : CuspUniformization) (hU' : _root_.MLC.Cusp.Uniformization)
    (hGB : GaussBonnet) (hBl : Delay.BlaschkeModel) (hCB : Delay.CenterBasins)
    (hΩ : Delay.OmegaRiemann) (hBm : Delay.BoettcherMotion) (hco : Centers.CenterCoord)
    (hP : LeauFatou) (hDH : Quad.Charts) (hF : PortraitFacts) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hA : RootExt r₁) {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC₁ : 0 < C₁) :
    ∃ B₀ C₁₄ : ℝ, 2 ≤ B₀ ∧ 0 < C₁₄ ∧ Centers.PropNineFiveB κ C₁ B₀ C₁₄ :=
  by
  obtain ⟨κ₀, hκ₀, εF, h1, h2, H⟩ := exists_satComp hU' hU hGB hS hP hDH hF hr₁ hA
  obtain ⟨C, hC, HK⟩ := exists_config hS hB hPar hJ hU hκ₀ h1 h2
  obtain ⟨C', C₈, B₁, C₉, B₀, C₁₁, C₁₄, -, -, -, ⟨hB₀, -, hC₁₄⟩, h9⟩ :=
    Sect.section_9_center hS hU hU' hGB hBl hCB hΩ hBm hκ hC₁ hC
  refine ⟨B₀, C₁₄, hB₀, hC₁₄, fun Y hY p ψ n hn hch K x₁ x₂ hK hx₁ _ hb d hd hd' => ?_⟩
  obtain ⟨ψ', -, e1, -, e2⟩ := H κ C₁ p ψ n hκ.1 hch
  obtain ⟨S, rfl, e3, e4, -⟩ := e2 hn
  have h0 : S.ψ 0 = ψ 0 := (e1 (mem_ball_self one_pos)).symm
  obtain ⟨ν, ν', g1, -, g3⟩ := exists_ν S.core.two_le S.core.prim
  obtain ⟨E, s, a1, a2, a3, -⟩ :=
    HK S.ψp S.ψ S.nm S.k S.ξ S.V S.core ν ν' S.P g3 (S.rays ν g1)
  have hc : E.c = ψ 0 := a1.trans h0
  have hG := chain_Gr hch
  have hΦ : Boettcher E.c fun w => Y w (ψ 0) := by rw [hc]; exact ext_boettcher hY hG
  obtain ⟨D, Z, b1, b2, -, -, b5, -, -, b8, -, -, h9'⟩ := h9 E _ hΦ
  have hkp : E.k ≤ p := by rw [a2]; exact e4
  have hp : 2 ≤ p := by have := S.core.two_le; omega
  have hnn : D.k * D.nm = n := by rw [b1, b2, a2, a3, e3]
  have hZc : Z.c = ψ 0 := b5.trans hc
  have hr : ∀ ϑ d, Z.ray ϑ d = Centers.ray Y Z.c ϑ d := fun ϑ d => by
    rw [b8, hZc]
    exact ray_eq_ext hY hG (ext_boettcher hY hG) ϑ d
  obtain ⟨-, -, h95⟩ := h9' p ψ n hp hch hc hkp
  have hL : 0 ≤ Delay.LL p :=
    Real.log_nonneg
      (by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp
        linarith)
  have hLK : 0 ≤ C₁₄ * (Delay.LL p + √K) := by positivity
  have key :=
    h95 K (Centers.tau B₀ (Delay.LL p) K) hK rfl x₁ x₂ hx₁
      (fun i φ ϑ u d hP hu k1 k2 => by
        rw [hnn] at k1 k2
        have hb' := hb d k1 k2
        rw [← hZc, ← hnn] at hb'
        obtain ⟨B, hB⟩ :=
          hco Z.c (D.k * D.nm) (by rw [hZc, hnn]; exact Delay.center_cycle hch.comp)
        exact len_of_bound hr hB hb' hP hu)
  rw [← hZc, ← hnn]
  rw [← hnn] at hd hd'
  exact bound_of_len hr hLK fun i φ ϑ u hP hu => (key i φ ϑ u d hP hu hd').2 hd

/--
**`ArmWire.Prop107` from the conclusion of Section 10** (`Centers.section_10`, `Centers.prop_10_7`)
-/
theorem prop107_of {Y : ℂ → ℂ → ℂ} (hY : Centers.Ext Y) (hco : Centers.CenterCoord)
    {κ C₁ : ℝ}
    (h :
      ∃ (D : ℝ) (p₀ : ℕ),
        ∀ (Y : ℂ → ℂ → ℂ),
          Centers.Ext Y →
            ∀ p : ℕ,
              p₀ ≤ p →
                ∀ (ψ : ℂ → ℂ) (n : ℕ),
                  1 < n →
                    Delay.Chain κ C₁ p ψ n →
                      ∀ d : ℝ,
                        n * Delay.LL p ^ 2 ≤ d →
                          Centers.Bound Y (ψ 0) n d (D * Delay.LL p)) :
    Prop107 κ C₁ := by
  obtain ⟨D₁, p₀, h⟩ := h
  refine ⟨D₁, p₀, fun p hp ψ n hn hch {C'} D Z Φ hΦ hZc hray hnn i φ ϑ u hP hu d hd => ?_⟩
  have hG := chain_Gr hch
  have hb := h Y hY p hp ψ n hn hch d hd
  obtain ⟨B, hB⟩ :=
    hco Z.c (D.k * D.nm) (by rw [hZc, hnn]; exact Delay.center_cycle hch.comp)
  rw [← hZc, ← hnn] at hb
  exact
    len_of_bound (fun ϑ d => by rw [hray, hZc]; exact ray_eq_ext hY hG hΦ ϑ d) hB hb hP hu

/--
**[Jas26b, Proposition 10.7] in the form used in Section 11**, for all constants `C₁` of the
charts, from the NEW input `Centers.L103` of Section 10.2.

ACCEPTED: `F`, `hY`, `hQ`, `hM`, `hD`, `hH`, `hcc`, `hco`, `hP`, `hDH`, `hF`. NEW: `hA`, [Jas26b,
Theorem A.1]; `h103`, [Jas26b, Section 10.2, Lemma 10.2(b), Lemma 10.3].
-/
theorem prop_107 (F : CenterFacts) {Y : ℂ → ℂ → ℂ} (hY : Centers.Ext Y)
    (hQ : Centers.QSmall) (hM : Centers.MotionExt) (hD : Centers.QcDisk)
    (hH : _root_.MLC.Cusp.HempelBound) (hcc : Centers.HasCharts) (hco : Centers.CenterCoord)
    (hP : LeauFatou) (hDH : Quad.Charts) (hF : PortraitFacts) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hA : RootExt r₁) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (h103 : ∀ C₁ : ℝ, 1 ≤ C₁ → Centers.L103 κ C₁) : ∀ C₁ : ℝ, 1 ≤ C₁ → Prop107 κ C₁ :=
  fun C₁ hC₁ =>
  by
  obtain ⟨B₀, C₁₄, hB₀, -, h95⟩ :=
    prop_9_5_b F.schottky F.basin F.parabolic F.jordan F.cusp F.unif F.gauss F.blaschke
      F.centers F.omega F.motion hco hP hDH hF hr₁ hA hκ (C₁ := C₁) (by linarith)
  exact
    prop107_of hY hco
      (Centers.section_10 hQ hM hD hH hcc hco F.cusp F.gauss hκ (h103 C₁ hC₁) hB₀ h95).2

/--
**[Jas26b, Proposition 10.7] in the form used in Section 11**, with `Centers.L103` reduced to the
dynamics at the roots (`Centers.L103_of`).

NEW: `hA`, [Jas26b, Theorem A.1]; `hRF`, the parabolic model at the root and the rays at the
parabolic cycle, [Jas26b, Section 10.2 and first half of Lemma 10.2(b)] (a part of `hRF` is
ACCEPTED, see `Centers.RootFacts`). ACCEPTED: all others.
-/
theorem prop_107' (F : CenterFacts) {Y : ℂ → ℂ → ℂ} (hY : Centers.Ext Y)
    (hQ : Centers.QSmall) (hM : Centers.MotionExt) (hD : Centers.QcDisk)
    (hH : _root_.MLC.Cusp.HempelBound) (hcc : Centers.HasCharts) (hco : Centers.CenterCoord)
    (hRL : Centers.RaysLand) (hP : LeauFatou) (hDH : Quad.Charts) (hF : PortraitFacts)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hA : RootExt r₁) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hRF : ∀ C₁ : ℝ, 1 ≤ C₁ → Centers.RootFacts κ C₁) : ∀ C₁ : ℝ, 1 ≤ C₁ → Prop107 κ C₁ :=
  by
  obtain ⟨εF, h1, -, h3⟩ := Delay.exists_L41 F.cusp F.gauss hκ
  exact
    prop_107 F hY hQ hM hD hH hcc hco hP hDH hF hr₁ hA hκ fun C₁ hC₁ =>
      Centers.L103_of hM hco hRL hκ.1 h1 h3 (hRF C₁ hC₁)

end MLC.ArmTen
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real UpperHalfPlane ENNReal

namespace MLC.ArmTen
open MLC.FinOrb MLC.SatRoot MLC.SatFam MLC.SatAll MLC.SatConf MLC.AMap MLC.ArmWire
open MLC.Center MLC.ArcOrder MLC.Vertex

/-! ## 6. The loop at the centers of the satellite words -/

end MLC.ArmTen
end
