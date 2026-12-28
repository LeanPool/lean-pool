/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RingDTop
public import LeanPool.MandelbrotLocalConnectivity.MrA
public import LeanPool.MandelbrotLocalConnectivity.DhC
public import LeanPool.MandelbrotLocalConnectivity.TnEB
public import LeanPool.MandelbrotLocalConnectivity.PtQ
public import LeanPool.MandelbrotLocalConnectivity.WdG

/-!
# Heights of annular covers under quasiconformal maps

First part of Package G in `Bounds-blueprint.md`.

* `qc_of_geo`: a `K`-quasiconformal homeomorphism of the plane changes the moduli of rings at most
  by the factor `K` (`BersR.ring_le` for the map and its inverse);
* `deg`: a lift that is low at one low point commutes with `z ↦ z + 1` up to a constant integer;
* `ac_qc`: **a `κ`-quasiconformal homeomorphism of the plane changes the height of an annular
  cover at most by the factor `κ`**, also if the base is not a ring;
* `ac_in`: `B ⊆ K` in a disk `O`: the height of `O ∖ K` is at most the height of `O ∖ B`;
* `gr_ac`: the height of `{G_c < 2^(-k)} ∖ B` is at least `1 / (2π 2^k)`, for a full continuum `B
  ⊆ K(f_c)`.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

namespace MLC.Wd
open MLC.Funnel MLC.CoverFacts MLC.Pt MLC.FinOrb MLC.Delay NoWanderingDomains

/-! ## 1. Quasiconformal maps and rings -/

lemma geo_dil {h : ℂ → ℂ} {K : ℝ} (hq : IsQCGeometric h K) :
    ∀ᵐ z, BersR.Dil h ((K - 1) / (K + 1)) z :=
  by
  obtain ⟨b, hb, H⟩ := isQCAnalytic_of_isQCGeometric hq.1 hq
  filter_upwards [Dh.bel_of H hb, IsQCAnalytic.ae_differentiableAt H, H.1.2] with z h1 h2 h3
  refine ⟨dz h z, dzbar h z, fun h0 => ?_, h1, by rw [BersR.wir_dz]; exact h2.hasFDerivAt⟩
  rw [BersR.det_eq, h0, norm_zero] at h3
  nlinarith [sq_nonneg ‖dzbar h z‖]

theorem qc_of_geo {h : ℂ ≃ₜ ℂ} {K : ℝ} (hq : IsQCGeometric h K) : Centers.Qc K h :=
  fun R R' e e' hR hR' he hei he' hei' him =>
  by
  have hK : 1 ≤ K := hq.1
  have k0 : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  have k1 : (K - 1) / (K + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have k2 : (1 + (K - 1) / (K + 1)) / (1 - (K - 1) / (K + 1)) = K :=
    by
    have : K + 1 ≠ 0 := by linarith
    field_simp; ring
  have hs := Str.symm_geometric hq
  obtain ⟨S, hS, h1⟩ := Mr.wq_of_geometric hK
  have e1 :=
    BersR.ring_le h (by linarith) (h1 _ hq) k0 k1 (geo_dil hq) hR hR' he hei he' hei' him
  have e2 :=
    BersR.ring_le h.symm (by linarith) (h1 _ hs) k0 k1 (geo_dil hs) hR' hR he' hei' he hei
      (by rw [← him, ← image_comp]; simp)
  rw [k2] at e1 e2
  exact ⟨e2, e1⟩

/-! ## 2. The degree of a lift -/

/-- a lift that is low at one low point commutes with `z ↦ z + 1` up to an integer -/
lemma deg {K Y : Set ℂ} {P f : ℂ → ℂ} {h m : ℝ} (A : AC K Y P h) (hd : Disjoint K Y)
    (f1 : ContinuousOn f (S m)) (f2 : MapsTo f (S m) Y) (f3 : ∀ z ∈ S m, f (z + 1) = f z)
    (f4 : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S m, z.im < ε → f z ∈ O) :
    ∃ ε > 0,
      ∀ T : ℂ → ℂ,
        ContinuousOn T (S m) →
          MapsTo T (S m) (S h) →
            (∀ z ∈ S m, P (T z) = f z) →
              ∀ z₀ ∈ S m,
                z₀.im < ε → (T z₀).im < h / 4 → ∃ n : ℤ, ∀ z ∈ S m, T (z + 1) = T z + n :=
  by
  have hh := A.h_pos
  obtain ⟨O, o1, o2, o3⟩ := A.onto (h / 4) (by linarith)
  obtain ⟨ε, ε0, hε⟩ := f4 O o1 o2
  refine ⟨ε, ε0, fun T t1 t2 t3 z₀ hz₀ him ht => ?_⟩
  have im1 : ∀ t : ℝ, (z₀ + t).im = z₀.im := fun t => by simp
  have hlow : ∀ t : ℝ, z₀ + t ∈ S m := fun t => by
    change (z₀ + t).im ∈ Ioo 0 m; rw [im1]
    exact hz₀
  obtain ⟨g, g1, g2⟩ :=
    low_lift (s := h / 4) A (by linarith) (show (-1 : ℝ) < 2 by norm_num) (c := fun t =>
      f (z₀ + t)) (f1.comp (by fun_prop) fun t _ => hlow t) fun t _ =>
      by
      obtain ⟨w, w1, w2, w3⟩ :=
        o3 (f (z₀ + t)) (hε _ (hlow t) (by rw [im1]; exact him)) fun h =>
          disjoint_left.1 hd h (f2 (hlow t))
      exact ⟨w, ⟨w1.1, w2⟩, w3⟩
  have m0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have m1 : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hs4 : S (h / 4) ⊆ S h := S_mono (by linarith)
  have hs42 : S (h / 4) ⊆ S (h / 2) := S_mono (by linarith)
  have hint : ∀ {z : ℂ} (j : ℤ) {s : ℝ}, z ∈ S s → z + j ∈ S s := fun {z} j {s} hz => by
    change (z + j).im ∈ Ioo 0 s; rw [show (z + j).im = z.im by simp]; exact hz
  have hPp : ∀ {z : ℂ} (j : ℤ), z ∈ S h → P (z + j) = P z := fun {z} j hz => by
    rw [per_int (f := P) (c := 0) (fun z hz => by rw [A.period z hz, add_zero]) hz,
      mul_zero, add_zero]
  obtain ⟨j, hj⟩ :=
    A.inj_half (z := T z₀) (w := g 0) (hs42 ⟨(t2 hz₀).1, ht⟩) (hs42 (g2 0 m0).1)
      (by rw [t3 _ hz₀, (g2 0 m0).2]; simp)
  have h1 :=
    A.uniq (C := Ioo (-1 : ℝ) 2) isPreconnected_Ioo (f := fun t : ℝ => T (z₀ + t) + j) (g :=
      g) ((t1.comp (by fun_prop) fun t _ => hlow t).add continuousOn_const) g1
      (fun t _ => hint j (t2 (hlow t)))
      (fun t ht => by rw [hPp j (t2 (hlow t)), t3 _ (hlow t), (g2 t ht).2]) m0
      (by simpa using hj.symm) 1 m1
  obtain ⟨n, hn⟩ :=
    A.inj_half (hs42 (g2 0 m0).1) (hs42 (g2 1 m1).1)
      (by rw [(g2 0 m0).2, (g2 1 m1).2]; simpa using (f3 z₀ hz₀).symm)
  refine
    ⟨n,
      A.uniq (convex_S m).isPreconnected (f := fun z => T (z + 1)) (g := fun z => T z + n)
        (t1.comp (by fun_prop) fun z hz => add_one_mem hz) (t1.add continuousOn_const)
        (fun z hz => t2 (add_one_mem hz))
        (fun z hz => by rw [t3 _ (add_one_mem hz), hPp n (t2 hz), t3 z hz, f3 z hz]) hz₀ ?_⟩
  have h2 : T (z₀ + 1) + j = g 1 := by simpa using h1
  linear_combination h2 + hn + hj

/-- **the height of an annular cover is quasi-invariant** -/
theorem ac_qc {h : ℂ ≃ₜ ℂ} {κ : ℝ} (hκ : 1 ≤ κ) (hh : Centers.Qc κ h) {K Y : Set ℂ} {P P' : ℂ → ℂ}
    {H H' : ℝ} (A : AC K Y P H) (A' : AC (h '' K) (h '' Y) P' H') (hd : Disjoint K Y)
    : H ≤ κ * H' := by
  have hd' : Disjoint (h '' K) (h '' Y) := (disjoint_image_iff h.injective).2 hd
  have hH := A.h_pos
  have hH' := A'.h_pos
  -- the two maps to lift
  have a1 : ContinuousOn (fun z => h (P z)) (S H) := h.continuous.comp_continuousOn
      A.diff.continuousOn
  have a2 : MapsTo (fun z => h (P z)) (S H) (h '' Y) := fun z hz => mem_image_of_mem _ (A.maps hz)
  have b1 : ContinuousOn (fun z => h.symm (P' z)) (S H') := h.symm.continuous.comp_continuousOn
      A'.diff.continuousOn
  have b2 : MapsTo (fun z => h.symm (P' z)) (S H') Y :=
    fun z hz => by obtain ⟨y, hy, e⟩ := A'.maps hz; beta_reduce; rw [←
    e, h.symm_apply_apply]; exact hy
  have a4 : ∀ O, IsOpen O → h '' K ⊆ O → ∃ ε > 0, ∀ z ∈ S H, z.im < ε → h (P z) ∈ O :=
      fun O hO hKO => A.low (h ⁻¹' O) (hO.preimage h.continuous) (image_subset_iff.1 hKO)
  have b4 : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S H', z.im < ε → h.symm (P' z) ∈ O :=
      fun O hO hKO => A'.low (h.symm ⁻¹' O) (hO.preimage h.symm.continuous) (by
    rintro _ ⟨x, hx, rfl⟩; rw [mem_preimage, h.symm_apply_apply]; exact hKO hx)
  obtain ⟨ε₁, e1, d1⟩ := deg A' hd' a1 a2 (fun z hz => by rw [A.period z hz]) a4
  obtain ⟨ε₂, e2, d2⟩ := deg A hd b1 b2 (fun z hz => by rw [A'.period z hz]) b4
  obtain ⟨O, o1, o2, o3⟩ := A'.onto (min (H' / 4) ε₂) (lt_min (by linarith) e2)
  obtain ⟨ε₃, e3, l3⟩ := a4 O o1 o2
  set t := min (min ε₁ ε₃) (H / 4) with ht
  have ht0 : 0 < t := lt_min (lt_min e1 e3) (by linarith)
  have hz₀ : ((t / 2 : ℝ) : ℂ) * I ∈ S H := S_mono ((min_le_right _ _).trans (by linarith))
      (mid_mem ht0)
  have him : (((t / 2 : ℝ) : ℂ) * I).im = t / 2 := by simp
  set z₀ : ℂ := ((t / 2 : ℝ) : ℂ) * I
  have t1 : t ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have t3 : t ≤ ε₃ := (min_le_left _ _).trans (min_le_right _ _)
  have t4 : t ≤ H / 4 := min_le_right _ _
  obtain ⟨a, ha, ha1, ha2⟩ := o3 _ (l3 z₀ hz₀ (by rw [him]; linarith)) fun h' => disjoint_left.1
      hd' h' (a2 hz₀)
  obtain ⟨G, g1, g2, g3, g4⟩ := A'.lift _ (convex_S H) _ a1 a2 z₀ hz₀ a ha ha2
  obtain ⟨L, l1, l2, l3', l4⟩ := A.lift _ (convex_S H') _ b1 b2 a ha z₀ hz₀ (by rw [ha2,
      h.symm_apply_apply])
  have id2 : ∀ z ∈ S H, L (G z) = z := A.uniq (convex_S H).isPreconnected (f := fun z => L (G z))
      (g := fun z => z) (l1.comp g1 g2) continuousOn_id (fun z hz => l2 (g2 hz))
    (fun z hz => by rw [l3' _ (g2 hz), g3 z hz, h.symm_apply_apply]) hz₀ (by rw [g4, l4])
  obtain ⟨n, hn⟩ := d1 G g1 g2 g3 z₀ hz₀ (by rw [him]; linarith)
      (by rw [g4]; exact ha1.trans_le (min_le_left _ _))
  obtain ⟨k, hk⟩ := d2 L l1 l2 l3' a ha (ha1.trans_le (min_le_right _ _))
      (by rw [l4, him]; linarith)
  have hnk : (n : ℂ) * k = 1 := by
    have h1 := id2 _ (add_one_mem hz₀)
    rw [hn _ hz₀, per_int (f := L) (c := k) hk (g2 hz₀), id2 _ hz₀] at h1
    linear_combination h1
  have hn1 : n = 1 ∨ n = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one k (by exact_mod_cast hnk))
  exact MotionFacts.ringS (RingD.ringQc_of_unif Uz.planeUnif) hκ hh hH hH' A.diff A.deriv_ne
      A.period A'.diff A'.deriv_ne A'.period g1 (fun z hz w hw e => by rw [← id2 z hz, e,
      id2 w hw]) g2 g3 hn1 hn

/-! ## 3. A smaller hole -/

/-- **a smaller hole has a larger height** -/
theorem ac_in {O K B : Set ℂ} {P Q : ℂ → ℂ} {h H : ℝ} (hO : IsOpen O) (cK : Cont K)
    (cB : Cont B) (hBK : B ⊆ K) (hKO : K ⊆ O) (A : AC K (O \ K) P h) (A' : AC B (O \ B) Q H)
    (hi : ∀ z ∈ S H, ∀ w ∈ S H, Q z = Q w → ∃ n : ℤ, w = z + n) : h ≤ H :=
  by
  obtain ⟨φ, Θ, X⟩ := hER K cK.cpt cK.conn cK.full cK.ntr
  obtain ⟨φ', Θ', X'⟩ := hER B cB.cpt cB.conn cB.full cB.ntr
  obtain ⟨q, hq⟩ := cB.conn.nonempty
  obtain ⟨M, m1, m2, m3⟩ :=
    FunnelFacts.AC_turn A X disjoint_sdiff_right (by rw [union_sdiff_cancel hKO]; exact hO)
      (hBK hq)
  obtain ⟨M', n1, n2, n3⟩ :=
    FunnelFacts.AC_turn A' X' disjoint_sdiff_right
      (by rw [union_sdiff_cancel (hBK.trans hKO)]; exact hO) hq
  have hz := mid_mem A.h_pos
  have hPm : MapsTo P (S h) (O \ B) := fun z hz =>
    ⟨(A.maps hz).1, fun h => (A.maps hz).2 (hBK h)⟩
  obtain ⟨a, ha, hae⟩ := A'.surj _ (hPm hz)
  obtain ⟨T, t1, t2, t3, -⟩ :=
    A'.lift _ (convex_S h) P A.diff.continuousOn hPm _ hz a ha hae
  have hc := (convex_S h).isPreconnected
  obtain ⟨d, hd⟩ :=
    int_diff hc (f := fun z => M' (T z)) (g := M) (n1.comp t1 t2) m1
      (fun z hz => by rw [n2 _ (t2 hz), t3 z hz, m2 z hz]) ⟨_, hz⟩
  refine
    schwarzAnn h H T A.h_pos A'.h_pos (A'.lift_diff (isOpen_S h) A.diff t1 t2 t3) t2
      fun z hz => ?_
  obtain ⟨n, hn⟩ :=
    hi _ (t2 hz) _ (t2 (add_one_mem hz))
      (by rw [t3 _ hz, t3 _ (add_one_mem hz), A.period z hz])
  have h1 := hd _ (add_one_mem hz)
  beta_reduce  at h1
  rw [hn, per_int (f := M') (c := 1) n3 (t2 hz), hd z hz, m3 z hz] at h1
  have h2 : (n : ℂ) = 1 := by linear_combination h1
  rw [hn, h2]

/--
the complement of a full continuum of `K(f_c)` in `{G_c < 2^(-k)}` has height at least `1 / (2π
2^k)`
-/
theorem gr_ac {c : ℂ} (hc : c ∈ M) (k : ℕ) {B : Set ℂ} (cB : Cont B)
    (hB : B ⊆ {z | Gr c z = 0}) : ∃ H Q, AC B (Om c k \ B) Q H ∧ 1 / H ≤ 2 * π * 2 ^ k :=
  by
  have h0 := Btt.Gr_M hc
  have hs : {z | Gr c z = 0} ⊆ Om c k := fun z hz => by
    rw [mem_Om, show Gr c z = 0 from hz]; positivity
  have hself :
    ∀ {K : Set ℂ},
      Cont K → K ⊆ Om c k → ∃ h P, Fl.Filled (Om c k) K K h P (Om c k) K id P :=
    fun {K} cK hK =>
    Fl.filled_self (isOpen_Om c k) ⟨⟨0, hs h0⟩, Om_conn h0 k⟩ (Om_bdd c k)
      (fun Q hQ hQ' x hx hb =>
        Fl.unif_hull (Tw.om_unif h0 k) hQ' hQ hb (mem_connectedComponentIn hx))
      hK cK.cpt cK.conn cK.full cK.ntr
  have cK : Cont {z | Gr c z = 0} :=
    ⟨McL.K_cpt c, ⟨⟨0, h0⟩, McL.K_conn h0⟩, Fl.KJ_full c, Fl.KJ_nontrivial c⟩
  obtain ⟨h, P, F⟩ := hself cK hs
  obtain ⟨H, Q, F'⟩ := hself cB (hB.trans hs)
  refine ⟨H, Q, F'.ac, (one_div_le_one_div_of_le F.ac.h_pos ?_).trans (gr_height hc k F)⟩
  exact ac_in (isOpen_Om c k) cK cB hB hs F.ac F'.ac F'.e_inj

end MLC.Wd
