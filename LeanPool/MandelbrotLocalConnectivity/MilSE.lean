/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MilSA
public import LeanPool.MandelbrotLocalConnectivity.WakeDD

/-!
# `M \ {1/4}` is connected

`Itf.mil_limb`: the field `limb` of `Orbit.Mil00bL`, from the connectedness of `M`, the landing
theorem for repelling points and [Mil00b, Theorem 1.2] (`WakeD.core`).

Proof. Let `c ∈ M` be outside the closed main cardioid. Both fixed points of `f_c` are repelling,
and one is not the landing point of the ray `0`; the rays that land there have a period `≥ 2`, so
there is a critical value sector `t, t'` there and a root `r` with `c` in the wake `W` (`core`).
`M ∩ (W ∪ {r})` is connected (`conn_piece`) and does not meet the closed cardioid, except perhaps
in `r`. If `r` were outside the closed cardioid, the ray `t` of `f_r` would land at a fixed point,
as for `c` (`fix_const`); this point is repelling, but the landing point has the multiplier `1`.
So `r` is in the closed cardioid, and `r ≠ 1/4`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MLC.MilS
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts MLC.SatRoot
open MLC.Crossing (rayG cut)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Fib (PLands)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c z y r : ℂ} {m n : ℕ} {s t t' : ℝ}

/-- a fixed point of `f^n` of multiplier `1` is on a parabolic cycle -/
lemma cyc_of_one (hn : 0 < n) {w : ℂ} (h : (f c)^[n] w = w) (hd : deriv (f c)^[n] w = 1) :
    ∃ p q l, IsCycle c p w l ∧ 0 < q ∧ IsPrimitiveRoot l q :=
  by
  have h1 : Function.IsPeriodicPt (f c) n w := h
  have D :
    IsCycle c (Function.minimalPeriod (f c) w) w
      (deriv (f c)^[Function.minimalPeriod (f c) w] w) :=
    ⟨h1.minimalPeriod_pos hn, rfl, rfl⟩
  obtain ⟨j, hj⟩ := h1.minimalPeriod_dvd
  rw [hj, RootP.mult_pow D.fix] at hd
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hj; omega
  exact
    ⟨_, _, _, D, orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨j, hj0, hd⟩),
      IsPrimitiveRoot.orderOf _⟩

/-- the closed main cardioid -/
noncomputable def Cb : Set ℂ := Chart.cardioid '' closedBall 0 1

lemma fix_card (h : f c z = z) : c = Chart.cardioid (2 * z) := by
  have h1 : z ^ 2 + c = z := h
  simp only [Chart.cardioid]; linear_combination h1

lemma fix_deriv (h : f c z = z) (n : ℕ) : deriv (f c)^[n] z = (2 * z) ^ n := by
  have := RootP.mult_pow (c := c) (p := 1) (q := n) (z := z) h
  rw [one_mul, Function.iterate_one, (FinOrb.hasDerivAt_f _ _).deriv] at this; exact this

/-- outside the closed cardioid the fixed points are repelling -/
lemma fix_rep (hc : c ∉ Cb) (h : f c z = z) (hn : 0 < n) : 1 < ‖deriv (f c)^[n] z‖ :=
  by
  rw [fix_deriv h, norm_pow]
  refine
    one_lt_pow₀
      (not_le.1 fun h1 => hc ⟨2 * z, mem_closedBall_zero_iff.2 h1, (fix_card h).symm⟩)
      hn.ne'

/-- two fixed points, if `c ≠ 1/4` -/
lemma two_fix (hc : c ≠ 1 / 4) :
    ∃ z z', z ≠ z' ∧ f c z = z ∧ f c z' = z' ∧ ∀ y, f c y = y → y = z ∨ y = z' :=
  by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * c) two_pos
  have hs0 : s ≠ 0 := fun h => hc (by rw [h] at hs; linear_combination hs / 4)
  refine ⟨(1 + s) / 2, (1 - s) / 2, fun h => hs0 (by linear_combination h),
    by simp only [f]; linear_combination hs / 4,
    by simp only [f]; linear_combination hs / 4, fun y hy => ?_⟩
  have h1 : y ^ 2 + c = y := hy
  have h2 : (y - (1 + s) / 2) * (y - (1 - s) / 2) = 0 := by linear_combination h1 - hs / 4
  rcases mul_eq_zero.1 h2 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

lemma quarter_Cb : (1 / 4 : ℂ) ∈ Cb := ⟨1, by simp, by simp [Chart.cardioid]; norm_num⟩

/--
the landing theorem for repelling periodic points ([McM94, Theorem 6.8]; `McL.landing_per`)
-/
def LandPer (R : ℂ → ℝ → ℝ → ℂ) : Prop :=
  ∀ c ∈ M,
    ∀ (z : ℂ) (n : ℕ),
      0 < n →
        (f c)^[n] z = z →
          1 < ‖deriv (f c)^[n] z‖ →
            ∃ θ : ℝ, (∃ p : ℕ, 0 < p ∧ ∃ m : ℤ, 2 ^ p * θ = θ + m) ∧ Lands R c θ z

/-- an angle of period `≥ 2` is not fixed -/
lemma not_fixed (hn : 2 ≤ n) (ht : PerAng n t) (k : ℤ) : 2 ^ 1 * t ≠ t + k :=
  ht.2 1 one_pos (by omega) k

/-- the ray `0` lands at a fixed point, and no ray of period `≥ 2` lands there -/
lemma Itf.ray_zero (I : Itf Φ Y R) (hc : c ∈ M) :
    ∃ w, f c w = w ∧ Lands R c 0 w ∧ ∀ n t, 2 ≤ n → PerAng n t → ¬Lands R c t w :=
  by
  obtain ⟨w, h1, h2, -⟩ :=
    DynR.lands I.boe (def_conn I.boe (Gr_eq_zero hc) 0) one_pos ⟨0, by simp⟩
  have h2 : f c w = w := h2
  have h1 := (lands_M I.boe I.eq hc).1 h1
  refine ⟨w, h2, h1, fun n t hn ht h => ?_⟩
  have hz : PerAng 1 0 := ⟨⟨0, by simp⟩, fun k h1 h2 => by omega⟩
  rcases
    cases_of I.jan I.rays I.boe I.eq I.land c hc w 1 0 one_pos
      (Function.minimalPeriod_eq_one_iff_isFixedPt.2 h2) ⟨1, one_pos, hz⟩ h1 with
    ⟨h3, -⟩ | h3
  · obtain ⟨k, hk⟩ := h3 t h; exact not_fixed hn ht k hk
  · obtain ⟨j, k, hk⟩ := h3 t h
    exact not_fixed hn ht k (by rw [hk]; ring)

/-- outside the closed cardioid a ray of period `≥ 2` lands at a fixed point -/
lemma Itf.exists_fix_ray (I : Itf Φ Y R) (hL : LandPer R) (hc : c ∈ M) (hb : c ∉ Cb) :
    ∃ z m s, f c z = z ∧ 2 ≤ m ∧ PerAng m s ∧ Lands R c s z :=
  by
  obtain ⟨w, w1, w2, -⟩ := I.ray_zero hc
  obtain ⟨a, b, hab, ha, hb', -⟩ := two_fix (c := c) fun h => hb (h ▸ quarter_Cb)
  obtain ⟨z, hz, hzw⟩ : ∃ z, f c z = z ∧ z ≠ w :=
    by
    by_cases h : a = w
    · exact ⟨b, hb', fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨θ, ⟨p, hp, hθ⟩, hl⟩ := hL c hc z 1 one_pos hz (fix_rep hb hz one_pos)
  obtain ⟨d, d0, -, hd⟩ := exists_perAng hp hθ
  refine ⟨z, d, θ, hz, ?_, hd, hl⟩
  by_contra h
  obtain rfl : d = 1 := by omega
  obtain ⟨k, hk⟩ := hd.1
  have h1 : θ = 0 + k := by linarith
  rw [h1] at hl
  have h2 := (I.dyn hc).ld_add (-k) hl
  rw [show (0 : ℝ) + k + ((-k : ℤ) : ℝ) = 0 by push_cast; ring] at h2
  exact hzw (tendsto_nhds_unique h2 w2)

/--
outside the closed cardioid the rays of period `≥ 2` that land at fixed points are on one orbit
-/
lemma Itf.fix_iff (I : Itf Φ Y R) (hc : c ∈ M) (hb : c ∉ Cb) (hm : 2 ≤ m) (hs : PerAng m s)
    (hz : f c z = z) (hl : Lands R c s z) (hn : 2 ≤ n) (ht : PerAng n t) :
    (∃ y, f c y = y ∧ Lands R c t y) ↔ SameOrb s t :=
  by
  have X := I.dyn hc
  constructor
  · rintro ⟨y, hy, hty⟩
    obtain ⟨w, w1, w2, w3⟩ := I.ray_zero hc
    obtain ⟨a, b, -, -, -, hu⟩ := two_fix (c := c) fun h => hb (h ▸ quarter_Cb)
    have e1 : z ≠ w := fun h => w3 m s hm hs (h ▸ hl)
    have e2 : y ≠ w := fun h => w3 n t hn ht (h ▸ hty)
    obtain rfl : y = z := by
      rcases hu _ hy with h1 | h1 <;> rcases hu _ hz with h2 | h2 <;>
          rcases hu _ w1 with h3 | h3 <;>
        first
        | exact h1.trans h2.symm
        | exact absurd (h2.trans h3.symm) e1
        | exact absurd (h1.trans h3.symm) e2
    rcases
      cases_of I.jan I.rays I.boe I.eq I.land c hc y 1 s one_pos
        (Function.minimalPeriod_eq_one_iff_isFixedPt.2 hy) ⟨m, by omega, hs⟩ hl with
      ⟨h3, -⟩ | h3
    · obtain ⟨k, hk⟩ := h3 t hty; exact absurd hk (not_fixed hn ht k)
    · exact h3 t hty
  · rintro ⟨j, k, rfl⟩
    refine ⟨z, hz, ?_⟩
    have h1 := X.ld_add k (X.ld_iter hl j)
    rwa [Function.iterate_fixed hz] at h1

/-- landing at a repelling fixed point is stable -/
lemma Itf.fix_open (I : Itf Φ Y R) (hc : c ∈ M) (hm : 0 < m)
    (hs : ∃ k : ℤ, 2 ^ m * s = s + k) (hz : f c z = z) (hrep : 1 < ‖deriv (f c)^[m] z‖)
    (hl : Lands R c s z) : ∀ᶠ b in 𝓝 c, b ∈ M → ∃ y, f b y = y ∧ Lands R b s y :=
  by
  obtain ⟨v, va, v0, v1, -⟩ :=
    stab_per I.boe hm hs (def_conn I.boe (Gr_eq_zero hc) s) ((lands_M I.boe I.eq hc).2 hl)
      hrep
  obtain ⟨m', hm1, hm'⟩ := exists_between hrep
  obtain ⟨ρ, hρ, hlow⟩ :=
    lower (F := fun p : ℂ × ℂ => (f p.1)^[m] p.2) (iter_an m (c, z)) (iter_hd m c z) hm'
  have hf : ContinuousAt (fun b => f b (v b)) c :=
    by
    have : ContinuousAt (fun b => v b ^ 2 + b) c :=
      (va.continuousAt.pow 2).add continuousAt_id
    exact this
  filter_upwards [v1, ball_mem_nhds c hρ,
    va.continuousAt.preimage_mem_nhds (by rw [v0]; exact ball_mem_nhds z hρ),
    hf.preimage_mem_nhds (by rw [v0, hz]; exact ball_mem_nhds z hρ)] with b a a1 d d' hbM
  have d' : f b (v b) ∈ ball z ρ := d'
  refine ⟨v b, ?_, (lands_M I.boe I.eq hbM).1 a.2.2.2⟩
  by_contra hne
  have h3 := hlow b a1 (f b (v b)) d' (v b) d
  have h5 : (f b)^[m] (f b (v b)) = f b (v b) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', a.2.1]
  simp only [a.2.1, h5] at h3
  have h4 : 0 < ‖f b (v b) - v b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith

/--
**On a connected set in `M` outside the closed cardioid the ray `t` lands at a fixed point for all
parameters or for none.**
-/
lemma Itf.fix_const (I : Itf Φ Y R) (hL : LandPer R) {E : Set ℂ} (hE : IsPreconnected E)
    (hEM : E ⊆ M) (hEb : ∀ b ∈ E, b ∉ Cb) (hn : 2 ≤ n) (ht : PerAng n t) {a b : ℂ}
    (ha : a ∈ E) (hb : b ∈ E) (h : ∃ y, f a y = y ∧ Lands R a t y) :
    ∃ y, f b y = y ∧ Lands R b t y :=
  by
  refine
    (hE.induction₂
          (fun a b => (∃ y, f a y = y ∧ Lands R a t y) ↔ ∃ y, f b y = y ∧ Lands R b t y)
          (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) ha
          hb).1
      h
  obtain ⟨z, m, s, hz, hm, hs, hl⟩ := I.exists_fix_ray hL (hEM hx) (hEb x hx)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds
      (I.fix_open (hEM hx) (by omega) hs.1 hz (fix_rep (hEb x hx) hz (by omega)) hl)] with
    b hbE hb
  obtain ⟨y, hy, hy'⟩ := hb (hEM hbE)
  rw [I.fix_iff (hEM hx) (hEb x hx) hm hs hz hl hn ht,
    I.fix_iff (hEM hbE) (hEb b hbE) hm hs hy hy' hn ht]

/-- **The part of `M` in a component of the complement of two rays that land at `r`, with `r`, is
connected.** -/
lemma conn_piece (hM : IsPreconnected M) (hΦ : Crossing.ExtMap Φ) (hr : r ∈ M) (l1 : PLands Φ t r)
    (l2 : PLands Φ t' r) (b : ℂ) : IsPreconnected (M ∩ (connectedComponentIn (cut Φ t t' r)ᶜ b ∪
    {r})) := by
  have hcl := Crossing.isClosed_cut hΦ l1 l2
  set W := connectedComponentIn (cut Φ t t' r)ᶜ b with hW
  have hWo : IsOpen W := hcl.isOpen_compl.connectedComponentIn
  -- the other components
  let W' : Set ℂ := (cut Φ t t' r)ᶜ \ closure W
  have hW'o : IsOpen W' := hcl.isOpen_compl.sdiff isClosed_closure
  have hcov : ∀ x ∈ M, x ∈ W ∨ x = r ∨ x ∈ W' := fun x hx => by
    by_cases h1 : x ∈ cut Φ t t' r
    · rcases h1 with (⟨v, hv, e⟩ | ⟨v, hv, e⟩) | e
      · exact absurd (by rw [e]; exact hx) (Crossing.rayG_notMem hΦ t hv)
      · exact absurd (by rw [e]; exact hx) (Crossing.rayG_notMem hΦ t' hv)
      · exact Or.inr (Or.inl e)
    · by_cases h2 : x ∈ W
      · exact Or.inl h2
      · refine Or.inr (Or.inr ⟨h1, fun h3 => h1 (Near.frontier_comp hcl b ⟨h3, ?_⟩)⟩)
        rw [← hW, hWo.interior_eq]; exact h2
  have hdis : ∀ x ∈ W, x ∉ W' := fun x hx h => h.2 (subset_closure hx)
  have hrW : r ∉ W := fun h => connectedComponentIn_subset _ _ h (Or.inr rfl)
  -- one of two open sets contains `r`; the other is cut off
  have key : ∀ U V : Set ℂ, IsOpen U → IsOpen V → M ∩ (W ∪ {r}) ⊆ U ∪ V → r ∈ U → (M ∩ (W ∪ {r})
      ∩ V).Nonempty → (M ∩ (W ∪ {r}) ∩ (U ∩ V)).Nonempty := by
    rintro U V hU hV hs hrU ⟨x, ⟨hxM, hx⟩, hxV⟩
    rcases hx with hx | hx
    · obtain ⟨u, huM, h1, h2⟩ := hM (U ∪ W') (V ∩ W) (hU.union hW'o) (hV.inter hWo) (fun u hu => by
        rcases hcov u hu with h | h | h
        · rcases hs ⟨hu, Or.inl h⟩ with h' | h'
          · exact Or.inl (Or.inl h')
          · exact Or.inr ⟨h', h⟩
        · exact Or.inl (Or.inl (by rw [h]; exact hrU))
        · exact Or.inl (Or.inr h)) ⟨r, hr, Or.inl hrU⟩ ⟨x, hxM, hxV, hx⟩
      exact ⟨u, ⟨huM, Or.inl h2.2⟩, h1.resolve_right (hdis u h2.2), h2.1⟩
    · rw [mem_singleton_iff] at hx
      exact ⟨r, ⟨hr, Or.inr rfl⟩, hrU, by rw [← hx]; exact hxV⟩
  intro U V hU hV hs hsU hsV
  rcases hs ⟨hr, Or.inr rfl⟩ with h | h
  · exact key U V hU hV hs h hsV
  · rw [inter_comm U V]; exact key V U hV hU (by rwa [union_comm V U]) h hsU

/-- **A point of `M` outside the closed cardioid is joined to the closed cardioid in `M \
{1/4}`.** -/
theorem Itf.exists_piece (I : Itf Φ Y R) (hL : LandPer R) (hM : IsPreconnected M)
    (hc : c ∈ M) (hb : c ∉ Cb) : ∃ S ⊆ M \ {1 / 4}, IsPreconnected S ∧ c ∈ S ∧ ∃ r ∈ S, r ∈ Cb := by
  have X := I.dyn hc
  obtain ⟨z, n, s, hz, hn, hs, hl⟩ := I.exists_fix_ray hL hc hb
  have hl2 : Lands R c (2 ^ 1 * s) z := by have := X.ld_iter hl 1; rwa
      [Function.iterate_one, hz] at this
  obtain ⟨j, t, t', C, -⟩ := sector_orb I.jan I.rays I.boe I.eq I.land hc (by omega)
      hs hl hl2 (not_fixed hn hs)
  rw [Function.iterate_fixed hz] at C
  have hT : c ∈ WakeD.To Y n t t' := ⟨def_conn I.boe (Gr_eq_zero hc) t, def_conn I.boe
      (Gr_eq_zero hc) t', z, (lands_M I.boe I.eq hc).2 C.land, (lands_M I.boe I.eq hc).2
      C.land', fix_rep hb hz (by omega)⟩
  have P := WakeD.pair_of I.jan I.rays I.boe I.eq I.land hc C
  obtain ⟨r, hrM, l1, l2, ⟨w, w1, w2, w3⟩, c1, c2, c3⟩ := WakeD.core I.boe I.ext I.dh I.jan P hT
  obtain ⟨p, q, l, D, hq, hlq⟩ := cyc_of_one (by omega) w2 w3
  have hcl := Crossing.isClosed_cut I.ext l1 l2
  set W := connectedComponentIn (cut Φ t t' r)ᶜ c with hW
  have hWo : IsOpen W := hcl.isOpen_compl.connectedComponentIn
  -- the open cardioid is in the component of `0`
  have hH : Chart.cardioid '' ball 0 1 ⊆ (cut Φ t t' r)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    have hx := mem_ball_zero_iff.1 hx
    have hxM := cardioid_mem hx.le
    rcases h with (⟨v, hv, e⟩ | ⟨v, hv, e⟩) | e
    · exact absurd (by rw [e]; exact hxM) (Crossing.rayG_notMem I.ext t hv)
    · exact absurd (by rw [e]; exact hxM) (Crossing.rayG_notMem I.ext t' hv)
    · have h1 := cardioid_cycle x
      rw [mem_singleton_iff.1 e] at h1
      obtain ⟨i, hi⟩ := RootMap.oneCycle I.flower r w l p q D hq hlq _ 1 one_pos h1.fix
          (by rw [h1.mult]; exact hx.le)
      have h3 := (mult_one (isCycle_shift D i) hlq)
      rw [← hi] at h3
      have h4 := congrArg norm h3.2
      rw [fix_deriv h1.fix, show 2 * (x / 2) = x by ring, norm_pow, norm_one] at h4
      exact (pow_lt_one₀ (norm_nonneg _) hx (Nat.mul_pos D.pos hq).ne').ne h4
  have h0 : (0 : ℂ) ∈ Chart.cardioid '' ball 0 1 := ⟨0, mem_ball_self one_pos,
      by simp [Chart.cardioid]⟩
  have hHc : IsPreconnected (Chart.cardioid '' ball 0 1) := (convex_ball (0 : ℂ)
      1).isPreconnected.image _ Chart.cardioid_diff.continuous.continuousOn
  have hHW : Disjoint (Chart.cardioid '' ball 0 1) W := disjoint_left.2 fun x hx hxW => c2 (by
    have h1 := hHc.subset_connectedComponentIn h0 hH hx
    rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq hxW]; exact
        mem_connectedComponentIn c1)
  have hCb : Cb ⊆ closure (Chart.cardioid '' ball 0 1) := by
    rw [Cb, ← closure_ball (0 : ℂ) one_ne_zero]; exact image_closure_subset_closure_image
        Chart.cardioid_diff.continuous
  have hWb : ∀ x ∈ W, x ∉ Cb := fun x hx h => disjoint_left.1 (hHW.closure_left hWo) (hCb h) hx
  have hS := conn_piece hM I.ext hrM l1 l2 c
  have hr4 : r ≠ 1 / 4 := by
    rintro rfl
    obtain ⟨i, hi⟩ := RootMap.oneCycle I.flower _ _ 1 1 1 RootMap.isCycle_quarter one_pos
        IsPrimitiveRoot.one w n (by omega) w2 (by rw [w3, norm_one])
    have h1 := I.period (isCycle_shift RootMap.isCycle_quarter i) IsPrimitiveRoot.one
        one_pos (θ := t) (by rw [← hi]; exact (lands_M I.boe I.eq hrM).1 w1)
    obtain ⟨k, hk⟩ := h1.1
    exact C.exact 1 one_pos (by omega) k hk
  have hrb : r ∈ Cb := by
    by_contra h
    obtain ⟨y, hy, hy'⟩ := I.fix_const hL hS inter_subset_left (fun b hb => by
      rcases hb.2 with h1 | h1
      · exact hWb b h1
      · rw [mem_singleton_iff.1 h1]; exact h) hn ⟨C.per, C.exact⟩ ⟨hc, Or.inl
          (mem_connectedComponentIn c1)⟩ ⟨hrM, Or.inr rfl⟩ ⟨z, hz, C.land⟩
    obtain rfl : y = w := tendsto_nhds_unique hy' ((lands_M I.boe I.eq hrM).1 w1)
    have := fix_rep h hy (n := n) (by omega)
    rw [w3, norm_one] at this; exact lt_irrefl _ this
  refine ⟨M ∩ (W ∪ {r}), fun x hx => ⟨hx.1, fun h => ?_⟩, hS, ⟨hc, Or.inl
      (mem_connectedComponentIn c1)⟩, r, ⟨hrM, Or.inr rfl⟩, hrb⟩
  rw [mem_singleton_iff] at h
  rcases hx.2 with h1 | h1
  · exact hWb x h1 (h ▸ quarter_Cb)
  · exact hr4 (by rw [← mem_singleton_iff.1 h1]; exact h)

/-- **The field `limb` of `Orbit.Mil00bL`**: `M \ {1/4}` is connected. -/
theorem Itf.mil_limb (I : Itf Φ Y R) (hL : LandPer R) (hM : IsPreconnected M) :
    IsPreconnected (M \ {1 / 4}) :=
  by
  have hq : ∀ l, Chart.cardioid l = 1 / 4 → l = 1 := fun l h =>
    by
    have h1 : (l - 1) ^ 2 = 0 := by
      simp only [Chart.cardioid] at h
      linear_combination -4 * h
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  set D : Set ℂ := Chart.cardioid '' (closedBall 0 1 \ { 1 })
  have hD : IsPreconnected D :=
    by
    have h1 : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ { 1 } := fun x hx =>
      ⟨ball_subset_closedBall hx, fun h => by rw [mem_singleton_iff.1 h] at hx; simp at hx⟩
    refine
      IsPreconnected.image ((convex_ball (0 : ℂ) 1).isPreconnected.subset_closure h1 ?_) _
        Chart.cardioid_diff.continuous.continuousOn
    rw [closure_ball _ one_ne_zero]; exact sdiff_subset
  have hDM : D ⊆ M \ {1 / 4} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨cardioid_mem (mem_closedBall_zero_iff.1 hx.1), fun h => hx.2 (hq x h)⟩
  have hCD : ∀ x ∈ Cb, x ≠ 1 / 4 → x ∈ D :=
    by
    rintro _ ⟨x, hx, rfl⟩ h
    exact
      ⟨x,
        ⟨hx, fun h1 => h (by rw [mem_singleton_iff.1 h1]; simp [Chart.cardioid]; norm_num)⟩,
        rfl⟩
  have h0 : (0 : ℂ) ∈ D := ⟨0, by simp, by simp [Chart.cardioid]⟩
  refine isPreconnected_of_forall 0 fun y hy => ?_
  by_cases hyb : y ∈ Cb
  · exact ⟨D, hDM, h0, hCD y hyb hy.2, hD⟩
  · obtain ⟨S, h1, h2, h3, r, h4, h5⟩ := I.exists_piece hL hM hy.1 hyb
    exact
      ⟨D ∪ S, union_subset hDM h1, Or.inl h0, Or.inr h3,
        hD.union r (hCD r h5 (h1 h4).2) h4 h2⟩

end MLC.MilS
