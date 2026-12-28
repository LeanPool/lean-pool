/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Tun
public import LeanPool.MandelbrotLocalConnectivity.MilUTop
public import LeanPool.MandelbrotLocalConnectivity.MilSK
public import LeanPool.MandelbrotLocalConnectivity.McLGTop
public import LeanPool.MandelbrotLocalConnectivity.QchA
public import LeanPool.MandelbrotLocalConnectivity.RootPTop

/-! # The tuning data, package A, I: the critical value sector over the wake

Paper proof: `notes-review/TunPackages-proof.md`, A1 to A3.
* `hyps`: the interface `LitRen.Hyps` for the actual rays, without hypotheses;
* `root_data`: **the angles of a portrait bound the critical value sector at the root**, for a
  parabolic cycle of period `p` and a multiplier that is a primitive `q`-th root of unity, `p q =
  n`;
* `wp_sub`: in the wake the rays `t`, `t'` land together at a repelling point (as
  `MilS.Rd.sub_To`, here for primitive roots too);
* `mem_wake`: the complement of the cut is the wake and the component of `0`;
* `sector`: **for `c ∈ M` in the wake, `(t, t')` bounds the critical value sector of a repelling
  orbit of `f_c`.** -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.WakeD MLC.MilS
  MLC.DynR MLC.FinOrb
open MLC.Tun (Po Co)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (rayG cut)
open MLC.Btt (Phi Yb Rb)

variable {n : ℕ} {t t' : ℝ} {r c : ℂ}

/-- the interface of `LitRen` for the actual rays -/
theorem hyps : Hyps Phi Yb Rb := by
  have I := itf
  have U := MLC.RootP.mil00bU.full I.jan I.rays I.boe I.eq I.land I.ext I.dh
  exact
    ⟨I.riem, I.rays, I.boe, I.eq, I.land, mil00bL Qch.charts mil00bS,
      (((U.full I.riem I.jan I.rays I.boe I.eq I.land).full I.flower I.jan I.rays I.boe I.eq
                I.land).full
            I.jan I.rays I.boe I.eq I.land).full
        I.flower I.rays I.boe I.eq I.land,
      McL.mcM94P'⟩

lemma cuspU : Cusp.Uniformization := PlaneRest.cuspUnif Uz.planeUnif (Gauss.area Uz.planeUnif)

lemma npos (P : Po n t t' r) : 0 < n := by have := P.two_le; omega

/-- the multiplier is constant along a cycle -/
lemma mult_shift {y : ℂ} (hn : 0 < n) (h : (f c)^[n] y = y) (j : ℕ) :
    deriv (f c)^[n] ((f c)^[j] y) = deriv (f c)^[n] y :=
  by
  have h1 : Function.IsPeriodicPt (f c) n y := h
  have D :
    IsCycle c (Function.minimalPeriod (f c) y) y
      (deriv (f c)^[Function.minimalPeriod (f c) y] y) :=
    ⟨h1.minimalPeriod_pos hn, rfl, rfl⟩
  have D' := SatRoot.isCycle_shift D j
  obtain ⟨k, hk⟩ := h1.minimalPeriod_dvd
  rw [hk, deriv_pow D.fix, deriv_pow D'.fix, D'.mult]

/-! ## The root -/

/-- **The root of a portrait** and its critical value sector -/
theorem root_data (P : Po n t t' r) :
    ∃ (p q : ℕ) (y l : ℂ),
      IsCycle r p y l ∧
        IsPrimitiveRoot l q ∧
          0 < q ∧
            p * q = n ∧ Crit (Rb r) (fill r) (f r) n r y t t' ∧ deriv (f r)^[n] y = 1 :=
  by
  have I := itf
  have hn := npos P
  obtain ⟨r₁, hrM, hl, w, w1, w2, w3⟩ := param_lands I.ext I.boe I.dh hn P.per
  obtain rfl : r₁ = r := tendsto_nhds_unique hl P.lands
  have w1 := (lands_M I.boe I.eq hrM).1 w1
  obtain ⟨p, q, l, D, hq, hl⟩ := cyc_of_one hn w2 w3
  have hp := I.period D hl hq w1
  have e : p * q = n :=
    Nat.dvd_antisymm (hp.dvd (Nat.mul_pos D.pos hq) P.per)
      (PerAng.dvd ⟨P.per, P.exact⟩ hn hp.1)
  obtain ⟨s, s', A⟩ := I.arc D hl hq (by rw [e]; exact P.two_le)
  have rat :
    ∀ {x : ℝ},
      (∃ m : ℤ, 2 ^ n * x = x + m) → PLands Phi x r₁ → 0 < x → x < 1 → x = s ∨ x = s' :=
    fun {x} ⟨m, hm⟩ hx h0 h1 => by
    have a1 := A.pos; have a2 := A.lt; have a3 := A.lt_one
    obtain ⟨k, hk⟩ :=
      I.only_rat cuspU (Near.schottky Uz.planeUnif) D hl hq A
        ⟨0, n, hn, m, by simpa using hm⟩ hx
    have k0 : k = 0 :=
      by
      have b1 : (k : ℝ) < 1 := by rcases hk with hk | hk <;> linarith
      have b2 : (-1 : ℝ) < k := by rcases hk with hk | hk <;> linarith
      have b1 : k < 1 := by exact_mod_cast b1
      have b2 : -1 < k := by exact_mod_cast b2
      omega
    rw [k0] at hk; simpa using hk
  have h1 := rat P.per P.lands P.pos (P.lt.trans P.lt_one)
  have h2 := rat P.per' P.lands' (P.pos.trans P.lt) P.lt_one
  have h3 := P.lt; have h4 := A.lt
  obtain ⟨e1, e2⟩ : t = s ∧ t' = s' :=
    by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · linarith
    · exact ⟨h1, h2⟩
    · linarith
    · linarith
  subst e1 e2
  obtain ⟨j, C, hd⟩ := I.crit D hl hq A
  rw [e] at C hd
  exact ⟨p, q, _, l, SatRoot.isCycle_shift D j, hl, hq, e, C, hd⟩

lemma pair (P : Po n t t' r) : Pair n t t' := by
  obtain ⟨p, q, y, l, -, -, -, -, C, -⟩ := root_data P
  exact pair_of itf.jan itf.rays itf.boe itf.eq itf.land P.root_mem C

lemma wp_open (P : Po n t t' r) : IsOpen (WP Phi t t' r) :=
  (Crossing.isClosed_cut itf.ext P.lands P.lands').isOpen_compl.connectedComponentIn

/-- the wake contains parameters of `To`; so it is in `To` up to finitely many points -/
lemma wp_sub' (P : Po n t t' r) : WP Phi t t' r ⊆ To Yb n t t' ∪ Pb Yb n t t' :=
  by
  have I := itf
  obtain ⟨p, q, y, l, D, hl, hq, rfl, C, -⟩ := root_data P
  obtain ⟨a, ha, hO⟩ :=
    I.flower.leauFatou.nondeg D.pos hq D.per hl (D.hasDerivAt (hl.ne_zero hq.ne') (D.mem 0))
  obtain ⟨hne, -⟩ :=
    RootP.fam D.pos hq D.fix (by rw [D.mult, hl.pow_eq_one])
      (fun j hj hjq => by rw [D.mult]; exact hl.pow_ne_one_of_pos_of_lt hj.ne' hjq) ha hO
  obtain ⟨x, h1, -, -, -⟩ := (gate_WP I D hl hq C P.lands).exists
  exact (mem_WP I (pair P) P.lands h1).2

/-- **[Mil00b, Theorem 1.2]**: in the wake the two rays land together at a repelling point.
-/
theorem wp_sub (P : Po n t t' r) : WP Phi t t' r ⊆ To Yb n t t' :=
  by
  have I := itf
  have h2 := wp_sub' P
  obtain ⟨p, q, y, l, D, hl, hq, e, C, -⟩ := root_data P
  have per' : PerAng n t' := by have := I.period D hl hq C.land'; rwa [e] at this
  intro c hc
  refine (h2 hc).resolve_right fun h3 => ?_
  have hT : ∀ᶠ b in 𝓝[≠] c, b ∈ To Yb n t t' :=
    by
    have h4 : (Pb Yb n t t' \ { c })ᶜ ∈ 𝓝 c :=
      ((pb_finite (npos P)).sdiff.isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h4, nhdsWithin_le_nhds ((wp_open P).mem_nhds hc),
      self_mem_nhdsWithin] with b h5 h6 h7
    exact (h2 h6).resolve_right fun h => h5 ⟨h, h7⟩
  obtain ⟨hcM, w, h5 | h5, h6, h7⟩ := h3
  · exact no_iso I hcM (npos P) ⟨P.per, P.exact⟩ hT h5 h6 h7
  · rw [to_symm] at hT
    exact no_iso I hcM (npos P) per' hT h5 h6 h7

/-! ## The two sides of the cut -/

lemma cut_shift (t t' : ℝ) (r : ℂ) : cut Phi t' (t + 1) r = cut Phi t t' r := by
  have h := (param_ex itf.ext).ry_add (y := r) t 1
  rw [Int.cast_one] at h
  rw [cut_eq, cut_eq, h, union_comm]

/-- the angles in `(0, 1)` of the exterior points of the wake -/
lemma ang_mem (P : Po n t t' r) {θ g : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hg : 0 < g)
    (h : rayG Phi θ g ∈ WP Phi t t' r) : θ ∈ Ioo t t' :=
  by
  have I := itf
  have hc := connectedComponentIn_subset _ _ h
  have out :=
    outside_of I.jan I.ext P.root_mem P.lt (by linarith [P.pos, P.lt_one]) P.lands P.lands'
  by_contra hn
  rcases lt_trichotomy θ t with h2 | h2 | h2
  · refine out (θ + 1) ⟨by linarith [P.lt_one], by linarith⟩ g hg ?_
    have := Fib.rayG_add (Φ := Phi) θ 1
    rw [Int.cast_one] at this
    rwa [this]
  · exact hc (Or.inl (Or.inl ⟨g, hg, by rw [h2]⟩))
  · rcases lt_trichotomy θ t' with h3 | h3 | h3
    · exact hn ⟨h2, h3⟩
    · exact hc (Or.inl (Or.inr ⟨g, hg, by rw [h3]⟩))
    · exact out θ ⟨h3, by linarith [P.pos]⟩ g hg h

/-- a point off the cut and not in the wake is in the component of the other exterior rays -/
lemma other_side (P : Po n t t' r) {b : ℂ} (hb : b ∉ cut Phi t t' r) (hw : b ∉ WP Phi t t' r)
    : b ∈ WP Phi t' (t + 1) r := by
  have I := itf
  have X := param_ex I.ext
  have p1 := P.pos; have p2 := P.lt; have p3 := P.lt_one
  obtain ⟨w, hwb, hwM⟩ := exists_ext P.root_mem P.lands P.lands' I.ext hb
  obtain ⟨τ, g, hg, rfl⟩ := exists_param I.ext hwM
  have hwc := connectedComponentIn_subset _ _ hwb
  have hb' : b ∈ connectedComponentIn (cut Phi t t' r)ᶜ (rayG Phi τ g) :=
      by rw [← connectedComponentIn_eq hwb]; exact mem_connectedComponentIn hb
  -- the angle in `[t, t + 1)`
  obtain ⟨m, h1, h2⟩ : ∃ m : ℤ, t ≤ τ + m ∧ τ + m < t + 1 :=
    ⟨-⌊τ - t⌋, by push_cast; linarith [Int.floor_le (τ - t)],
    by push_cast; linarith [Int.lt_floor_add_one (τ - t)]⟩
  have e : rayG Phi (τ + m) g = rayG Phi τ g := X.add _ _ hg
  rw [← e] at hb' hwc
  have n1 : τ + m ≠ t := fun h => hwc (Or.inl (Or.inl ⟨g, hg, by rw [h]⟩))
  have n2 : τ + m ≠ t' := fun h => hwc (Or.inl (Or.inr ⟨g, hg, by rw [h]⟩))
  rcases lt_or_gt_of_ne n2 with h3 | h3
  · refine absurd ?_ hw
    rwa [WP, connectedComponentIn_eq (ray_WP I.ext P.root_mem p2 (by linarith) ⟨lt_of_le_of_ne h1
        n1.symm, h3⟩ hg)]
  · have h4 := ray_WP I.ext P.root_mem (t := t') (t' := t + 1) (by linarith) (by linarith) (θ :=
      τ + m) ⟨h3, h2⟩ hg
    rw [WP, connectedComponentIn_eq h4, cut_shift t t' r]; exact hb'

/-- **The far side of the cut is the wake.** -/
theorem mem_wake (P : Po n t t' r) (h1 : c ∉ cut Phi t t' r)
    (h2 : c ∉ connectedComponentIn (cut Phi t t' r)ᶜ 0) : c ∈ WP Phi t t' r :=
  by
  have I := itf
  by_contra h
  have h3 := zero_not I.boe (pair P)
  have h4 : (0 : ℂ) ∉ cut Phi t t' r := fun h4 =>
    h3
      (Or.inr
        (by
          have h5 : (0 : ℂ) ∈ M ∩ cut Phi t t' r := ⟨zero_mem_M, h4⟩
          rw [(line_cut I.ext P.root_mem P.lands P.lands').2] at h5
          have h5 : (0 : ℂ) = r := h5
          obtain ⟨r₁, hrM, hl, w, w1, w2, w3⟩ := param_lands I.ext I.boe I.dh (npos P) P.per
          obtain rfl : r₁ = r := tendsto_nhds_unique hl P.lands
          rw [h5]; exact ⟨hrM, w, Or.inl w1, w2, w3⟩))
  have h5 := other_side P h4 fun h => h3 (wp_sub' P h)
  have h6 := other_side P h1 h
  rw [WP, cut_shift t t' r] at h5 h6
  rw [← connectedComponentIn_eq h5] at h2
  exact h2 h6

/-- points of the copy other than the root are in the wake -/
lemma copy_wake (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) : c ∈ WP Phi t t' r :=
  have h := hc.2.resolve_left hr
  mem_wake P h.1 h.2.1

/--
two wakes with a common point: if the end points of the second interval are not inside the first,
the first wake is in the second one
-/
lemma wake_nest {n' : ℕ} {s s' : ℝ} {r' : ℂ} (P : Po n t t' r) (P' : Po n' s s' r')
    (hc : c ∈ WP Phi t t' r) (hc' : c ∈ WP Phi s s' r') (h1 : s ∉ Ioo t t')
    (h2 : s' ∉ Ioo t t') : (t + t') / 2 ∈ Ioo s s' :=
  by
  have p1 := P.pos; have p2 := P.lt; have p3 := P.lt_one
  have hd : WP Phi t t' r ⊆ (cut Phi s s' r')ᶜ :=
    by
    have key :
      ∀ {x g}, 0 < x → x < 1 → x ∉ Ioo t t' → 0 < g → rayG Phi x g ∉ WP Phi t t' r :=
      fun h3 h4 h5 hg h => h5 (ang_mem P h3 h4 hg h)
    have k1 : ∀ g, 0 < g → rayG Phi s g ∉ WP Phi t t' r := fun g =>
      key P'.pos (P'.lt.trans P'.lt_one) h1
    rintro z hz ((⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) | h)
    · exact k1 g hg hz
    · exact key (P'.pos.trans P'.lt) P'.lt_one h2 hg hz
    · rw [mem_singleton_iff.1 h] at hz
      obtain ⟨g, h3, h4⟩ :=
        ((P'.lands.eventually ((wp_open P).mem_nhds hz)).and self_mem_nhdsWithin).exists
      exact k1 g h4 h3
  have h3 :=
    (isPreconnected_connectedComponentIn (F := (cut Phi t t' r)ᶜ) (x :=
          rayG Phi ((t + t') / 2) 1)).subset_connectedComponentIn
      hc hd
  have hm : (t + t') / 2 ∈ Ioo t t' := ⟨by linarith, by linarith⟩
  have h4 := h3 (ray_WP itf.ext P.root_mem p2 (by linarith) hm one_pos)
  rw [← connectedComponentIn_eq hc'] at h4
  exact ang_mem P' (by linarith) (by linarith) one_pos h4

/-! ## The sector over the wake -/

/-- the rays at the orbit of `y` have angles on the orbits of `t` and `t'` -/
lemma angs (hc : c ∈ M) {y : ℂ} (hn : 0 < n) (hp : PerAng n t) (hne : ∀ m : ℤ, t' ≠ t + m)
    (l1 : Lands Rb c t y) (l2 : Lands Rb c t' y) {j : ℕ} {x : ℝ} (hx : Lands Rb c x ((f c)^[j] y)) :
    ∃ (i : ℕ) (m : ℤ), x = 2 ^ i * t + m ∨ x = 2 ^ i * t' + m := by
  have I := itf
  have X := I.dyn hc
  obtain ⟨-, hfix, -, hall⟩ := orbit_data I.jan I.rays I.boe I.eq I.land hc hn hp.1 l1
  -- back to `y`
  set a := n * j - j with ha
  have haj : a + j = n * j := Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hn)
  have h1 : Lands Rb c (2 ^ a * x) y := by
    have := X.ld_iter hx a
    rwa [← Function.iterate_add_apply, haj, Function.iterate_mul, Function.iterate_fixed hfix]
        at this
  obtain ⟨k, hk⟩ := fix_mul (hall j x hx) j
  have h2 : ∃ (i : ℕ) (m : ℤ), 2 ^ a * x = 2 ^ i * t + m ∨ 2 ^ a * x = 2 ^ i * t' + m := by
    have h0 : 0 < Function.minimalPeriod (f c) y := Function.IsPeriodicPt.minimalPeriod_pos hn hfix
    rcases cases_of I.jan I.rays I.boe I.eq I.land c hc y _ t h0 rfl ⟨n, hn, hp⟩ l1 with ⟨-, h3⟩
        | h3
    · rcases h3 _ _ _ h1 l1 l2 with ⟨m, h4⟩ | ⟨m, h4⟩ | ⟨m, h4⟩
      · exact ⟨0, m, Or.inl (by rw [h4]; ring)⟩
      · exact absurd (show t' = t + ((-m : ℤ) : ℝ) by push_cast; linarith) (hne _)
      · exact ⟨0, m, Or.inr (by rw [h4]; ring)⟩
    · obtain ⟨i, m, h4⟩ := h3 _ h1; exact ⟨i, m, Or.inl h4⟩
  obtain ⟨i, m, h3⟩ := h2
  have e : (2 : ℝ) ^ (n * j) * x = 2 ^ j * (2 ^ a * x) := by rw [← haj, pow_add]; ring
  rw [e] at hk
  refine ⟨j + i, 2 ^ j * m - k, h3.imp (fun h => ?_) fun h => ?_⟩ <;> rw [h] at hk <;> push_cast
      <;> rw [pow_add] <;> linear_combination -hk

lemma ne_int (P : Po n t t' r) (m : ℤ) : t' ≠ t + m := fun h => by
  have h1 : (0 : ℝ) < m := by linarith [P.lt]
  have h2 : (m : ℝ) < 1 := by linarith [P.pos, P.lt_one]
  have h1 : (0 : ℤ) < m := by exact_mod_cast h1
  have h2 : m < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- **The critical value sector over the wake.** -/
theorem sector (P : Po n t t' r) (hc : c ∈ M) (hw : c ∈ WP Phi t t' r) : ∃ y, Crit (Rb c) (fill c)
    (f c) n c y t t' ∧ 1 < ‖deriv (f c)^[n] y‖ := by
  have I := itf
  have X := I.dyn hc
  have hn := npos P
  obtain ⟨-, -, y, l1, l2, hrep⟩ := wp_sub P hw
  have l1 := (lands_M I.boe I.eq hc).1 l1
  have l2 := (lands_M I.boe I.eq hc).1 l2
  have hper : PerAng n t := ⟨P.per, P.exact⟩
  obtain ⟨-, hfix, -, -⟩ := orbit_data I.jan I.rays I.boe I.eq I.land hc hn hper.1 l1
  obtain ⟨j, s, s', C, -⟩ := sector_orb I.jan I.rays I.boe I.eq I.land hc hn hper l1 l2 (ne_int P)
  have hrep' : 1 < ‖deriv (f c)^[n] ((f c)^[j] y)‖ := by rw [mult_shift hn hfix]; exact hrep
  obtain ⟨r', P', w1, w2⟩ := wake_of I.jan I.rays I.boe I.eq I.land I.ext I.dh c hc n _ s s' C hrep'
  have hw' := mem_wake P' w1 w2
  -- no end point of an interval is inside of the other interval
  have Q := pair P
  have a1 : ∀ x, Lands Rb c x ((f c)^[j] y) → x ∉ Ioo t t' := fun x hx => by
    obtain ⟨i, m, rfl | rfl⟩ := angs hc hn hper (ne_int P) l1 l2 hx
    · exact Q.no i m
    · exact Q.no' i m
  have hback : (f c)^[n * j - j] ((f c)^[j] y) = y := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hn),
        Function.iterate_mul, Function.iterate_fixed hfix]
  have a2 : ∀ x, Lands Rb c x y → x ∉ Ioo s s' := fun x hx h => by
    have h2 : Ld (Rb c) x ((f c)^[n * j - j] ((f c)^[j] y)) := by rw [hback]; exact hx
    exact disjoint_left.1 (X.orbit_ry I.jan C _ h2) (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
        (X.mem_sec C.mem C.lt (by linarith [C.pos, C.lt_one]) h one_pos)
  have b1 := wake_nest P P' hw hw' (a1 s C.land) (a1 s' C.land')
  have b2 := wake_nest P' P hw' hw (a2 t l1) (a2 t' l2)
  have c1 := a1 s C.land; have c2 := a1 s' C.land'; have c3 := a2 t l1; have c4 := a2 t' l2
  simp only [mem_Ioo, not_and_or, not_lt] at b1 b2 c1 c2 c3 c4
  have p2 := P.lt; have p2' := C.lt
  have e1 : t = s := le_antisymm (c3.resolve_right (by linarith)) (c1.resolve_right (by linarith))
      |>.symm ▸ rfl
  have e2 : t' = s' := le_antisymm (c2.resolve_left (by linarith)) (c4.resolve_left (by linarith))
  subst e1 e2
  have e3 : (f c)^[j] y = y := tendsto_nhds_unique C.land l1
  rw [e3] at C
  exact ⟨y, C, hrep⟩

end MLC.Tn
