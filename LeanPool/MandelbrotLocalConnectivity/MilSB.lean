/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MilSA
public import LeanPool.MandelbrotLocalConnectivity.RootPE

/-!
# Satellite parabolic points II

The characteristic arc, its parameter rays, and the exterior of the wake.

* `Itf.arc`: the characteristic arc exists ([Mil00b, Theorem 1.4 and Lemma 2.6]):
  `Orbit.Mil00bL.arc`;
* `Itf.crit`: a characteristic arc bounds the critical value sector ([Mil00b, Theorem 1.1 and
  Lemma 2.6]);
* `Itf.mil_land`: its two parameter rays land at the parameter ([Mil00b, Theorem 1.2]):
  `Orbit.Mil00bL.land`;
* `Itf.mil_outside`: the parameter rays with the other angles are not in the wake:
  `Orbit.Mil00bL.outside`.
-/

public section

open Set Filter Topology Metric

namespace MLC.MilS
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts
open MLC.Crossing (rayG cut)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Fib (PLands)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c y z l : ℂ} {p q n a : ℕ} {t t' : ℝ}

/-- the fractional part of a difference of angles in `[0, 1)` -/
lemma fract_diff (α β : ℝ) (h : 0 < Int.fract (β - α)) :
    (Int.fract α < Int.fract β ∧ Int.fract (β - α) = Int.fract β - Int.fract α) ∨
      Int.fract β < Int.fract α ∧ Int.fract (β - α) = 1 - (Int.fract α - Int.fract β) :=
  by
  obtain ⟨k, hk⟩ := fr_ex α; obtain ⟨j, hj⟩ := fr_ex β
  have a0 := Int.fract_nonneg α; have a1 := Int.fract_lt_one α;
  have b0 := Int.fract_nonneg β; have b1 := Int.fract_lt_one β
  rcases lt_trichotomy (Int.fract α) (Int.fract β) with h1 | h1 | h1
  · exact Or.inl ⟨h1, fr_eq (by linarith) (by linarith) ⟨j - k, by push_cast; linarith⟩⟩
  · exact absurd h (fr_zero.2 ⟨j - k, by push_cast; linarith⟩)
  · exact Or.inr ⟨h1, fr_eq (by linarith) (by linarith) ⟨j - k - 1, by push_cast; linarith⟩⟩

/-- the ray with the angle in `[0, 1)` -/
lemma ld_fract (X : Dyn (R c) (fill c) (f c) (Gr c)) {α : ℝ} {w : ℂ} (h : Lands R c α w) :
    Lands R c (Int.fract α) w := by
  obtain ⟨k, hk⟩ := fr_ex α
  have := X.ld_add (-k) h
  rwa [show α + ((-k : ℤ) : ℝ) = Int.fract α by push_cast; linarith] at this

/-- **The characteristic arc.** -/
theorem Itf.arc (I : Itf Φ Y R) (D : IsCycle c p y l) (hl : IsPrimitiveRoot l q)
    (hq : 0 < q) (h2 : 2 ≤ p * q) : ∃ t t', CharArc R c y t t' :=
  by
  have hc := mem_M I.flower D hl hq
  have X := I.dyn hc
  obtain ⟨θ, θ', h, h', hne⟩ := I.two D hl hq h2
  obtain ⟨j, t, t', C, O⟩ :=
    sector_orb I.jan I.rays I.boe I.eq I.land hc (Nat.mul_pos D.pos hq) (I.period D hl hq h)
      h h' hne
  refine
    ⟨t, t', C.pos, C.lt, C.lt_one, ⟨j, C.land, C.land'⟩, fun i s s' hs hss hs' l1 l2 => ?_⟩
  have e : (f c)^[i] y = (f c)^[i + (p * j - j)] ((f c)^[j] y) := by
    rw [Function.iterate_add_apply, back D.pos D.fix]
  rw [e] at l1 l2
  have e0 : Int.fract (t' - t) = t' - t :=
    Int.fract_eq_self.2 ⟨by linarith [C.lt], by linarith [C.pos, C.lt_one]⟩
  have e1 : Int.fract (s' - s) = s' - s := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  have e2 : Int.fract (s - s') = 1 - (s' - s) :=
    fr_eq (by linarith) (by linarith) ⟨-1, by push_cast; ring⟩
  have m1 := O.min _ s s' l1 l2 (by rw [e1]; linarith)
  have m2 := O.min _ s' s l2 l1 (by rw [e2]; linarith)
  rw [e0, e1] at m1; rw [e0, e2] at m2
  exact ⟨m1, m2⟩

/--
**A shortest pair bounds the critical value sector.** (As in the proof of `LitRen.sector_orb`, for
a given pair.)
-/
theorem Itf.crit_of_orb (I : Itf Φ Y R) (hc : c ∈ M) (O : Orb (R c) (fill c) (f c) n y t t')
    (h0 : 0 < t) (h1 : t < t') (h2 : t' < 1)
    (hex : ∀ k, 0 < k → k < n → ∀ m : ℤ, 2 ^ k * t ≠ t + m) :
    Crit (R c) (fill c) (f c) n c y t t' :=
  by
  have X := I.dyn hc
  have hsur : ∀ w ∉ fill c, ∃ θ t, 0 < t ∧ w = R c θ t := fun w hw =>
    by
    obtain ⟨x, s, hs, e⟩ :=
      RayL.boe_sur (ArmTen.ext_boettcher (ext_of_boe I.boe) (Gr_fill (zero_fill hc))) w
        (Gr_pos hw).ne'
    exact ⟨x, s, hs, by rw [I.eq c hc _ _ hs]; exact e⟩
  have hcrit := O.crit X I.jan hsur (fun _ _ e => CoverFacts.f_eq_iff.1 e) (zero_fill hc)
  have fl : Int.fract (t' - t) = t' - t := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  rw [fl, add_sub_cancel] at hcrit
  have hnone : ∀ i x, Lands R c x ((f c)^[i] y) → x ∉ Ioo t t' := fun i x hx ⟨a1, a2⟩ =>
    by
    have h3 : Int.fract (x - t) = x - t := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    have := O.none X I.jan hx (by rw [h3]; linarith)
    rw [h3, fl] at this; linarith
  refine
    ⟨O.hn, h0, h1, h2, O.mem, O.fix, O.fx 0 _ O.land, O.fx 0 _ O.land', hex, O.land,
      O.land', fun x hx hxl => hnone 0 x hxl hx, by simpa [f] using hcrit, fun i hi hmem =>
      ?_⟩
  have l1 : Lands R c (2 ^ i * t) ((f c)^[i] y) := X.ld_iter O.land i
  have hKi := X.mem_iter O.mem i
  have h3 : ry (R c) ((f c)^[i] y) (2 ^ i * t) ⊆ Sec (R c) y t t' :=
    by
    refine
      comp_sub (X.avoid O.mem (by linarith) ⟨by linarith, by linarith⟩ one_pos)
        (X.ry_conn l1) (fun w hw hw' => ?_) (Or.inl rfl) hmem
    rcases hw' with hw' | hw'
    · exact disjoint_left.1 (X.ry_disj hKi O.mem l1 O.land hi) hw hw'
    · exact disjoint_left.1 (X.ry_disj hKi O.mem l1 O.land' hi) hw hw'
  obtain ⟨b, hb⟩ :=
    X.angle_sec I.jan O.mem h1 (by linarith) O.land O.land' one_pos
      (h3 (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
  exact hnone i _ (X.ld_add b l1) hb

/-- **A characteristic arc bounds the critical value sector.** -/
theorem Itf.crit (I : Itf Φ Y R) (D : IsCycle c p z l) (hl : IsPrimitiveRoot l q)
    (hq : 0 < q) (A : CharArc R c z t t') :
    ∃ j,
      Crit (R c) (fill c) (f c) (p * q) c ((f c)^[j] z) t t' ∧
        deriv (f c)^[p * q] ((f c)^[j] z) = 1 :=
  by
  have hc := mem_M I.flower D hl hq
  have X := I.dyn hc
  have hn : 0 < p * q := Nat.mul_pos D.pos hq
  obtain ⟨j, h1, h2⟩ := A.pair
  have Dj := SatRoot.isCycle_shift D j
  set w := (f c)^[j] z with hw
  obtain ⟨hper, hex⟩ := I.period Dj hl hq h1
  obtain ⟨hK, hfix, hne, hfx⟩ := orbit_data I.jan I.rays I.boe I.eq I.land hc hn hper h1
  have fl : Int.fract (t' - t) = t' - t :=
    Int.fract_eq_self.2 ⟨by linarith [A.lt], by linarith [A.pos, A.lt_one]⟩
  obtain ⟨i₀, s, s', O⟩ :=
    exists_orb X I.jan hn hK hfix hne hfx h1 h2 (by rw [fl]; linarith [A.lt])
  have two :
    ∀ i α,
      Lands R c α ((f c)^[i] w) → ∃ β, Lands R c β ((f c)^[i] w) ∧ 0 < Int.fract (β - α) :=
    fun i α h =>
    by
    have e : (f c)^[i] w = (f c)^[i + (p * i₀ - i₀)] ((f c)^[i₀] w) := by
      rw [Function.iterate_add_apply, back Dj.pos Dj.fix]
    rw [e] at h ⊢; exact O.two _ α h
  refine
    ⟨j,
      I.crit_of_orb hc
        ⟨hn, hK, hfix, hne, hfx, h1, h2, by rw [fl]; linarith [A.lt], fun i α β ha hb h =>
          ?_, two⟩
        A.pos A.lt A.lt_one hex,
      (mult_one Dj hl).2⟩
  have e : (f c)^[i] w = (f c)^[i + j] z := by rw [hw, ← Function.iterate_add_apply]
  rw [e] at ha hb
  have la := ld_fract X ha; have lb := ld_fract X hb
  rw [fl]
  rcases fract_diff α β h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h4]; exact (A.short _ _ _ (Int.fract_nonneg _) h3 (Int.fract_lt_one _) la lb).1
  · rw [h4]; exact (A.short _ _ _ (Int.fract_nonneg _) h3 (Int.fract_lt_one _) lb la).2

/-- the portrait at a parabolic parameter -/
theorem Itf.portrait (I : Itf Φ Y R) (D : IsCycle c p z l) (hl : IsPrimitiveRoot l q)
    (hq : 0 < q) (A : CharArc R c z t t') : Fib.Portrait Φ (p * q) t t' c :=
  by
  obtain ⟨j, C, hd⟩ := I.crit D hl hq A
  exact
    RootP.root_of I.jan I.rays I.boe I.eq I.land I.flower I.ext I.dh c
      (mem_M I.flower D hl hq) _ _ _ _ C hd

/-- the field `arc` of `Orbit.Mil00bL` -/
theorem Itf.mil_arc (I : Itf Φ Y R) (S : SatPar c p q z a) : ∃ t t', CharArc R c z t t' := by
  have h1 := S.two_le; have h2 := S.cyc.pos
  exact I.arc S.cyc (satPar_prim S) (by omega) (by nlinarith)

/-- the field `land` of `Orbit.Mil00bL` -/
theorem Itf.mil_land (I : Itf Φ Y R) (S : SatPar c p q z a) (A : CharArc R c z t t') :
    PLands Φ t c ∧ PLands Φ t' c :=
  by
  have P := I.portrait S.cyc (satPar_prim S) (by have := S.two_le; omega) A
  exact ⟨P.lands, P.lands'⟩

/-- the parameter rays with angles outside `(t, t')` are not in the wake -/
theorem outside_of (hJ : Fib.Janiszewski) (hΦ : Crossing.ExtMap Φ) (hc : c ∈ M)
    (h0 : t < t') (h1 : t' < t + 1) (l1 : PLands Φ t c) (l2 : PLands Φ t' c) :
    ∀ x ∈ Ioo t' (t + 1), ∀ G : ℝ, 0 < G → rayG Φ x G ∉ WP Φ t t' c :=
  by
  intro x hx G hG h
  have X := WakeD.param_ex hΦ
  have e : cut Φ t t' c = ry (rayG Φ) c t ∪ ry (rayG Φ) c t' := by
    ext z; simp only [ry, cut, mem_union, mem_singleton_iff]; tauto
  have hsub : WP Φ t t' c ⊆ (ry (rayG Φ) c t ∪ ry (rayG Φ) c t')ᶜ := by
    rw [← e]
    exact connectedComponentIn_subset _ _
  have hb : rayG Φ ((t + t') / 2) 1 ∈ (cut Φ t t' c)ᶜ :=
    by
    by_contra h3
    rw [WP, connectedComponentIn_eq_empty h3] at h; exact h
  exact
    X.sep hJ l1 l2 (fun θ s hs e => Crossing.rayG_notMem hΦ θ hs (by rw [e]; exact hc)) h0
      h1 (α := (t + t') / 2) (β := x) ⟨by linarith, by linarith⟩ hx one_pos hG
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hb) h hsub

/-- the field `outside` of `Orbit.Mil00bL` -/
theorem Itf.mil_outside (I : Itf Φ Y R) (S : SatPar c p q z a) (A : CharArc R c z t t') :
    ∀ x ∈ Ioo t' (t + 1), ∀ G : ℝ, 0 < G → rayG Φ x G ∉ WP Φ t t' c :=
  by
  obtain ⟨l1, l2⟩ := I.mil_land S A
  exact
    outside_of I.jan I.ext
      (mem_M I.flower S.cyc (satPar_prim S) (by have := S.two_le; omega)) A.lt
      (by linarith [A.pos, A.lt_one]) l1 l2

end MLC.MilS
