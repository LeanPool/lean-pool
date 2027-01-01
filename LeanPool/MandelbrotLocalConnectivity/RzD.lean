/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RzC
public import LeanPool.MandelbrotLocalConnectivity.PtZQ

/-! # `Re.Deliver`, IV: the paths of rays between the levels

* `turn`: down the ray `θ`, up again, across to `θ'` and down = across far out, and down the ray
  `θ'`;
* `ld_al`, `al_orb`: the accesses land at the base points, and these are not on the critical orbit;
* `rr_dd`, `rr_DD`: **down an access and then on to a base point of a deeper level = far out to
  the access of the deeper level, and down there**;
* `dd'_form`: `dd'` in the sheet `Bus.shd`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Pt MLC.Rg MLC.Bus
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Btt (Rb)
open MLC.Nc (Chain)
open MLC.PBw (Lnd cat Pth)
open MLC.Prim (fill)
open MLC.Re (rev far i0 i1 cat0 cat1 cat_mem cat_mem' lnd_refl catOn Orb pt)

noncomputable section
namespace MLC.Rz

/-! ## 0. Calculus for paths with given ends -/

section paths
variable {P : Set ℂ} {a b d e : ℂ} {α β γ α' β' : ℝ → ℂ}

lemma pth_cat (h : Pth P a b α) (h' : Pth P b d β) : Pth P a d (cat α β) :=
  ⟨catOn h.1 h'.1 (h.2.2.2.trans h'.2.2.1.symm), fun _ ht => cat_mem h.2.1 h'.2.1 _ ht,
    cat0.trans h.2.2.1, cat1.trans h'.2.2.2⟩
lemma pth_rev (h : Pth P a b α) : Pth P b a (rev α) :=
  ⟨rev_cont h.1, fun _ ht => rev_mem h.2.1 _ ht, rev0.trans h.2.2.2, rev1.trans h.2.2.1⟩
lemma pth_mono {P' : Set ℂ} (h : Pth P a b α) (hP : P ⊆ P') : Pth P' a b α :=
  ⟨h.1, h.2.1.mono_right hP, h.2.2⟩
lemma cat_eq (h : EqOn α α' (Icc 0 1)) : EqOn (cat α β) (cat α' β) (Icc 0 1) := fun t ht => by
  unfold PBw.cat
  split_ifs with a
  · exact h ⟨by linarith [ht.1], by linarith⟩
  · rfl
lemma p_refl (h : Pth P a b α) : Lnd P α α := lnd_refl h.1 (ico h.2.1)
lemma p_end (h : Pth P a b α) (hL : Lnd P α β) : Pth P a b β := by
  obtain ⟨e0, e1⟩ := hL.ends
  refine ⟨hL.cont.2, fun t ht => ?_, e0.trans h.2.2.1, e1.trans h.2.2.2⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [e1]; exact h.2.1 i1
  · exact hL.mem.2 t ⟨ht.1, h1⟩
lemma p_as (h1 : Pth P a b α) (h2 : Pth P b d β) (h3 : Pth P d e γ) :
    Lnd P (cat (cat α β) γ) (cat α (cat β γ)) :=
  Re.assoc h1.1 h2.1 h3.1 (h1.2.2.2.trans h2.2.2.1.symm) (h2.2.2.2.trans h3.2.2.1.symm)
    h1.2.1 h2.2.1 (ico h3.2.1)
lemma p_cat (h1 : Pth P a b α) (h2 : Pth P b d β) (h : Lnd P α α') (h' : Lnd P β β') :
    Lnd P (cat α β) (cat α' β') :=
  h.cat h' (h1.2.2.2.trans h2.2.2.1.symm) (h1.2.1 i1)
lemma p_l (h1 : Pth P a b α) (h2 : Pth P b d β) (h : Lnd P α α') :
    Lnd P (cat α β) (cat α' β) :=
  p_cat h1 h2 h (p_refl h2)
lemma p_r (h1 : Pth P a b α) (h2 : Pth P b d β) (h : Lnd P β β') :
    Lnd P (cat α β) (cat α β') :=
  p_cat h1 h2 (p_refl h1) h
lemma p_canr (h1 : Pth P a b α) (h2 : Pth P a d β) : Lnd P (cat α (cat (rev α) β)) β :=
  can_r h1.1 h2.1 (h1.2.2.1.trans h2.2.2.1.symm) h1.2.1 (ico h2.2.1)
lemma p_canl (h1 : Pth P a b α) (h2 : Pth P b d β) : Lnd P (cat (rev α) (cat α β)) β :=
  can_l h1.1 h2.1 (h1.2.2.2.trans h2.2.2.1.symm) h1.2.1 (ico h2.2.1)

/-- two squares side by side -/
lemma p_sq {f g : ℂ} {r D q g₁ g₂ g₃ w δ : ℝ → ℂ} (hr : Pth P a b r) (hD : Pth P b d D)
    (hδ : Pth P d e δ) (h1 : Pth P a f g₁) (hq : Pth P f d q) (h2 : Pth P f g g₂)
    (hw : Pth P g e w) (s1 : Lnd P (cat r D) (cat g₁ q)) (s2 : Lnd P (cat q δ) (cat g₂ w))
    (s3 : Lnd P (cat g₁ g₂) g₃) : Lnd P (cat r (cat D δ)) (cat g₃ w) :=
  (((((p_as hr hD hδ).symm.trans (p_l (pth_cat hr hD) hδ s1)).trans (p_as h1 hq hδ)).trans
            (p_r h1 (pth_cat hq hδ) s2)).trans
        (p_as h1 h2 hw).symm).trans
    (p_l (pth_cat h1 h2) hw s3)

end paths

/-! ## 1. Any path far out -/

/-- first `p`, then `q` -/
def qcat (p q : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ := if t ≤ 1 / 2 then p (2 * t) else q (2 * t - 1)

/-- a path in (angle, potential) with positive potential -/
structure Hi (p : ℝ → ℝ × ℝ) : Prop where
  cont : ContinuousOn p (Icc 0 1)
  pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (p t).2

section
variable {p q : ℝ → ℝ × ℝ}

lemma hi_sgm {x y : ℝ × ℝ} (hx : 0 < x.2) (hy : 0 < y.2) : Hi (sgm x y) :=
  ⟨(sgm_cont x y).continuousOn, fun _ ht => sgm_pos hx hy ht⟩

lemma Hi.cat (hp : Hi p) (hq : Hi q) (e : p 1 = q 0) : Hi (qcat p q) :=
  by
  refine ⟨?_, fun t ht => ?_⟩
  · have hu : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hu]
    refine
      ContinuousOn.union_of_isClosed
        ((hp.cont.comp (f := fun t : ℝ => 2 * t) (by fun_prop) fun t ht =>
              ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
          fun t ht => ite_eq_left ht.2)
        ((hq.cont.comp (f := fun t : ℝ => 2 * t - 1) (by fun_prop) fun t ht =>
              ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
          fun t ht => ?_)
        isClosed_Icc isClosed_Icc
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; norm_num [qcat, e]
    · exact ite_eq_right (not_le.2 h)
  · unfold qcat; split_ifs with h
    · exact hp.pos _ ⟨by linarith [ht.1], by linarith⟩
    · exact hq.pos _ ⟨by linarith, by linarith [ht.2]⟩

lemma qcat0 : qcat p q 0 = p 0 := by norm_num [qcat]
lemma qcat1 : qcat p q 1 = q 1 := by norm_num [qcat]
lemma far_qcat (c : ℂ) (t : ℝ) :
    far c (qcat p q t) = PBw.cat (fun t => far c (p t)) (fun t => far c (q t)) t := by
  simp only [qcat, PBw.cat]; split_ifs <;> rfl

end

section rays
variable {c α α' : ℂ} {θ θ' : ℝ} {S P : Set ℂ} (X : Ex (Rb c) S) (hP : ∀ θ u, 0 < u → Rb c θ u ∈ P)
include X hP

omit hP in
lemma Hi.fc {p : ℝ → ℝ × ℝ} (h : Hi p) : ContinuousOn (fun t => far c (p t)) (Icc 0 1) :=
  X.cont.comp h.cont fun _ ht => ⟨mem_univ _, h.pos _ ht⟩
omit X hP in
lemma Hi.fm (hP : ∀ θ u, 0 < u → Rb c θ u ∈ P) {p : ℝ → ℝ × ℝ} (h : Hi p) :
    ∀ t ∈ Icc (0 : ℝ) 1, far c (p t) ∈ P := fun _ ht => hP _ _ (h.pos _ ht)

/-- far out only the ends count -/
theorem hpp {p q : ℝ → ℝ × ℝ} (hp : Hi p) (hq : Hi q) (e0 : p 0 = q 0) (e1 : p 1 = q 1) :
    Lnd P (fun t => far c (p t)) fun t => far c (q t) :=
  by
  have k : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (sgm (p t) (q t) s).2 :=
    fun s hs t ht => sgm_pos (hp.pos t ht) (hq.pos t ht) hs
  have cs :
    ∀ {f : ℝ → ℝ × ℝ},
      ContinuousOn f (Icc 0 1) →
        ContinuousOn (fun q : ℝ × ℝ => f q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    fun hf => hf.comp continuousOn_snd fun q hq => hq.2
  refine
    ⟨fun z => Re.far c (sgm (p z.2) (q z.2) z.1),
      X.cont.comp (f := fun z : ℝ × ℝ => sgm (p z.2) (q z.2) z.1) ?_ fun z hz =>
        ⟨mem_univ _, k _ hz.1 _ hz.2⟩,
      fun t _ => by simp only [sgm0, sgm1, and_self], fun s _ => by simp [e0, e1, sgm],
      fun s hs t ht => hP _ _ (k s hs t (Ico_subset_Icc_self ht))⟩
  have h1 := cs hp.cont; have h2 := cs hq.cont
  exact
    ((continuous_fst.comp_continuousOn h1).add
          (continuousOn_fst.mul
            ((continuous_fst.comp_continuousOn h2).sub
              (continuous_fst.comp_continuousOn h1)))).prodMk
      ((continuous_snd.comp_continuousOn h1).add
        (continuousOn_fst.mul
          ((continuous_snd.comp_continuousOn h2).sub
            (continuous_snd.comp_continuousOn h1))))

omit hP in
lemma hi_pth (hP : ∀ θ u, 0 < u → Rb c θ u ∈ P) {p : ℝ → ℝ × ℝ} (h : Hi p) {x y : ℝ × ℝ}
    (h0 : p 0 = x) (h1 : p 1 = y) :
    Pth P (Re.far c x) (Re.far c y) (fun t => Re.far c (p t)) :=
  ⟨h.fc X, h.fm hP, congrArg _ h0, congrArg _ h1⟩

/-- two segments far out -/
theorem hss {x y z : ℝ × ℝ} (hx : 0 < x.2) (hy : 0 < y.2) (hz : 0 < z.2) :
    Lnd P (cat (fun t => Re.far c (sgm x y t)) (fun t => Re.far c (sgm y z t))) fun t =>
      Re.far c (sgm x z t) :=
  by
  have H : Hi (qcat (sgm x y) (sgm y z)) :=
    (hi_sgm hx hy).cat (hi_sgm hy hz) (sgm1.trans sgm0.symm)
  have h :=
    hpp X hP H (hi_sgm hx hz) (qcat0.trans (sgm0.trans sgm0.symm))
      (qcat1.trans (sgm1.trans sgm1.symm))
  exact h.congr (fun t _ => far_qcat c t) (eqOn_refl _ _)

/-- far out, then down a ray: only the start and the ray count -/
theorem hpd (hα : Ld (Rb c) θ α) {p q : ℝ → ℝ × ℝ} (hp : Hi p) (hq : Hi q) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (e0 : p 0 = q 0) (ep : p 1 = (θ, u)) (eq : q 1 = (θ, v)) :
    Lnd P (cat (fun t => far c (p t)) (dn c α θ u))
      (cat (fun t => far c (q t)) (dn c α θ v)) :=
  by
  have key :
    ∀ {p : ℝ → ℝ × ℝ} {u : ℝ},
      Hi p →
        0 < u →
          p 1 = (θ, u) →
            ∃ A U : ℝ → ℝ,
              ContinuousOn A (Icc 0 1) ∧
                ContinuousOn U (Icc 0 1) ∧
                  (∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ t → A t = θ) ∧
                    (∀ t ∈ Ico (0 : ℝ) 1, 0 < U t) ∧
                      A 0 = (p 0).1 ∧
                        U 0 = (p 0).2 ∧
                          U 1 = 0 ∧
                            EqOn (fun t => Rl c α (A t) (U t))
                              (PBw.cat (fun t => Re.far c (p t)) (dn c α θ u)) (Icc 0 1) :=
    fun {p u} hp hu e =>
    by
    have h : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → min (2 * t) 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
    have h1 : ContinuousOn (fun t : ℝ => p (min (2 * t) 1)) (Icc 0 1) :=
      hp.cont.comp (by fun_prop) h
    have hl : ∀ t : ℝ, 1 / 2 ≤ t → p (min (2 * t) 1) = (θ, u) := fun t ht => by
      rw [min_eq_right (by linarith), e]
    have r0 : p (min (2 * 0) 1) = p 0 := by norm_num
    obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ × ℝ, ∀ t, r t = p (min (2 * t) 1) := ⟨_, fun _ => rfl⟩
    have h2 : ContinuousOn r (Icc 0 1) := h1.congr fun t _ => hr t
    have h3 : ContinuousOn (fun t : ℝ => min 1 (2 - 2 * t)) (Icc 0 1) :=
      (by fun_prop : Continuous fun t : ℝ => min 1 (2 - 2 * t)).continuousOn
    refine
      ⟨fun t => (r t).1, fun t => min 1 (2 - 2 * t) * (r t).2, h2.fst, h3.mul h2.snd,
        fun t _ ht => ?_, fun t ht => ?_, ?_, ?_, ?_, fun t ht => ?_⟩
    · simp only [hr, hl t ht]
    · simp only [hr];
      exact
        mul_pos (lt_min one_pos (by linarith [ht.2]))
          (hp.pos _ (h t (Ico_subset_Icc_self ht)))
    · simp only [hr, r0]
    · simp only [hr, r0]; norm_num
    · norm_num
    · unfold PBw.cat
      simp only [hr]
      split_ifs with a
      · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - 2 * t), one_mul,
          min_eq_left (by linarith : 2 * t ≤ 1),
          rl_pos (hp.pos _ ⟨by linarith [ht.1], by linarith⟩)];
        rfl
      · rw [hl t (by linarith), min_eq_right (by linarith : 2 - 2 * t ≤ (1 : ℝ)), dn];
        congr 1; ring
  obtain ⟨A, U, a1, a2, a3, a4, a5, a6, a7, a8⟩ := key hp hu ep
  obtain ⟨B, V, b1, b2, b3, b4, b5, b6, b7, b8⟩ := key hq hv eq
  exact
    (hpl X hP hα (t₀ := 1 / 2) (by norm_num) a1 b1 a2 b2
          (fun t ht h => ⟨a3 t ht h, b3 t ht h⟩) (fun t ht => ⟨a4 t ht, b4 t ht⟩)
          (by rw [a5, b5, e0]) (by rw [a6, b6, e0]) (by rw [a7, b7])).congr
      a8 b8

lemma dn_pth (hα : Ld (Rb c) θ α) (hm : α ∈ P) {u : ℝ} (hu : 0 < u) :
    Pth P (Re.far c (θ, u)) α (dn c α θ u) :=
  ⟨(dn_cont X hα u).continuousOn, dn_mem' hP hm hu, dn0 hu, dn1⟩

/-- down the ray `θ` and up again, across to the ray `θ'` and down -/
theorem turn (hα : Ld (Rb c) θ α) (hm : α ∈ P) (hα' : Ld (Rb c) θ' α') {u h u' : ℝ}
    (hu : 0 < u) (hh : 0 < h) (hu' : 0 < u') :
    Lnd P
      (cat (dn c α θ u)
        (cat (rev (dn c α θ h))
          (cat (fun t => far c (sgm (θ, h) (θ', h) t)) (dn c α' θ' h))))
      (cat (fun t => far c (sgm (θ, u) (θ', u') t)) (dn c α' θ' u')) :=
  by
  have d0 : Pth P (Re.far c (θ, u)) α (dn c α θ u) := dn_pth X hP hα hm hu
  have d1 : Pth P (Re.far c (θ, h)) α (dn c α θ h) := dn_pth X hP hα hm hh
  have s1 := hi_pth X hP (hi_sgm (x := (θ, h)) (y := (θ', h)) hh hh) sgm0 sgm1
  have c3 := (dn_cont X hα' h).continuousOn (s := Icc (0 : ℝ) 1)
  have m3 := dn_mem hP (α := α') (θ := θ') hh
  have e1 : (fun t => Re.far c (sgm (θ, h) (θ', h) t)) 1 = dn c α' θ' h 0 :=
    s1.2.2.2.trans (dn0 hh).symm
  have cc := catOn s1.1 c3 e1
  have mm := cat_mem' s1.2.1 m3
  have e2 :
    rev (dn c α θ h) 1 =
      PBw.cat (fun t => Re.far c (sgm (θ, h) (θ', h) t)) (dn c α' θ' h) 0 :=
    (pth_rev d1).2.2.2.trans (cat0.trans s1.2.2.1).symm
  have e0 : dn c α θ u 1 = rev (dn c α θ h) 0 := d0.2.2.2.trans (pth_rev d1).2.2.1.symm
  refine (Re.assoc d0.1 (pth_rev d1).1 cc e0 e2 d0.2.1 (pth_rev d1).2.1 mm).symm.trans ?_
  refine
    ((vert X hP hα hm hu hh).cat (lnd_refl cc mm) (cat1.trans e2)
          (by rw [cat1]; exact (pth_rev d1).2.1 i1)).trans
      ?_
  have s2 := hi_pth X hP (hi_sgm (x := (θ, u)) (y := (θ, h)) hu hh) sgm0 sgm1
  refine
    (Re.assoc s2.1 s1.1 c3 (s2.2.2.2.trans s1.2.2.1.symm) e1 s2.2.1 s1.2.1 m3).symm.trans ?_
  have h3 : Hi (qcat (sgm (θ, u) (θ, h)) (sgm (θ, h) (θ', h))) :=
    (hi_sgm hu hh).cat (hi_sgm hh hh) (sgm1.trans sgm0.symm)
  have h4 :=
    hpd X hP hα' h3 (hi_sgm (x := (θ, u)) (y := (θ', u')) hu hu') hh hu'
      (qcat0.trans (sgm0.trans sgm0.symm)) (qcat1.trans sgm1) sgm1
  exact h4.congr (cat_eq fun t _ => far_qcat c t) (eqOn_refl _ _)

end rays

/-! ## 2. The accesses -/

/-- angle and potential of the start of an access -/
def stt (a : ℕ → ℕ → ℝ) (δ₀ : ℝ) (N κ : ℕ) : ℝ × ℝ := (a N κ, 2 ^ (κ - 1) * δ₀)

section acc
variable {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {Kf : ℕ → Set ℂ}
  {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} (C : ∀ N, 1 ≤ N → Chain c N n t t' ρ y)
  (L : Lvs c n t t' ρ y y' Kf) (A : Acc n t t' pr τ e x a)

include L in
lemma ex : Ex (Rb c) (fill c) := (L.lv 1 le_rfl).dyn.toEx

include L in
/-- the rays do not meet the critical orbit -/
lemma ray_orb (θ u : ℝ) (hu : 0 < u) : Rb c θ u ∈ (Orb c)ᶜ := by
  have X := (L.lv 1 le_rfl).dyn
  rintro ⟨κ, hκ, h⟩
  have h2 := L.gr_pt (κ - 1)
  rw [Nat.sub_add_cancel hκ, h, X.gr _ _ hu] at h2; linarith

include C in
lemma al_eq {N i j : ℕ} (h : i % n N = j % n N) : al c n y N i = al c n y N j :=
  cu_eq (C (N + 1) (by omega)) h

include C L A

lemma ld_al {N κ : ℕ} (hκ : κ ∈ Icc 1 (n (N + 1))) : Ld (Rb c) (a N κ) (al c n y N κ) := by
  have X := (L.lv 1 le_rfl).dyn
  obtain ⟨z, hz⟩ := A.eq N κ hκ
  rw [hz]
  have h1 := X.ld_add z (X.ld_iter ((C (N + 1) (by omega)).land N (by omega)).1 (κ - 1))
  have h2 : al c n y N κ = (f c)^[κ - 1] (y (N + 1)) := by
    have h3 := (cu_one (C (N + 2) (by omega))).1
    have h4 := cu_iter (c := c) (n (N + 1)) (y (N + 1)) 1 (κ - 1)
    rw [h3, Nat.add_sub_cancel' hκ.1] at h4; exact h4.symm
  rw [h2]; exact h1

omit C in
/-- the accesses are good rays -/
lemma gd_acc {N κ : ℕ} (hκ : κ ∈ Icc 1 (n (N + 1))) {m : ℕ} (hm : N + 1 ≤ m) :
    Gd (t m) (t' m) (a N κ) := by
  obtain ⟨z, hz⟩ := A.eq N κ hκ
  refine
    L.gd (by omega) hm fun i k hi h =>
      gd_up (L.four (m := N + 1) (by omega)).1 (κ - 1) i (2 ^ i * z + k) hi ?_
  rw [hz] at h; push_cast; convert h using 1; ring

/-- the base points are not on the critical orbit -/
lemma al_orb {N κ : ℕ} (hκ : κ ∈ Icc 1 (n (N + 1))) : al c n y N κ ∈ (Orb c)ᶜ := by
  rintro ⟨k, hk, h⟩
  have hmono : StrictMono n := strictMono_nat_of_lt_succ L.lt
  set m := max (N + 1) k with hm
  have h1 : k - 1 < n m := by
    have := hmono.le_apply (x := m); have := le_max_right (N + 1) k; have : 1 ≤ k := hk; omega
  have hm1 : 1 ≤ m := by omega
  have h2 := L.orb hm1 (k - 1)
  rw [Nat.sub_add_cancel hk, h] at h2
  exact (strip_good (L.lv m hm1) h1 (gd_acc L A hκ (le_max_left _ _))).2 _ (ld_al C L A hκ) h2

omit L in
lemma al_pr {N lam : ℕ} (h : lam ∈ Icc 1 (n (N + 2))) :
    al c n y N (pr N lam) = al c n y N lam :=
  al_eq C (A.mem N lam h).2

omit C L A in
lemma hh_pos (N lam : ℕ) : 0 < hh n N lam := by unfold hh H₁; positivity

variable {δ₀ : ℝ} (hδ : 0 < δ₀)
include hδ

/-- **one level** -/
theorem rr_dd {N lam : ℕ} (h : lam ∈ Icc 1 (n (N + 2))) :
    Lnd (Orb c)ᶜ (cat (rr c n y a δ₀ N (pr N lam)) (dd' c n y pr a N lam))
      (cat (fun s => far c (sgm (stt a δ₀ N (pr N lam)) (stt a δ₀ (N + 1) lam) s))
        (rr c n y a δ₀ (N + 1) lam)) :=
  turn (ex L) (ray_orb L) (ld_al C L A (A.mem N lam h).1) (al_orb C L A (A.mem N lam h).1)
    (ld_al C L A h) (by positivity) (hh_pos N lam) (by positivity)

lemma rr_fac {N κ : ℕ} (hκ : κ ∈ Icc 1 (n (N + 1))) :
    Pth (Orb c)ᶜ (far c (stt a δ₀ N κ)) (al c n y N κ) (rr c n y a δ₀ N κ) :=
  ⟨(dn_cont (ex L) (ld_al C L A hκ) _).continuousOn,
    dn_mem' (ray_orb L) (al_orb C L A hκ) (by positivity), dn0 (by positivity), dn1⟩

omit hδ in
lemma dd_fac {N lam : ℕ} (h : lam ∈ Icc 1 (n (N + 2))) :
    Pth (Orb c)ᶜ (al c n y N (pr N lam)) (al c n y (N + 1) lam) (dd' c n y pr a N lam) :=
  by
  have h0 := hh_pos (n := n) N lam
  have h1 := (A.mem N lam h).1
  have H : Hi (sgm (a N (pr N lam), hh n N lam) (a (N + 1) lam, hh n N lam)) := hi_sgm h0 h0
  refine
    ⟨catOn (rev_cont (dn_cont (ex L) (ld_al C L A h1) _).continuousOn)
        (catOn (H.fc (ex L)) (dn_cont (ex L) (ld_al C L A h) _).continuousOn ?_) ?_,
      cat_mem (rev_mem (dn_mem' (ray_orb L) (al_orb C L A h1) h0))
        (cat_mem (H.fm (ray_orb L)) (dn_mem' (ray_orb L) (al_orb C L A h) h0)),
      ?_, ?_⟩
  · simp only [sgm1, dn0 h0]; rfl
  · rw [rev1, cat0, dn0 h0]; simp only [sgm0]; rfl
  · rw [dd', cat0, rev0, dn1]
  · rw [dd', cat1, cat1, dn1]

omit hδ in
lemma DD_fac (N : ℕ) :
    ∀ l,
      ∀ κ ∈ Icc 1 (n (N + l + 1)),
        Pth (Orb c)ᶜ (al c n y N (prs pr N l κ)) (al c n y (N + l) κ)
          (DD c n y pr a N l κ) :=
  fun l => by
  induction l with
  | zero => exact fun κ hκ => ⟨continuousOn_const, fun _ _ => al_orb C L A hκ, rfl, rfl⟩
  | succ l ih =>
    intro κ hκ
    exact pth_cat (ih _ (A.mem (N + l) κ hκ).1) (dd_fac C L A (N := N + l) hκ)

/-- **`l` levels** -/
theorem rr_DD (hd : ∀ k, n k ∣ n (k + 1)) (N : ℕ) :
    ∀ l,
      ∀ κ ∈ Icc 1 (n (N + l + 1)),
        Lnd (Orb c)ᶜ (cat (rr c n y a δ₀ N (prs pr N l κ)) (DD c n y pr a N l κ))
          (cat (fun s => far c (sgm (stt a δ₀ N (prs pr N l κ)) (stt a δ₀ (N + l) κ) s))
            (rr c n y a δ₀ (N + l) κ)) :=
  fun l =>
  by
  have hs : ∀ N κ, 0 < (stt a δ₀ N κ).2 := fun N κ => by unfold stt; positivity
  have X := ex L
  have hP := ray_orb L
  induction l with
  | zero =>
    intro κ hκ
    have r := rr_fac C L A hδ hκ
    have h1 := cat_const r.1 (fun s hs => r.2.1 hs)
    rw [r.2.2.2] at h1
    have h2 := const_cat r.1 (ico r.2.1)
    refine h1.trans (h2.symm.congr (fun _ _ => rfl) fun s _ => ?_)
    have e : ∀ v, far c (sgm (stt a δ₀ N κ) (stt a δ₀ N κ) v) = rr c n y a δ₀ N κ 0 :=
      fun v => by rw [r.2.2.1]; simp [sgm]
    simp only [PBw.cat]
    split_ifs with h
    · exact (e _).symm
    · rfl
  | succ l ih =>
    intro κ hκ
    have hp := A.mem (N + l) κ hκ
    exact
      p_sq (rr_fac C L A hδ (A.prs_mem hd N l _ hp.1).1) (DD_fac C L A N l _ hp.1)
        (dd_fac C L A (N := N + l) hκ) (hi_pth X hP (hi_sgm (hs _ _) (hs _ _)) sgm0 sgm1)
        (rr_fac C L A hδ hp.1) (hi_pth X hP (hi_sgm (hs _ _) (hs _ _)) sgm0 sgm1)
        (rr_fac C L A hδ (N := N + l + 1) hκ) (ih _ hp.1) (rr_dd C L A hδ (N := N + l) hκ)
        (hss X hP (hs _ _) (hs _ _) (hs _ _))

end acc
end MLC.Rz
