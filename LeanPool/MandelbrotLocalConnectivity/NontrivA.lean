/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SectA

/-! # `LitRen.Mil00bR.nontrivial` proved: [Mil00b, Theorem 1.4]

At least two rays land at a parabolic point `y` of period `n ≥ 2` and multiplier `1` (for `c =
1/4` the period is `1`, and one ray lands).

Proof, by a count (not Milnor's, which uses the Hubbard tree and the parameter plane). Suppose
that at most one ray lands at `y`. Then every critical value sector whose ray period divides `n`
has a repelling base point: a point with a multiplier of absolute value `≤ 1` is on the orbit of
`y` (`RootMap.OneCycle`), and two rays land at the base point.
So the assignment of `LitRenE` (an angle goes to the landing point of its ray, or, for the angles
`2^i t`, `(t, t')` a critical value sector, to `f^i(α)`, `α` the second fixed point in the sector)
is an injection of the `2^n - 1` angles fixed by `2^n` into the fixed points of `f^n`. But the `n`
points of the orbit of `y` are double fixed points,
so there are at most `2^n - n` fixed points (`fixed_card_le`).

`HypN` is the part of `Hyps` that is needed. It does not contain `nontrivial`, `wake`, `root` or
`Mil00bL`; the lemmas of `LitRenE` are repeated for it. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts MLC.FinOrb
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

/--
**At most `2^n - n` fixed points of `f^n`**, if there is a cycle of period `n` with multiplier `1`.
-/
theorem fixed_card_le {c y : ℂ} {n : ℕ} (hn : 0 < n)
    (hper : Function.minimalPeriod (f c) y = n) (hd : deriv (f c)^[n] y = 1) :
    ∃ S : Finset ℂ, (∀ z, (f c)^[n] z = z → z ∈ S) ∧ S.card + n ≤ 2 ^ n := by
  classical
  set q : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C c with hq
  have hqd : q.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  set Q : Polynomial ℂ := q.comp^[n] Polynomial.X with hQ
  have hQe : ∀ z, Q.eval z = (f c)^[n] z := fun z =>
    by
    rw [hQ, Polynomial.iterate_comp_eval, Polynomial.eval_X]
    have : (fun x => Polynomial.eval x q) = f c := funext fun x => by simp [hq, f]
    rw [this]
  have hQd : Q.natDegree = 2 ^ n := by
    rw [hQ, Polynomial.natDegree_iterate_comp, hqd, Polynomial.natDegree_X, mul_one]
  have h2n : 1 < 2 ^ n := Nat.one_lt_two_pow hn.ne'
  set S : Polynomial ℂ := Q - Polynomial.X with hS
  have hSd : S.natDegree = 2 ^ n := by
    rw [hS,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by rw [hQd, Polynomial.natDegree_X]; exact h2n),
      hQd]
  have hS0 : S ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hSd; omega
  have hder : ∀ z, S.derivative.eval z = deriv (f c)^[n] z - 1 := fun z =>
    by
    have h1 : deriv (f c)^[n] z = Q.derivative.eval z := by
      rw [← Polynomial.deriv]
      congr 1; exact funext fun w => (hQe w).symm
    rw [h1, hS, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.eval_sub,
      Polynomial.eval_one]
  have hroot : ∀ z, S.IsRoot z ↔ (f c)^[n] z = z := fun z => by
    rw [Polynomial.IsRoot.def, hS, Polynomial.eval_sub, hQe, Polynomial.eval_X, sub_eq_zero]
  have hmem : ∀ z, z ∈ S.roots.toFinset ↔ (f c)^[n] z = z := fun z => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hS0, hroot]
  refine
    ⟨S.roots.toFinset, fun z hz => (hmem z).2 hz, ?_⟩
      -- the orbit of `y`
  have hfix : (f c)^[n] y = y := by rw [← hper]; exact Function.iterate_minimalPeriod
  let O : Finset ℂ := (Finset.range n).image fun i => (f c)^[i] y
  have hO : O.card = n :=
    by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    exact
      (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := f c) (x := y)
            (by rw [hper]; simpa using hi) (by rw [hper]; simpa using hj)).1
        he
  have hOd : ∀ z ∈ O, (f c)^[n] z = z ∧ deriv (f c)^[n] z = 1 := fun z hz =>
    by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    have D := SatRoot.isCycle_shift (⟨hn, hper, hd⟩ : IsCycle c n y 1) i
    exact ⟨D.fix, D.mult⟩
  have hOS : O ⊆ S.roots.toFinset := fun z hz => (hmem z).2 (hOd z hz).1
  have hcount : ∀ z ∈ S.roots.toFinset, (1 + if z ∈ O then 1 else 0) ≤ S.roots.count z :=
    fun z hz => by
    split_ifs with h
    · rw [Polynomial.count_roots]
      exact
        (Polynomial.one_lt_rootMultiplicity_iff_isRoot hS0).2
          ⟨(hroot z).2 (hOd z h).1, by
            rw [Polynomial.IsRoot.def, hder, (hOd z h).2, sub_self]⟩
    · exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 hz)
  have h1 := Finset.sum_le_sum hcount
  rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree, hSd,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hOS, Finset.sum_const, smul_eq_mul, mul_one, hO] at h1
  exact h1

/-- the part of `Hyps` for this file -/
structure HypN (Y : ℂ → ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  jan : Fib.Janiszewski
  rays : Pseudo.Rays R
  boe : RecordWire.Boe Y
  eq : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t
  land : Centers.RaysLand
  /-- the field `pull` of `Mil00bR` -/
  pull :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' →
          1 < ‖deriv (f c)^[n] y‖ →
            ∃ y' ∈ fill c,
              y' ≠ y ∧
                (f c)^[n] y' = y ∧
                  Lands R c (t + (t' - t) / 2 ^ n) y' ∧
                    Lands R c (t' - (t' - t) / 2 ^ n) y' ∧
                      MapsTo (f c)^[n] (Sec' (R c) n y y' t t') (Sec (R c) y t t') ∧
                        ∃ (U' U : Set ℂ) (e : ℂ),
                          QE (f c)^[n] U' U e ∧
                            (f c)^[n] e = c ∧
                              closure (Sec (R c) y t t') ∩ fill c ⊆ U ∧
                                Kf (f c)^[n] U' =
                                  {z |
                                    z ∈ fill c ∧
                                      ∀ k : ℕ,
                                        ((f c)^[n])^[k] z ∈
                                          closure (Sec' (R c) n y y' t t')}

/-- the base points of the critical value sectors of ray period `n` are repelling -/
def RepB (R : ℂ → ℝ → ℝ → ℂ) (c : ℂ) (n : ℕ) : Prop :=
  ∀ y t t', Crit (R c) (fill c) (f c) n c y t t' → 1 < ‖deriv (f c)^[n] y‖

variable {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c : ℂ} {n : ℕ}

lemma HypN.dyn (H : HypN Y R) (hc : c ∈ M) : Dyn (R c) (fill c) (f c) (Gr c) :=
  StarRot.dyn H.rays H.boe H.eq hc

lemma HypN.lnd (H : HypN Y R) (hc : c ∈ M) (hn : 0 < n) {θ : ℝ}
    (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) : ∃ w, Lands R c θ w ∧ (f c)^[n] w = w := by
  obtain ⟨w, h1, h2, -⟩ := H.rays.land_per c hc θ n hn hθ; exact ⟨w, h1, h2⟩

/--
the data of a critical value sector with repelling base point: `Hyps.data`, for one sector
-/
theorem HypN.data (H : HypN Y R) (hc : c ∈ M) (hs : RepB R c n) {y : ℂ} {t t' : ℝ}
    (C : Crit (R c) (fill c) (f c) n c y t t') :
    ∃ y' α U' U e, Data R c n y t t' y' α U' U e :=
  by
  have X := H.dyn hc
  have w2 := C.fix
  have w3 := hs _ _ _ C
  have w4 : deriv (f c)^[n] y ≠ 1 := fun h => by
    rw [h, norm_one] at w3
    exact lt_irrefl _ w3
  obtain ⟨y', hy', hne, hF, l1, l2, hm, U', U, e, hQ, he, hsub, hK⟩ :=
    H.pull c hc n y t t' C w3
  obtain ⟨a, ha, b, hb, fa, fb, hall, hab, -⟩ :=
    hQ.fix
      (Pseudo.f_iter_diff c n)
        -- a temporary point, to use the lemmas on `Sec'`
  have key :
    ∀ α, α ∈ U' → (f c)^[n] α = α → α ≠ y → Pull (R c) (fill c) (f c) n y y' α t t' :=
    fun α h1 h2 h3 =>
    by
    have h4 : α ∈ HC.Kf (f c)^[n] U' := QE.fix_mem h1 h2
    rw [hK] at h4
    exact ⟨hy', hne, hF, l1, l2, hm, h4.1, h2, h3, h4.2 0⟩
  have hw : y ∈ U' :=
    by
    obtain ⟨α, a1, a2, a3⟩ : ∃ α ∈ U', (f c)^[n] α = α ∧ α ≠ y :=
      by
      by_cases h : a = y
      · exact ⟨b, hb, fb, fun h' => w4 (by rw [← h]; exact hab (h.trans h'.symm))⟩
      · exact ⟨a, ha, fa, h⟩
    have h1 := base_mem X C fun θ hθ u hu => X.mem_sec' C (key α a1 a2 a3) hθ hu
    have h2 : y ∈ HC.Kf (f c)^[n] U' := by rw [hK]; exact ⟨C.mem,
      fun k => by rw [Function.iterate_fixed w2]; exact h1⟩
    exact h2 0
  have hab' : a ≠ b := fun h =>
    by
    rcases hall y hw w2 with h' | h'
    · exact w4 (by rw [h']; exact hab h)
    · exact w4 (by rw [h', ← h]; exact hab h)
  rcases hall y hw w2 with h | h
  · exact
      ⟨y', b, U', U, e, C, key b hb fb (fun h' => hab' (h.symm.trans h'.symm)), hQ, he,
        hsub, hK, w3, hw, hb, fun z hz hz' => by rw [h]; exact hall z hz hz'⟩
  · exact
      ⟨y', a, U', U, e, C, key a ha fa (fun h' => hab' (h'.trans h)), hQ, he, hsub, hK, w3,
        hw, ha, fun z hz hz' => by rw [h]; exact (hall z hz hz').symm⟩

lemma HypN.pt_spec (H : HypN Y R) (hc : c ∈ M) {d : ℕ} (hs : RepB R c d) {t : ℝ}
    (h : IsCrit R c d t) : Sec2 R c d t (pt R c d t) :=
  by
  obtain ⟨y, t', C⟩ := h
  obtain ⟨y', α, U', U, e, D⟩ := H.data hc hs C
  have hex : ∃ α, Sec2 R c d t α := ⟨α, y, t', y', U', U, e, D⟩
  rw [pt, dite_eq_left hex]; exact hex.choose_spec

lemma HypN.per_α {d : ℕ} {t : ℝ} {α : ℂ} (H : HypN Y R) (hc : c ∈ M) (h : Sec2 R c d t α) :
    Function.minimalPeriod (f c) α = d :=
  by
  obtain ⟨y, t', y', U', U, e, D⟩ := h
  have X := H.dyn hc
  have h1 : Function.IsPeriodicPt (f c) d α := D.pull.αfix
  by_contra hne
  have h2 : Function.minimalPeriod (f c) α < d :=
    lt_of_le_of_ne (h1.minimalPeriod_le D.crit.hn) hne
  refine X.off H.jan D.crit D.pull (h1.minimalPeriod_pos D.crit.hn) h2 ?_
  rw [Function.iterate_minimalPeriod]
  exact X.sec'_sub D.crit D.pull (X.α_mem D.crit D.pull)

/-- if two rays land at the landing point of `θ`, then `θ` is on the orbit of a characteristic
angle, or all rays there are fixed by `f^p`, there are at most two, and one of them is on the
orbit of a characteristic angle -/
lemma HypN.two_rays (H : HypN Y R) (hc : c ∈ M) {d p : ℕ} (hd : 0 < d) (hp : 0 < p) {w : ℂ}
    {θ θ' : ℝ} (hw : Function.minimalPeriod (f c) w = p) (hθ : PerAng d θ) (h : Lands R c θ w)
    (h' : Lands R c θ' w)
    (hne : ∀ m : ℤ, θ' ≠ θ + m) : (∃ t, IsCrit R c d t ∧ SameOrb t θ) ∨ (∃ m : ℤ, 2 ^ p * θ =
        θ + m) ∧ ∃ t, IsCrit R c d t ∧ SameOrb t θ' := by
  have X := H.dyn hc
  have hwp : (f c)^[p] w = w := by rw [← hw]; exact Function.iterate_minimalPeriod
  obtain ⟨j, t, t', C⟩ := sector_of H.jan H.rays H.boe H.eq H.land c hc w d p θ θ' hd hp hwp hθ h
      h' hne
  -- the ray `2^k t` lands at `w`
  have hx : Lands R c (2 ^ (p * j - j) * t) w := by
    have h1 := X.ld_iter C.land (p * j - j)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp),
        Function.iterate_mul, Function.iterate_fixed hwp] at h1
    exact h1
  have ht : IsCrit R c d t := ⟨_, _, C⟩
  have hto : SameOrb t (2 ^ (p * j - j) * t) := ⟨p * j - j, 0, by simp⟩
  have shift : ∀ {a b : ℝ}, (∃ m : ℤ, a = b + m) → SameOrb t b → SameOrb t a := by
    rintro a b ⟨m, rfl⟩ ⟨i, m', rfl⟩; exact ⟨i, m' + m, by push_cast; ring⟩
  have shift' : ∀ {a b : ℝ}, (∃ m : ℤ, a = b + m) → SameOrb t a → SameOrb t b := by
    rintro a b ⟨m, rfl⟩ h1; exact shift ⟨-m, by push_cast; ring⟩ h1
  rcases cases_of H.jan H.rays H.boe H.eq H.land c hc w p θ hp hw ⟨d, hd, hθ⟩ h with ⟨h1, h2⟩ | h1
  · rcases h2 _ _ _ h h' hx with h3 | h3 | h3
    · obtain ⟨m, hm⟩ := h3; exact absurd (by rw [hm]; push_cast; ring) (hne (-m))
    · exact Or.inr ⟨h1 θ h, t, ht, shift h3 hto⟩
    · exact Or.inl ⟨t, ht, shift h3 hto⟩
  · exact Or.inl ⟨t, ht, orb_trans hto (orb_symm hd hθ.1 (h1 _ hx))⟩

/-- the assigned point has the exact period of the angle -/
theorem HypN.asg_per (H : HypN Y R) (hc : c ∈ M) {d : ℕ} (hd : 0 < d) (hs : RepB R c d)
    {θ : ℝ} {w : ℂ} (hθ : PerAng d θ) (h : Asg R c d θ w) :
    Function.minimalPeriod (f c) w = d :=
  by
  rcases h with ⟨t, i, m, ht, -, rfl⟩ | ⟨h1, h2⟩
  · have h3 := H.per_α hc (H.pt_spec hc hs ht)
    rw [Function.minimalPeriod_apply_iterate, h3]
    exact Function.minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [h3]; exact hd)
  · obtain ⟨w', a1, a2⟩ := H.lnd hc hd hθ.1
    obtain rfl : w' = w := tendsto_nhds_unique a1 h2
    have X := H.dyn hc
    have h3 : Function.IsPeriodicPt (f c) d w' := a2
    set p := Function.minimalPeriod (f c) w' with hp
    have hp0 : 0 < p := h3.minimalPeriod_pos hd
    have hpd : p ≤ d := h3.minimalPeriod_le hd
    by_contra hne
    have hlt : p < d := lt_of_le_of_ne hpd hne
    have h4 : Lands R c (2 ^ p * θ) w' := by have := X.ld_iter h2 p; rwa [hp,
        Function.iterate_minimalPeriod] at this
    rcases H.two_rays hc hd hp0 hp.symm hθ h2 h4 (hθ.2 p hp0 hlt) with ⟨t, ht, h5⟩ |
      ⟨⟨m, hm⟩, -⟩
    · exact h1 t ht h5
    · exact hθ.2 p hp0 hlt m hm

/-- every periodic angle has an assigned point -/
lemma HypN.asg_ex (H : HypN Y R) (hc : c ∈ M) {d : ℕ} (hd : 0 < d) {θ : ℝ}
    (hθ : PerAng d θ) : ∃ w, Asg R c d θ w :=
  by
  by_cases h : ∃ t, IsCrit R c d t ∧ SameOrb t θ
  · obtain ⟨t, ht, i, m, hm⟩ := h
    exact ⟨_, Or.inl ⟨t, i, m, ht, hm, rfl⟩⟩
  · push Not at h
    obtain ⟨w, h1, -⟩ := H.lnd hc hd hθ.1
    exact ⟨w, Or.inr ⟨h, h1⟩⟩

/-- no ray fixed by `f^d` lands on the orbit of the second fixed point -/
lemma HypN.no_land (H : HypN Y R) (hc : c ∈ M) {d : ℕ} (hd : 0 < d) {t : ℝ} {α : ℂ}
    (h : Sec2 R c d t α) {i : ℕ} {θ : ℝ} (hθ : ∃ m : ℤ, 2 ^ d * θ = θ + m) :
    ¬Lands R c θ ((f c)^[i] α) := by
  intro h1
  obtain ⟨y, t', y', U', U, e, D⟩ := h
  have X := H.dyn hc
  have h2 := X.ld_iter h1 (d * i - i)
  rw [back hd D.pull.αfix] at h2
  obtain ⟨m, hm⟩ := hθ
  exact
    X.noray H.jan D.crit D.pull (θ := 2 ^ (d * i - i) * θ) (m := 2 ^ (d * i - i) * m)
      (by push_cast; linear_combination (2 : ℝ) ^ (d * i - i) * hm) h2

/-- **The assignment is injective.** -/
theorem HypN.asg_inj (H : HypN Y R) (hc : c ∈ M) {d : ℕ} (hd : 0 < d) (hs : RepB R c d)
    {θ θ' : ℝ} {w : ℂ} (hθ : PerAng d θ) (hθ' : PerAng d θ') (h : Asg R c d θ w)
    (h' : Asg R c d θ' w) : ∃ m : ℤ, θ' = θ + m :=
  by
  have X := H.dyn hc
  have hper := H.asg_per hc hd hs hθ h
  rcases h with ⟨t, i, m, ht, h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h' with ⟨s, j, m', hs', h1', h2'⟩ | ⟨h1', h2'⟩
  · -- both angles are on orbits of characteristic angles
    have S := H.pt_spec hc hs ht
    have S' := H.pt_spec hc hs hs'
    have pα := H.per_α hc S
    have hts : t = s := by
      obtain ⟨y, t', y', U', U, e, D⟩ := S
      obtain ⟨y₂, s', y₂', U₂', U₂, e₂, D₂⟩ := S'
      have e1 : (f c)^[i] (pt R c d t) = (f c)^[j] (pt R c d s) := h2.symm.trans h2'
      refine
        X.uniq H.jan D.crit D.pull D₂.crit D₂.pull ⟨d * j - j + i, ?_⟩ ⟨d * i - i + j, ?_⟩
      · rw [Function.iterate_add_apply, e1]; exact back hd D₂.pull.αfix
      · rw [Function.iterate_add_apply, ← e1]; exact back hd D.pull.αfix
    subst hts
    have hmod : i % d = j % d :=
      by
      have h3 : (f c)^[i] (pt R c d t) = (f c)^[j] (pt R c d t) := h2.symm.trans h2'
      have h4 :=
        (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := f c) (x := pt R c d t)
            (m := i % d) (n := j % d) (by rw [pα]; exact Nat.mod_lt _ hd)
            (by rw [pα]; exact Nat.mod_lt _ hd)).1
      refine h4 ?_
      have h5 : Function.IsPeriodicPt (f c) d (pt R c d t) := by
        have := Function.isPeriodicPt_minimalPeriod (f c) (pt R c d t); rwa [pα] at this
      rw [h5.iterate_mod_apply, h5.iterate_mod_apply, h3]
    obtain ⟨y, t', C⟩ := ht
    obtain ⟨k, hk⟩ := pow_eq_mod C.perAng hmod
    exact ⟨m' - m - k, by rw [h1, h1', hk]; push_cast; ring⟩
  · exact absurd (h2 ▸ h2') (H.no_land hc hd (H.pt_spec hc hs ht) hθ'.1)
  · exact absurd (h2' ▸ h2) (H.no_land hc hd (H.pt_spec hc hs hs') hθ.1)
  · by_contra! hne
    rcases H.two_rays hc hd hd hper hθ h2 h2' hne with ⟨t, ht, h5⟩ | ⟨-, t, ht, h5⟩
    · exact h1 t ht h5
    · exact h1' t ht h5

/-- **[Mil00b, Theorem 1.4]** for the multiplier `1` -/
theorem HypN.nontrivial (H : HypN Y R) (hO : RootMap.OneCycle) (hc : c ∈ M) {y : ℂ} (hn : 2 ≤ n)
    (hyp : Function.minimalPeriod (f c) y = n) (hyd : deriv (f c)^[n] y = 1) :
    ∃ θ θ' : ℝ, Lands R c θ y ∧ Lands R c θ' y ∧ ∀ m : ℤ, θ' ≠ θ + m := by
  classical
  by_contra! hcon
  have X := H.dyn hc
  have D : IsCycle c n y 1 := ⟨by omega, hyp, hyd⟩
  -- the critical value sectors have repelling base points
  have hs : ∀ d, 0 < d → d ∣ n → RepB R c d := fun d hd hdn x t t' C => by
    by_contra! hle
    obtain ⟨i, hi⟩ := hO c y 1 n 1 D one_pos (IsPrimitiveRoot.one) x d hd C.fix hle
    have C1 := C.land; have C2 := C.land'
    rw [hi] at C1 C2
    have h1 := X.ld_iter C1 (n * i - i); have h2 := X.ld_iter C2 (n * i - i)
    rw [back D.pos D.fix] at h1 h2
    obtain ⟨m, hm⟩ := hcon _ _ h1 h2
    -- the two rays at `x` are different
    obtain ⟨a, ha⟩ := fix_mul C.per (n * i); obtain ⟨b, hb⟩ := fix_mul C.per' (n * i)
    have hc0 := (orbit_data H.jan H.rays H.boe H.eq H.land hc hd C.per C.land).2.2.1
    have h3 := X.order_iter H.jan C.mem (m := n * i - i) (fun j _ => hc0 j) C.land C.land C.land'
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
  -- count
  obtain ⟨S, h1, h2⟩ := fixed_card_le hn0 hyp hyd
  have h3 := Finset.card_le_card_of_injOn (s := Finset.range (2 ^ n - 1)) (t := S)
      w (fun k _ => h1 _ (hfix k)) fun k hk l hl he => hinj k (by simpa using hk)
      l (by simpa using hl) he
  rw [Finset.card_range] at h3
  have := Nat.one_lt_two_pow hn0.ne'
  omega

end MLC.LitRen
