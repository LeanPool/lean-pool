/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitRenD
public import LeanPool.MandelbrotLocalConnectivity.OrbitA
public import LeanPool.MandelbrotLocalConnectivity.StarRotC

/-! # The count of periodic points against periodic angles

Fourth part of the proof of `Lit.LitRen` (notes-review/LitRen-proof.md, 3.1, 3.3-3.6). Let `n ≥
2`, and let no fixed point of `F = f_c^n` have multiplier `1`. Then `F` has `2^n` fixed points,
and there are `2^n - 1` angles fixed by `2^n`. To each such angle a fixed point of `F` is
assigned, injectively: the landing point of
its ray, or, for the angles `2^i t` with `(t, t')` a critical value sector, the point `f^i(α)`,
`α` the second fixed point in the sector. The assignment keeps the exact period. The second fixed
point of `f` is not taken; so every point of exact period `n` is taken. A point of exact period
`n` at which no ray
fixed by `F` lands is therefore on the orbit of such an `α` (`exists_sector`). -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts MLC.FinOrb
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

/-! ## Angles -/

lemma fix_mul {θ : ℝ} {a : ℕ} (h : ∃ m : ℤ, 2 ^ a * θ = θ + m) (k : ℕ) :
    ∃ m : ℤ, 2 ^ (a * k) * θ = θ + m :=
  by
  obtain ⟨m, hm⟩ := h
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨m', hm'⟩ := ih
    refine ⟨m + 2 ^ a * m', ?_⟩
    rw [Nat.mul_succ, Nat.add_comm, pow_add, mul_assoc, hm']
    push_cast
    linear_combination hm

lemma PerAng.dvd {d n : ℕ} {θ : ℝ} (h : PerAng d θ) (h0 : 0 < d)
    (hn : ∃ m : ℤ, 2 ^ n * θ = θ + m) : d ∣ n :=
  by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨m', hm'⟩ := fix_mul h.1 (n / d)
  by_contra hd
  have h1 : 0 < n % d := Nat.pos_of_ne_zero fun h2 => hd (Nat.dvd_of_mod_eq_zero h2)
  refine h.2 (n % d) h1 (Nat.mod_lt _ h0) (m - 2 ^ (n % d) * m') ?_
  have h3 : (2 : ℝ) ^ n = 2 ^ (n % d) * 2 ^ (d * (n / d)) := by
    rw [← pow_add, Nat.mod_add_div]
  rw [h3, mul_assoc, hm'] at hm
  push_cast; linear_combination hm

lemma exists_perAng {n : ℕ} {θ : ℝ} (h0 : 0 < n) (h : ∃ m : ℤ, 2 ^ n * θ = θ + m) :
    ∃ d, 0 < d ∧ d ∣ n ∧ PerAng d θ := by
  classical
  have hex : ∃ d, 0 < d ∧ ∃ m : ℤ, 2 ^ d * θ = θ + m := ⟨n, h0, h⟩
  have h1 := Nat.find_spec hex
  have h2 : PerAng (Nat.find hex) θ :=
    ⟨h1.2, fun k hk hk' m hm => Nat.find_min hex hk' ⟨hk, m, hm⟩⟩
  exact ⟨_, h1.1, h2.dvd h1.1 h, h2⟩

/-- the way back on a periodic orbit of angles -/
lemma orb_symm {d : ℕ} {θ x : ℝ} (h0 : 0 < d) (h : ∃ m : ℤ, 2 ^ d * θ = θ + m)
    (hx : SameOrb θ x) : SameOrb x θ :=
  by
  obtain ⟨i, m, rfl⟩ := hx
  obtain ⟨m', hm'⟩ := fix_mul h i
  refine ⟨d * i - i, m' * (-1) - 2 ^ (d * i - i) * m, ?_⟩
  have h1 : (2 : ℝ) ^ (d * i) = 2 ^ (d * i - i) * 2 ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h0)]
  rw [h1] at hm'
  push_cast; linear_combination -hm'

lemma orb_trans {θ x y : ℝ} (h : SameOrb θ x) (h' : SameOrb x y) : SameOrb θ y := by
  obtain ⟨i, m, rfl⟩ := h; obtain ⟨j, m', rfl⟩ := h'
  exact ⟨j + i, 2 ^ j * m + m', by rw [pow_add]; push_cast; ring⟩

lemma orb_per {d : ℕ} {θ x : ℝ} (h0 : 0 < d) (h : PerAng d θ) (hx : SameOrb θ x) :
    PerAng d x :=
  by
  have key :
    ∀ {a b : ℝ} {k : ℕ},
      SameOrb a b → (∃ m : ℤ, 2 ^ k * a = a + m) → ∃ m : ℤ, 2 ^ k * b = b + m :=
    by
    rintro a b k ⟨i, m, rfl⟩ ⟨m', hm'⟩
    exact ⟨2 ^ i * m' + 2 ^ k * m - m, by push_cast; linear_combination (2 : ℝ) ^ i * hm'⟩
  exact
    ⟨key hx h.1, fun k h1 h2 m hm =>
      by
      obtain ⟨m', hm'⟩ := key (orb_symm h0 h.1 hx) ⟨m, hm⟩
      exact h.2 k h1 h2 m' hm'⟩

/-- two times on one orbit with the same angle agree modulo the period -/
lemma pow_eq_mod {d i j : ℕ} {t : ℝ} (h : PerAng d t) (hij : i % d = j % d) :
    ∃ m : ℤ, 2 ^ i * t = 2 ^ j * t + m :=
  by
  have key : ∀ i, ∃ m : ℤ, 2 ^ i * t = 2 ^ (i % d) * t + m := fun i =>
    by
    obtain ⟨m, hm⟩ := fix_mul h.1 (i / d)
    refine ⟨2 ^ (i % d) * m, ?_⟩
    have h3 : (2 : ℝ) ^ i = 2 ^ (i % d) * 2 ^ (d * (i / d)) := by
      rw [← pow_add, Nat.mod_add_div]
    rw [h3, mul_assoc, hm]; push_cast; ring
  obtain ⟨a, ha⟩ := key i; obtain ⟨b, hb⟩ := key j
  exact ⟨a - b, by rw [ha, hb, hij]; push_cast; ring⟩

/-! ## The fixed points of `f^n` -/

lemma fixed_ncard {c : ℂ} {n : ℕ} (hn : 0 < n)
    (hs : ∀ z, (f c)^[n] z = z → deriv (f c)^[n] z ≠ 1) :
    {z | (f c)^[n] z = z}.ncard = 2 ^ n := by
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
  have hnd : S.roots.Nodup :=
    by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [Polynomial.count_roots]
    by_contra! h1
    obtain ⟨h2, h3⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hS0).1 h1
    rw [Polynomial.IsRoot.def, hder, sub_eq_zero] at h3
    exact hs z ((hroot z).1 h2) h3
  have hset : {z | (f c)^[n] z = z} = (S.roots.toFinset : Set ℂ) := by
    ext z; simp only [mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hS0, hroot]
  rw [hset, ncard_coe_finset, Multiset.toFinset_card_of_nodup hnd,
    IsAlgClosed.card_roots_eq_natDegree, hSd]

lemma deriv_pow {c w : ℂ} {d : ℕ} (hw : (f c)^[d] w = w) (k : ℕ) :
    deriv (f c)^[d * k] w = deriv (f c)^[d] w ^ k := by
  rw [Function.iterate_mul];
  exact ((Pseudo.f_iter_diff c d w).hasDerivAt.iterate w hw k).deriv

/-- no fixed point of `f^n` has multiplier `1` -/
def Simple (c : ℂ) (n : ℕ) : Prop := ∀ z, (f c)^[n] z = z → deriv (f c)^[n] z ≠ 1

lemma Simple.dvd {c : ℂ} {n d : ℕ} (h : Simple c n) (hd : d ∣ n) : Simple c d :=
  by
  obtain ⟨k, rfl⟩ := hd
  intro z hz h1
  exact
    h z (by rw [Function.iterate_mul]; exact Function.iterate_fixed hz k)
      (by rw [deriv_pow hz, h1, one_pow])

/-! ## Landing points -/

/-- the hypotheses of this part -/
structure Hyps (Φ : ℂ → ℂ) (Y : ℂ → ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  riem : Ident.RiemannMapping
  rays : Pseudo.Rays R
  boe : RecordWire.Boe Y
  eq : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t
  land : Centers.RaysLand
  mil : Orbit.Mil00bL Φ R
  port : Mil00bP Φ R
  mcm : McM94P R

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c : ℂ} {n : ℕ}

lemma Hyps.jan (_H : Hyps Φ Y R) : Janiszewski := RayL.janiszewski

lemma Hyps.dyn (H : Hyps Φ Y R) (hc : c ∈ M) : Dyn (R c) (fill c) (f c) (Gr c) :=
  StarRot.dyn H.rays H.boe H.eq hc

/-- a periodic cycle whose multiplier is a root of unity `≠ 1` is one of `SatPar` -/
lemma satPar_of {w : ℂ} {p q : ℕ} (hp : 0 < p) (hper : Function.minimalPeriod (f c) w = p)
    (hq : 0 < q) (hr : deriv (f c)^[p] w ^ q = 1) (h1 : deriv (f c)^[p] w ≠ 1) :
    ∃ q' a, SatPar c p q' w a ∧ deriv (f c)^[p] w ^ q' = 1 :=
  by
  set l := deriv (f c)^[p] w
  have hfin : 0 < orderOf l := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨q, hq, hr⟩)
  have hne : orderOf l ≠ 1 := fun h => h1 (orderOf_eq_one_iff.1 h)
  obtain ⟨a, ha, hco, he⟩ :=
    (Complex.isPrimitiveRoot_iff l (orderOf l) hfin.ne').1 (IsPrimitiveRoot.orderOf l)
  refine ⟨orderOf l, a, ⟨⟨hp, hper, ?_⟩, hco, ha, by omega⟩, pow_orderOf_eq_one l⟩
  exact he.symm.trans (by rw [Chart.e]; congr 1; push_cast; ring)

/--
**A ray fixed by `f^n` lands at a repelling fixed point of `f^n`**, if no multiplier is `1`.
-/
theorem Hyps.rep (H : Hyps Φ Y R) (hc : c ∈ M) (hn : 0 < n) (hs : Simple c n) {θ : ℝ}
    (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) :
    ∃ w, Lands R c θ w ∧ (f c)^[n] w = w ∧ 1 < ‖deriv (f c)^[n] w‖ :=
  by
  obtain ⟨m, hm⟩ := hθ
  obtain ⟨w, h1, h2, -⟩ := H.rays.land_per c hc θ n hn ⟨m, hm⟩
  obtain ⟨x, a1, a2, a3⟩ :=
    (H.land Y (ext_of_boe H.boe) c (Gr_fill (zero_fill hc)) θ).1 n hn ⟨m, by linarith⟩
  have e : x = w := tendsto_nhds_unique a1 (lands_iff H.eq hc h1)
  subst e
  refine ⟨x, h1, h2, a3.resolve_right ?_⟩
  rintro ⟨q, hq, hd⟩
  have hper : Function.IsPeriodicPt (f c) n x := h2
  set p := Function.minimalPeriod (f c) x with hp
  have hp0 : 0 < p := hper.minimalPeriod_pos hn
  have hpx : (f c)^[p] x = x := Function.iterate_minimalPeriod
  obtain ⟨k, hk⟩ : p ∣ n := hper.minimalPeriod_dvd
  have e1 : deriv (f c)^[n] x = deriv (f c)^[p] x ^ k :=
    by
    conv_lhs => rw [hk]
    exact deriv_pow hpx k
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
  have hne : deriv (f c)^[p] x ≠ 1 := fun h => hs x h2 (by rw [e1, h, one_pow])
  obtain ⟨q', a, hS, hq'⟩ :=
    satPar_of hp0 hp.symm (Nat.mul_pos hk0 hq) (by rw [pow_mul, ← e1, hd]) hne
  have hP : PerAng (p * q') θ := H.mil.period hS 0 θ h1
  have hq2 := hS.two_le
  obtain ⟨j, hj⟩ := hP.dvd (Nat.mul_pos hp0 (by omega)) ⟨m, hm⟩
  have hkj : k = q' * j := Nat.eq_of_mul_eq_mul_left hp0 (by rw [← hk, hj, mul_assoc])
  exact hs x h2 (by rw [e1, hkj, pow_mul, hq', one_pow])

/-- `y` is in the closure of `Sec'` -/
lemma base_mem {y y' : ℂ} {t t' : ℝ} (X : Dyn (R c) (fill c) (f c) (Gr c))
    (C : Crit (R c) (fill c) (f c) n c y t t')
    (h :
      ∀ θ ∈ Ioo t (t + (t' - t) / 2 ^ n), ∀ u, 0 < u → R c θ u ∈ Sec' (R c) n y y' t t') :
    y ∈ closure (Sec' (R c) n y y' t t') :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := Dyn.num C
  have h1 : ∀ u : ℝ, 0 < u → R c t u ∈ closure (Sec' (R c) n y y' t t') := fun u hu =>
    by
    have h2 : ContinuousAt (fun θ : ℝ => R c θ u) t :=
      by
      have h3 : ContinuousOn (fun θ : ℝ => R c θ u) univ :=
        X.cont.comp (f := fun θ : ℝ => (θ, u)) (by fun_prop) fun θ _ => ⟨mem_univ _, hu⟩
      exact h3.continuousAt univ_mem
    refine
      mem_closure_of_tendsto (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show t < t + (t' - t) / 2 ^ n by linarith)] with θ
      hθ using h θ hθ u hu
  refine isClosed_closure.mem_of_tendsto C.land ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using h1 u hu

/-- all data of a critical value sector -/
structure Data (R : ℂ → ℝ → ℝ → ℂ) (c : ℂ) (n : ℕ) (y : ℂ) (t t' : ℝ) (y' α : ℂ)
    (U' U : Set ℂ) (e : ℂ) : Prop where
  crit : Crit (R c) (fill c) (f c) n c y t t'
  pull : Pull (R c) (fill c) (f c) n y y' α t t'
  ql : QE (f c)^[n] U' U e
  val : (f c)^[n] e = c
  sub : closure (Sec (R c) y t t') ∩ fill c ⊆ U
  Kf :
    Kf (f c)^[n] U' =
      {z | z ∈ fill c ∧ ∀ k : ℕ, ((f c)^[n])^[k] z ∈ closure (Sec' (R c) n y y' t t')}
  rep : 1 < ‖deriv (f c)^[n] y‖
  ymem : y ∈ U'
  αmem : α ∈ U'
  two : ∀ z ∈ U', (f c)^[n] z = z → z = y ∨ z = α

theorem Hyps.data (H : Hyps Φ Y R) (hc : c ∈ M) (hs : Simple c n) {y : ℂ} {t t' : ℝ}
    (C : Crit (R c) (fill c) (f c) n c y t t') :
    ∃ y' α U' U e, Data R c n y t t' y' α U' U e :=
  by
  have X := H.dyn hc
  obtain ⟨w, w1, w2, w3⟩ := H.rep hc C.hn hs C.per
  obtain rfl : w = y := tendsto_nhds_unique w1 C.land
  obtain ⟨y', hy', hne, hF, l1, l2, hm, U', U, e, hQ, he, hsub, hK⟩ :=
    H.port.pull c hc n w t t' C w3
  obtain ⟨a, ha, b, hb, fa, fb, hall, hab, -⟩ := hQ.fix (Pseudo.f_iter_diff c n)
  have hab' : a ≠ b := fun h =>
    hs a fa
      (hab h)
        -- a temporary point, to use the lemmas on `Sec'`
  have key :
    ∀ α, α ∈ U' → (f c)^[n] α = α → α ≠ w → Pull (R c) (fill c) (f c) n w y' α t t' :=
    fun α h1 h2 h3 =>
    by
    have h4 : α ∈ HC.Kf (f c)^[n] U' := QE.fix_mem h1 h2
    rw [hK] at h4
    exact ⟨hy', hne, hF, l1, l2, hm, h4.1, h2, h3, h4.2 0⟩
  have hw : w ∈ U' :=
    by
    obtain ⟨α, a1, a2, a3⟩ : ∃ α ∈ U', (f c)^[n] α = α ∧ α ≠ w :=
      by
      by_cases h : a = w
      · exact ⟨b, hb, fb, fun h' => hab' (h.trans h'.symm)⟩
      · exact ⟨a, ha, fa, h⟩
    have h1 := base_mem X C fun θ hθ u hu => X.mem_sec' C (key α a1 a2 a3) hθ hu
    have h2 : w ∈ HC.Kf (f c)^[n] U' := by rw [hK]; exact ⟨C.mem,
      fun k => by rw [Function.iterate_fixed w2]; exact h1⟩
    exact h2 0
  rcases hall w hw w2 with h | h
  · exact
      ⟨y', b, U', U, e, C, key b hb fb (fun h' => hab' (h.symm.trans h'.symm)), hQ, he,
        hsub, hK, w3, hw, hb, fun z hz hz' => by rw [h]; exact hall z hz hz'⟩
  · exact
      ⟨y', a, U', U, e, C, key a ha fa (fun h' => hab' (h'.trans h)), hQ, he, hsub, hK, w3,
        hw, ha, fun z hz hz' => by rw [h]; exact (hall z hz hz').symm⟩

/-! ## The assignment -/

/-- there is a critical value sector with left angle `t` -/
def IsCrit (R : ℂ → ℝ → ℝ → ℂ) (c : ℂ) (d : ℕ) (t : ℝ) : Prop :=
  ∃ (y : ℂ) (t' : ℝ), Crit (R c) (fill c) (f c) d c y t t'

/-- `α` is the second fixed point of such a sector -/
def Sec2 (R : ℂ → ℝ → ℝ → ℂ) (c : ℂ) (d : ℕ) (t : ℝ) (α : ℂ) : Prop :=
  ∃ (y : ℂ) (t' : ℝ) (y' : ℂ) (U' U : Set ℂ) (e : ℂ), Data R c d y t t' y' α U' U e

open Classical in
/-- a choice of the second fixed point -/
def pt (R : ℂ → ℝ → ℝ → ℂ) (c : ℂ) (d : ℕ) (t : ℝ) : ℂ :=
  if h : ∃ α, Sec2 R c d t α then h.choose else 0

lemma Hyps.pt_spec (H : Hyps Φ Y R) (hc : c ∈ M) {d : ℕ} (hs : Simple c d) {t : ℝ}
    (h : IsCrit R c d t) : Sec2 R c d t (pt R c d t) :=
  by
  obtain ⟨y, t', C⟩ := h
  obtain ⟨y', α, U', U, e, D⟩ := H.data hc hs C
  have hex : ∃ α, Sec2 R c d t α := ⟨α, y, t', y', U', U, e, D⟩
  rw [pt, dite_eq_left hex]; exact hex.choose_spec

/-- `w` is assigned to the angle `θ` of exact period `d` -/
def Asg (R : ℂ → ℝ → ℝ → ℂ) (c : ℂ) (d : ℕ) (θ : ℝ) (w : ℂ) : Prop :=
  (∃ (t : ℝ) (i : ℕ) (m : ℤ),
      IsCrit R c d t ∧ θ = 2 ^ i * t + m ∧ w = (f c)^[i] (pt R c d t)) ∨
    ((∀ t, IsCrit R c d t → ¬SameOrb t θ) ∧ Lands R c θ w)

lemma _root_.MLC.StarRot.Crit.perAng {d : ℕ} {y : ℂ} {t t' : ℝ}
    (C : Crit (R c) (fill c) (f c) d c y t t') : PerAng d t :=
  ⟨C.per, C.exact⟩

lemma per_α {d : ℕ} {t : ℝ} {α : ℂ} (H : Hyps Φ Y R) (hc : c ∈ M) (h : Sec2 R c d t α) :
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
lemma two_rays (H : Hyps Φ Y R) (hc : c ∈ M) {d p : ℕ} (hd : 0 < d) (hp : 0 < p) {w : ℂ}
    {θ θ' : ℝ} (hw : Function.minimalPeriod (f c) w = p) (hθ : PerAng d θ) (h : Lands R c θ w)
    (h' : Lands R c θ' w)
    (hne : ∀ m : ℤ, θ' ≠ θ + m) : (∃ t, IsCrit R c d t ∧ SameOrb t θ) ∨ (∃ m : ℤ, 2 ^ p * θ =
        θ + m) ∧ ∃ t, IsCrit R c d t ∧ SameOrb t θ' := by
  have X := H.dyn hc
  have hwp : (f c)^[p] w = w := by rw [← hw]; exact Function.iterate_minimalPeriod
  obtain ⟨j, t, t', C⟩ := H.port.sector c hc w d p θ θ' hd hp hwp hθ h h' hne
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
  rcases H.port.cases c hc w p θ hp hw ⟨d, hd, hθ⟩ h with ⟨h1, h2⟩ | h1
  · rcases h2 _ _ _ h h' hx with h3 | h3 | h3
    · obtain ⟨m, hm⟩ := h3; exact absurd (by rw [hm]; push_cast; ring) (hne (-m))
    · exact Or.inr ⟨h1 θ h, t, ht, shift h3 hto⟩
    · exact Or.inl ⟨t, ht, shift h3 hto⟩
  · exact Or.inl ⟨t, ht, orb_trans hto (orb_symm hd hθ.1 (h1 _ hx))⟩

/-- the assigned point has the exact period of the angle -/
theorem Hyps.asg_per (H : Hyps Φ Y R) (hc : c ∈ M) {d : ℕ} (hd : 0 < d) (hs : Simple c d)
    {θ : ℝ} {w : ℂ} (hθ : PerAng d θ) (h : Asg R c d θ w) :
    Function.minimalPeriod (f c) w = d :=
  by
  rcases h with ⟨t, i, m, ht, -, rfl⟩ | ⟨h1, h2⟩
  · have h3 := per_α H hc (H.pt_spec hc hs ht)
    rw [Function.minimalPeriod_apply_iterate, h3]
    exact Function.minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [h3]; exact hd)
  · obtain ⟨w', a1, a2, -⟩ := H.rep hc hd hs hθ.1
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
    rcases two_rays H hc hd hp0 hp.symm hθ h2 h4 (hθ.2 p hp0 hlt) with ⟨t, ht, h5⟩ |
      ⟨⟨m, hm⟩, -⟩
    · exact h1 t ht h5
    · exact hθ.2 p hp0 hlt m hm

/-- every periodic angle has an assigned point -/
lemma Hyps.asg_ex (H : Hyps Φ Y R) (hc : c ∈ M) {d : ℕ} (hd : 0 < d) (hs : Simple c d)
    {θ : ℝ} (hθ : PerAng d θ) : ∃ w, Asg R c d θ w :=
  by
  by_cases h : ∃ t, IsCrit R c d t ∧ SameOrb t θ
  · obtain ⟨t, ht, i, m, hm⟩ := h
    exact ⟨_, Or.inl ⟨t, i, m, ht, hm, rfl⟩⟩
  · push Not at h
    obtain ⟨w, h1, -⟩ := H.rep hc hd hs hθ.1
    exact ⟨w, Or.inr ⟨h, h1⟩⟩

lemma back {d i : ℕ} {α : ℂ} (hd : 0 < d) (h : (f c)^[d] α = α) :
    (f c)^[d * i - i] ((f c)^[i] α) = α := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hd),
    Function.iterate_mul, Function.iterate_fixed h]

/-- no ray fixed by `f^d` lands on the orbit of the second fixed point -/
lemma Hyps.no_land (H : Hyps Φ Y R) (hc : c ∈ M) {d : ℕ} (hd : 0 < d) {t : ℝ} {α : ℂ}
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
theorem Hyps.asg_inj (H : Hyps Φ Y R) (hc : c ∈ M) {d : ℕ} (hd : 0 < d) (hs : Simple c d)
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
    have pα := per_α H hc S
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
    rcases two_rays H hc hd hd hper hθ h2 h2' hne with ⟨t, ht, h5⟩ | ⟨-, t, ht, h5⟩
    · exact h1 t ht h5
    · exact h1' t ht h5

/-- **The pigeonhole.** A point of exact period `n ≥ 2` at which no ray fixed by `f^n` lands is on
the orbit of the second fixed point of a critical value sector of ray period `n`. -/
theorem Hyps.exists_sector (H : Hyps Φ Y R) (hc : c ∈ M) (hn : 2 ≤ n) (hs : Simple c n) {a : ℂ}
    (ha : Function.minimalPeriod (f c) a = n) (hno : ∀ θ : ℝ, (∃ m : ℤ, 2 ^ n * θ = θ + m)
    → ¬ Lands R c θ a) :
    ∃ (t : ℝ) (α : ℂ) (i : ℕ), Sec2 R c n t α ∧ a = (f c)^[i] α := by
  classical
  by_contra hcon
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
    obtain ⟨w, hw⟩ := H.asg_ex hc h1 (hs.dvd h2) h3
    exact ⟨d, w, h1, h2, h3, hw⟩
  choose d w hd hdn hper hasg using hex
  have hwp : ∀ k, Function.minimalPeriod (f c) (w k) = d k := fun k => H.asg_per hc (hd k)
      (hs.dvd (hdn k)) (hper k) (hasg k)
  have hinj : ∀ k < 2 ^ n - 1, ∀ l < 2 ^ n - 1, w k = w l → k = l := fun k hk l hl he => by
    have h1 : d k = d l := by rw [← hwp k, ← hwp l, he]
    refine hθinj k hk l hl (H.asg_inj hc (hd k) (hs.dvd (hdn k)) (hper k) (h1 ▸ hper l) (hasg k) ?_)
    rw [h1, he]; exact hasg l
  have hfix : ∀ k, (f c)^[n] (w k) = w k := fun k => (Function.isPeriodicPt_iff_minimalPeriod_dvd
      (f := f c) (n := n) (x := w k)).2 (by rw [hwp]; exact hdn k)
  -- `a` is not taken
  have ha' : ∀ k, w k ≠ a := fun k he => by
    have h1 : d k = n := by rw [← hwp k, he, ha]
    have h2 := hasg k
    rw [h1, he] at h2
    rcases h2 with ⟨t, i, m, ht, -, h3⟩ | ⟨-, h3⟩
    · exact hcon ⟨t, _, i, H.pt_spec hc hs ht, h3⟩
    · exact hno _ (hθ k) h3
  -- the fixed points of `f`
  have h1n := hs.dvd (one_dvd n)
  have hc1 := fixed_ncard one_pos h1n
  rw [pow_one, ncard_eq_two] at hc1
  obtain ⟨u, v, huv, hS⟩ := hc1
  have hu : (f c)^[1] u = u := (by rw [hS]; exact Or.inl rfl : u ∈ {z | (f c)^[1] z = z})
  have hv : (f c)^[1] v = v := (by rw [hS]; exact Or.inr rfl : v ∈ {z | (f c)^[1] z = z})
  have h0n : 0 < 2 ^ n - 1 := by have := Nat.one_lt_two_pow hn0.ne'; omega
  have hone : ∀ k < 2 ^ n - 1, (f c)^[1] (w k) = w k → k = 0 := fun k hk he => by
    have h1 : d k = 1 := by rw [← hwp k]; exact Function.minimalPeriod_eq_one_iff_isFixedPt.2 he
    obtain ⟨m, hm⟩ := (hper k).1
    rw [h1, pow_one] at hm
    have h0 : θ 0 = 0 := by simp [θ]
    exact (hθinj 0 h0n k hk ⟨m, by rw [h0]; linarith⟩).symm
  obtain ⟨b, hb, hb'⟩ : ∃ b, (f c)^[1] b = b ∧ ∀ k < 2 ^ n - 1, w k ≠ b := by
    by_cases h : ∃ k < 2 ^ n - 1, w k = u
    · obtain ⟨k, hk, hku⟩ := h
      refine ⟨v, hv, fun l hl hlv => huv ?_⟩
      rw [← hku, ← hlv, hone k hk (by rw [hku]; exact hu), hone l hl (by rw [hlv]; exact hv)]
    · push Not at h; exact ⟨u, hu, h⟩
  have hbn : (f c)^[n] b = b := by have := Function.iterate_fixed hb n; rwa [←
      Function.iterate_mul, one_mul] at this
  have hab : a ≠ b := fun h => by
    have h1 : Function.minimalPeriod (f c) b = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.2 hb
    rw [h, h1] at ha; omega
  have han : (f c)^[n] a = a := by have :=
      Function.iterate_minimalPeriod (f := f c) (x := a); rwa [ha] at this
  -- count
  have hcard := fixed_ncard hn0 hs
  have hfin : {z | (f c)^[n] z = z}.Finite := finite_of_ncard_ne_zero (by rw [hcard]; positivity)
  let A : Finset ℂ := (Finset.range (2 ^ n - 1)).image w
  have hA : A.card = 2 ^ n - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k hk l hl he
    exact hinj k (by simpa using hk) l (by simpa using hl) he
  have hb'' : b ∉ A := fun h => by
    obtain ⟨k, hk, he⟩ := Finset.mem_image.1 h
    exact hb' k (Finset.mem_range.1 hk) he
  have ha'' : a ∉ insert b A := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hab h
    · obtain ⟨k, hk, he⟩ := Finset.mem_image.1 h; exact ha' k he
  have hsub : ((insert a (insert b A) : Finset ℂ) : Set ℂ) ⊆ {z | (f c)^[n] z = z} := by
    intro z hz
    rw [Finset.coe_insert, Finset.coe_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact han
    · exact hbn
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz); exact hfix k
  have h9 := ncard_le_ncard hsub hfin
  rw [ncard_coe_finset, Finset.card_insert_of_notMem ha'', Finset.card_insert_of_notMem hb'', hA,
      hcard] at h9
  have := Nat.one_lt_two_pow hn0.ne'
  omega

end MLC.LitRen
