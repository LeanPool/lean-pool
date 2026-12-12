/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.JetSound
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Leaf
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Cast.Field

/-!
# C-B1: soundness of the leaf test and of the split-tree checker

Real-semantics soundness of `QStab/Cert/Pair/Leaf.lean` (design `tasks/L3_CB1_DESIGN.md`, soundness
chain 1-5), on
top of W1's `ArithRel` parametricity (`Generic.lean`), ball enclosures (`BallSound.lean`) and jet
enclosures
(`JetSound.lean`).

* `Param ev`: relational parametricity of a case evaluator (every relation preserved by the `Arith`
operations is
  preserved by both components of `ev`); `param_evB1` … `param_evC3` from `pair*_rel` /
  `stage3_pair*_rel`.
* `DBox.box`: the real box of a dyadic box (centre `(lo + h)/2⁶⁴`, half-width `h/2⁶⁴` per axis);
`jet0_enc` …
  `jet2_enc`: the input jets satisfy `JEnc` for the coordinate functions (including the
  derivative-flag invariant);
  `ctr0_mem` … `ctr2_mem`: the centre balls enclose the centre exactly.
* `step_bound`, `mv_pos`: the three-step one-dimensional mean-value argument: if `JEnc X g j` and
`J.ok j = true`
  (MANDATORY, AI-assisted audit QS-R1-E1: a failed inverse / square root leaves derivative balls
  flagged `true` with meaningless
  contents), the centre ball `gc` (`ok`) encloses `g` at the centre and `2^128 + R_c + J.dsum j <
  M_c`, then
  `g > 0` on `X`.
* `exprOK_sound`, `checkLeaf_sound`: the leaf test (`J.ok` of both jets, then value test or
mean-value test for each
  expression) gives `Good ev b`: both expressions of `ev` at `realArith` are positive on the real
  box of `b`.
* `good_of_halves`, `checkTree_sound`: coverage — an exact bisection (even half-width, axis
`0`/`1`/`2`) covers its
  box, so `checkTree ev t b = true` gives `Good ev b`.
* `mem_root12`, `mem_root3`: the real root boxes contain the target parameter ranges.
  `QStab.Cert.Pair.BoxBridge` applies these bounds to the Stage B cell predicates.
-/

@[expose] public section

namespace QStab.Cert.Pair

open QStab.Sec9

/-! ## Parametric evaluators -/

/-- Relational parametricity of a case evaluator. -/
def Param (ev : Eval) : Prop :=
  ∀ {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}, ArithRel A B R →
    ∀ {x y z : α} {x' y' z' : β}, R x x' → R y y' → R z z' →
      R (ev α A x y z).1 (ev β B x' y' z').1 ∧ R (ev α A x y z).2 (ev β B x' y' z').2

theorem param_evB1 (q : CellQ) : Param (evB1 q) := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact pair1_rel h (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _) hx hy hz

theorem param_evB2 (q : CellQ) : Param (evB2 q) := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact pair2_rel h (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _) hx hy hz

theorem param_evB3 (q : CellQ) : Param (evB3 q) := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact pair3_rel h (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _) hx hy hz

theorem param_evC1 (s : SplitQ) (q : CellQ) : Param (evC1 s q) := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact stage3_pair1_rel h (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _)
    (h.ofRat _ _) hx hy hz

theorem param_evC2 (s : SplitQ) (q : CellQ) : Param (evC2 s q) := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact stage3_pair2_rel h (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _)
    (h.ofRat _ _) hx hy hz

theorem param_evC3 (s : SplitQ) (q : CellQ) : Param (evC3 s q) := by
  intro _ _ _ _ _ h _ _ _ _ _ _ hx hy hz
  exact stage3_pair3_rel h (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _) (h.ofRat _ _)
    (h.ofRat _ _) hx hy hz

/-! ## Real boxes, input jets and centre balls -/

/-- The real box of a dyadic box: centre `(lo k + h k) / 2⁶⁴`, half-width `h k / 2⁶⁴`. -/
noncomputable def DBox.box (b : DBox) : Box where
  c := ![((b.lo0 : ℝ) + b.h0) / 2 ^ 64, ((b.lo1 : ℝ) + b.h1) / 2 ^ 64, ((b.lo2 : ℝ) + b.h2) / 2 ^
    64]
  h := ![(b.h0 : ℝ) / 2 ^ 64, (b.h1 : ℝ) / 2 ^ 64, (b.h2 : ℝ) / 2 ^ 64]

theorem off_cast : ((340282366920938463463374607431768211456 : ℕ) : ℝ) = 2 ^ 128 := by norm_num

theorem Bmem_valB {lo h : ℕ} {x : ℝ} (hx : |x - ((lo : ℝ) + h) / 2 ^ 64| ≤ (h : ℝ) / 2 ^ 64) :
    Bmem (valB lo h) x := by
  intro _
  simp only [B.mid, B.rad, valB, Nat.add_eq, Nat.cast_add, off_cast]
  convert hx using 3
  ring

theorem Bmem_ctrB (lo h : ℕ) : Bmem (ctrB lo h) (((lo : ℝ) + h) / 2 ^ 64) := by
  intro _
  simp only [B.mid, B.rad, ctrB, Nat.add_eq, Nat.cast_add, off_cast, Nat.cast_zero]
  ring_nf
  simp

theorem Bmem_exB (h : ℕ) (x : ℝ) (hx : x = (h : ℝ) / 2 ^ 64) : Bmem (exB h) x := by
  intro _
  subst hx
  simp only [B.mid, B.rad, exB, Nat.add_eq, Nat.cast_add, off_cast, Nat.cast_zero]
  ring_nf
  simp

theorem Bmem_zero (x : ℝ) (hx : x = 0) : Bmem B.zero x := by
  intro _
  subst hx
  have hM : B.zero.M = 340282366920938463463374607431768211456 := rfl
  have hR : B.zero.R = 0 := rfl
  simp only [B.mid, B.rad, hM, hR, off_cast, Nat.cast_zero]
  simp


theorem DBox.box_h_nonneg (b : DBox) (k : Fin 3) : 0 ≤ b.box.h k := by
  fin_cases k
  · change 0 ≤ (b.h0 : ℝ) / 2 ^ 64
    positivity
  · change 0 ≤ (b.h1 : ℝ) / 2 ^ 64
    positivity
  · change 0 ≤ (b.h2 : ℝ) / 2 ^ 64
    positivity

theorem hasDerivAt_update_self (p : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun t => Function.update p k t k) 1 (p k) := by
  simp only [Function.update_self]
  exact hasDerivAt_id' (p k)

theorem hasDerivAt_update_ne (p : Fin 3 → ℝ) {k i : Fin 3} (h : i ≠ k) :
    HasDerivAt (fun t => Function.update p k t i) 0 (p k) := by
  simp only [Function.update_of_ne h]
  exact hasDerivAt_const (p k) (p i)

theorem jet0_enc (b : DBox) : JEnc b.box (fun p => p 0) b.jet0 := by
  refine ⟨⟨rfl, rfl, rfl⟩, fun _ p hp => ?_⟩
  refine ⟨Bmem_valB (by simpa [DBox.box] using hp 0), fun k => ?_⟩
  fin_cases k
  · exact ⟨1, hasDerivAt_update_self p 0, Bmem_exB _ _ (by simp [DBox.box])⟩
  · exact ⟨0, hasDerivAt_update_ne p (by decide), Bmem_zero _ (by simp)⟩
  · exact ⟨0, hasDerivAt_update_ne p (by decide), Bmem_zero _ (by simp)⟩

theorem jet1_enc (b : DBox) : JEnc b.box (fun p => p 1) b.jet1 := by
  refine ⟨⟨rfl, rfl, rfl⟩, fun _ p hp => ?_⟩
  refine ⟨Bmem_valB (by simpa [DBox.box] using hp 1), fun k => ?_⟩
  fin_cases k
  · exact ⟨0, hasDerivAt_update_ne p (by decide), Bmem_zero _ (by simp)⟩
  · exact ⟨1, hasDerivAt_update_self p 1, Bmem_exB _ _ (by simp [DBox.box])⟩
  · exact ⟨0, hasDerivAt_update_ne p (by decide), Bmem_zero _ (by simp)⟩

theorem jet2_enc (b : DBox) : JEnc b.box (fun p => p 2) b.jet2 := by
  refine ⟨⟨rfl, rfl, rfl⟩, fun _ p hp => ?_⟩
  refine ⟨Bmem_valB (by simpa [DBox.box] using hp 2), fun k => ?_⟩
  fin_cases k
  · exact ⟨0, hasDerivAt_update_ne p (by decide), Bmem_zero _ (by simp)⟩
  · exact ⟨0, hasDerivAt_update_ne p (by decide), Bmem_zero _ (by simp)⟩
  · exact ⟨1, hasDerivAt_update_self p 2, Bmem_exB _ _ (by simp [DBox.box])⟩

theorem ctr0_mem (b : DBox) : Bmem b.ctr0 (b.box.c 0) := by
  simpa [DBox.box, DBox.ctr0] using Bmem_ctrB b.lo0 b.h0

theorem ctr1_mem (b : DBox) : Bmem b.ctr1 (b.box.c 1) := by
  simpa [DBox.box, DBox.ctr1] using Bmem_ctrB b.lo1 b.h1

theorem ctr2_mem (b : DBox) : Bmem b.ctr2 (b.box.c 2) := by
  simpa [DBox.box, DBox.ctr2] using Bmem_ctrB b.lo2 b.h2

/-! ## The three-step mean-value lemma -/

theorem Box.mem_update {X : Box} {q : Fin 3 → ℝ} (hq : X.mem q) {k : Fin 3} {t : ℝ}
    (ht : |t - X.c k| ≤ X.h k) : X.mem (Function.update q k t) := by
  intro i
  by_cases hik : i = k
  · subst hik
    simpa using ht
  · simpa [Function.update_of_ne hik] using hq i

/-- One step of the mean-value argument: moving coordinate `k` of a point `q` of the box from the
centre value
`X.c k` to `t` changes `g` by at most `sup |X.h k · ∂ₖ g| ≤ B.sup (j.d k) / 2⁶⁴`. -/
theorem step_bound {X : Box} {g : (Fin 3 → ℝ) → ℝ} {j : J} (hj : JEnc X g j) (hjok : j.ok = true)
    {k : Fin 3} (hdok : (j.d k).ok = true) {q : Fin 3 → ℝ} (hq : X.mem q) (hqk : q k = X.c k)
    {t : ℝ} (ht : |t - X.c k| ≤ X.h k) :
    |g (Function.update q k t) - g q| ≤ (B.sup (j.d k) : ℝ) / 2 ^ 64 := by
  set S : ℝ := (B.sup (j.d k) : ℝ) / 2 ^ 64 with hSdef
  have hS : 0 ≤ S := by positivity
  set f : ℝ → ℝ := fun u => g (Function.update q k u) with hfdef
  have hder : ∀ s, |s - X.c k| ≤ X.h k → ∃ g', HasDerivAt f g' s ∧ |X.h k * g'| ≤ S := by
    intro s hs
    obtain ⟨_, hd⟩ := hj.2 hjok _ (Box.mem_update hq hs)
    obtain ⟨g', hg', hm⟩ := hd k
    refine ⟨g', ?_, B.sup_sound hdok hm⟩
    simpa [Function.update_idem, Function.update_self] using hg'
  have hfq : f (X.c k) = g q := by
    simp only [hfdef, ← hqk, Function.update_eq_self]
  have hh0 : 0 ≤ X.h k := le_trans (abs_nonneg _) ht
  rcases hh0.lt_or_eq with hhpos | hh
  · -- `X.h k > 0`: the derivative of `f` is bounded by `S / X.h k` on `[c - h, c + h]`
    have hsub : ∀ x ∈ Set.Icc (X.c k - X.h k) (X.c k + X.h k), |x - X.c k| ≤ X.h k := by
      intro x hx
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hdiff : ∀ x ∈ Set.Icc (X.c k - X.h k) (X.c k + X.h k), DifferentiableAt ℝ f x := by
      intro x hx
      obtain ⟨g', hg', -⟩ := hder x (hsub x hx)
      exact hg'.differentiableAt
    have hbound : ∀ x ∈ Set.Icc (X.c k - X.h k) (X.c k + X.h k), ‖deriv f x‖ ≤ S / X.h k := by
      intro x hx
      obtain ⟨g', hg', hb⟩ := hder x (hsub x hx)
      rw [hg'.deriv, Real.norm_eq_abs, le_div_iff₀ hhpos, mul_comm]
      rwa [abs_mul, abs_of_pos hhpos] at hb
    have hcs : X.c k ∈ Set.Icc (X.c k - X.h k) (X.c k + X.h k) := ⟨by linarith, by linarith⟩
    have hts : t ∈ Set.Icc (X.c k - X.h k) (X.c k + X.h k) := by
      rw [abs_le] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have key := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc _ _) hcs hts
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hfq] at key
    calc |g (Function.update q k t) - g q| = |f t - g q| := rfl
      _ ≤ S / X.h k * |t - X.c k| := key
      _ ≤ S / X.h k * X.h k := by gcongr
      _ = S := by field_simp
  · -- `X.h k = 0`: then `t = X.c k` and nothing moves
    have htc : t = X.c k := by
      rw [← hh] at ht
      have := abs_nonneg (t - X.c k)
      have h0 : |t - X.c k| = 0 := le_antisymm ht this
      linarith [abs_eq_zero.mp h0]
    rw [htc, ← hqk, Function.update_eq_self, sub_self, abs_zero]
    exact hS

/-- The three-step mean-value lemma (design §4): `g > 0` on `X` if the centre ball `gc` of `g(X.c)`
satisfies
`2^128 + R_c + J.dsum j < M_c`. -/
theorem mv_pos {X : Box} {g : (Fin 3 → ℝ) → ℝ} {j : J} {gc : B}
    (hj : JEnc X g j) (hjok : j.ok = true)
    (hd0 : j.d0.ok = true) (hd1 : j.d1.ok = true) (hd2 : j.d2.ok = true)
    (hc : Bmem gc (g X.c)) (hcok : gc.ok = true)
    (ht : 2 ^ 128 + gc.R + J.dsum j < gc.M) {p : Fin 3 → ℝ} (hp : X.mem p) : 0 < g p := by
  have hh : ∀ k, 0 ≤ X.h k := fun k => le_trans (abs_nonneg _) (hp k)
  have hc0 : X.mem X.c := fun k => by simpa using hh k
  set q1 := Function.update X.c 0 (p 0) with hq1def
  set q2 := Function.update q1 1 (p 1) with hq2def
  have hq1 : X.mem q1 := Box.mem_update hc0 (hp 0)
  have hq2 : X.mem q2 := Box.mem_update hq1 (hp 1)
  have hq3 : Function.update q2 2 (p 2) = p := by
    funext i
    fin_cases i <;> simp [hq1def, hq2def]
  have e1 := step_bound hj hjok (k := 0) (by simpa [J.d] using hd0) hc0 rfl (hp 0)
  have e2 := step_bound hj hjok (k := 1) (by simpa [J.d] using hd1) hq1 (by simp [hq1def]) (hp 1)
  have e3 := step_bound hj hjok (k := 2) (by simpa [J.d] using hd2) hq2 (by simp [hq1def, hq2def])
    (hp 2)
  rw [hq3] at e3
  rw [← hq1def] at e1
  rw [← hq2def] at e2
  have hcb := hc hcok
  simp only [B.mid, B.rad] at hcb
  have hnum : (2 : ℝ) ^ 128 + gc.R + (J.dsum j : ℕ) < gc.M := by exact_mod_cast ht
  simp only [J.dsum, Nat.add_eq, J.d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Nat.cast_add] at hnum e1 e2 e3
  rw [abs_le] at hcb e1 e2 e3
  have h64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have hmid : ((gc.M : ℝ) - 2 ^ 128) / 2 ^ 64 - (gc.R : ℝ) / 2 ^ 64 >
      ((B.sup j.d0 : ℝ) + B.sup j.d1 + B.sup j.d2) / 2 ^ 64 := by
    rw [gt_iff_lt, ← sub_div, div_lt_div_iff_of_pos_right h64]
    linarith
  have : (((B.sup j.d0 : ℝ) + B.sup j.d1 + B.sup j.d2) / 2 ^ 64) =
      (B.sup j.d0 : ℝ) / 2 ^ 64 + (B.sup j.d1 : ℝ) / 2 ^ 64 + (B.sup j.d2 : ℝ) / 2 ^ 64 := by ring
  linarith [hcb.1, e1.1, e2.1, e3.1]

/-! ## Soundness of the leaf test -/

/-- One expression: the value test or the mean-value test gives positivity on the box. -/
theorem exprOK_sound {X : Box} {g : (Fin 3 → ℝ) → ℝ} {j : J} {c : B} (hj : JEnc X g j)
    (hjok : j.ok = true) (hc : Bmem c (g X.c)) (h : exprOK j c = true) :
    ∀ p, X.mem p → 0 < g p := by
  intro p hp
  have hd : j.d0.ok = true ∧ j.d1.ok = true ∧ j.d2.ok = true := hj.1
  simp only [exprOK, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at h
  rcases h with hpos | ⟨hcok, hlt⟩
  · exact B.pos_sound hpos (hj.2 hjok p hp).1
  · exact mv_pos hj hjok hd.1 hd.2.1 hd.2.2 hc hcok (by norm_num at hlt ⊢; omega) hp

/-- Positivity of both expressions of `ev` (at `ℝ`) on the real box of `b`. -/
def Good (ev : Eval) (b : DBox) : Prop :=
  ∀ p, b.box.mem p → 0 < (ev ℝ realArith (p 0) (p 1) (p 2)).1 ∧ 0 < (ev ℝ realArith (p 0) (p 1) (p
    2)).2

/-- Soundness of the leaf test. -/
theorem checkLeaf_sound {ev : Eval} (hev : Param ev) {b : DBox} (h : checkLeaf ev b = true) :
    Good ev b := by
  intro p hp
  obtain ⟨hJ1, hJ2⟩ := hev (jetArith_rel b.box b.box_h_nonneg) (jet0_enc b) (jet1_enc b) (jet2_enc
    b)
  have hF : ∀ q : Fin 3 → ℝ,
      (ev _ funArith (fun p => p 0) (fun p => p 1) (fun p => p 2)).1 q = (ev ℝ realArith (q 0) (q
        1) (q 2)).1 ∧
      (ev _ funArith (fun p => p 0) (fun p => p 1) (fun p => p 2)).2 q = (ev ℝ realArith (q 0) (q
        1) (q 2)).2 :=
    fun q => hev (funArith_eval q) rfl rfl rfl
  obtain ⟨hB1, hB2⟩ := hev ballArith_rel (ctr0_mem b) (ctr1_mem b) (ctr2_mem b)
  rw [← (hF b.box.c).1] at hB1
  rw [← (hF b.box.c).2] at hB2
  rw [← (hF p).1, ← (hF p).2]
  simp only [checkLeaf, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hok1, hok2⟩, ⟨hv1, hv2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨B.pos_sound hv1 (hJ1.2 hok1 p hp).1, B.pos_sound hv2 (hJ2.2 hok2 p hp).1⟩
  · exact ⟨exprOK_sound hJ1 hok1 hB1 h1 p hp, exprOK_sound hJ2 hok2 hB2 h2 p hp⟩

/-! ## Soundness of the tree checker (coverage) -/

/-- One-dimensional bisection: a point of `[lo, lo + 2h]` (`h` even) lies in `[lo, lo + h]` or in
`[lo + h, lo + 2h]`, written with centres and half-widths. -/
theorem split1 {lo h : ℕ} (he : h % 2 = 0) {x : ℝ}
    (hx : |x - ((lo : ℝ) + h) / 2 ^ 64| ≤ (h : ℝ) / 2 ^ 64) :
    |x - ((lo : ℝ) + ((h / 2 : ℕ) : ℝ)) / 2 ^ 64| ≤ ((h / 2 : ℕ) : ℝ) / 2 ^ 64 ∨
      |x - ((lo : ℝ) + h + ((h / 2 : ℕ) : ℝ)) / 2 ^ 64| ≤ ((h / 2 : ℕ) : ℝ) / 2 ^ 64 := by
  have h2 : ((h / 2 : ℕ) : ℝ) = (h : ℝ) / 2 := by
    rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero he) (by norm_num)]
    norm_num
  rw [h2]
  rw [abs_le] at hx
  by_cases hle : x ≤ ((lo : ℝ) + h) / 2 ^ 64
  · left
    rw [abs_le]
    constructor
    · have : ((lo : ℝ) + h / 2) / 2 ^ 64 - h / 2 / 2 ^ 64 = (lo : ℝ) / 2 ^ 64 := by ring
      have : ((lo : ℝ) + h) / 2 ^ 64 - h / 2 ^ 64 = (lo : ℝ) / 2 ^ 64 := by ring
      linarith [hx.1]
    · have : ((lo : ℝ) + h / 2) / 2 ^ 64 + h / 2 / 2 ^ 64 = ((lo : ℝ) + h) / 2 ^ 64 := by ring
      linarith
  · right
    push Not at hle
    rw [abs_le]
    constructor
    · have : ((lo : ℝ) + h + h / 2) / 2 ^ 64 - h / 2 / 2 ^ 64 = ((lo : ℝ) + h) / 2 ^ 64 := by ring
      linarith
    · have : ((lo : ℝ) + h + h / 2) / 2 ^ 64 + h / 2 / 2 ^ 64 = ((lo : ℝ) + h) / 2 ^ 64 + h / 2 ^
      64 := by
        ring
      linarith [hx.2]

/-- Gluing two halves. -/
theorem good_of_halves {ev : Eval} {b : DBox} {a : ℕ} (hs : b.splitOK a = true)
    (h0 : Good ev (b.lower a)) (h1 : Good ev (b.upper a)) : Good ev b := by
  intro p hp
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  simp only [DBox.box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hp0 hp1 hp2
  match a, hs with
  | 0, hs =>
    have he : b.h0 % 2 = 0 := by simpa [DBox.splitOK] using hs
    rcases split1 he hp0 with hl | hu
    · apply h0 p
      intro k
      fin_cases k <;> simpa [DBox.box, DBox.lower]
    · apply h1 p
      intro k
      fin_cases k <;> simpa [DBox.box, DBox.upper]
  | 1, hs =>
    have he : b.h1 % 2 = 0 := by simpa [DBox.splitOK] using hs
    rcases split1 he hp1 with hl | hu
    · apply h0 p
      intro k
      fin_cases k <;> simpa [DBox.box, DBox.lower]
    · apply h1 p
      intro k
      fin_cases k <;> simpa [DBox.box, DBox.upper]
  | 2, hs =>
    have he : b.h2 % 2 = 0 := by simpa [DBox.splitOK] using hs
    rcases split1 he hp2 with hl | hu
    · apply h0 p
      intro k
      fin_cases k <;> simpa [DBox.box, DBox.lower]
    · apply h1 p
      intro k
      fin_cases k <;> simpa [DBox.box, DBox.upper]
  | n + 3, hs => simp [DBox.splitOK] at hs

/-- Soundness of the tree checker. -/
theorem checkTree_sound {ev : Eval} (hev : Param ev) :
    ∀ (t : PTree) (b : DBox), checkTree ev t b = true → Good ev b
  | .lf, b, h => checkLeaf_sound hev h
  | .sp a t₀ t₁, b, h => by
    simp only [checkTree, Bool.and_eq_true] at h
    exact good_of_halves h.1.1 (checkTree_sound hev t₀ _ h.1.2) (checkTree_sound hev t₁ _ h.2)

/-! ## Root boxes -/

/-- The real box of `root12 lo2 h2` contains `[0, 1] × [0, 13/16] × [lo2, lo2 + 2 h2] / 2⁶⁴`. -/
theorem mem_root12 {lo2 h2 : ℕ} {u v d : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 13 / 16) (hd0 : (lo2 : ℝ) / 2 ^ 64 ≤ d) (hd1 : d ≤ ((lo2 : ℝ) + 2 * h2) / 2 ^ 64) :
    (root12 lo2 h2).box.mem ![u, v, d] := by
  intro k
  fin_cases k <;> simp only [root12, DBox.box] <;> norm_num <;> rw [abs_le] <;>
    constructor <;> linarith

/-- The real box of `root3 lo2 h2` contains `[0, 19/32]² × [lo2, lo2 + 2 h2] / 2⁶⁴`. -/
theorem mem_root3 {lo2 h2 : ℕ} {l u d : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 19 / 32) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 19 / 32) (hd0 : (lo2 : ℝ) / 2 ^ 64 ≤ d) (hd1 : d ≤ ((lo2 : ℝ) + 2 * h2) / 2 ^ 64) :
    (root3 lo2 h2).box.mem ![l, u, d] := by
  intro k
  fin_cases k <;> simp only [root3, DBox.box] <;> norm_num <;> rw [abs_le] <;>
    constructor <;> linarith

end QStab.Cert.Pair
