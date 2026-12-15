/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.Acceleration
import LeanPool.FigureEight.Soundness.Calculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar

/-!
# Step

(section `StepS` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8

namespace Fig8C

/-! ### complex-coordinate MVT / Taylor -/

lemma p2_mvt {z z' : ℝ → ℂ} {s : ℝ} (hs : 0 < s) (hd : ∀ r ∈ Icc 0 s, HasDerivAt z (z' r) r)
    {X G H0 : _} (h0 : P2.mem (z 0) X) (hG : ∀ r ∈ Ioo 0 s, P2.mem (z' r) G)
    (hsH : IV.mem s H0) : P2.mem (z s) (X.add (G.smul H0)) := by
  obtain ⟨c1, hc1, e1⟩ := mvt1 hs (fun r hr => hasDerivAt_re (hd r hr))
  obtain ⟨c2, hc2, e2⟩ := mvt1 hs (fun r hr => hasDerivAt_im (hd r hr))
  constructor
  · change IV.mem (z s).re (X.x.add (H0.mul G.x))
    rw [e1]; exact IV.add_mem h0.1 (IV.mul_mem hsH (hG c1 hc1).1)
  · change IV.mem (z s).im (X.y.add (H0.mul G.y))
    rw [e2]; exact IV.add_mem h0.2 (IV.mul_mem hsH (hG c2 hc2).2)

lemma p2_taylor3 {z z1 z2 z3 : ℝ → ℂ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt z (z1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt z1 (z2 s) s)
    (d2 : ∀ s ∈ Icc 0 h, HasDerivAt z2 (z3 s) s)
    {X V A J H H2 H3 : _} (hJ : ∀ s ∈ Ioo 0 h, P2.mem (z3 s) J)
    (hX : P2.mem (z 0) X) (hV : P2.mem (z1 0) V) (hA : P2.mem (z2 0) A)
    (hH : IV.mem h H) (hH2 : IV.mem (h ^ 2 / 2) H2) (hH3 : IV.mem (h ^ 3 / 6) H3) :
    P2.mem (z h) (((X.add (V.smul H)).add (A.smul H2)).add (J.smul H3)) := by
  obtain ⟨c1, hc1, e1⟩ := taylor3_mem hh (fun s hs => hasDerivAt_re (d0 s hs))
    (fun s hs => hasDerivAt_re (d1 s hs)) (fun s hs => hasDerivAt_re (d2 s hs))
    (J := J.x) (fun s hs => (hJ s hs).1)
  obtain ⟨c2, hc2, e2⟩ := taylor3_mem hh (fun s hs => hasDerivAt_im (d0 s hs))
    (fun s hs => hasDerivAt_im (d1 s hs)) (fun s hs => hasDerivAt_im (d2 s hs))
    (J := J.y) (fun s hs => (hJ s hs).2)
  constructor
  · change IV.mem (z h).re (((X.x.add (H.mul V.x)).add (H2.mul A.x)).add (H3.mul J.x))
    rw [e1]
    exact IV.add_mem (IV.add_mem (IV.add_mem hX.1 (IV.mul_mem hH hV.1)) (IV.mul_mem hH2 hA.1))
      (IV.mul_mem hH3 hc1)
  · change IV.mem (z h).im (((X.y.add (H.mul V.y)).add (H2.mul A.y)).add (H3.mul J.y))
    rw [e2]
    exact IV.add_mem (IV.add_mem (IV.add_mem hX.2 (IV.mul_mem hH hV.2)) (IV.mul_mem hH2 hA.2))
      (IV.mul_mem hH3 hc2)

lemma p2_taylor2 {z z1 z2 : ℝ → ℂ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt z (z1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt z1 (z2 s) s)
    {X A J H H2 : _} (hJ : ∀ s ∈ Ioo 0 h, P2.mem (z2 s) J)
    (hX : P2.mem (z 0) X) (hA : P2.mem (z1 0) A)
    (hH : IV.mem h H) (hH2 : IV.mem (h ^ 2 / 2) H2) :
    P2.mem (z h) ((X.add (A.smul H)).add (J.smul H2)) := by
  obtain ⟨c1, hc1, e1⟩ := taylor2_mem hh (fun s hs => hasDerivAt_re (d0 s hs))
    (fun s hs => hasDerivAt_re (d1 s hs)) (J := J.x) (fun s hs => (hJ s hs).1)
  obtain ⟨c2, hc2, e2⟩ := taylor2_mem hh (fun s hs => hasDerivAt_im (d0 s hs))
    (fun s hs => hasDerivAt_im (d1 s hs)) (J := J.y) (fun s hs => (hJ s hs).2)
  constructor
  · change IV.mem (z h).re ((X.x.add (H.mul A.x)).add (H2.mul J.x))
    rw [e1]; exact IV.add_mem (IV.add_mem hX.1 (IV.mul_mem hH hA.1)) (IV.mul_mem hH2 hc1)
  · change IV.mem (z h).im ((X.y.add (H.mul A.y)).add (H2.mul J.y))
    rw [e2]; exact IV.add_mem (IV.add_mem hX.2 (IV.mul_mem hH hA.2)) (IV.mul_mem hH2 hc2)

/-! ### strict membership and openness -/

/-- The complex number lies in the interior of the box. -/
def P2.smem (z : ℂ) (p : P2) : Prop := IV.smem z.re p.x ∧ IV.smem z.im p.y

/-- The state lies in the interior of the state box. -/
def St.smem (x : PS) (B : St) : Prop :=
  P2.smem (x.1 0) B.q0 ∧ P2.smem (x.1 1) B.q1 ∧ P2.smem (x.1 2) B.q2 ∧
  P2.smem (x.2 0) B.v0 ∧ P2.smem (x.2 1) B.v1 ∧ P2.smem (x.2 2) B.v2

lemma P2.smem_of_inside {z : ℂ} {a b : P2} (h : a.inside b = true) (hz : P2.mem z a) :
    P2.smem z b := by
  unfold P2.inside at h; simp only [Bool.and_eq_true] at h
  exact ⟨IV.smem_of_inside h.1 hz.1, IV.smem_of_inside h.2 hz.2⟩

lemma St.smem_of_inside {x : PS} {a b : St} (h : a.inside b = true) (hx : St.mem x a) :
    St.smem x b := by
  unfold St.inside at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hx
  exact ⟨P2.smem_of_inside h0 m0, P2.smem_of_inside h1 m1, P2.smem_of_inside h2 m2,
    P2.smem_of_inside h3 m3, P2.smem_of_inside h4 m4, P2.smem_of_inside h5 m5⟩

lemma St.mem_of_smem {x : PS} {B : St} (h : St.smem x B) : St.mem x B := by
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := h
  exact ⟨⟨IV.mem_of_smem m0.1, IV.mem_of_smem m0.2⟩, ⟨IV.mem_of_smem m1.1, IV.mem_of_smem m1.2⟩,
    ⟨IV.mem_of_smem m2.1, IV.mem_of_smem m2.2⟩, ⟨IV.mem_of_smem m3.1, IV.mem_of_smem m3.2⟩,
    ⟨IV.mem_of_smem m4.1, IV.mem_of_smem m4.2⟩, ⟨IV.mem_of_smem m5.1, IV.mem_of_smem m5.2⟩⟩

lemma isOpen_smem_c (f : PS → ℝ) (hf : Continuous f) (a : IV) :
    IsOpen {x : PS | IV.smem (f x) a} :=
  (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)

lemma isOpen_P2smem (g : PS → ℂ) (hg : Continuous g) (p : P2) :
    IsOpen {x : PS | P2.smem (g x) p} :=
  (isOpen_smem_c _ (Complex.continuous_re.comp hg) p.x).inter
    (isOpen_smem_c _ (Complex.continuous_im.comp hg) p.y)

lemma isOpen_St_smem (B : St) : IsOpen {x : PS | St.smem x B} := by
  have c1 : ∀ i : Fin 3, Continuous fun x : PS => x.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  have c2 : ∀ i : Fin 3, Continuous fun x : PS => x.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  exact (isOpen_P2smem _ (c1 0) _).inter ((isOpen_P2smem _ (c1 1) _).inter
    ((isOpen_P2smem _ (c1 2) _).inter ((isOpen_P2smem _ (c2 0) _).inter
    ((isOpen_P2smem _ (c2 1) _).inter (isOpen_P2smem _ (c2 2) _)))))

/-! ### findBox -/

lemma findBox_spec {n : Nat} {h0 : IV} {x B0 B : St} (h : findBox n h0 x B0 = some B) :
    okSt B = true ∧ x.inside B = true ∧ (picard h0 x B).inside B = true := by
  induction n generalizing B0 with
  | zero => simp [findBox] at h
  | succ k ih =>
    unfold findBox at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · exact ih h

/-! ### the step -/

/-- The step data `d` encloses the step `h` and its powers. -/
structure HDok (d : HD) (h : ℝ) : Prop where
  hh : IV.mem h d.h
  h2 : IV.mem (h ^ 2 / 2) d.h2
  h3 : IV.mem (h ^ 3 / 6) d.h3
  h0 : ∀ s ∈ Icc 0 h, IV.mem s d.h0

section
variable {α : ℝ → PS} {a b : ℝ} (hα : ∀ t ∈ Ioo a b, HasDerivAt α (FR (1 / 2) (α t)) t)
include hα

lemma dpos {t : ℝ} (ht : t ∈ Ioo a b) (i : Fin 3) :
    HasDerivAt (fun s => (α s).1 i) ((α t).2 i) t :=
  hasDerivAt_pi.mp (hα t ht).fst i

lemma dvel {t : ℝ} (ht : t ∈ Ioo a b) (i : Fin 3) :
    HasDerivAt (fun s => (α s).2 i) (accelR (1 / 2) (α t).1 i) t :=
  hasDerivAt_pi.mp (hα t ht).snd i

lemma dposv {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => (α s).1) ((α t).2) t := (hα t ht).fst

theorem apriori {t h : ℝ} (_hh : 0 < h) (hab : Icc t (t + h) ⊆ Ioo a b) {d : HD} (hd : HDok d h)
    {X B : St} (hB : findBox 30 d.h0 X (X.map (fun p => p.infl (2 ^ 40))) = some B)
    (hx : St.mem (α t) X) : ∀ s ∈ Icc 0 h, St.smem (α (t + s)) B := by
  obtain ⟨hok, hin, hpic⟩ := findBox_spec hB
  have hdom : ∀ s ∈ Icc 0 h, t + s ∈ Ioo a b := fun s hs => hab ⟨by linarith [hs.1],
      by linarith [hs.2]⟩
  have hc : ContinuousOn (fun s => α (t + s)) (Icc 0 h) := fun s hs =>
    ((hα _ (hdom s hs)).continuousAt.comp (continuous_const_add t).continuousAt).continuousWithinAt
  refine first_exit' (γ := fun s => α (t + s)) (U := {x | St.smem x B}) (isOpen_St_smem B) hc
    (by simpa using St.smem_of_inside hin hx) ?_
  intro s hs hprev
  have hsep : ∀ r ∈ Ioo 0 s, Sep (1 / 2) (α (t + r)).1 := fun r hr =>
    okSt_Sep (St.mem_of_smem (hprev r hr)) hok
  have hmB : ∀ r ∈ Ioo 0 s, St.mem (α (t + r)) B := fun r hr => St.mem_of_smem (hprev r hr)
  have hdom' : ∀ r ∈ Icc 0 s, t + r ∈ Ioo a b := fun r hr => hdom r ⟨hr.1, hr.2.trans hs.2⟩
  have hsH := hd.h0 s ⟨hs.1.le, hs.2⟩
  have P : ∀ i, (∀ r ∈ Ioo 0 s, P2.mem ((α (t + r)).2 i) (B.v0)) ∨ True := fun _ => Or.inr trivial
  have pos : ∀ i : Fin 3, ∀ r ∈ Icc 0 s,
      HasDerivAt (fun u => (α (t + u)).1 i) ((α (t + r)).2 i) r := fun i r hr =>
    (dpos hα (hdom' r hr) i).comp_const_add t r
  have vel : ∀ i : Fin 3, ∀ r ∈ Ioo 0 s,
      HasDerivAt (fun u => (α (t + u)).2 i) (accel (α (t + r)).1 i) r := fun i r hr => by
    have := (dvel hα (hdom' r (Ioo_subset_Icc_self hr)) i).comp_const_add t r
    rwa [accelR_eq (hsep r hr) (by norm_num)] at this
  have vel' : ∀ i : Fin 3, ∀ r ∈ Icc 0 s,
      HasDerivAt (fun u => (α (t + u)).2 i) (accelR (1/2) (α (t + r)).1 i) r := fun i r hr =>
    (dvel hα (hdom' r hr) i).comp_const_add t r
  -- velocities: derivative values in acc(B) on the open interval
  have va : ∀ i : Fin 3, ∀ r ∈ Ioo 0 s, accelR (1/2) (α (t + r)).1 i = accel (α (t + r)).1 i :=
    fun i r hr => by rw [accelR_eq (hsep r hr) (by norm_num)]
  have m : St.mem (α (t + s)) (picard d.h0 X B) := by
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact p2_mvt (z := fun u => (α (t + u)).1 0) hs.1 (pos 0) (by simpa using x0)
        (fun r hr => (hmB r hr).2.2.2.1) hsH
    · exact p2_mvt (z := fun u => (α (t + u)).1 1) hs.1 (pos 1) (by simpa using x1)
        (fun r hr => (hmB r hr).2.2.2.2.1) hsH
    · exact p2_mvt (z := fun u => (α (t + u)).1 2) hs.1 (pos 2) (by simpa using x2)
        (fun r hr => (hmB r hr).2.2.2.2.2) hsH
    · exact p2_mvt (z := fun u => (α (t + u)).2 0) hs.1 (vel' 0) (by simpa using x3)
        (fun r hr => by rw [va 0 r hr]; exact (acc_mem (hmB r hr) hok).1) hsH
    · exact p2_mvt (z := fun u => (α (t + u)).2 1) hs.1 (vel' 1) (by simpa using x4)
        (fun r hr => by rw [va 1 r hr]; exact (acc_mem (hmB r hr) hok).2.1) hsH
    · exact p2_mvt (z := fun u => (α (t + u)).2 2) hs.1 (vel' 2) (by simpa using x5)
        (fun r hr => by rw [va 2 r hr]; exact (acc_mem (hmB r hr) hok).2.2) hsH
  exact St.smem_of_inside hpic m

theorem step_sound {t h : ℝ} (hh : 0 < h) (hab : Icc t (t + h) ⊆ Ioo a b) {d : HD} (hd : HDok d h)
    {chk : St → Bool} {X B Y : St} (hs : step d chk X = some (B, Y)) (hx : St.mem (α t) X) :
    chk B = true ∧ okSt B = true ∧ (∀ s ∈ Icc 0 h, St.mem (α (t + s)) B) ∧ St.mem (α (t + h)) Y :=
        by
  unfold step at hs
  split at hs
  · simp at hs
  · rename_i B' hB
    split_ifs at hs with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hokX, hchk⟩ := hc
    have hokB := (findBox_spec hB).1
    have hin : ∀ s ∈ Icc 0 h, St.mem (α (t + s)) B' := fun s hs =>
      St.mem_of_smem (apriori hα hh hab hd hB hx s hs)
    refine ⟨hchk, hokB, hin, ?_⟩
    have hdom : ∀ s ∈ Icc 0 h, t + s ∈ Ioo a b := fun s hs =>
      hab ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsep : ∀ s ∈ Icc 0 h, Sep (1 / 2) (α (t + s)).1 := fun s hs => okSt_Sep (hin s hs) hokB
    have pos : ∀ i : Fin 3, ∀ r ∈ Icc 0 h,
        HasDerivAt (fun u => (α (t + u)).1 i) ((α (t + r)).2 i) r := fun i r hr =>
      (dpos hα (hdom r hr) i).comp_const_add t r
    have vel : ∀ i : Fin 3, ∀ r ∈ Icc 0 h,
        HasDerivAt (fun u => (α (t + u)).2 i) (accel (α (t + r)).1 i) r := fun i r hr => by
      have := (dvel hα (hdom r hr) i).comp_const_add t r
      rwa [accelR_eq (hsep r hr) (by norm_num)] at this
    have jrk : ∀ i : Fin 3, ∀ r ∈ Icc 0 h,
        HasDerivAt (fun u => accel (α (t + u)).1 i) (jerk (α (t + r)).1 (α (t + r)).2 i) r :=
      fun i r hr => by
        have hg : HasDerivAt (fun u => (α (t + u)).1) ((α (t + r)).2) r :=
          (dposv hα (hdom r hr)).comp_const_add t r
        have hns : ∀ i j, i ≠ j → (α (t + r)).1 i ≠ (α (t + r)).1 j := by
          intro i j hij heq
          have := okSt_sep (hin r hr) hokB i j hij
          rw [heq, sub_self, norm_zero] at this; linarith
        exact hasDerivAt_accel (γ := fun u => (α (t + u)).1) hg hns i
    have hJ := fun r (hr : r ∈ Ioo 0 h) => jrk_mem (hin r (Ioo_subset_Icc_self hr)) hokB
    have hA := acc_mem hx hokX
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    have e0 : ∀ i, (α (t + 0)).1 i = (α t).1 i := fun i => by simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact p2_taylor3 (z := fun u => (α (t + u)).1 0) hh (pos 0) (vel 0) (jrk 0)
        (fun r hr => (hJ r hr).1) (by simpa using x0) (by simpa using x3) (by simpa using hA.1)
        hd.hh hd.h2 hd.h3
    · exact p2_taylor3 (z := fun u => (α (t + u)).1 1) hh (pos 1) (vel 1) (jrk 1)
        (fun r hr => (hJ r hr).2.1) (by simpa using x1) (by simpa using x4) (by simpa using hA.2.1)
        hd.hh hd.h2 hd.h3
    · exact p2_taylor3 (z := fun u => (α (t + u)).1 2) hh (pos 2) (vel 2) (jrk 2)
        (fun r hr => (hJ r hr).2.2) (by simpa using x2) (by simpa using x5) (by simpa using hA.2.2)
        hd.hh hd.h2 hd.h3
    · exact p2_taylor2 (z := fun u => (α (t + u)).2 0) hh (vel 0) (jrk 0)
        (fun r hr => (hJ r hr).1) (by simpa using x3) (by simpa using hA.1) hd.hh hd.h2
    · exact p2_taylor2 (z := fun u => (α (t + u)).2 1) hh (vel 1) (jrk 1)
        (fun r hr => (hJ r hr).2.1) (by simpa using x4) (by simpa using hA.2.1) hd.hh hd.h2
    · exact p2_taylor2 (z := fun u => (α (t + u)).2 2) hh (vel 2) (jrk 2)
        (fun r hr => (hJ r hr).2.2) (by simpa using x5) (by simpa using hA.2.2) hd.hh hd.h2

theorem run_sound {h : ℝ} (hh : 0 < h) {d : HD} (hd : HDok d h) {chk : St → Bool} :
    ∀ (n : ℕ) {t0 : ℝ} {X Y : St}, Icc t0 (t0 + n * h) ⊆ Ioo a b → run d chk n X = some Y →
      St.mem (α t0) X →
      St.mem (α (t0 + n * h)) Y ∧
        (0 < n → ∀ s ∈ Icc t0 (t0 + n * h), ∃ B, chk B = true ∧ okSt B = true ∧ St.mem (α s) B) :=
            by
  intro n
  induction n with
  | zero =>
    intro t0 X Y _ hr hx
    simp only [run, Option.some.injEq] at hr
    subst hr
    exact ⟨by simpa using hx, fun h0 => absurd h0 (lt_irrefl 0)⟩
  | succ k ih =>
    intro t0 X Y hab hr hx
    unfold run at hr
    split at hr
    · simp at hr
    · rename_i B Y1 hstep
      have hab1 : Icc t0 (t0 + h) ⊆ Ioo a b := fun s hs =>
        hab ⟨hs.1, by push_cast at *; nlinarith [hs.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
      obtain ⟨hchk, hokB, hin, hy⟩ := step_sound hα hh hab1 hd hstep hx
      have hab2 : Icc (t0 + h) (t0 + h + k * h) ⊆ Ioo a b := fun s hs =>
        hab ⟨by linarith [hs.1], by push_cast; linarith [hs.2]⟩
      obtain ⟨hY, hall⟩ := ih hab2 hr hy
      refine ⟨by push_cast; convert hY using 2; ring, fun _ s hs => ?_⟩
      rcases le_total s (t0 + h) with h1 | h1
      · refine ⟨B, hchk, hokB, ?_⟩
        have := hin (s - t0) ⟨by linarith [hs.1], by linarith⟩
        simpa using this
      · rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; refine ⟨B, hchk, hokB, ?_⟩
          have hs2 : s ≤ t0 + h := by push_cast at hs; linarith [hs.2]
          have := hin (s - t0) ⟨by linarith [hs.1], by linarith⟩
          simpa using this
        · exact hall hk s ⟨h1, by push_cast at hs; linarith [hs.2]⟩

end

end Fig8C
