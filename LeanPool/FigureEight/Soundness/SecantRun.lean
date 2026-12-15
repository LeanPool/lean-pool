/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.SecantDifference
public import LeanPool.FigureEight.Soundness.Step
import LeanPool.FigureEight.Soundness.Calculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar

/-!
# SecantRun

(section `SecS3` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8

namespace Fig8C

section
variable {w : Fin 4 → ℝ}
variable {α β : ℝ → PS} {a b : ℝ} (hα : ∀ t ∈ Ioo a b, HasDerivAt α (FR (1 / 2) (α t)) t)
  (hβ : ∀ t ∈ Ioo a b, HasDerivAt β (FR (1 / 2) (β t)) t)
include hα hβ

theorem sec_step {t h : ℝ} (hh : 0 < h) (hab : Icc t (t + h) ⊆ Ioo a b) {d : HD} (hd : HDok d h)
    {h2I : IV} (hd2 : ∀ r ∈ Icc 0 h, IV.mem (r ^ 2 / 2) h2I) {B : St} {N T : SM}
    (hBa : ∀ s ∈ Icc 0 h, St.mem (α (t + s)) B) (hBb : ∀ s ∈ Icc 0 h, St.mem (β (t + s)) B)
    (hok : okSt B = true) (hT : findT 30 d.h0 B N (N.map (fun p => p.infl (2 ^ 40))) = some T)
    (hw : w ≠ 0) (hN : SMm (α t) (β t) N w) :
    SMm (α (t + h)) (β (t + h)) (nstepN d h2I B N T) w := by
  obtain ⟨hTne, hNT, hpic⟩ := findT_spec hT
  have hdom : ∀ s ∈ Icc 0 h, t + s ∈ Ioo a b := fun s hs =>
    hab ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsa : ∀ s ∈ Icc 0 h, Sep (1 / 2) (α (t + s)).1 := fun s hs => okSt_Sep (hBa s hs) hok
  have hsb : ∀ s ∈ Icc 0 h, Sep (1 / 2) (β (t + s)).1 := fun s hs => okSt_Sep (hBb s hs) hok
  -- derivatives of the differences
  have pos : ∀ i : Fin 3, ∀ r ∈ Icc 0 h, HasDerivAt (fun u => (α (t + u)).1 i - (β (t + u)).1 i)
      ((α (t + r)).2 i - (β (t + r)).2 i) r := fun i r hr =>
    ((dpos hα (hdom r hr) i).comp_const_add t r).sub ((dpos hβ (hdom r hr) i).comp_const_add t r)
  have vel : ∀ i : Fin 3, ∀ r ∈ Icc 0 h, HasDerivAt (fun u => (α (t + u)).2 i - (β (t + u)).2 i)
      (accel (α (t + r)).1 i - accel (β (t + r)).1 i) r := fun i r hr => by
    have := ((dvel hα (hdom r hr) i).comp_const_add t r).sub
      ((dvel hβ (hdom r hr) i).comp_const_add t r)
    rwa [accelR_eq (hsa r hr) (by norm_num), accelR_eq (hsb r hr) (by norm_num)] at this
  -- a priori enclosure in T
  have hap : ∀ s ∈ Icc 0 h, SMs (α (t + s)) (β (t + s)) T w := by
    have hc : ContinuousOn (fun s => α (t + s)) (Icc 0 h) := fun s hs =>
      ((hα _ (hdom s hs)).continuousAt.comp (continuous_const_add
          t).continuousAt).continuousWithinAt
    -- the set depends on β (t+s) too; work with the pair as a single path in PS × PS
    have key : ∀ s ∈ Icc 0 h, (fun s => (α (t + s), β (t + s))) s ∈
        {p : PS × PS | SMs p.1 p.2 T w} := by
      have hop : IsOpen {p : PS × PS | SMs p.1 p.2 T w} := by
        have c1 : ∀ i : Fin 3, Continuous fun p : PS × PS => p.1.1 i - p.2.1 i := fun i =>
          ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
            ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
        have c2 : ∀ i : Fin 3, Continuous fun p : PS × PS => p.1.2 i - p.2.2 i := fun i =>
          ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).sub
            ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
        have o : ∀ (g : PS × PS → ℂ), Continuous g → ∀ P : PR,
            IsOpen {p : PS × PS | PR.smem (g p) P w} :=
          fun g hg P => ((isOpen_lt continuous_const (Complex.continuous_re.comp hg)).inter
            (isOpen_lt (Complex.continuous_re.comp hg) continuous_const)).inter
            ((isOpen_lt continuous_const (Complex.continuous_im.comp hg)).inter
            (isOpen_lt (Complex.continuous_im.comp hg) continuous_const))
        exact (o _ (c1 0) _).inter ((o _ (c1 1) _).inter ((o _ (c1 2) _).inter
          ((o _ (c2 0) _).inter ((o _ (c2 1) _).inter (o _ (c2 2) _)))))
      have hcb : ContinuousOn (fun s => β (t + s)) (Icc 0 h) := fun s hs =>
        ((hβ _ (hdom s hs)).continuousAt.comp (continuous_const_add
            t).continuousAt).continuousWithinAt
      refine first_exit' hop (hc.prodMk hcb) ?_ ?_
      · simpa using SMs_of_inside hNT hN hw
      · intro s hs hprev
        have hm : ∀ r ∈ Ioo 0 s, SMm (α (t + r)) (β (t + r)) T w := fun r hr =>
          SMm_of_SMs (hprev r hr) hTne
        have hsH := hd.h0 s ⟨hs.1.le, hs.2⟩
        have hsI : ∀ r ∈ Icc 0 s, r ∈ Icc 0 h := fun r hr => ⟨hr.1, hr.2.trans hs.2⟩
        have hA : ∀ r ∈ Ioo 0 s, _ := fun r hr =>
          AT_mem (Qmem_of (hBa r (hsI r (Ioo_subset_Icc_self hr))))
            (Qmem_of (hBb r (hsI r (Ioo_subset_Icc_self hr)))) hok (hm r hr).1 (hm r hr).2.1
            (hm r hr).2.2.1
        obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hN
        have m : SMm (α (t + s)) (β (t + s)) (secPic d.h0 B N T) w := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact pr_mvt hs.1 (fun r hr => pos 0 r (hsI r hr)) (by simpa using x0)
              (fun r hr => (hm r hr).2.2.2.1) hsH
          · exact pr_mvt hs.1 (fun r hr => pos 1 r (hsI r hr)) (by simpa using x1)
              (fun r hr => (hm r hr).2.2.2.2.1) hsH
          · exact pr_mvt hs.1 (fun r hr => pos 2 r (hsI r hr)) (by simpa using x2)
              (fun r hr => (hm r hr).2.2.2.2.2) hsH
          · exact pr_mvt hs.1 (fun r hr => vel 0 r (hsI r hr)) (by simpa using x3)
              (fun r hr => (hA r hr).1) hsH
          · exact pr_mvt hs.1 (fun r hr => vel 1 r (hsI r hr)) (by simpa using x4)
              (fun r hr => (hA r hr).2.1) hsH
          · exact pr_mvt hs.1 (fun r hr => vel 2 r (hsI r hr)) (by simpa using x5)
              (fun r hr => (hA r hr).2.2) hsH
        exact SMs_of_inside hpic m hw
    exact fun s hs => key s hs
  have hmT : ∀ s ∈ Icc 0 h, SMm (α (t + s)) (β (t + s)) T w := fun s hs =>
    SMm_of_SMs (hap s hs) hTne
  have hA : ∀ r ∈ Ioo 0 h, _ := fun r hr =>
    AT_mem (Qmem_of (hBa r (Ioo_subset_Icc_self hr))) (Qmem_of (hBb r (Ioo_subset_Icc_self hr))) hok
      (hmT r (Ioo_subset_Icc_self hr)).1 (hmT r (Ioo_subset_Icc_self hr)).2.1
      (hmT r (Ioo_subset_Icc_self hr)).2.2.1
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hN
  -- positions over the step lie in tq2
  have hU : ∀ r ∈ Ioo 0 h, ∀ i : Fin 3, PR.mem ((α (t + r)).1 i - (β (t + r)).1 i)
      (match i with | 0 => (tq2 d h2I B N T).q0 | 1 => (tq2 d h2I B N T).q1
                    | 2 => (tq2 d h2I B N T).q2) w := by
    intro r hr i
    have hsI : ∀ u ∈ Icc 0 r, u ∈ Icc 0 h := fun u hu => ⟨hu.1, hu.2.trans hr.2.le⟩
    have hr0 : r ∈ Icc 0 h := Ioo_subset_Icc_self hr
    have hA' : ∀ u ∈ Ioo 0 r, u ∈ Ioo 0 h := fun u hu => ⟨hu.1, hu.2.trans hr.2⟩
    fin_cases i
    · exact pr_taylor2 hr.1 (fun u hu => pos 0 u (hsI u hu)) (fun u hu => vel 0 u (hsI u hu))
        (fun u hu => (hA u (hA' u hu)).1) (by simpa using x0) (by simpa using x3)
        (hd.h0 r hr0) (hd2 r hr0)
    · exact pr_taylor2 hr.1 (fun u hu => pos 1 u (hsI u hu)) (fun u hu => vel 1 u (hsI u hu))
        (fun u hu => (hA u (hA' u hu)).2.1) (by simpa using x1) (by simpa using x4)
        (hd.h0 r hr0) (hd2 r hr0)
    · exact pr_taylor2 hr.1 (fun u hu => pos 2 u (hsI u hu)) (fun u hu => vel 2 u (hsI u hu))
        (fun u hu => (hA u (hA' u hu)).2.2) (by simpa using x2) (by simpa using x5)
        (hd.h0 r hr0) (hd2 r hr0)
  have hA2 : ∀ r ∈ Ioo 0 h, _ := fun r hr =>
    AT_mem (T := tq2 d h2I B N T) (Qmem_of (hBa r (Ioo_subset_Icc_self hr)))
      (Qmem_of (hBb r (Ioo_subset_Icc_self hr))) hok (hU r hr 0) (hU r hr 1) (hU r hr 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pr_taylor2 hh (pos 0) (vel 0) (fun u hu => (hA u hu).1) (by simpa using x0)
      (by simpa using x3) hd.hh hd.h2
  · exact pr_taylor2 hh (pos 1) (vel 1) (fun u hu => (hA u hu).2.1) (by simpa using x1)
      (by simpa using x4) hd.hh hd.h2
  · exact pr_taylor2 hh (pos 2) (vel 2) (fun u hu => (hA u hu).2.2) (by simpa using x2)
      (by simpa using x5) hd.hh hd.h2
  · exact pr_mvt hh (vel 0) (by simpa using x3) (fun u hu => (hA2 u hu).1) hd.hh
  · exact pr_mvt hh (vel 1) (by simpa using x4) (fun u hu => (hA2 u hu).2.1) hd.hh
  · exact pr_mvt hh (vel 2) (by simpa using x5) (fun u hu => (hA2 u hu).2.2) hd.hh

theorem runS_sound {h : ℝ} (hh : 0 < h) {d : HD} (hd : HDok d h) {h2I : IV}
    (hd2 : ∀ r ∈ Icc 0 h, IV.mem (r ^ 2 / 2) h2I) {chk : St → Bool} (hw : w ≠ 0) :
    ∀ (n : ℕ) {t0 : ℝ} {X Y : St} {N N' : SM}, Icc t0 (t0 + n * h) ⊆ Ioo a b →
      runS d h2I chk n X N = some (Y, N') → St.mem (α t0) X → St.mem (β t0) X →
      SMm (α t0) (β t0) N w → SMm (α (t0 + n * h)) (β (t0 + n * h)) N' w := by
  intro n
  induction n with
  | zero =>
    intro t0 X Y N N' _ hr _ _ hN
    rw [runS.eq_1, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    have e : t0 + ((0 : ℕ) : ℝ) * h = t0 := by simp
    rw [e]; exact hN
  | succ k ih =>
    intro t0 X Y N N' hab hr hxa hxb hN
    rw [runS.eq_2, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨B, Y1, N1⟩, hstep, hr⟩ := hr
    · unfold stepS at hstep
      split at hstep
      · simp at hstep
      · rename_i B' Y' hst
        split at hstep
        · simp at hstep
        · rename_i T hT
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl, rfl⟩ := hstep
          have hab1 : Icc t0 (t0 + h) ⊆ Ioo a b := fun s hs =>
            hab ⟨hs.1, by push_cast at *; nlinarith [hs.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
          obtain ⟨-, -, hina, hya⟩ := step_sound hα hh hab1 hd hst hxa
          obtain ⟨-, -, hinb, hyb⟩ := step_sound hβ hh hab1 hd hst hxb
          have hok : okSt B' = true := by
            unfold step at hst
            split at hst
            · simp at hst
            · rename_i B2 hB2
              split_ifs at hst
              simp only [Option.some.injEq, Prod.mk.injEq] at hst
              obtain ⟨rfl, -⟩ := hst
              exact (findBox_spec hB2).1
          have hN1 := sec_step hα hβ hh hab1 hd hd2 hina hinb hok hT hw hN
          have hab2 : Icc (t0 + h) (t0 + h + k * h) ⊆ Ioo a b := fun s hs =>
            hab ⟨by linarith [hs.1], by push_cast; linarith [hs.2]⟩
          have := ih hab2 hr hya hyb hN1
          have e : t0 + h + (k : ℝ) * h = t0 + ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
          rw [e] at this; exact this

end

theorem runS_run {d : HD} {h2I : IV} {chk : St → Bool} :
    ∀ (n : ℕ) {X Y : St} {N N' : SM}, runS d h2I chk n X N = some (Y,
        N') → run d chk n X = some Y := by
  intro n
  induction n with
  | zero =>
    intro X Y N N' hr
    rw [runS.eq_1, Option.some.injEq, Prod.mk.injEq] at hr
    rw [run.eq_1, hr.1]
  | succ k ih =>
    intro X Y N N' hr
    rw [runS.eq_2, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨B, Y1, N1⟩, hstep, hr⟩ := hr
    · unfold stepS at hstep
      split at hstep
      · simp at hstep
      · rename_i B' Y' hst
        split at hstep
        · simp at hstep
        · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl, rfl⟩ := hstep
          unfold run; rw [hst]; exact ih hr

end Fig8C
