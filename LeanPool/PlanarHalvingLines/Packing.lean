/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Process.LocalMass
public import LeanPool.PlanarHalvingLines.LowerBound

/-! # Activity packing for disjoint slope intervals -/

@[expose] public section

noncomputable section


namespace Halving
namespace Packing

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type}

section Expectation

variable (π : Proc N Φ C)

open Classical in
/-- The sum over `g` of `π.μ g * f g`. -/
def Ex (f : Φ → ℝ) : ℝ := ∑ g, π.μ g * f g

open Classical in
theorem Ex_mono {f f' : Φ → ℝ} (h : ∀ g, f g ≤ f' g) : Ex π f ≤ Ex π f' :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (π.μ_pos g).le

open Classical in
theorem Ex_add (f f' : Φ → ℝ) : Ex π (fun g => f g + f' g) = Ex π f + Ex π f' := by
  unfold Ex; rw [← sum_add_distrib]; exact sum_congr rfl fun g _ => mul_add _ _ _

open Classical in
theorem Ex_sub (f f' : Φ → ℝ) : Ex π (fun g => f g - f' g) = Ex π f - Ex π f' := by
  unfold Ex; rw [← sum_sub_distrib]; exact sum_congr rfl fun g _ => mul_sub _ _ _

open Classical in
theorem Ex_const (c : ℝ) : Ex π (fun _ => c) = c := by
  unfold Ex; rw [← sum_mul, π.μ_sum, one_mul]

open Classical in
theorem Ex_smul (a : ℝ) (f : Φ → ℝ) : Ex π (fun g => a * f g) = a * Ex π f := by
  unfold Ex; rw [mul_sum]; exact sum_congr rfl fun g _ => by ring

open Classical in
theorem Ex_nonneg {f : Φ → ℝ} (h : ∀ g, 0 ≤ f g) : 0 ≤ Ex π f :=
  sum_nonneg fun g _ => mul_nonneg (π.μ_pos g).le (h g)

end Expectation

variable [DecidableEq C]

section Fixed

variable (π : Proc N Φ C)

open Classical in
/-- The et given by `Ex π (π.model.t n)`. -/
def Et (n : ℕ) : ℝ := Ex π (π.model.t n)
open Classical in
/-- The event given by `Ex π (π.model.v n)`. -/
def Ev (n : ℕ) : ℝ := Ex π (π.model.v n)
open Classical in
/-- The ez given by `Ex π (π.model.z n)`. -/
def Ez (n : ℕ) : ℝ := Ex π (π.model.z n)
open Classical in
/-- The eell given by `Ex π (π.model.ell n)`. -/
def Eell (n : ℕ) : ℝ := Ex π (π.model.ell n)
open Classical in
/-- The ea sum given by `Ex π (π.model.aSum n)`. -/
def EaSum (n : ℕ) : ℝ := Ex π (π.model.aSum n)
open Classical in
/-- The erf given by `Ex π (fun g => -Real.logb 2 (π.rr (3 * n) g))`. -/
def Erf (n : ℕ) : ℝ := Ex π (fun g => -Real.logb 2 (π.rr (3 * n) g))
open Classical in
/--
The ang given by `Ex π (fun g => ∑ l ∈ range n, Real.logb 2 (π.rr (3 * l) g / π.rr (3 * l +
1) g))`.
-/
def Ang (n : ℕ) : ℝ :=
  Ex π (fun g => ∑ l ∈ range n, Real.logb 2 (π.rr (3 * l) g / π.rr (3 * l + 1) g))
open Classical in
/--
The vert given by `Ex π (fun g => ∑ l ∈ range n, Real.logb 2 (π.rr (3 * l + 1) g / π.rr (3 *
l + 1 + 1) g))`.
-/
def Vert (n : ℕ) : ℝ :=
  Ex π (fun g => ∑ l ∈ range n, Real.logb 2 (π.rr (3 * l + 1) g / π.rr (3 * l + 1 + 1) g))
open Classical in
/--
The space given by `Ex π (fun g => ∑ l ∈ range n, Real.logb 2 (π.rr (3 * l + 2) g / π.rr (3 *
l + 2 + 1) g))`.
-/
def Space (n : ℕ) : ℝ :=
  Ex π (fun g => ∑ l ∈ range n, Real.logb 2 (π.rr (3 * l + 2) g / π.rr (3 * l + 2 + 1) g))
open Classical in
/-- The dsel given by `Ex π (fun g => ∑ l ∈ range n, if π.selected l g then π.Dsc l g else 0)`. -/
def Dsel (n : ℕ) : ℝ := Ex π (fun g => ∑ l ∈ range n, if π.selected l g then π.Dsc l g else 0)
open Classical in
/-- The nsel given by `Ex π (fun g => ∑ l ∈ range n, if π.selected l g then (1 : ℝ) else 0)`. -/
def Nsel (n : ℕ) : ℝ := Ex π (fun g => ∑ l ∈ range n, if π.selected l g then (1 : ℝ) else 0)

variable {π}

open Classical in
/-- The numerical msum used in the packing estimate. -/
def Msum (hH : π.Hyp) (n : ℕ) : ℝ :=
  Ex π (fun g => ∑ l ∈ range n,
    if Proc.Regular hH l g then -Real.logb 2 (Proc.leafMass hH l g) else 0)
open Classical in
/-- The hsum data in the packing construction. -/
def Hsum (hH : π.Hyp) (n : ℕ) : ℝ :=
  Ex π (fun g => ∑ l ∈ range n,
    if Proc.Regular hH l g then ∑ j ∈ range (Proc.leafDepth hH l g), Proc.uInfo hH l g j else 0)

open Classical in
/--
The dover given by `Ex π (fun g => ∑ l ∈ range n, if Proc.Over hH l g then π.Dsc l g else
0)`.
-/
def Dover (hH : π.Hyp) (n : ℕ) : ℝ :=
  Ex π (fun g => ∑ l ∈ range n, if Proc.Over hH l g then π.Dsc l g else 0)
open Classical in
/--
The nsing given by `Ex π (fun g => ∑ l ∈ range n, if Proc.HeavySingle hH l g then (1 : ℝ)
else 0)`.
-/
def Nsing (hH : π.Hyp) (n : ℕ) : ℝ :=
  Ex π (fun g => ∑ l ∈ range n, if Proc.HeavySingle hH l g then (1 : ℝ) else 0)
open Classical in
/-- The zc given by `n * (π.Cc * π.δK + 2 * ((π.b0 : ℝ) + 1))`. -/
def Zc (π : Proc N Φ C) (n : ℕ) : ℝ := n * (π.Cc * π.δK + 2 * ((π.b0 : ℝ) + 1))
open Classical in
/-- The sum defining the pexc in the packing calculation. -/
def Pexc (π : Proc N Φ C) (n : ℕ) (a0 L : ℝ) : ℝ :=
  ∑ g ∈ univ.filter (fun g => (1 - (1 - a0) / 2) * L < π.model.ell n g), π.μ g

variable {q Cq Cv C8 : ℝ}

open Classical in
theorem tele (R : π.model.RData q Cq Cv C8) (hR : R.rr = π.rr) (n : ℕ) :
    Ang π n + Vert π n + Space π n ≤ Erf π n := by
  unfold Ang Vert Space Erf
  rw [← Ex_add, ← Ex_add]
  refine Ex_mono π fun g => ?_
  have hpos : ∀ k ≤ 3 * n, 0 < π.rr k g := fun k _ => by rw [← hR]; exact R.pos k g
  have h0 : π.rr 0 g ≤ 1 := by rw [← hR]; exact R.init g
  have h := LowerBound.telescope_cost (fun k => π.rr k g) (3 * n) hpos h0
  rw [Rectangles.sum_range_three_mul] at h
  simp only [sum_add_distrib] at h
  exact h

open Classical in
theorem rr_pos' (R : π.model.RData q Cq Cv C8) (hR : R.rr = π.rr) (k : ℕ) (g : Φ) :
    0 < π.rr k g := by rw [← hR]; exact R.pos k g

open Classical in
theorem vert_ge (R : π.model.RData q Cq Cv C8) (hR : R.rr = π.rr) (hCv : 0 < Cv) (n : ℕ) :
    Ev π n - n * Real.logb 2 Cv ≤ Vert π n := by
  have h := π.model.seg_expect 1 (by norm_num) R.wV (fun l ω => (R.wV_pos hCv l ω).le)
    R.wV_meas (R.wV_node hCv) π.μ_pos (R.wV_pos hCv) n
  have key : ∀ g, ∑ l ∈ range n, Real.logb 2 (R.wV l g / π.model.toFilt.cond (3 * l + 1) g) =
      π.model.v n g - n * Real.logb 2 Cv -
        ∑ l ∈ range n, Real.logb 2 (π.rr (3 * l + 1) g / π.rr (3 * l + 1 + 1) g) := by
    intro g
    have hterm : ∀ l, Real.logb 2 (R.wV l g / π.model.toFilt.cond (3 * l + 1) g) =
        π.model.vl l g - Real.logb 2 Cv -
          Real.logb 2 (π.rr (3 * l + 1) g / π.rr (3 * l + 1 + 1) g) := by
      intro l
      have ha := rr_pos' R hR (3 * l + 1 + 1) g
      have hb := rr_pos' R hR (3 * l + 1) g
      have hc : 0 < π.model.toFilt.cond (3 * l + 1) g := π.model.toFilt.cond_pos _ (π.μ_pos g)
      unfold Rectangles.SegModel.RData.wV Rectangles.SegModel.vl Rectangles.Filt.info
      rw [hR, Real.logb_div (div_pos ha (mul_pos hCv hb)).ne' hc.ne',
        Real.logb_div ha.ne' (mul_pos hCv hb).ne', Real.logb_mul hCv.ne' hb.ne',
        Real.logb_div hb.ne' ha.ne']
      ring
    rw [sum_congr rfl fun l _ => hterm l, sum_sub_distrib, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul]
    rfl
  have e : Ex π (fun g => π.model.v n g - n * Real.logb 2 Cv -
      ∑ l ∈ range n, Real.logb 2 (π.rr (3 * l + 1) g / π.rr (3 * l + 1 + 1) g)) ≤ 0 := by
    unfold Ex
    rw [← sum_congr rfl fun g _ => congrArg (π.μ g * ·) (key g)]
    exact h
  rw [Ex_sub, Ex_sub, Ex_const] at e
  unfold Ev Vert
  linarith

open Classical in
theorem eq5_8 (R : π.model.RData q Cq Cv C8) (hR : R.rr = π.rr) (hCq : 0 < Cq) (hCv : 0 < Cv)
    (hq : 0 < q) (hC8 : 0 < C8) (n : ℕ) : (1 / q) * Et π n + Ev π n ≤
      Erf π n + n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) := by
  have h := R.eq5_8_expect hCq hCv hq hC8 π.μ_pos n
  rw [hR] at h
  have e : ∑ ω, π.model.μ ω * ((1 / q) * π.model.t n ω + π.model.v n ω) =
      (1 / q) * Et π n + Ev π n := by
    unfold Et Ev Ex
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by rw [Proc.model_μ]; ring
  rw [e] at h
  exact h

open Classical in
theorem Et_le (n : ℕ) : Et π n ≤ EaSum π n := π.model.lemma5_4_t_expect π.μ_pos n

open Classical in
theorem Eell_eq (n : ℕ) : Eell π n = Et π n + Ev π n + Ez π n := by
  unfold Eell Et Ev Ez
  rw [← Ex_add, ← Ex_add]
  unfold Ex
  exact sum_congr rfl fun g _ => by rw [π.model.ell_eq n (π.μ_pos g)]

open Classical in
theorem Et_nonneg (n : ℕ) : 0 ≤ Et π n := Ex_nonneg π fun g => π.model.t_nonneg n (π.μ_pos g)
open Classical in
theorem Ev_nonneg (n : ℕ) : 0 ≤ Ev π n := Ex_nonneg π fun g => π.model.v_nonneg n (π.μ_pos g)
open Classical in
theorem Ez_nonneg (n : ℕ) : 0 ≤ Ez π n := Ex_nonneg π fun g => π.model.z_nonneg n (π.μ_pos g)

open Classical in
theorem eq5_7 (hH : π.Hyp) (R : π.model.RData q Cq Cv C8) (hR : R.rr = π.rr)
    (hCq : 0 < Cq) (hCv : 0 < Cv) (hC8 : 0 < C8) (hq : 0 < q)
    (hδ : 0 < π.δK) (hC : 1 ≤ π.Cc) (hb : 1 ≤ π.b0) (n : ℕ)
    (d L E52 : ℝ) (h52 : π.R_eq5_2 d L E52)
    (a0 epsC43 : ℝ) (hC43a : ∀ g, a0 * L ≤ π.model.aSum n g) (hC43b : EaSum π n ≤ a0 * L + epsC43)
    (ellMax : ℝ) (hellMax : ∀ g, π.model.ell n g ≤ ellMax) (hellMax0 : 0 ≤ ellMax)
    (s x : ℝ) (hx : 0 < x)
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hdq : 1 / q ≤ d) (hL : 0 < L) (ha0 : a0 < 1)
    (hc1 : x + 2 * s + Zc π n ≤ (1 - a0) * L / 4)
    (hc2 : (d - 1 / q) * L + d * (Zc π n + s) + E52
        + (n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) + (1 + 1 / q) * s)
        ≤ (1 - d) * ((1 - a0) * L / 4)) :
    Pexc π n a0 L ≤ 4 * (2 : ℝ) ^ (-s) + epsC43 / x ∧
      Erf π n ≤ d * Eell π n + E52 + (1 - d) * ellMax * Pexc π n a0 L := by
  have hZc : ∀ g, ∑ l ∈ range n, π.cz l g ≤ Zc π n := fun g =>
    Rectangles.sum_cz_le n π.Cc π.δK π.b0 (by linarith) (fun l => π.Dsc l g)
      (fun l => π.Dsc_le hδ l g)
  have h := π.model.path_end π.μ_pos R hCq hCv hC8 hq π.P π.S (π.rEnd n) n (π.cellF n)
    (π.labF n) (fun g g' => Proc.obs_final hH n g g')
    (fun g => by rw [hR]; exact Proc.rEnd_rf hH n g)
    d L E52 (fun I U hpos => Proc.rEnd_eq5_2 hH h52 n I U hpos) a0 epsC43 hC43a hC43b
    π.cz (fun l g g' hgg => π.cz_meas l g g' hgg)
    (fun l g T hT hinj => Proc.card_records hH hδ.le hC hb l g T hT hinj)
    (Zc π n) hZc ellMax hellMax hellMax0 s x hx hd0 hd1 hdq hL ha0 hc1 hc2
  rw [hR] at h
  exact h

open Classical in
theorem Regular_sel (hH : π.Hyp) {l : ℕ} {g : Φ} (h : Proc.Regular hH l g) : π.selected l g :=
  h.1
open Classical in
theorem Over_sel (hH : π.Hyp) {l : ℕ} {g : Φ} (h : Proc.Over hH l g) : π.selected l g := h.1
open Classical in
theorem Single_sel (hH : π.Hyp) {l : ℕ} {g : Φ} (h : Proc.HeavySingle hH l g) :
    π.selected l g := h.1

open Classical in
theorem sel_split_pt (hH : π.Hyp) (hδ : 0 < π.δK) (l : ℕ) (g : Φ) :
    (if π.selected l g then π.Dsc l g else 0) ≤
      (if Proc.Regular hH l g then -Real.logb 2 (Proc.leafMass hH l g) else 0) +
        (if Proc.Over hH l g then π.Dsc l g else 0) +
          π.δK * (if Proc.HeavySingle hH l g then (1 : ℝ) else 0) := by
  have hD0 := π.Dsc_nonneg hδ.le l g
  have hDm := π.Dsc_le hδ l g
  by_cases hs : π.selected l g
  · rw [ite_eq_left hs]
    by_cases h1 : Proc.leafMass hH l g ≤ 2 ^ (-π.Dsc l g)
    · by_cases h2 : (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) ≤ Proc.leafMass hH l g
      · have hr : Proc.Regular hH l g := ⟨hs, h1, h2⟩
        have ho : ¬ Proc.Over hH l g := fun ho => absurd h2 (not_le.2 ho.2.2)
        have hsg : ¬ Proc.HeavySingle hH l g := fun hsg => absurd h1 (not_le.2 hsg.2)
        rw [ite_eq_left hr, ite_eq_right ho, ite_eq_right hsg]
        have hlm : 0 < Proc.leafMass hH l g :=
          lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) h2
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hlm h1
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
        linarith
      · have ho : Proc.Over hH l g := ⟨hs, h1, not_le.1 h2⟩
        have hr : ¬ Proc.Regular hH l g := fun hr => h2 hr.2.2
        have hsg : ¬ Proc.HeavySingle hH l g := fun hsg => absurd h1 (not_le.2 hsg.2)
        rw [ite_eq_right hr, ite_eq_left ho, ite_eq_right hsg]
        linarith
    · have hsg : Proc.HeavySingle hH l g := ⟨hs, not_le.1 h1⟩
      have hr : ¬ Proc.Regular hH l g := fun hr => h1 hr.2.1
      have ho : ¬ Proc.Over hH l g := fun ho => h1 ho.2.1
      rw [ite_eq_left hsg, ite_eq_right hr, ite_eq_right ho]
      linarith
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs (Regular_sel hH h)),
      ite_eq_right (fun h => hs (Over_sel hH h)),
      ite_eq_right (fun h => hs (Single_sel hH h))]
    linarith

open Classical in
theorem sel_split (hH : π.Hyp) (hδ : 0 < π.δK) (n : ℕ) :
    Dsel π n ≤ Msum hH n + Dover hH n + π.δK * Nsing hH n := by
  unfold Dsel Msum Dover Nsing
  rw [← Ex_smul, ← Ex_add, ← Ex_add]
  refine Ex_mono π fun g => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun l _ => sel_split_pt hH hδ l g

open Classical in
theorem Msum_le (hH : π.Hyp) (hδ : 0 < π.δK) (hC : 0 ≤ π.Cc) (n : ℕ) :
    Msum hH n ≤ π.Cc * Dsel π n := by
  unfold Msum Dsel
  rw [← Ex_smul]
  refine Ex_mono π fun g => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hD0 := π.Dsc_nonneg hδ.le l g
  by_cases hr : Proc.Regular hH l g
  · rw [ite_eq_left hr, ite_eq_left (Regular_sel hH hr)]
    have hlm : 0 < Proc.leafMass hH l g :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hr.2.2
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
      hr.2.2
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
    linarith
  · rw [ite_eq_right hr]
    split_ifs <;> positivity

open Classical in
theorem Dover_le (hH : π.Hyp) (hδ : 0 < π.δK) (n : ℕ) : Dover hH n ≤ Dsel π n := by
  unfold Dover Dsel
  refine Ex_mono π fun g => sum_le_sum fun l _ => ?_
  have hD0 := π.Dsc_nonneg hδ.le l g
  by_cases ho : Proc.Over hH l g
  · rw [ite_eq_left ho, ite_eq_left (Over_sel hH ho)]
  · rw [ite_eq_right ho]; split_ifs <;> linarith

open Classical in
theorem Dover_nonneg (hH : π.Hyp) (hδ : 0 < π.δK) (n : ℕ) : 0 ≤ Dover hH n :=
  Ex_nonneg π fun g => sum_nonneg fun l _ => by
    have := π.Dsc_nonneg hδ.le l g; split_ifs <;> linarith

end Fixed

section Eq5_6

variable {π : Proc N Φ C}

open Classical in
/-- The kind data in the packing construction. -/
def kind {N : ℕ} : Lab N → ℕ
  | .none => 0
  | .leaf _ _ => 1
  | .heavy _ _ _ => 2
  | .single => 3

open Classical in
theorem recOf_sel_iff (hH : π.Hyp) (l : ℕ) (g : Φ) :
    (π.recOf l g).sel = true ↔ π.selected l g := by
  by_cases hs : π.selected l g
  · rw [Proc.recOf_sel hH l g hs]
    unfold Proc.selRec
    split_ifs <;> simp [hs]
  · rw [π.recOf_unsel l g hs]
    simp [Proc.recUnsel, hs]

open Classical in
theorem selRec_kind (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) (p : Fin N) (hg : π.Good h c v p) :
    kind (π.selRec prev l h c v p hg).lab =
      if π.Reg prev l h c v p hg then 1
      else if π.lmass prev l h c v p hg ≤ 2 ^ (-π.scale l h) then 2 else 3 := by
  unfold Proc.selRec
  split_ifs <;> rfl

open Classical in
/-- The numerical wsel used in the packing estimate. -/
def wsel (Cc : ℝ) (b0 : ℕ) (D m : ℝ) : ℝ :=
  if m ≤ 2 ^ (-D) ∧ 2 ^ (-(Cc * D)) ≤ m then 1 / 3 * (2 : ℝ) ^ (-(2 * (b0 : ℝ))) * m
  else if m ≤ 2 ^ (-D) then 1 / 12 * (2 : ℝ) ^ (-D) else 1 / 6

open Classical in
theorem wsel_pos (Cc : ℝ) (b0 : ℕ) (D m : ℝ) : 0 < wsel Cc b0 D m := by
  unfold wsel
  split_ifs with h1 h2
  · have hm : 0 < m := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) h1.2
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hm
  · exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  · norm_num

open Classical in
variable (π) in
open Classical in
/-- The wq given by `wsel π.Cc π.b0 (π.scale l h) (π.lmass (π.RecF l) l h c v p hg)`. -/
def wq (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (p : Fin N) (hg : π.Good h c v p) : ℝ :=
  wsel π.Cc π.b0 (π.scale l h) (π.lmass (π.RecF l) l h c v p hg)

open Classical in
/--
The w z given by `if π.selected l g then wsel π.Cc π.b0 (π.Dsc l g) (Proc.leafMass hH l g)
else 1 / 6`.
-/
def wZ (hH : π.Hyp) (l : ℕ) (g : Φ) : ℝ :=
  if π.selected l g then wsel π.Cc π.b0 (π.Dsc l g) (Proc.leafMass hH l g) else 1 / 6

open Classical in
theorem wZ_pos (hH : π.Hyp) (l : ℕ) (g : Φ) : 0 < wZ hH l g := by
  unfold wZ; split_ifs
  · exact wsel_pos _ _ _ _
  · norm_num

open Classical in
theorem wq_congr {l : ℕ} {h h' : C × List (SegRec N)} {c c' : C} {v v' : ℤ} {p : Fin N}
    (hg : π.Good h c v p) (hg' : π.Good h' c' v' p) (e1 : h = h') (e2 : c = c') (e3 : v = v') :
    wq π l h c v p hg = wq π l h' c' v' p hg' := by
  subst e1 e2 e3; rfl

open Classical in
theorem wq_eq (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) {p p' : Fin N}
    (hg : π.Good h c v p) (hg' : π.Good h c v p')
    (e : π.selRec (π.RecF l) l h c v p hg = π.selRec (π.RecF l) l h c v p' hg') :
    wq π l h c v p hg = wq π l h c v p' hg' := by
  have hk := congrArg (fun r => kind r.lab) e
  simp only [selRec_kind] at hk
  unfold wq wsel
  by_cases hr : π.Reg (π.RecF l) l h c v p hg
  · have hr' : π.Reg (π.RecF l) l h c v p' hg' := by
      by_contra hn
      rw [ite_eq_left hr, ite_eq_right hn] at hk
      split_ifs at hk <;> omega
    have hm : π.lmass (π.RecF l) l h c v p hg = π.lmass (π.RecF l) l h c v p' hg' := by
      have e2 := e
      unfold Proc.selRec at e2
      rw [ite_eq_left hr, ite_eq_left hr'] at e2
      have hlab := congrArg SegRec.lab e2
      dsimp only at hlab
      injection hlab with hj hV
      change (π.tree (π.RecF l) l h c v p hg).mass (π.lvl (π.RecF l) l h c v p hg) ⟨p, hg.1⟩ =
        (π.tree (π.RecF l) l h c v p hg).mass (π.lvl (π.RecF l) l h c v p' hg') ⟨p', hg'.1⟩
      rw [← hj]
      apply Rectangles.Tree.mass_congr
      apply Rectangles.Tree.cell_le (Nat.le_add_right (π.lvl (π.RecF l) l h c v p hg) π.b0)
      rw [← hj] at hV
      exact hV
    have hr0 : π.lmass (π.RecF l) l h c v p hg ≤ 2 ^ (-π.scale l h) ∧
        2 ^ (-(π.Cc * π.scale l h)) ≤ π.lmass (π.RecF l) l h c v p hg := hr
    have hr0' : π.lmass (π.RecF l) l h c v p' hg' ≤ 2 ^ (-π.scale l h) ∧
        2 ^ (-(π.Cc * π.scale l h)) ≤ π.lmass (π.RecF l) l h c v p' hg' := hr'
    rw [ite_eq_left hr0, ite_eq_left hr0', hm]
  · have hr' : ¬ π.Reg (π.RecF l) l h c v p' hg' := by
      intro hr'
      rw [ite_eq_right hr, ite_eq_left hr'] at hk
      split_ifs at hk <;> omega
    have hr0 : ¬ (π.lmass (π.RecF l) l h c v p hg ≤ 2 ^ (-π.scale l h) ∧
        2 ^ (-(π.Cc * π.scale l h)) ≤ π.lmass (π.RecF l) l h c v p hg) := hr
    have hr0' : ¬ (π.lmass (π.RecF l) l h c v p' hg' ≤ 2 ^ (-π.scale l h) ∧
        2 ^ (-(π.Cc * π.scale l h)) ≤ π.lmass (π.RecF l) l h c v p' hg') := hr'
    rw [ite_eq_right hr, ite_eq_right hr'] at hk
    rw [ite_eq_right hr0, ite_eq_right hr0']
    by_cases h1 : π.lmass (π.RecF l) l h c v p hg ≤ 2 ^ (-π.scale l h)
    · have h2 : π.lmass (π.RecF l) l h c v p' hg' ≤ 2 ^ (-π.scale l h) := by
        by_contra h2
        rw [ite_eq_left h1, ite_eq_right h2] at hk
        omega
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ π.lmass (π.RecF l) l h c v p' hg' ≤ 2 ^ (-π.scale l h) := by
        intro h2
        rw [ite_eq_right h1, ite_eq_left h2] at hk
        omega
      rw [ite_eq_right h1, ite_eq_right h2]

open Classical in
theorem wZ_meas (hH : π.Hyp) (l : ℕ) (g g' : Φ)
    (hobs : π.model.toFilt.obs (3 * l + 2 + 1) g = π.model.toFilt.obs (3 * l + 2 + 1) g') :
    wZ hH l g = wZ hH l g' := by
  have h3 : π.hist (l + 1) g = π.hist (l + 1) g' := by
    apply (π.obs3_eq (l + 1) g g').1
    rw [show 3 * (l + 1) = 3 * l + 2 + 1 by ring]
    exact hobs
  obtain ⟨e1, e2, e⟩ := π.hist_succ_inj h3
  have hv : π.vOf l g = π.vOf l g' := by rw [π.vOf_eq_rec, π.vOf_eq_rec, e]
  have hsel : π.selected l g ↔ π.selected l g' := by
    rw [← recOf_sel_iff hH, ← recOf_sel_iff hH, e]
  unfold wZ
  by_cases hs : π.selected l g
  · have hs' := hsel.1 hs
    rw [ite_eq_left hs, ite_eq_left hs']
    have hg' : π.Good (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g') := by
      have := Proc.good_of_flag hH l g'
      rw [← e1, ← e2, ← hv] at this
      exact this
    change wq π l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) (Proc.good_of_flag hH l g) =
      wq π l (π.hist l g') (π.cOf l g') (π.vOf l g') (π.P g') (Proc.good_of_flag hH l g')
    rw [← wq_congr hg' (Proc.good_of_flag hH l g') e1 e2 hv]
    apply wq_eq
    rw [π.selRec_congr (π.RecF l) l hg' (Proc.good_of_flag hH l g') e1 e2 hv,
      ← Proc.recOf_sel hH l g hs, ← Proc.recOf_sel hH l g' hs']
    exact e
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs (hsel.2 h))]

open Classical in
theorem four_pow_mul (b : ℕ) : (4 : ℝ) ^ b * (2 : ℝ) ^ (-(2 * (b : ℝ))) = 1 := by
  have e : (4 : ℝ) ^ b = (2 : ℝ) ^ (2 * (b : ℝ)) := by
    rw [show (2 * (b : ℝ)) = ((2 * b : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
    norm_num
  rw [e, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]

open Classical in
theorem sum_wq_le (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (p0 : Fin N)
    (hg0 : π.Good h c v p0) (hD : 0 ≤ π.scale l h) (hC : 1 ≤ π.Cc)
    (Q : Finset {q // q ∈ π.locSet h c v})
    (hinj : Set.InjOn (fun q : {q // q ∈ π.locSet h c v} =>
      π.selRec (π.RecF l) l h c v q.val ⟨q.property, hg0.2⟩) Q) :
    ∑ q ∈ Q, wq π l h c v q.val ⟨q.property, hg0.2⟩ ≤ 5 / 6 := by
  set T0 := π.tree (π.RecF l) l h c v p0 hg0 with hT0
  set D := π.scale l h with hDdef
  let m : {q // q ∈ π.locSet h c v} → ℝ := fun q => T0.mass (T0.leafLevel D q) q
  have hwq : ∀ q : {q // q ∈ π.locSet h c v},
      wq π l h c v q.val ⟨q.property, hg0.2⟩ = wsel π.Cc π.b0 D (m q) := fun q => rfl
  rw [sum_congr rfl fun q _ => hwq q]
  rw [← sum_filter_add_sum_filter_not Q (fun q => m q ≤ 2 ^ (-D) ∧ 2 ^ (-(π.Cc * D)) ≤ m q),
    ← sum_filter_add_sum_filter_not
      (Q.filter fun q => ¬ (m q ≤ 2 ^ (-D) ∧ 2 ^ (-(π.Cc * D)) ≤ m q)) (fun q => m q ≤ 2 ^ (-D))]
  have hR : ∑ q ∈ Q.filter (fun q => m q ≤ 2 ^ (-D) ∧ 2 ^ (-(π.Cc * D)) ≤ m q),
      wsel π.Cc π.b0 D (m q) ≤ 1 / 3 := by
    set QR := Q.filter (fun q => m q ≤ 2 ^ (-D) ∧ 2 ^ (-(π.Cc * D)) ≤ m q) with hQR
    have hval : ∀ q ∈ QR, wsel π.Cc π.b0 D (m q) = 1 / 3 * (2 : ℝ) ^ (-(2 * (π.b0 : ℝ))) * m q :=
      fun q hq => by unfold wsel; rw [ite_eq_left (mem_filter.1 hq).2]
    rw [sum_congr rfl hval, ← mul_sum]
    have hrecR : ∀ q ∈ QR, π.selRec (π.RecF l) l h c v q.val ⟨q.property, hg0.2⟩ =
        π.recReg l h c v (T0.leafLevel D q, T0.cell (T0.leafLevel D q + π.b0) q) := by
      intro q hq
      unfold Proc.selRec
      rw [ite_eq_left (show π.Reg (π.RecF l) l h c v q.val ⟨q.property, hg0.2⟩ from
        (mem_filter.1 hq).2)]
      rfl
    have hsum : ∑ q ∈ QR, m q ≤ 4 ^ π.b0 := by
      set Ls := QR.image (T0.leaf D) with hLs
      have hdisj : (Ls : Set (Finset {q // q ∈ π.locSet h c v})).PairwiseDisjoint id := by
        intro L1 hL1 L2 hL2 hne
        obtain ⟨x1, -, rfl⟩ := mem_image.1 hL1
        obtain ⟨x2, -, rfl⟩ := mem_image.1 hL2
        exact Rectangles.Tree.leaf_disjoint hne
      have htot : ∑ L ∈ Ls, ∑ y ∈ L, T0.σ y ≤ 1 := by
        calc ∑ L ∈ Ls, ∑ y ∈ L, T0.σ y = ∑ y ∈ Ls.biUnion id, T0.σ y := (sum_biUnion hdisj).symm
          _ ≤ ∑ y, T0.σ y :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => T0.nonneg y)
          _ = 1 := T0.total
      have hfib : ∀ L ∈ Ls, ∑ q ∈ QR with T0.leaf D q = L, m q ≤
          4 ^ π.b0 * ∑ y ∈ L, T0.σ y := by
        intro L hL
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hL
        have e : ∀ q ∈ QR.filter (fun q => T0.leaf D q = T0.leaf D x),
            m q = ∑ y ∈ T0.leaf D x, T0.σ y := by
          intro q hq
          change ∑ y ∈ T0.leaf D q, T0.σ y = _
          rw [(mem_filter.1 hq).2]
        rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun y _ => T0.nonneg y)
        have hcard : (QR.filter (fun q => T0.leaf D q = T0.leaf D x)).card ≤ 4 ^ π.b0 := by
          have hmaps : ∀ q ∈ QR.filter (fun q => T0.leaf D q = T0.leaf D x),
              (fun q => (T0.leafLevel D q, T0.cell (T0.leafLevel D q + π.b0) q)) q ∈
                ((T0.node (T0.leafLevel D x) x).image
                  (T0.cell (T0.leafLevel D x + π.b0))).image (fun V => (T0.leafLevel D x, V)) := by
            intro q hq
            have hqx : q ∈ T0.leaf D x := by
              rw [← (mem_filter.1 hq).2]; exact Rectangles.Tree.self_mem_leaf D q
            have hlv : T0.leafLevel D q = T0.leafLevel D x :=
                Rectangles.Tree.leafLevel_eq_of_mem hqx
            refine mem_image.2 ⟨T0.cell (T0.leafLevel D x + π.b0) q, mem_image_of_mem _ hqx, ?_⟩
            change (T0.leafLevel D x, T0.cell (T0.leafLevel D x + π.b0) q) =
              (T0.leafLevel D q, T0.cell (T0.leafLevel D q + π.b0) q)
            rw [hlv]
          have hinjR : Set.InjOn (fun q => (T0.leafLevel D q, T0.cell (T0.leafLevel D q + π.b0) q))
              (QR.filter (fun q => T0.leaf D q = T0.leaf D x)) := by
            intro q1 hq1 q2 hq2 hp
            have hq1R := (mem_filter.1 hq1).1
            have hq2R := (mem_filter.1 hq2).1
            apply hinj (mem_filter.1 hq1R).1 (mem_filter.1 hq2R).1
            change π.selRec (π.RecF l) l h c v q1.val ⟨q1.property, hg0.2⟩ =
              π.selRec (π.RecF l) l h c v q2.val ⟨q2.property, hg0.2⟩
            rw [hrecR q1 hq1R, hrecR q2 hq2R]
            exact congrArg (π.recReg l h c v) hp
          calc (QR.filter (fun q => T0.leaf D q = T0.leaf D x)).card
              ≤ (((T0.node (T0.leafLevel D x) x).image
                  (T0.cell (T0.leafLevel D x + π.b0))).image (fun V => (T0.leafLevel D x,
                      V))).card :=
                card_le_card_of_injOn _ hmaps hinjR
            _ ≤ ((T0.node (T0.leafLevel D x) x).image (T0.cell (T0.leafLevel D x + π.b0))).card :=
                card_image_le
            _ ≤ 4 ^ π.b0 := T0.card_image_desc_le _ x π.b0
        exact_mod_cast hcard
      calc ∑ q ∈ QR, m q = ∑ L ∈ Ls, ∑ q ∈ QR with T0.leaf D q = L, m q :=
            (sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem _ hq) m).symm
        _ ≤ ∑ L ∈ Ls, 4 ^ π.b0 * ∑ y ∈ L, T0.σ y := sum_le_sum hfib
        _ = 4 ^ π.b0 * ∑ L ∈ Ls, ∑ y ∈ L, T0.σ y := by rw [mul_sum]
        _ ≤ 4 ^ π.b0 * 1 := mul_le_mul_of_nonneg_left htot (by positivity)
        _ = 4 ^ π.b0 := mul_one _
    have h4 := four_pow_mul π.b0
    have h2pos : 0 < (2 : ℝ) ^ (-(2 * (π.b0 : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
    calc 1 / 3 * (2 : ℝ) ^ (-(2 * (π.b0 : ℝ))) * ∑ q ∈ QR, m q
        ≤ 1 / 3 * (2 : ℝ) ^ (-(2 * (π.b0 : ℝ))) * 4 ^ π.b0 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 / 3 := by linear_combination (1 / 3 : ℝ) * h4
  have hO : ∑ q ∈ (Q.filter fun q => ¬ (m q ≤ 2 ^ (-D) ∧ 2 ^ (-(π.Cc * D)) ≤ m q)).filter
      (fun q => m q ≤ 2 ^ (-D)), wsel π.Cc π.b0 D (m q) ≤ 1 / 3 := by
    set QO := (Q.filter fun q => ¬ (m q ≤ 2 ^ (-D) ∧ 2 ^ (-(π.Cc * D)) ≤ m q)).filter
      (fun q => m q ≤ 2 ^ (-D)) with hQO
    have hval : ∀ q ∈ QO, wsel π.Cc π.b0 D (m q) = 1 / 12 * (2 : ℝ) ^ (-D) := fun q hq => by
      have h1 := mem_filter.1 hq
      have h2 := mem_filter.1 h1.1
      unfold wsel; rw [ite_eq_right h2.2, ite_eq_left h1.2]
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
    have hlv : ∀ q ∈ QO, 1 ≤ T0.leafLevel D q := by
      intro q hq
      have h1 := mem_filter.1 hq
      have h2 := mem_filter.1 h1.1
      by_contra h0
      have h00 : T0.leafLevel D q = 0 := by omega
      have hm1 : m q = 1 := by
        change T0.mass (T0.leafLevel D q) q = 1
        rw [h00]; exact Proc.tree_mass_zero T0 q
      apply h2.2
      refine ⟨h1.2, ?_⟩
      rw [hm1]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
    have hcen := Proc.card_centres_lt T0 D QO hlv
    have hrecO : ∀ q ∈ QO, π.selRec (π.RecF l) l h c v q.val ⟨q.property, hg0.2⟩ =
        π.recOver h c v ((T0.cen D (T0.leafLevel D q - 1) q).val,
          (π.farX l h c v (T0.leafLevel D q - 1) q.val,
            π.farY l h c v (T0.leafLevel D q - 1) q.val)) := by
      intro q hq
      have h1 := mem_filter.1 hq
      have h2 := mem_filter.1 h1.1
      unfold Proc.selRec
      rw [ite_eq_right (show ¬ π.Reg (π.RecF l) l h c v q.val ⟨q.property, hg0.2⟩ from h2.2),
        ite_eq_left (show π.lmass (π.RecF l) l h c v q.val ⟨q.property, hg0.2⟩ ≤
            2 ^ (-π.scale l h) from h1.2)]
      rfl
    have hcard : QO.card ≤ (QO.image (fun q =>
        T0.cen D (T0.leafLevel D q - 1) q)).card * 4 := by
      have := card_le_card_of_injOn
        (fun q => (T0.cen D (T0.leafLevel D q - 1) q,
          (π.farX l h c v (T0.leafLevel D q - 1) q.val,
            π.farY l h c v (T0.leafLevel D q - 1) q.val)))
        (t := (QO.image (fun q =>
          T0.cen D (T0.leafLevel D q - 1) q)) ×ˢ
            (univ : Finset (Bool × Bool)))
        (fun q hq => mem_product.2 ⟨mem_image_of_mem _ hq, mem_univ _⟩) (by
          intro q1 hq1 q2 hq2 hp
          apply hinj (mem_filter.1 (mem_filter.1 hq1).1).1 (mem_filter.1 (mem_filter.1 hq2).1).1
          change π.selRec (π.RecF l) l h c v q1.val ⟨q1.property, hg0.2⟩ =
            π.selRec (π.RecF l) l h c v q2.val ⟨q2.property, hg0.2⟩
          rw [hrecO q1 hq1, hrecO q2 hq2]
          obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
          rw [hp1, hp2])
      rwa [card_product, card_univ, Fintype.card_prod, Fintype.card_bool,
        show (2 : ℕ) * 2 = 4 from rfl] at this
    have hc : (QO.card : ℝ) ≤ 4 * 2 ^ D := by
      have : ((QO.card : ℕ) : ℝ) ≤ ((QO.image (fun q =>
          T0.cen D (T0.leafLevel D q - 1) q)).card : ℝ) * 4 := by
        exact_mod_cast hcard
      linarith
    have h2D : (2 : ℝ) ^ D * 2 ^ (-D) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 / 12 * (2 : ℝ) ^ (-D) by positivity)
    have e : (4 : ℝ) * 2 ^ D * (1 / 12 * 2 ^ (-D)) = 1 / 3 := by linear_combination (1 / 3 : ℝ) *
        h2D
    linarith
  have hS : ∑ q ∈ (Q.filter fun q => ¬ (m q ≤ 2 ^ (-D) ∧ 2 ^ (-(π.Cc * D)) ≤ m q)).filter
      (fun q => ¬ m q ≤ 2 ^ (-D)), wsel π.Cc π.b0 D (m q) ≤ 1 / 6 := by
    set QS := (Q.filter fun q => ¬ (m q ≤ 2 ^ (-D) ∧ 2 ^ (-(π.Cc * D)) ≤ m q)).filter
      (fun q => ¬ m q ≤ 2 ^ (-D)) with hQS
    have hval : ∀ q ∈ QS, wsel π.Cc π.b0 D (m q) = 1 / 6 := fun q hq => by
      have h1 := mem_filter.1 hq
      have h2 := mem_filter.1 h1.1
      unfold wsel; rw [ite_eq_right h2.2, ite_eq_right h1.2]
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
    have hrecS : ∀ q ∈ QS,
        π.selRec (π.RecF l) l h c v q.val ⟨q.property, hg0.2⟩ = π.recSingle h c v := by
      intro q hq
      have h1 := mem_filter.1 hq
      have h2 := mem_filter.1 h1.1
      unfold Proc.selRec
      rw [ite_eq_right (show ¬ π.Reg (π.RecF l) l h c v q.val ⟨q.property, hg0.2⟩ from h2.2),
        ite_eq_right (show ¬ π.lmass (π.RecF l) l h c v q.val ⟨q.property, hg0.2⟩ ≤
            2 ^ (-π.scale l h) from h1.2)]
      rfl
    have hc : QS.card ≤ 1 := by
      apply card_le_one.2
      intro a ha b hb
      apply hinj (mem_filter.1 (mem_filter.1 ha).1).1 (mem_filter.1 (mem_filter.1 hb).1).1
      change π.selRec (π.RecF l) l h c v a.val ⟨a.property, hg0.2⟩ =
        π.selRec (π.RecF l) l h c v b.val ⟨b.property, hg0.2⟩
      rw [hrecS a ha, hrecS b hb]
    have : (QS.card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  linarith

open Classical in
theorem wZ_children (hH : π.Hyp) (hδ : 0 < π.δK) (hC : 1 ≤ π.Cc) (l : ℕ) (g : Φ) (T : Finset Φ)
    (hT : ∀ g' ∈ T, π.model.toFilt.obs (3 * l + 2) g' = π.model.toFilt.obs (3 * l + 2) g)
    (hinj : Set.InjOn (π.model.toFilt.obs (3 * l + 2 + 1)) T) :
    ∑ g' ∈ T, wZ hH l g' ≤ 1 := by
  have hg0 := Proc.good_of_flag hH l g
  have hnode : ∀ g' ∈ T, π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
      π.vOf l g' = π.vOf l g := fun g' hg' => (π.obs32_eq l g' g).1 (hT g' hg')
  have hrinj : Set.InjOn (π.recOf l) T := by
    intro a ha b hb hab
    apply hinj ha hb
    change π.obs (3 * l + 2 + 1) a = π.obs (3 * l + 2 + 1) b
    rw [show 3 * l + 2 + 1 = 3 * (l + 1) by ring]
    apply (π.obs3_eq (l + 1) a b).2
    rw [π.hist_succ, π.hist_succ, hab, (hnode a ha).1, (hnode a ha).2.1, (hnode b hb).1,
      (hnode b hb).2.1]
  have hmem : ∀ g' ∈ T, π.P g' ∈ π.locSet (π.hist l g) (π.cOf l g) (π.vOf l g) := by
    intro g' hg'
    have := (Proc.good_of_flag hH l g').1
    obtain ⟨h1, h2, h3⟩ := hnode g' hg'
    rwa [h1, h2, h3] at this
  let ptq : Φ → {q // q ∈ π.locSet (π.hist l g) (π.cOf l g) (π.vOf l g)} := fun g' =>
    if hp : π.P g' ∈ π.locSet (π.hist l g) (π.cOf l g) (π.vOf l g) then ⟨π.P g', hp⟩
    else ⟨π.P g, hg0.1⟩
  have hptq : ∀ g' (hg' : g' ∈ T), ptq g' = ⟨π.P g', hmem g' hg'⟩ := fun g' hg' =>
    dite_eq_left (hmem g' hg')
  have hrec : ∀ g' ∈ T, π.selected l g' → π.recOf l g' =
      π.selRec (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (ptq g').val ⟨(ptq g').property,
          hg0.2⟩ := by
    intro g' hg' hs
    rw [hptq g' hg', Proc.recOf_sel hH l g' hs]
    obtain ⟨h1, h2, h3⟩ := hnode g' hg'
    exact π.selRec_congr (π.RecF l) l (Proc.good_of_flag hH l g') ⟨hmem g' hg', hg0.2⟩ h1 h2 h3
  have hw : ∀ g' ∈ T, π.selected l g' → wZ hH l g' =
      wq π l (π.hist l g) (π.cOf l g) (π.vOf l g) (ptq g').val ⟨(ptq g').property, hg0.2⟩ := by
    intro g' hg' hs
    have e0 : wZ hH l g' = wq π l (π.hist l g') (π.cOf l g') (π.vOf l g') (π.P g')
        (Proc.good_of_flag hH l g') := by
      unfold wZ; rw [ite_eq_left hs]; rfl
    rw [e0, hptq g' hg']
    obtain ⟨h1, h2, h3⟩ := hnode g' hg'
    exact wq_congr _ _ h1 h2 h3
  rw [← sum_filter_add_sum_filter_not T (fun g' => π.selected l g')]
  have hU : ∑ g' ∈ T.filter (fun g' => ¬ π.selected l g'), wZ hH l g' ≤ 1 / 6 := by
    have hc : (T.filter (fun g' => ¬ π.selected l g')).card ≤ 1 := by
      apply card_le_one.2
      intro a ha b hb
      rw [mem_filter] at ha hb
      apply hrinj ha.1 hb.1
      rw [π.recOf_unsel l a ha.2, π.recOf_unsel l b hb.2, (hnode a ha.1).1, (hnode a ha.1).2.1,
        (hnode a ha.1).2.2, (hnode b hb.1).1, (hnode b hb.1).2.1, (hnode b hb.1).2.2]
    have e : ∀ g' ∈ T.filter (fun g' => ¬ π.selected l g'), wZ hH l g' = 1 / 6 := fun g' hg' => by
      unfold wZ; rw [ite_eq_right (mem_filter.1 hg').2]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
    have : ((T.filter (fun g' => ¬ π.selected l g')).card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  have hS : ∑ g' ∈ T.filter (fun g' => π.selected l g'), wZ hH l g' ≤ 5 / 6 := by
    have hinjp : Set.InjOn ptq (T.filter (fun g' => π.selected l g')) := by
      intro a ha b hb hab
      have ha' := mem_filter.1 ha
      have hb' := mem_filter.1 hb
      apply hrinj ha'.1 hb'.1
      rw [hrec a ha'.1 ha'.2, hrec b hb'.1 hb'.2]
      simp only [hab]
    rw [sum_congr rfl fun g' hg' => hw g' (mem_filter.1 hg').1 (mem_filter.1 hg').2]
    rw [← sum_image (f := fun q : {q // q ∈ π.locSet (π.hist l g) (π.cOf l g) (π.vOf l g)} =>
      wq π l (π.hist l g) (π.cOf l g) (π.vOf l g) q.val ⟨q.property, hg0.2⟩) hinjp]
    apply sum_wq_le l _ _ _ (π.P g) hg0 (π.Dsc_nonneg hδ.le l g) hC
    intro q1 hq1 q2 hq2 hq
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hq1
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hq2
    have ha' := mem_filter.1 ha
    have hb' := mem_filter.1 hb
    have : π.recOf l a = π.recOf l b := by
      rw [hrec a ha'.1 ha'.2, hrec b hb'.1 hb'.2]; exact hq
    rw [hrinj ha'.1 hb'.1 this]
  linarith

open Classical in
theorem wZ_node (hH : π.Hyp) (hδ : 0 < π.δK) (hC : 1 ≤ π.Cc) (l : ℕ) (g : Φ) :
    π.model.toFilt.nodeSum (3 * l + 2) (wZ hH l) g ≤ 1 :=
  π.model.toFilt.nodeSum_le_of_children (3 * l + 2) (wZ hH l) (fun g => (wZ_pos hH l g).le)
    (fun g g' hgg => wZ_meas hH l g g' hgg) g 1
    (fun T hT hinj => wZ_children hH hδ hC l g T hT hinj)

open Classical in
theorem neg_logb_wZ_le (hH : π.Hyp) (hδ : 0 < π.δK) (l : ℕ) (g : Φ) :
    -Real.logb 2 (wZ hH l g) ≤
      (if Proc.Regular hH l g then -Real.logb 2 (Proc.leafMass hH l g) else 0) +
        (if Proc.Over hH l g then π.Dsc l g else 0) + (Real.logb 2 12 + 2 * π.b0) := by
  have hl3 : Real.logb 2 3 ≤ Real.logb 2 12 :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hl6 : Real.logb 2 6 ≤ Real.logb 2 12 :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hb0 : (0 : ℝ) ≤ π.b0 := Nat.cast_nonneg _
  have hD0 := π.Dsc_nonneg hδ.le l g
  have h6 : -Real.logb 2 (1 / 6) = Real.logb 2 6 := by rw [one_div, Real.logb_inv, neg_neg]
  unfold wZ
  by_cases hs : π.selected l g
  · rw [ite_eq_left hs]
    unfold wsel
    by_cases h1 : Proc.leafMass hH l g ≤ 2 ^ (-π.Dsc l g) ∧
        2 ^ (-(π.Cc * π.Dsc l g)) ≤ Proc.leafMass hH l g
    · have hr : Proc.Regular hH l g := ⟨hs, h1⟩
      have ho : ¬ Proc.Over hH l g := fun ho => absurd h1.2 (not_le.2 ho.2.2)
      rw [ite_eq_left h1, ite_eq_left hr, ite_eq_right ho]
      have hlm : 0 < Proc.leafMass hH l g :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) h1.2
      have h2p : 0 < (2 : ℝ) ^ (-(2 * (π.b0 : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
      rw [Real.logb_mul (mul_pos (by norm_num) h2p).ne' hlm.ne',
        Real.logb_mul (by norm_num) h2p.ne', one_div, Real.logb_inv,
        Real.logb_rpow (by norm_num) (by norm_num)]
      linarith
    · have hr : ¬ Proc.Regular hH l g := fun hr => h1 hr.2
      by_cases h2 : Proc.leafMass hH l g ≤ 2 ^ (-π.Dsc l g)
      · have ho : Proc.Over hH l g := ⟨hs, h2, not_le.1 fun h => h1 ⟨h2, h⟩⟩
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hr, ite_eq_left ho]
        have h2p : 0 < (2 : ℝ) ^ (-π.Dsc l g) := Real.rpow_pos_of_pos (by norm_num) _
        rw [Real.logb_mul (by norm_num) h2p.ne', one_div, Real.logb_inv,
          Real.logb_rpow (by norm_num) (by norm_num)]
        linarith
      · have ho : ¬ Proc.Over hH l g := fun ho => h2 ho.2.1
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hr, ite_eq_right ho, h6]
        linarith
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs (Regular_sel hH h)),
      ite_eq_right (fun h => hs (Over_sel hH h)),
      h6]
    linarith
open Classical in
theorem eq5_6 (hH : π.Hyp) (hδ : 0 < π.δK) (hC : 1 ≤ π.Cc) (n : ℕ) :
    Ez π n ≤ Msum hH n + Dover hH n + n * (Real.logb 2 12 + 2 * π.b0) := by
  have h := π.model.seg_expect 2 (by norm_num) (wZ hH) (fun l g => (wZ_pos hH l g).le)
    (fun l g g' hgg => wZ_meas hH l g g' hgg) (fun l g => wZ_node hH hδ hC l g) π.μ_pos
    (wZ_pos hH) n
  have key : ∀ g, ∑ l ∈ range n, Real.logb 2 (wZ hH l g / π.model.toFilt.cond (3 * l + 2) g) =
      ∑ l ∈ range n, Real.logb 2 (wZ hH l g) + π.model.z n g := by
    intro g
    unfold Rectangles.SegModel.z Rectangles.SegModel.zl Rectangles.Filt.info
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [Real.logb_div (wZ_pos hH l g).ne' (π.model.toFilt.cond_pos _ (π.μ_pos g)).ne']
    ring
  have e : Ex π (fun g => ∑ l ∈ range n, Real.logb 2 (wZ hH l g) + π.model.z n g) ≤ 0 := by
    unfold Ex
    rw [← sum_congr rfl fun g _ => congrArg (π.μ g * ·) (key g)]
    exact h
  rw [Ex_add] at e
  have hneg : Ex π (fun g => -∑ l ∈ range n, Real.logb 2 (wZ hH l g)) =
      -Ex π (fun g => ∑ l ∈ range n, Real.logb 2 (wZ hH l g)) := by
    unfold Ex; rw [← sum_neg_distrib]; exact sum_congr rfl fun g _ => by ring
  have hc : Ex π (fun g => -∑ l ∈ range n, Real.logb 2 (wZ hH l g)) ≤
      Msum hH n + Dover hH n + n * (Real.logb 2 12 + 2 * π.b0) := by
    calc Ex π (fun g => -∑ l ∈ range n, Real.logb 2 (wZ hH l g))
        ≤ Ex π (fun g => (∑ l ∈ range n,
            (if Proc.Regular hH l g then -Real.logb 2 (Proc.leafMass hH l g) else 0)) +
          (∑ l ∈ range n, (if Proc.Over hH l g then π.Dsc l g else 0)) +
            n * (Real.logb 2 12 + 2 * π.b0)) := by
          refine Ex_mono π fun g => ?_
          rw [← sum_neg_distrib]
          have := sum_le_sum fun l (_ : l ∈ range n) => neg_logb_wZ_le hH hδ l g
          rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this
          exact this
      _ = Msum hH n + Dover hH n + n * (Real.logb 2 12 + 2 * π.b0) := by
          rw [Ex_add, Ex_add, Ex_const]; rfl
  unfold Ez
  linarith

end Eq5_6

section Single

variable {π : Proc N Φ C}

open Classical in
theorem ell_le (n : ℕ) (g : Φ) : π.model.ell n g ≤ -Real.logb 2 (π.μ g) := by
  unfold Rectangles.SegModel.ell
  have h1 : π.μ g ≤ π.model.toFilt.am (3 * n) g :=
    Rectangles.le_atomMass (fun g => (π.μ_pos g).le) _ g
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (π.μ_pos g) h1
  linarith

open Classical in
theorem single_exc (hH : π.Hyp) (hδ : 0 < π.δK) {n l : ℕ} (hl : l < n) {g : Φ}
    (hs : Proc.HeavySingle hH l g) {a2L : ℝ}
    (hpt : ∀ p, (∑ g' ∈ univ.filter (fun g' => π.P g' = p), π.μ g') * 2 ^ a2L ≤ 2 ^ (-π.δK)) :
    a2L < π.model.ell n g := by
  by_contra hle
  rw [not_lt] at hle
  set T := Proc.treeOf hH l g
  set pt := Proc.ptOf hH l g
  set D := π.Dsc l g
  have hstop := Rectangles.Tree.stops_leafLevel (T := T) D pt
  have hmass : 2 ^ (-D) < T.mass (T.leafLevel D pt) pt := hs.2
  have hcard : (T.node (T.leafLevel D pt) pt).card ≤ 1 := by
    rcases hstop with h | h
    · exact absurd h (not_le.2 hmass)
    · exact h
  have hnode : T.node (T.leafLevel D pt) pt = {pt} :=
    eq_singleton_iff_unique_mem.2 ⟨Rectangles.Tree.self_mem_node _ pt, fun x hx =>
      card_le_one.1 hcard x hx pt (Rectangles.Tree.self_mem_node _ pt)⟩
  have hσ : T.mass (T.leafLevel D pt) pt = T.σ pt := by
    unfold Rectangles.Tree.mass; rw [hnode, sum_singleton]
  rw [hσ, Proc.sigmaE_eq hH l g hs.1 pt] at hmass
  set A := π.atom l g
  have hsub : univ.filter (fun g' => π.model.toFilt.obs (3 * n) g' = π.model.toFilt.obs (3 * n) g)
      ⊆ A := by
    intro g' hg'
    have he : π.model.toFilt.obs (3 * n) g' = π.model.toFilt.obs (3 * n) g := (mem_filter.1 hg').2
    have h3 : π.model.toFilt.obs (3 * l + 2 + 1) g' = π.model.toFilt.obs (3 * l + 2 + 1) g :=
      π.model.toFilt.obs_le (by omega) he
    have h2 : π.model.toFilt.obs (3 * l + 2) g' = π.model.toFilt.obs (3 * l + 2) g :=
      π.model.toFilt.obs_succ _ _ _ h3
    have hh : π.hist (l + 1) g' = π.hist (l + 1) g := by
      apply (π.obs3_eq (l + 1) g' g).1
      rw [show 3 * (l + 1) = 3 * l + 2 + 1 by ring]
      exact h3
    obtain ⟨-, -, e⟩ := π.hist_succ_inj hh
    have hsel : π.selected l g' := by
      rw [← recOf_sel_iff hH, e, recOf_sel_iff hH]; exact hs.1
    exact (π.mem_atom l g g').2 ⟨h2, hsel⟩
  have hA : π.model.toFilt.am (3 * n) g ≤ ∑ g' ∈ A, π.μ g' :=
    sum_le_sum_of_subset_of_nonneg hsub (fun g' _ _ => (π.μ_pos g').le)
  have ham : 0 < π.model.toFilt.am (3 * n) g := π.model.toFilt.am_pos _ (π.μ_pos g)
  have hAp : 0 < ∑ g' ∈ A, π.μ g' := lt_of_lt_of_le ham hA
  have h2am : (2 : ℝ) ^ (-a2L) ≤ π.model.toFilt.am (3 * n) g := by
    have : -a2L ≤ Real.logb 2 (π.model.toFilt.am (3 * n) g) := by
      unfold Rectangles.SegModel.ell at hle; linarith
    calc (2 : ℝ) ^ (-a2L) ≤ 2 ^ Real.logb 2 (π.model.toFilt.am (3 * n) g) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) this
      _ = _ := Real.rpow_logb (by norm_num) (by norm_num) ham
  set μP := ∑ g' ∈ univ.filter (fun g' => π.P g' = π.P g), π.μ g'
  have hnum : ∑ g' ∈ A.filter (fun g' => π.P g' = pt.val), π.μ g' ≤ μP :=
    sum_le_sum_of_subset_of_nonneg (fun g' hg' => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg').2⟩)
      (fun g' _ _ => (π.μ_pos g').le)
  have hpt' := hpt (π.P g)
  have hD : (2 : ℝ) ^ (-π.δK) ≤ 2 ^ (-D) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [π.Dsc_le hδ l g])
  have h2pos : (0 : ℝ) < 2 ^ a2L := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : (2 : ℝ) ^ a2L * 2 ^ (-a2L) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hle1 : (∑ g' ∈ A.filter (fun g' => π.P g' = pt.val), π.μ g') / ∑ g' ∈ A, π.μ g' ≤
      μP * 2 ^ a2L := by
    rw [div_le_iff₀ hAp]
    have hμP : 0 ≤ μP := sum_nonneg fun g' _ => (π.μ_pos g').le
    calc ∑ g' ∈ A.filter (fun g' => π.P g' = pt.val), π.μ g' ≤ μP := hnum
      _ = μP * 2 ^ a2L * 2 ^ (-a2L) := by rw [mul_assoc, hinv, mul_one]
      _ ≤ μP * 2 ^ a2L * ∑ g' ∈ A, π.μ g' :=
          mul_le_mul_of_nonneg_left (h2am.trans hA) (mul_nonneg hμP h2pos.le)
  linarith

open Classical in
theorem Nsing_le (hH : π.Hyp) (hδ : 0 < π.δK) (n : ℕ) (a0 L : ℝ)
    (hpt : ∀ p, (∑ g' ∈ univ.filter (fun g' => π.P g' = p), π.μ g') *
      2 ^ ((1 - (1 - a0) / 2) * L) ≤ 2 ^ (-π.δK)) :
    Nsing hH n ≤ n * Pexc π n a0 L := by
  have hpt' : ∀ g, ∑ l ∈ range n, (if Proc.HeavySingle hH l g then (1 : ℝ) else 0) ≤
      n * (if (1 - (1 - a0) / 2) * L < π.model.ell n g then (1 : ℝ) else 0) := by
    intro g
    by_cases he : (1 - (1 - a0) / 2) * L < π.model.ell n g
    · rw [ite_eq_left he, mul_one]
      calc ∑ l ∈ range n, (if Proc.HeavySingle hH l g then (1 : ℝ) else 0)
          ≤ ∑ l ∈ range n, (1 : ℝ) := sum_le_sum fun l _ => by split_ifs <;> norm_num
        _ = n := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right he, mul_zero]
      refine le_of_eq (sum_eq_zero fun l hl => ?_)
      rw [ite_eq_right]
      intro hs
      exact he (single_exc hH hδ (mem_range.1 hl) hs hpt)
  calc Nsing hH n ≤ Ex π (fun g => n * (if (1 - (1 - a0) / 2) * L < π.model.ell n g then
        (1 : ℝ) else 0)) := Ex_mono π hpt'
    _ = n * Pexc π n a0 L := by
        rw [Ex_smul]
        unfold Ex Pexc
        congr 1
        rw [sum_filter]
        exact sum_congr rfl fun g _ => by rw [mul_ite, mul_one, mul_zero]

open Classical in
omit [DecidableEq C] in
theorem Nsel_le (n : ℕ) (π : Proc N Φ C) : Nsel π n ≤ n := by
  calc Nsel π n ≤ Ex π (fun _ => (n : ℝ)) := Ex_mono π fun g => by
        calc ∑ l ∈ range n, (if π.selected l g then (1 : ℝ) else 0) ≤ ∑ l ∈ range n, (1 : ℝ) :=
              sum_le_sum fun l _ => by split_ifs <;> norm_num
          _ = n := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    _ = n := Ex_const π _
end Single

section Avg

variable {Θ : Type} [Fintype Θ] (w : Θ → ℝ)

open Classical in
/-- The sum over `θ` of `w θ * f θ`. -/
def avg (f : Θ → ℝ) : ℝ := ∑ θ, w θ * f θ

variable {w}

open Classical in
theorem avg_mono (hw : ∀ θ, 0 ≤ w θ) {f f' : Θ → ℝ} (h : ∀ θ, f θ ≤ f' θ) :
    avg w f ≤ avg w f' :=
  sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h θ) (hw θ)

open Classical in
theorem avg_add (f f' : Θ → ℝ) : avg w (fun θ => f θ + f' θ) = avg w f + avg w f' := by
  unfold avg; rw [← sum_add_distrib]; exact sum_congr rfl fun θ _ => mul_add _ _ _

open Classical in
theorem avg_sub (f f' : Θ → ℝ) : avg w (fun θ => f θ - f' θ) = avg w f - avg w f' := by
  unfold avg; rw [← sum_sub_distrib]; exact sum_congr rfl fun θ _ => mul_sub _ _ _

open Classical in
theorem avg_const (hw1 : ∑ θ, w θ = 1) (c : ℝ) : avg w (fun _ => c) = c := by
  unfold avg; rw [← sum_mul, hw1, one_mul]

open Classical in
theorem avg_smul (a : ℝ) (f : Θ → ℝ) : avg w (fun θ => a * f θ) = a * avg w f := by
  unfold avg; rw [mul_sum]; exact sum_congr rfl fun θ _ => by ring

open Classical in
theorem avg_nonneg (hw : ∀ θ, 0 ≤ w θ) {f : Θ → ℝ} (h : ∀ θ, 0 ≤ f θ) : 0 ≤ avg w f :=
  sum_nonneg fun θ _ => mul_nonneg (hw θ) (h θ)

variable {q Cq Cv C8 : ℝ}

open Classical in
/-- The err eq5 7 given by `E52 + (1 - d) * ellMax * (4 * (2 : ℝ) ^ (-s) + epsC43 / x)`. -/
def errorEq57 (d E52 ellMax s x epsC43 : ℝ) : ℝ :=
  E52 + (1 - d) * ellMax * (4 * (2 : ℝ) ^ (-s) + epsC43 / x)

open Classical in
/-- The err b given by `n * (|Real.logb 2 Cq| / q + |Real.logb 2 Cv| + |Real.logb 2 C8|)`. -/
def errB (q Cq Cv C8 : ℝ) (n : ℕ) : ℝ :=
  n * (|Real.logb 2 Cq| / q + |Real.logb 2 Cv| + |Real.logb 2 C8|)

open Classical in
theorem errB_nonneg (hq : 0 < q) (n : ℕ) : 0 ≤ errB q Cq Cv C8 n := by
  unfold errB; positivity

open Classical in
theorem eq5_8_le_errB (hq : 0 < q) (n : ℕ) :
    n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) ≤ errB q Cq Cv C8 n := by
  unfold errB
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have h1 : Real.logb 2 Cq / q ≤ |Real.logb 2 Cq| / q :=
    div_le_div_of_nonneg_right (le_abs_self _) hq.le
  linarith [le_abs_self (Real.logb 2 Cv), le_abs_self (Real.logb 2 C8)]

open Classical in
theorem err_eq5_7_nonneg {d E52 ellMax s x epsC43 : ℝ} (hd1 : d < 1) (hE52 : 0 ≤ E52)
    (hell : 0 ≤ ellMax) (hx : 0 < x) (heps : 0 ≤ epsC43) : 0 ≤
        errorEq57 d E52 ellMax s x epsC43 := by
  unfold errorEq57
  have : 0 < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
  have : 0 ≤ 1 - d := by linarith
  positivity

open Classical in
/-- The hyp eq5 7 data used by `Packing`, carrying `hH`, `hPa`, `hCq`, `hCv`, `hC8`. -/
structure HypEq5_7 (π : Θ → Proc N Φ C) (Pa : Params) (q Cq Cv C8 : ℝ) (n : ℕ)
    (d L E52 a0 epsC43 ellMax s x : ℝ) : Prop where
  hH : ∀ θ, (π θ).Hyp
  hPa : ∀ θ, (π θ).toParams = Pa
  hCq : 0 < Cq
  hCv : 0 < Cv
  hC8 : 0 < C8
  hq : 0 < q
  hδ : 0 < Pa.δK
  hC : 1 ≤ Pa.Cc
  hb : 1 ≤ Pa.b0
  h52 : ∀ θ, (π θ).R_eq5_2 d L E52
  hC43a : ∀ θ g, a0 * L ≤ (π θ).model.aSum n g
  hC43b : ∀ θ, EaSum (π θ) n ≤ a0 * L + epsC43
  hellMax : ∀ θ g, (π θ).model.ell n g ≤ ellMax
  hellMax0 : 0 ≤ ellMax
  hx : 0 < x
  hd0 : 0 ≤ d
  hd1 : d < 1
  hdq : 1 / q ≤ d
  hL : 0 < L
  ha0 : a0 < 1
  hE52 : 0 ≤ E52
  heps : 0 ≤ epsC43
  hc1 : x + 2 * s + n * (Pa.Cc * Pa.δK + 2 * ((Pa.b0 : ℝ) + 1)) ≤ (1 - a0) * L / 4
  hc2 : (d - 1 / q) * L + d * (n * (Pa.Cc * Pa.δK + 2 * ((Pa.b0 : ℝ) + 1)) + s) + E52
      + (n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) + (1 + 1 / q) * s)
      ≤ (1 - d) * ((1 - a0) * L / 4)

open Classical in
omit [DecidableEq C] [Fintype Θ] in
theorem HypEq5_7.Zc_eq {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} (hPa : ∀ θ, (π θ).toParams = Pa)
    (θ : Θ) : Zc (π θ) n = n * (Pa.Cc * Pa.δK + 2 * ((Pa.b0 : ℝ) + 1)) := by
  unfold Zc
  rw [show (π θ).Cc = Pa.Cc from congrArg Params.Cc (hPa θ),
    show (π θ).δK = Pa.δK from congrArg Params.δK (hPa θ),
    show (π θ).b0 = Pa.b0 from congrArg Params.b0 (hPa θ)]

open Classical in
omit [Fintype Θ] in
theorem HypEq5_7.path_end {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {d L E52 a0 epsC43 ellMax s
    x : ℝ}
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr) (θ : Θ) :
    Pexc (π θ) n a0 L ≤ 4 * (2 : ℝ) ^ (-s) + epsC43 / x ∧
      Erf (π θ) n ≤ d * Eell (π θ) n + E52 + (1 - d) * ellMax * Pexc (π θ) n a0 L := by
  have e1 : (π θ).Cc = Pa.Cc := congrArg Params.Cc (H.hPa θ)
  have e2 : (π θ).δK = Pa.δK := congrArg Params.δK (H.hPa θ)
  have e3 : (π θ).b0 = Pa.b0 := congrArg Params.b0 (H.hPa θ)
  have hZ := HypEq5_7.Zc_eq (n := n) H.hPa θ
  exact eq5_7 (H.hH θ) (R θ) (hR θ) H.hCq H.hCv H.hC8 H.hq (e2 ▸ H.hδ)
    (e1 ▸ H.hC) (e3 ▸ H.hb) n d L E52 (H.h52 θ) a0 epsC43 (H.hC43a θ) (H.hC43b θ) ellMax
    (H.hellMax θ) H.hellMax0 s x H.hx H.hd0 H.hd1 H.hdq H.hL H.ha0 (hZ ▸ H.hc1) (hZ ▸ H.hc2)

open Classical in
theorem avg_eq5_7 {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {d L E52 a0 epsC43 ellMax s x : ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr) :
    avg w (fun θ => Erf (π θ) n) ≤
      d * avg w (fun θ => Eell (π θ) n) + errorEq57 d E52 ellMax s x epsC43 := by
  have hθ : ∀ θ, Erf (π θ) n ≤ d * Eell (π θ) n + errorEq57 d E52 ellMax s x epsC43 := by
    intro θ
    obtain ⟨h1, h2⟩ := H.path_end R hR θ
    have hβ : 0 ≤ (1 - d) * ellMax := mul_nonneg (by linarith [H.hd1]) H.hellMax0
    have := mul_le_mul_of_nonneg_left h1 hβ
    unfold errorEq57
    linarith
  calc avg w (fun θ => Erf (π θ) n)
      ≤ avg w (fun θ => d * Eell (π θ) n + errorEq57 d E52 ellMax s x epsC43) := avg_mono hw hθ
    _ = _ := by rw [avg_add, avg_smul, avg_const hw1]

open Classical in
theorem avg_Pexc {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {d L E52 a0 epsC43 ellMax s x : ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr) :
    avg w (fun θ => Pexc (π θ) n a0 L) ≤ 4 * (2 : ℝ) ^ (-s) + epsC43 / x := by
  have := avg_mono hw fun θ => (H.path_end R hR θ).1
  rwa [avg_const hw1] at this

open Classical in
theorem avg_eq5_7' {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {d L E52 a0 epsC43 ellMax s x : ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr) :
    avg w (fun θ => Erf (π θ) n) ≤ d * (avg w (fun θ => Et (π θ) n) +
      avg w (fun θ => Ev (π θ) n) + avg w (fun θ => Ez (π θ) n)) +
        errorEq57 d E52 ellMax s x epsC43 := by
  have := avg_eq5_7 hw hw1 H R hR
  have e : avg w (fun θ => Eell (π θ) n) = avg w (fun θ => Et (π θ) n) +
      avg w (fun θ => Ev (π θ) n) + avg w (fun θ => Ez (π θ) n) := by
    rw [← avg_add, ← avg_add]
    unfold avg
    exact sum_congr rfl fun θ _ => congrArg (w θ * ·) (Eell_eq (π := π θ) n)
  rwa [e] at this

open Classical in
/-- The err eq5 6 given by `n * (Real.logb 2 12 + 2 * b0)`. -/
def errorEq56 (b0 : ℕ) (n : ℕ) : ℝ := n * (Real.logb 2 12 + 2 * b0)
open Classical in
theorem err_eq5_6_nonneg (b0 n : ℕ) : 0 ≤ errorEq56 b0 n := by
  unfold errorEq56
  have : 0 ≤ Real.logb 2 12 := Real.logb_nonneg (by norm_num) (by norm_num)
  positivity

open Classical in
theorem avg_eq5_6 {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {d L E52 a0 epsC43 ellMax s x : ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x) :
    avg w (fun θ => Ez (π θ) n) ≤ avg w (fun θ => Msum (H.hH θ) n) +
      avg w (fun θ => Dover (H.hH θ) n) + errorEq56 Pa.b0 n := by
  have h : ∀ θ, Ez (π θ) n ≤ Msum (H.hH θ) n + Dover (H.hH θ) n + errorEq56 Pa.b0 n := by
    intro θ
    have e1 : (π θ).Cc = Pa.Cc := congrArg Params.Cc (H.hPa θ)
    have e2 : (π θ).δK = Pa.δK := congrArg Params.δK (H.hPa θ)
    have e3 : (π θ).b0 = Pa.b0 := congrArg Params.b0 (H.hPa θ)
    have := eq5_6 (H.hH θ) (e2 ▸ H.hδ) (e1 ▸ H.hC) n
    rw [e3] at this
    exact this
  have := avg_mono hw h
  rwa [avg_add, avg_add, avg_const hw1] at this

open Classical in
theorem avg_Nsing {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {d L E52 a0 epsC43 ellMax s x : ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (hpt : ∀ θ p, (∑ g' ∈ univ.filter (fun g' => (π θ).P g' = p), (π θ).μ g') *
      2 ^ ((1 - (1 - a0) / 2) * L) ≤ 2 ^ (-Pa.δK)) :
    avg w (fun θ => Nsing (H.hH θ) n) ≤ n * (4 * (2 : ℝ) ^ (-s) + epsC43 / x) := by
  have e2 : ∀ θ, (π θ).δK = Pa.δK := fun θ => congrArg Params.δK (H.hPa θ)
  have h := avg_mono hw fun θ => Nsing_le (H.hH θ) ((e2 θ).symm ▸ H.hδ) n a0 L
    (fun p => (e2 θ).symm ▸ hpt θ p)
  rw [avg_smul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (avg_Pexc hw hw1 H R hR) (Nat.cast_nonneg n))

open Classical in
theorem eq5_9 {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {d L E52 a0 epsC43 ellMax s x : ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (C7 W : ℝ) (hC7 : 0 ≤ C7) (hW : 0 ≤ W)
    (hDsel : avg w (fun θ => Dsel (π θ) n) ≤ C7 * W) :
    avg w (fun θ => Ev (π θ) n) + avg w (fun θ => Ez (π θ) n) ≤
      (1 + 2 / (1 - d)) * (1 + 2 * C7) * (Pa.Cc * W + (d - 1 / q) * (a0 * L + epsC43) +
        errorEq56 Pa.b0 n + errB q Cq Cv C8 n + errorEq57 d E52 ellMax s x epsC43) := by
  have e1 : ∀ θ, (π θ).Cc = Pa.Cc := fun θ => congrArg Params.Cc (H.hPa θ)
  have e2 : ∀ θ, (π θ).δK = Pa.δK := fun θ => congrArg Params.δK (H.hPa θ)
  have hδ : ∀ θ, 0 < (π θ).δK := fun θ => (e2 θ).symm ▸ H.hδ
  have hlow : (1 / q) * avg w (fun θ => Et (π θ) n) + avg w (fun θ => Ev (π θ) n) -
      errB q Cq Cv C8 n ≤ avg w (fun θ => Erf (π θ) n) := by
    have h : ∀ θ, (1 / q) * Et (π θ) n + Ev (π θ) n - errB q Cq Cv C8 n ≤ Erf (π θ) n := by
      intro θ
      have := eq5_8 (R θ) (hR θ) H.hCq H.hCv H.hq H.hC8 n
      have := eq5_8_le_errB (Cq := Cq) (Cv := Cv) (C8 := C8) H.hq n
      linarith
    have := avg_mono hw h
    rwa [avg_sub, avg_add, avg_smul, avg_const hw1] at this
  have hup := avg_eq5_7' hw hw1 H R hR
  have hEt : avg w (fun θ => Et (π θ) n) ≤ a0 * L + epsC43 := by
    have := avg_mono hw (fun θ => (Et_le (π := π θ) n).trans (H.hC43b θ))
    rwa [avg_const hw1] at this
  have hM : avg w (fun θ => Msum (H.hH θ) n) ≤ Pa.Cc * C7 * W := by
    have h1 := avg_mono hw (fun θ => Msum_le (H.hH θ) (hδ θ) (by rw [e1]; linarith [H.hC]) n)
    simp only [e1] at h1
    rw [avg_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left hDsel (show 0 ≤ Pa.Cc by linarith [H.hC])
    linarith
  have hDd : avg w (fun θ => Dover (H.hH θ) n) ≤ C7 * W :=
    (avg_mono hw fun θ => Dover_le (H.hH θ) (hδ θ) n).trans hDsel
  exact LowerBound.eq5_9 d (1 / q) Pa.Cc C7 W (a0 * L + epsC43) _ _ _ _ _ _ (errB q Cq Cv C8 n)
    (errorEq57 d E52 ellMax s x epsC43) (errorEq56 Pa.b0 n) H.hd1 H.hdq H.hC hC7 hW
    (avg_nonneg hw fun θ => Et_nonneg (π := π θ) n) hEt
    (avg_nonneg hw fun θ => Ez_nonneg (π := π θ) n)
    (errB_nonneg H.hq n) (err_eq5_7_nonneg H.hd1 H.hE52 H.hellMax0 H.hx H.heps)
        (err_eq5_6_nonneg _ _)
    hlow hup (avg_eq5_6 hw hw1 H) hM hDd

open Classical in
theorem prop3_6 {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {d L E52 a0 epsC43 ellMax s x : ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (c10 G W eL61 e6_3 η1 η2 : ℝ)
    (hL61 : avg w (fun θ => Msum (H.hH θ) n) - avg w (fun θ => Hsum (H.hH θ) n) - eL61 ≤
      avg w (fun θ => Space (π θ) n))
    (hEq6_3 : (1 / q) * avg w (fun θ => Et (π θ) n) + c10 * Pa.Cc *
        avg w (fun θ => Dover (H.hH θ) n)
      - e6_3 ≤ avg w (fun θ => Ang (π θ) n))
    (hsel : G ≤ avg w (fun θ => Dsel (π θ) n))
    (hpt : ∀ θ p, (∑ g' ∈ univ.filter (fun g' => (π θ).P g' = p), (π θ).μ g') *
      2 ^ ((1 - (1 - a0) / 2) * L) ≤ 2 ^ (-Pa.δK))
    (hCbig : 1 ≤ c10 * Pa.Cc - d)
    (hq' : (d - 1 / q) * (a0 * L + epsC43) ≤ η1 * W)
    (herr : errorEq57 d E52 ellMax s x epsC43 + d * errorEq56 Pa.b0 n + eL61 + e6_3 + n *
        Real.logb 2 Cv ≤
      η2 * W) :
    (1 - d) * G - ((1 - d) * (Pa.δK * (n * (4 * (2 : ℝ) ^ (-s) + epsC43 / x))) +
      (η1 + η2) * W) ≤ avg w (fun θ => Hsum (H.hH θ) n) := by
  have e2 : ∀ θ, (π θ).δK = Pa.δK := fun θ => congrArg Params.δK (H.hPa θ)
  have hδ : ∀ θ, 0 < (π θ).δK := fun θ => (e2 θ).symm ▸ H.hδ
  have htele : avg w (fun θ => Ang (π θ) n) + avg w (fun θ => Vert (π θ) n) +
      avg w (fun θ => Space (π θ) n) ≤ avg w (fun θ => Erf (π θ) n) := by
    have := avg_mono hw fun θ => tele (R θ) (hR θ) n
    rwa [avg_add, avg_add] at this
  have hup := avg_eq5_7' hw hw1 H R hR
  have h54 : avg w (fun θ => Ev (π θ) n) - n * Real.logb 2 Cv ≤ avg w (fun θ => Vert (π θ) n) := by
    have := avg_mono hw fun θ => vert_ge (R θ) (hR θ) H.hCv n
    rwa [avg_sub, avg_const hw1] at this
  have h611 := LowerBound.eq6_5 d (1 / q) c10 Pa.Cc _ _ _ _ _ _ _ _ _ _
      (errorEq57 d E52 ellMax s x epsC43)
    (errorEq56 Pa.b0 n) eL61 e6_3 (n * Real.logb 2 Cv) H.hd0 htele hup
        (avg_eq5_6 hw hw1 H) hL61 hEq6_3 h54
  have hEt : avg w (fun θ => Et (π θ) n) ≤ a0 * L + epsC43 := by
    have := avg_mono hw (fun θ => (Et_le (π := π θ) n).trans (H.hC43b θ))
    rwa [avg_const hw1] at this
  have hat := avg_Nsing hw hw1 H R hR hpt
  have hMD : G - Pa.δK * (n * (4 * (2 : ℝ) ^ (-s) + epsC43 / x)) ≤
      avg w (fun θ => Msum (H.hH θ) n) + avg w (fun θ => Dover (H.hH θ) n) := by
    have h1 := avg_mono hw fun θ => sel_split (H.hH θ) (hδ θ) n
    simp only [e2] at h1
    rw [avg_add, avg_add, avg_smul] at h1
    have := mul_le_mul_of_nonneg_left hat H.hδ.le
    linarith
  exact LowerBound.prop3_6 d (1 / q) c10 Pa.Cc G W (a0 * L + epsC43) _ _ _ _ _ _ _ η1 η2 H.hd0 H.hd1
    H.hdq h611 hCbig (avg_nonneg hw fun θ => Dover_nonneg (H.hH θ) (hδ θ) n)
    (avg_nonneg hw fun θ => Ev_nonneg (π := π θ) n) hEt hMD hq' herr

open Classical in
theorem avg_Dsel_eq {π : Θ → Proc N Φ C} (I : Input N Φ C) (hI : ∀ θ, (π θ).toInput = I)
    (Dbar : ℝ) (hDbar : ∀ l g, avg w (fun θ => (π θ).Dsc l g) = Dbar) (θ0 : Θ) (n : ℕ) :
    avg w (fun θ => Dsel (π θ) n) = Dbar * Nsel (π θ0) n := by
  have hμ : ∀ θ, (π θ).μ = I.μ := fun θ => congrArg Input.μ (hI θ)
  have hs : ∀ θ l g, ((π θ).selected l g ↔
      I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) = true) := by
    intro θ l g
    change (π θ).toInput.sel (l + 1) ((π θ).toInput.P g)
      ((π θ).toInput.cell (l + 1) ((π θ).toInput.S g)) = true ↔ _
    rw [hI θ]
  have step : ∀ θ, Dsel (π θ) n = ∑ g, ∑ l ∈ range n, I.μ g *
      (if I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) = true then (π θ).Dsc l g else 0) := by
    intro θ
    unfold Dsel Ex
    refine sum_congr rfl fun g _ => ?_
    rw [hμ θ, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) = true
    · rw [ite_eq_left h, ite_eq_left ((hs θ l g).2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hs θ l g).1 h'))]
  unfold avg
  simp only [step, mul_sum]
  rw [sum_comm]
  unfold Nsel Ex
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, hμ θ0, mul_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) = true
  · simp only [ite_eq_left h, ite_eq_left ((hs θ0 l g).2 h)]
    have := hDbar l g
    unfold avg at this
    calc ∑ θ, w θ * (I.μ g * (π θ).Dsc l g) = I.μ g * ∑ θ, w θ * (π θ).Dsc l g := by
          rw [mul_sum]; exact sum_congr rfl fun θ _ => by ring
      _ = Dbar * (I.μ g * 1) := by rw [this]; ring
  · simp only [ite_eq_right h, ite_eq_right (fun h' => h ((hs θ0 l g).1 h')), mul_zero,
      sum_const_zero]

end Avg

end Packing
end Halving
