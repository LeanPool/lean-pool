/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Rectangles.Prob
public import LeanPool.PlanarHalvingLines.Rectangles.PathInfo
public import LeanPool.PlanarHalvingLines.Rectangles.Lemma5_4
public import LeanPool.PlanarHalvingLines.Rectangles.Grid
public import LeanPool.PlanarHalvingLines.Rectangles.Rules
public import LeanPool.PlanarHalvingLines.LowerBound

/-! # Observed cells and atoms of a segment -/

@[expose] public section

noncomputable section


namespace Halving
namespace Lemma63

open Finset Rectangles LowerBound

variable {Ω : Type*} [Fintype Ω] {K A : Type*} [DecidableEq K]
variable (M : SegModel Ω K A)

open Classical in
/--
The filtered set `univ.filter fun ω' => M.obs (3 * l) ω' = M.obs (3 * l) ω` used by
`Lemma6_3`.
-/
def hAt (l : ℕ) (ω : Ω) : Finset Ω := univ.filter fun ω' => M.obs (3 * l) ω' = M.obs (3 * l) ω

open Classical in
/-- The obs cell given by `{U : Finset Ω // U.Nonempty}`. -/
abbrev ObsCell (Ω : Type*) := {U : Finset Ω // U.Nonempty}

open Classical in
/--
The filtered set `⟨univ.filter fun ω' => M.obs (3 * l + 1) ω' = M.obs (3 * l + 1) ω, ⟨ω,
mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩` used by `Lemma6_3`.
-/
def jAt (l : ℕ) (ω : Ω) : ObsCell Ω :=
  ⟨univ.filter fun ω' => M.obs (3 * l + 1) ω' = M.obs (3 * l + 1) ω,
    ⟨ω, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩

open Classical in
theorem mem_hAt {l : ℕ} {ω ω' : Ω} : ω' ∈ hAt M l ω ↔ M.obs (3 * l) ω' = M.obs (3 * l) ω := by
  simp [hAt]

open Classical in
theorem mem_jAt {l : ℕ} {ω ω' : Ω} : ω' ∈ (jAt M l ω).val ↔ M.obs (3 * l + 1) ω' = M.obs (3 * l +
    1) ω := by
  simp [jAt]

open Classical in
theorem hAt_eq_iff {l : ℕ} {ω ω' : Ω} : hAt M l ω' = hAt M l ω ↔ M.obs (3 * l) ω' = M.obs (3 *
    l) ω := by
  constructor
  · intro h
    have : ω' ∈ hAt M l ω := h ▸ (mem_hAt M).2 rfl
    exact (mem_hAt M).1 this
  · intro h
    ext x
    rw [mem_hAt, mem_hAt, h]

open Classical in
/-- The h cell given by `⟨hAt M l ω, ⟨ω, (mem_hAt M).2 rfl⟩⟩`. -/
def hCell (l : ℕ) (ω : Ω) : ObsCell Ω :=
  ⟨hAt M l ω, ⟨ω, (mem_hAt M).2 rfl⟩⟩

open Classical in
theorem hCell_eq_iff {l : ℕ} {ω ω' : Ω} :
    hCell M l ω' = hCell M l ω ↔ M.obs (3 * l) ω' = M.obs (3 * l) ω :=
  Subtype.ext_iff.trans (hAt_eq_iff M)

open Classical in
theorem jAt_eq_iff {l : ℕ} {ω ω' : Ω} :
    jAt M l ω' = jAt M l ω ↔ M.obs (3 * l + 1) ω' = M.obs (3 * l + 1) ω := by
  constructor
  · intro h
    have : ω' ∈ (jAt M l ω).val := h ▸ (mem_jAt M).2 rfl
    exact (mem_jAt M).1 this
  · intro h
    apply Subtype.ext
    ext x
    rw [mem_jAt, mem_jAt, h]

open Classical in
omit [DecidableEq K] in
theorem obs_of_jAt {l : ℕ} {ω ω' : Ω} (h : M.obs (3 * l + 1) ω' = M.obs (3 * l + 1) ω) :
    M.obs (3 * l) ω' = M.obs (3 * l) ω :=
  M.obs_succ (3 * l) ω' ω h

open Classical in
theorem PH_hAt (l : ℕ) (ω : Ω) : PH M.μ (hCell M) l (hCell M l ω) = M.toFilt.am (3 * l) ω := by
  unfold PH Filt.am atomMass massOf
  apply sum_congr _ (fun _ _ => rfl)
  ext ω'
  simp only [mem_filter, mem_univ, true_and]
  exact hCell_eq_iff M

open Classical in
theorem PHJ_hAt (l : ℕ) (ω : Ω) :
    PHJ M.μ (hCell M) (jAt M) l (hCell M l ω) (jAt M l ω) = M.toFilt.am (3 * l + 1) ω := by
  unfold PHJ Filt.am atomMass massOf
  apply sum_congr _ (fun _ _ => rfl)
  ext ω'
  simp only [mem_filter, mem_univ, true_and]
  rw [hCell_eq_iff, jAt_eq_iff]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨obs_of_jAt M h, h⟩

open Classical in
theorem cpr_hAt (l : ℕ) (ω : Ω) :
    cpr M.μ (hCell M) (jAt M) l (hCell M l ω) (jAt M l ω) = M.toFilt.cond (3 * l) ω := by
  unfold cpr Filt.cond
  rw [PHJ_hAt, PH_hAt]

open Classical in
theorem tinfo_eq (l : ℕ) (ω : Ω) : tinfo M.μ (hCell M) (jAt M) l ω = M.tl l ω := by
  unfold tinfo SegModel.tl Filt.info
  rw [cpr_hAt]

open Classical in
theorem Etot_eq (n : ℕ) : Etot M.μ (hCell M) (jAt M) n = ∑ ω, M.μ ω * M.t n ω := by
  unfold Etot SegModel.t
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_congr rfl fun l _ => tinfo_eq M l ω]

open Classical in
theorem sum_PH_mul (l : ℕ) (G : ObsCell Ω → ℝ) :
    ∑ h, PH M.μ (hCell M) l h * G h = ∑ ω, M.μ ω * G (hCell M l ω) := by
  unfold PH
  simp only [sum_mul]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := hCell M l) (fun _ _ => mem_univ _)
    (fun ω => M.μ ω * G (hCell M l ω))]
  refine sum_congr rfl fun h _ => sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.1 hω).2]

open Classical in
/-- The existence condition `∃ ω ∈ h.val, P l ω`. -/
def liftP (P : ℕ → Ω → Prop) (l : ℕ) (h : ObsCell Ω) : Prop := ∃ ω ∈ h.val, P l ω

open Classical in
/-- The lift r given by `f l h.property.choose`. -/
def liftR (f : ℕ → Ω → ℝ) (l : ℕ) (h : ObsCell Ω) : ℝ :=
  f l h.property.choose

open Classical in
/-- The uniform condition `∀ l ω ω', M.obs (3 * l) ω = M.obs (3 * l) ω' → (P l ω ↔ P l ω')`. -/
def MeasP (P : ℕ → Ω → Prop) : Prop := ∀ l ω ω', M.obs (3 * l) ω = M.obs (3 * l) ω' →
    (P l ω ↔ P l ω')
open Classical in
/-- The uniform condition `∀ l ω ω', M.obs (3 * l) ω = M.obs (3 * l) ω' → f l ω = f l ω'`. -/
def MeasR (f : ℕ → Ω → ℝ) : Prop := ∀ l ω ω', M.obs (3 * l) ω = M.obs (3 * l) ω' → f l ω = f l ω'

variable {M}

open Classical in
theorem liftP_hAt {P : ℕ → Ω → Prop} (hP : MeasP M P) (l : ℕ) (ω : Ω) :
    liftP P l (hCell M l ω) ↔ P l ω := by
  constructor
  · rintro ⟨ω', hω', h⟩
    exact (hP l ω' ω ((mem_hAt M).1 hω')).1 h
  · intro h
    exact ⟨ω, (mem_hAt M).2 rfl, h⟩

open Classical in
theorem liftR_hAt {f : ℕ → Ω → ℝ} (hf : MeasR M f) (l : ℕ) (ω : Ω) :
    liftR f l (hCell M l ω) = f l ω := by
  exact hf l _ _ ((mem_hAt M).1 (hCell M l ω).property.choose_spec)

variable {q Cq Cv C8 : ℝ} (R : M.RData q Cq Cv C8)

open Classical in
/-- The r i given by `R.rr (3 * l) h.property.choose`. -/
def rI (l : ℕ) (h : ObsCell Ω) : ℝ := R.rr (3 * l) h.property.choose

open Classical in
/-- The r j given by `R.rr (3 * l + 1) j.property.choose`. -/
def rJ (l : ℕ) (_ : ObsCell Ω) (j : ObsCell Ω) : ℝ := R.rr (3 * l + 1) j.property.choose

open Classical in
theorem rI_hAt (l : ℕ) (ω : Ω) : rI R l (hCell M l ω) = R.rr (3 * l) ω :=
  R.meas _ _ _ ((mem_hAt M).1 (hCell M l ω).property.choose_spec)

open Classical in
theorem rJ_jAt (l : ℕ) (h : ObsCell Ω) (ω : Ω) : rJ R l h (jAt M l ω) = R.rr (3 * l + 1) ω :=
  R.meas _ _ _ ((mem_jAt M).1 (jAt M l ω).property.choose_spec)

open Classical in
omit [DecidableEq K] in
theorem rI_pos (l : ℕ) (h : ObsCell Ω) : 0 < rI R l h := R.pos _ _

open Classical in
omit [DecidableEq K] in
theorem rJ_pos (l : ℕ) (h j : ObsCell Ω) : 0 < rJ R l h j := R.pos _ _

open Classical in
theorem cst_hAt (l : ℕ) (ω : Ω) :
    cst (rI R) (rJ R) l (hCell M l ω) (jAt M l ω) = Real.logb 2 (R.rr (3 * l) ω / R.rr (3 * l +
        1) ω) := by
  unfold cst; rw [rI_hAt, rJ_jAt]

open Classical in
theorem AngCost_eq (n : ℕ) :
    AngCost M.μ (hCell M) (jAt M) (rI R) (rJ R) n =
      ∑ ω, M.μ ω * ∑ l ∈ range n, Real.logb 2 (R.rr (3 * l) ω / R.rr (3 * l + 1) ω) := by
  unfold AngCost
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_congr rfl fun l _ => cst_hAt R l ω]

open Classical in
theorem h_eq5_1_of_rdata (l : ℕ) (h : ObsCell Ω) (hpos : 0 < PH M.μ (hCell M) l h) :
    0 < rI R l h ∧ (∀ j, 0 ≤ rJ R l h j) ∧
      (∀ j, 0 < cpr M.μ (hCell M) (jAt M) l h j → 0 < rJ R l h j) ∧
      ∑ j with 0 < cpr M.μ (hCell M) (jAt M) l h j, rJ R l h j ^ q ≤ Cq * rI R l h ^ q := by
  refine ⟨rI_pos R l h, fun j => (rJ_pos R l h j).le, fun j _ => rJ_pos R l h j, ?_⟩
  obtain ⟨ω0, hω0, -⟩ : ∃ ω0 ∈ univ.filter (fun ω => hCell M l ω = h), 0 < M.μ ω0 := by
    by_contra hcon
    push Not at hcon
    have : PH M.μ (hCell M) l h ≤ 0 := sum_nonpos fun ω hω => hcon ω hω
    linarith
  have hh : hCell M l ω0 = h := (mem_filter.1 hω0).2
  subst hh
  set H := hCell M l ω0 with hH
  set Img := H.val.image (jAt M l) with hImg
  have hsub : (univ.filter fun j => 0 < cpr M.μ (hCell M) (jAt M) l H j) ⊆ Img := by
    intro j hj
    have hc := (mem_filter.1 hj).2
    unfold cpr at hc
    have hPHJ : 0 < PHJ M.μ (hCell M) (jAt M) l H j := by
      by_contra hn
      push Not at hn
      have : PHJ M.μ (hCell M) (jAt M) l H j / PH M.μ (hCell M) l H ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hn (PH_nonneg _ (fun ω => M.nonneg ω) l H)
      linarith
    obtain ⟨ω, hω, -⟩ : ∃ ω ∈ univ.filter (fun ω => hCell M l ω = H ∧ jAt M l ω = j),
        0 < M.μ ω := by
      by_contra hcon
      push Not at hcon
      have : PHJ M.μ (hCell M) (jAt M) l H j ≤ 0 := sum_nonpos fun ω hω => hcon ω hω
      linarith
    obtain ⟨h1, h2⟩ := (mem_filter.1 hω).2
    rw [hImg, mem_image]
    refine ⟨ω, ?_, h2⟩
    exact (mem_hAt M).2 ((hCell_eq_iff M).1 h1)
  have hle : ∑ j with 0 < cpr M.μ (hCell M) (jAt M) l H j, rJ R l H j ^ q ≤ ∑ j ∈ Img,
      rJ R l H j ^ q :=
    sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => Real.rpow_nonneg (rJ_pos R l H j).le q
  have hrep : ∀ j : Img, ∃ ω ∈ H.val, jAt M l ω = j.val := fun j => mem_image.mp j.property
  choose rep hmem heq using hrep
  have hinj : Function.Injective rep := by
    intro j1 j2 he
    apply Subtype.ext
    rw [← heq j1, ← heq j2, he]
  set Rs := univ.image rep with hRs
  have hsum : ∑ j ∈ Img, rJ R l H j ^ q = ∑ ω ∈ Rs, R.rr (3 * l + 1) ω ^ q := by
    rw [hRs, sum_image hinj.injOn, ← Finset.sum_coe_sort Img]
    refine sum_congr rfl fun j _ => ?_
    rw [← heq j, rJ_jAt]
  have hRobs : ∀ ω' ∈ Rs, M.obs (3 * l) ω' = M.obs (3 * l) ω0 := by
    intro ω' hω'
    obtain ⟨j, _, rfl⟩ := mem_image.1 hω'
    exact (mem_hAt M).1 (hmem j)
  have hRinj : Set.InjOn (M.obs (3 * l + 1)) Rs := by
    intro ω1 h1 ω2 h2 he
    obtain ⟨j1, _, rfl⟩ := mem_image.1 h1
    obtain ⟨j2, _, rfl⟩ := mem_image.1 h2
    have h : jAt M l (rep j1) = jAt M l (rep j2) := (jAt_eq_iff M).2 he
    rw [heq j1, heq j2] at h
    exact congrArg rep (Subtype.ext h)
  have h51 := R.ang_eq5_1 l ω0 Rs hRobs hRinj
  rw [rI_hAt]
  linarith

variable [DecidableEq A]

open Classical in
theorem eq6_3_seg (hq : 0 < q) (hCq : 1 ≤ Cq) (Lm : ℕ) (c3 c5 α c2 C Dmax ctK : ℝ)
    (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2) (hC : 0 ≤ C) (hDm0 : 0 ≤ Dmax)
    (hctK : 0 < ctK) (hthr : c2 * (C * Dmax / 2) < ctK / 6)
    (Dl : ℕ → Ω → ℝ) (hDmeas : MeasR M Dl) (hD0 : ∀ l ω, 0 ≤ Dl l ω) (hDmax : ∀ l ω, Dl l ω ≤ Dmax)
    (Oc good : ℕ → Ω → Prop) (hOmeas : MeasP M Oc) (hgmeas : MeasP M good) (eNG : ℝ)
    (hNG : ∑ ω, M.μ ω * ∑ l ∈ range Lm, (if Oc l ω ∧ ¬ good l ω then Dl l ω else 0) ≤ eNG)
    (hnext : ∀ ω, ∑ l ∈ range Lm, (if Oc l ω ∧ M.al l ω < ctK / 3 then (1 : ℝ) else 0) ≤ 1)
    (hgood : ∀ l < Lm, ∀ ω, 0 < M.μ ω → good l ω →
      ∃ (Fs : Finset Ω) (Y : Ω → ℝ),
        DispHyp (fun ω' => if ω' ∈ hAt M l ω then M.μ ω' / M.toFilt.am (3 * l) ω else 0) Fs Y α
          (C * Dl l ω / 2))
    (hL5 : ∀ l < Lm, ∀ ω, 0 < M.μ ω → good l ω →
      (∑ ω' ∈ hAt M l ω with (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < M.toFilt.cond (3 * l) ω',
          M.μ ω')
        ≤ α / 4 * M.toFilt.am (3 * l) ω →
      (1 / q) * (∑ ω' ∈ hAt M l ω, M.μ ω' * M.tl l ω')
        + (c3 * (C * Dl l ω / 2) - c5) * M.toFilt.am (3 * l) ω
        ≤ ∑ ω' ∈ hAt M l ω, M.μ ω' * Real.logb 2 (R.rr (3 * l) ω' / R.rr (3 * l + 1) ω')) :
    (1 / q) * (∑ ω, M.μ ω * M.t Lm ω) - Lm * ((1 / q) * Real.logb 2 Cq + c5)
        + c3 * ((C / 2) * (∑ ω, M.μ ω * ∑ l ∈ range Lm, (if Oc l ω then Dl l ω else 0)
            - eNG - Dmax * ((4 / α) * (1 + (6 / ctK) *
              ∑ ω, M.μ ω * ∑ l ∈ range Lm, max (M.al l ω - M.tl l ω) 0))))
      ≤ ∑ ω, M.μ ω * ∑ l ∈ range Lm, Real.logb 2 (R.rr (3 * l) ω / R.rr (3 * l + 1) ω) := by
  have hp : ∀ ω, 0 ≤ M.μ ω := fun ω => M.nonneg ω
  have hp1 : ∑ ω, M.μ ω ≤ 1 := M.total.le
  set F := hCell M with hF
  set J := jAt M with hJ
  set Dl' := liftR Dl with hDl'
  set Oc' := liftP Oc with hOc'
  set good' := liftP good with hgood'
  have hD0' : ∀ l h, 0 ≤ Dl' l h := fun l h => hD0 l h.property.choose
  have hDmax' : ∀ l h, Dl' l h ≤ Dmax := fun l h => hDmax l h.property.choose
  have hcellpt : ∀ l h, 0 < PH M.μ F l h → ∃ ω, 0 < M.μ ω ∧ F l ω = h := by
    intro l h hpos
    by_contra hcon
    push Not at hcon
    have : PH M.μ F l h ≤ 0 := by
      unfold PH
      refine sum_nonpos fun ω hω => ?_
      by_contra hn
      push Not at hn
      exact hcon ω hn (mem_filter.1 hω).2
    linarith
  have hNG' : ∑ l ∈ range Lm, ∑ h,
      (if Oc' l h ∧ ¬ good' l h then PH M.μ F l h * Dl' l h else 0) ≤ eNG := by
    have e : ∀ l, ∑ h, (if Oc' l h ∧ ¬ good' l h then PH M.μ F l h * Dl' l h else 0) =
        ∑ ω, M.μ ω * (if Oc l ω ∧ ¬ good l ω then Dl l ω else 0) := by
      intro l
      have := sum_PH_mul M l (fun h => if Oc' l h ∧ ¬ good' l h then Dl' l h else 0)
      rw [show (∑ h, (if Oc' l h ∧ ¬ good' l h then PH M.μ F l h * Dl' l h else 0)) =
          ∑ h, PH M.μ (hCell M) l h * (if Oc' l h ∧ ¬ good' l h then Dl' l h else 0) from
        sum_congr rfl fun h _ => by split_ifs <;> simp [hF], this]
      refine sum_congr rfl fun ω _ => ?_
      simp only [hOc', hgood', hDl', liftP_hAt hOmeas, liftP_hAt hgmeas, liftR_hAt hDmeas]
    rw [sum_congr rfl fun l _ => e l, sum_comm]
    refine le_trans (le_of_eq ?_) hNG
    exact sum_congr rfl fun ω _ => (mul_sum _ _ _).symm
  have hR : ∀ ω, ∑ l ∈ range Lm,
      (if Oc' l (F l ω) ∧ M.al l ω < ctK / 3 then (1 : ℝ) else 0) ≤ 1 := by
    intro ω
    refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) (hnext ω)
    have e : Oc' l (F l ω) ↔ Oc l ω := liftP_hAt hOmeas l ω
    by_cases h1 : Oc l ω ∧ M.al l ω < ctK / 3
    · rw [ite_eq_left ⟨e.2 h1.1, h1.2⟩, ite_eq_left h1]
    · rw [ite_eq_right (fun h => h1 ⟨e.1 h.1, h.2⟩), ite_eq_right h1]
  have h10 : ∀ l < Lm, ∀ h, 0 < PH M.μ F l h → 0 < rI R l h ∧ (∀ j, 0 ≤ rJ R l h j) ∧
      (∀ j, 0 < cpr M.μ F J l h j → 0 < rJ R l h j) ∧
      ∑ j with 0 < cpr M.μ F J l h j, rJ R l h j ^ q ≤ Cq * rI R l h ^ q :=
    fun l _ h hpos => h_eq5_1_of_rdata R l h hpos
  have hcondP : ∀ l ω, condP M.μ F l (F l ω) =
      fun ω' => if ω' ∈ hAt M l ω then M.μ ω' / M.toFilt.am (3 * l) ω else 0 := by
    intro l ω
    funext ω'
    unfold condP
    rw [PH_hAt]
    have : (F l ω' = F l ω) ↔ ω' ∈ hAt M l ω := by
      rw [hF, hCell_eq_iff, mem_hAt]
    by_cases h : ω' ∈ hAt M l ω
    · rw [ite_eq_left (this.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (this.1 h')), ite_eq_right h]
  have hgood2 : ∀ l < Lm, ∀ h, 0 < PH M.μ F l h → good' l h →
      DispAt M.μ F α (fun l h => C * Dl' l h / 2) l h := by
    intro l hl h hpos hg
    obtain ⟨ω, hω, rfl⟩ := hcellpt l h hpos
    have hg' : good l ω := (liftP_hAt hgmeas l ω).1 hg
    obtain ⟨Fs, Y, hD⟩ := hgood l hl ω hω hg'
    refine ⟨Fs, Y, ?_⟩
    rw [hcondP]
    change DispHyp _ Fs Y α (C * Dl' l (F l ω) / 2)
    rw [show Dl' l (F l ω) = Dl l ω from liftR_hAt hDmeas l ω]
    exact hD
  have hcs : ∀ l ω (G : ObsCell Ω → ℝ),
      ∑ ω' ∈ hAt M l ω, M.μ ω' * G (jAt M l ω') =
        M.toFilt.am (3 * l) ω * ∑ j, cpr M.μ F J l (F l ω) j * G j := by
    intro l ω G
    rw [← PH_hAt, ← cell_sum F J hp l (F l ω) G]
    apply sum_congr _ (fun _ _ => rfl)
    ext ω'
    simp only [mem_filter, mem_univ, true_and, hF]
    rw [hCell_eq_iff, mem_hAt]
  have hL52 : ∀ l < Lm, ∀ h, 0 < PH M.μ F l h → good' l h →
      DispAt M.μ F α (fun l h => C * Dl' l h / 2) l h →
      ¬ Bc M.μ F J α c2 (fun l h => C * Dl' l h / 2) l h →
      (1 / q) * Ent M.μ F J l h + c3 * (C * Dl' l h / 2) - c5 ≤
        ∑ j, cpr M.μ F J l h j * cst (rI R) (rJ R) l h j := by
    intro l hl h hpos hg _ hB
    obtain ⟨ω, hω, rfl⟩ := hcellpt l h hpos
    have hg' : good l ω := (liftP_hAt hgmeas l ω).1 hg
    have hDw : Dl' l (F l ω) = Dl l ω := liftR_hAt hDmeas l ω
    rw [hDw]
    have hPpos : 0 < M.toFilt.am (3 * l) ω := by rw [← PH_hAt]; exact hpos
    have hFω : ∀ ω' ∈ hAt M l ω, F l ω = F l ω' := fun ω' hω' => by
      rw [hF, hCell_eq_iff]; exact ((mem_hAt M).1 hω').symm
    have h57 : (∑ ω' ∈ hAt M l ω with (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < M.toFilt.cond (3 *
        l) ω',
        M.μ ω') ≤ α / 4 * M.toFilt.am (3 * l) ω := by
      unfold Bc at hB
      push Not at hB
      simp only [hDw] at hB
      have e := hcs l ω (fun j =>
        if (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < cpr M.μ F J l (F l ω) j then (1 : ℝ) else 0)
      have e2 : ∑ j, cpr M.μ F J l (F l ω) j *
          (if (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < cpr M.μ F J l (F l ω) j then (1 : ℝ) else 0) =
          ∑ j with (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < cpr M.μ F J l (F l ω) j,
            cpr M.μ F J l (F l ω) j := by
        rw [sum_filter]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
      have e3 : ∑ ω' ∈ hAt M l ω, M.μ ω' *
          (if (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < cpr M.μ F J l (F l ω) (jAt M l ω') then (1 : ℝ)
            else 0) =
          ∑ ω' ∈ hAt M l ω with (2 : ℝ) ^ (-(c2 * (C * Dl l ω / 2))) < M.toFilt.cond (3 * l) ω',
            M.μ ω' := by
        rw [sum_filter]
        refine sum_congr rfl fun ω' hω' => ?_
        rw [hFω ω' hω', hJ, cpr_hAt]
        split_ifs <;> simp
      rw [← e3, e, e2]
      have := mul_le_mul_of_nonneg_left hB hPpos.le
      linarith
    have h5 := hL5 l hl ω hω hg' h57
    have eEnt : ∑ ω' ∈ hAt M l ω, M.μ ω' * M.tl l ω' =
        M.toFilt.am (3 * l) ω * Ent M.μ F J l (F l ω) := by
      have := hcs l ω (fun j => -Real.logb 2 (cpr M.μ F J l (F l ω) j))
      rw [Ent, ← this]
      refine sum_congr rfl fun ω' hω' => ?_
      rw [hFω ω' hω', hJ, cpr_hAt]; rfl
    have eCost : ∑ ω' ∈ hAt M l ω, M.μ ω' * Real.logb 2 (R.rr (3 * l) ω' / R.rr (3 * l + 1) ω') =
        M.toFilt.am (3 * l) ω * ∑ j, cpr M.μ F J l (F l ω) j * cst (rI R) (rJ R) l (F l ω) j := by
      rw [← hcs l ω (fun j => cst (rI R) (rJ R) l (F l ω) j)]
      refine sum_congr rfl fun ω' hω' => ?_
      rw [hFω ω' hω', hF, cst_hAt]
    rw [eEnt, eCost] at h5
    have : M.toFilt.am (3 * l) ω * ((1 / q) * Ent M.μ F J l (F l ω) + c3 * (C * Dl l ω / 2) - c5) ≤
        M.toFilt.am (3 * l) ω * ∑ j, cpr M.μ F J l (F l ω) j * cst (rI R) (rJ R) l (F l ω) j := by
      nlinarith
    exact le_of_mul_le_mul_left this hPpos
  have main := eq6_3 F J (rI R) (rJ R) hp hp1 Lm q Cq c3 c5 α c2 C Dmax ctK hq hCq hc5 hc3 hα
    hc2 hC hDm0 hctK hthr Dl' hD0' hDmax' Oc' good' eNG hNG' (fun l ω => M.al l ω) hR h10 hgood2
    hL52
  rw [hF, hJ, Etot_eq, AngCost_eq] at main
  have eO : ∑ l ∈ range Lm, ∑ h, (if Oc' l h then PH M.μ (hCell M) l h * Dl' l h else 0) =
      ∑ ω, M.μ ω * ∑ l ∈ range Lm, (if Oc l ω then Dl l ω else 0) := by
    have e : ∀ l, ∑ h, (if Oc' l h then PH M.μ (hCell M) l h * Dl' l h else 0) =
        ∑ ω, M.μ ω * (if Oc l ω then Dl l ω else 0) := by
      intro l
      rw [show (∑ h, (if Oc' l h then PH M.μ (hCell M) l h * Dl' l h else 0)) =
          ∑ h, PH M.μ (hCell M) l h * (if Oc' l h then Dl' l h else 0) from
        sum_congr rfl fun h _ => by split_ifs <;> simp, sum_PH_mul M l]
      refine sum_congr rfl fun ω _ => ?_
      simp only [hOc', hDl', liftP_hAt hOmeas, liftR_hAt hDmeas]
    rw [sum_congr rfl fun l _ => e l, sum_comm]
    exact sum_congr rfl fun ω _ => (mul_sum _ _ _).symm
  have eT : ∑ ω, M.μ ω * ∑ l ∈ range Lm, max (M.al l ω - tinfo M.μ (hCell M) (jAt M) l ω) 0 =
      ∑ ω, M.μ ω * ∑ l ∈ range Lm, max (M.al l ω - M.tl l ω) 0 := by
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_congr rfl fun l _ => by rw [tinfo_eq]]
  rw [eO, eT] at main
  exact main

end Lemma63
end Halving
