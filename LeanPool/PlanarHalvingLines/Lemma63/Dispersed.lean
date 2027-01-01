/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Lemma63.Defs

/-! # Dispersed labels and separation of grid cells -/

@[expose] public section

noncomputable section


namespace Halving
namespace Lemma63

open Finset Process LowerBound

open Classical in
/-- The uniform condition on hyp good pos used in the lemma6 3 argument. -/
def HypGoodPos {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} (I : Input N Φ C) (α γ : ℝ) : Prop :=
  ∀ (l : ℕ) (p : Fin N) (c : C), I.sel (l + 1) p c = true →
    ∃ U1 U2 : Set ℝ, (∀ u ∈ U1, 0 ≤ u ∧ u ≤ 1) ∧ (∀ u ∈ U2, 0 ≤ u ∧ u ≤ 1) ∧
      (∀ u ∈ U1, ∀ v ∈ U2, γ ≤ |u - v|) ∧
      α * (∑ f ∈ univ.filter (fun f => I.P f = p ∧ I.cell (l + 1) (I.S f) = c), I.μ f) ≤
        ∑ f ∈ univ.filter (fun f => I.P f = p ∧ I.cell (l + 1) (I.S f) = c ∧
          (I.S f - I.sc c) / I.wc c ∈ U1), I.μ f ∧
      α * (∑ f ∈ univ.filter (fun f => I.P f = p ∧ I.cell (l + 1) (I.S f) = c), I.μ f) ≤
        ∑ f ∈ univ.filter (fun f => I.P f = p ∧ I.cell (l + 1) (I.S f) = c ∧
          (I.S f - I.sc c) / I.wc c ∈ U2), I.μ f

open Classical in
theorem floor_child {o W u : ℝ} (hW : 0 < W) (j : ℕ) (a : ℤ)
    (hu : ⌊(2 : ℝ) ^ j * (u - o) / W⌋ = a) :
    ⌊(2 : ℝ) ^ (j + 1) * (u - o) / W⌋ =
      if u < o + ((a : ℝ) + 1 / 2) * (W / 2 ^ j) then 2 * a else 2 * a + 1 := by
  rw [floor_cell_iff j hW, Set.mem_Ico] at hu
  obtain ⟨h1, h2⟩ := hu
  have hs : W / 2 ^ (j + 1) = W / 2 ^ j / 2 := by rw [pow_succ, div_div]
  have e1 : ((2 * a : ℤ) : ℝ) * (W / 2 ^ j / 2) = (a : ℝ) * (W / 2 ^ j) := by push_cast; ring
  have e2 : (((2 * a : ℤ) : ℝ) + 1) * (W / 2 ^ j / 2) = ((a : ℝ) + 1 / 2) * (W / 2 ^ j) := by
    push_cast; ring
  have e3 : ((2 * a + 1 : ℤ) : ℝ) * (W / 2 ^ j / 2) = ((a : ℝ) + 1 / 2) * (W / 2 ^ j) := by
    push_cast; ring
  have e4 : (((2 * a + 1 : ℤ) : ℝ) + 1) * (W / 2 ^ j / 2) = ((a : ℝ) + 1) * (W / 2 ^ j) := by
    push_cast; ring
  split_ifs with hlt
  · rw [floor_cell_iff (j + 1) hW, Set.mem_Ico, hs, e1, e2]
    exact ⟨h1, hlt⟩
  · rw [floor_cell_iff (j + 1) hW, Set.mem_Ico, hs, e3, e4]
    exact ⟨not_lt.1 hlt, h2⟩

open Classical in
theorem axis_sep {o W κ u u' : ℝ} (hW : 0 < W) (j : ℕ) (a : ℤ)
    (hu : ⌊(2 : ℝ) ^ j * (u - o) / W⌋ = a) (hu' : ⌊(2 : ℝ) ^ j * (u' - o) / W⌋ = a) :
    |u - u'| < W / 2 ^ j ∧
      (⌊(2 : ℝ) ^ (j + 1) * (u - o) / W⌋ ≠ ⌊(2 : ℝ) ^ (j + 1) * (u' - o) / W⌋ →
        κ * (W / 2 ^ j) < |u - (o + ((a : ℝ) + 1 / 2) * (W / 2 ^ j))| →
        κ * (W / 2 ^ j) < |u - u'|) := by
  have c1 := floor_child hW j a hu
  have c2 := floor_child hW j a hu'
  rw [floor_cell_iff j hW, Set.mem_Ico] at hu hu'
  have e : ((a : ℝ) + 1) * (W / 2 ^ j) = (a : ℝ) * (W / 2 ^ j) + W / 2 ^ j := by ring
  refine ⟨?_, fun hne hfar => ?_⟩
  · rw [abs_sub_lt_iff]
    constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
  · rw [c1, c2] at hne
    by_contra hle
    rw [not_lt] at hle
    by_cases h1 : u < o + ((a : ℝ) + 1 / 2) * (W / 2 ^ j)
    · by_cases h2 : u' < o + ((a : ℝ) + 1 / 2) * (W / 2 ^ j)
      · rw [ite_eq_left h1, ite_eq_left h2] at hne; exact hne rfl
      · rw [not_lt] at h2
        have : |u - (o + ((a : ℝ) + 1 / 2) * (W / 2 ^ j))| ≤ |u - u'| := by
          rw [abs_of_neg (show u - (o + ((a : ℝ) + 1 / 2) * (W / 2 ^ j)) < 0 by linarith),
            abs_of_nonpos (show u - u' ≤ 0 by linarith)]
          linarith
        linarith
    · rw [not_lt] at h1
      by_cases h2 : u' < o + ((a : ℝ) + 1 / 2) * (W / 2 ^ j)
      · have : |u - (o + ((a : ℝ) + 1 / 2) * (W / 2 ^ j))| ≤ |u - u'| := by
          rw [abs_of_nonneg (show 0 ≤ u - (o + ((a : ℝ) + 1 / 2) * (W / 2 ^ j)) by linarith),
            abs_of_pos (show 0 < u - u' by linarith)]
          linarith
        linarith
      · rw [ite_eq_right (not_lt.2 h1), ite_eq_right h2] at hne; exact hne rfl

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type}

open Classical in
theorem cellAt_far (π : Proc N Φ C) {l : ℕ} {h : C × List (SegRec N)} {c : C} {v : ℤ} {j : ℕ}
    {p p0 : Fin N} (hW : 0 < rootW h) (hHt : 0 < π.rootH h c)
    (hj : π.cellAt l h c v j p0 = π.cellAt l h c v j p)
    (hne : π.cellAt l h c v (j + 1) p0 ≠ π.cellAt l h c v (j + 1) p)
    (hfx : π.farX l h c v j p = true) (hfy : π.farY l h c v j p = true) :
    (π.κ * (rootW h / 2 ^ j) < |π.x p - π.x p0| ∨
        π.κ * (π.rootH h c / 2 ^ j) < |π.sy c p - π.sy c p0|) ∧
      |π.x p - π.x p0| < rootW h / 2 ^ j ∧ |π.sy c p - π.sy c p0| < π.rootH h c / 2 ^ j := by
  unfold Proc.farX at hfx
  unfold Proc.farY at hfy
  rw [decide_eq_true_eq] at hfx hfy
  have hx := axis_sep (o := π.rootX l h) (κ := π.κ) (u := π.x p) (u' := π.x p0) hW j
    (π.cellAt l h c v j p).1 rfl (congrArg Prod.fst hj)
  have hy := axis_sep (o := π.rootY l h c v) (κ := π.κ) (u := π.sy c p) (u' := π.sy c p0) hHt j
    (π.cellAt l h c v j p).2 rfl (congrArg Prod.snd hj)
  refine ⟨?_, hx.1, hy.1⟩
  by_cases h1 : (π.cellAt l h c v (j + 1) p).1 = (π.cellAt l h c v (j + 1) p0).1
  · have h2 : (π.cellAt l h c v (j + 1) p).2 ≠ (π.cellAt l h c v (j + 1) p0).2 :=
      fun h2 => hne (Prod.ext h1.symm h2.symm)
    exact Or.inr (hy.2 h2 hfy)
  · exact Or.inl (hx.2 h1 hfx)

open Classical in
theorem scaled_far {κ A w wc dx dy : ℝ} (hκ : 0 < κ) (hA : 1 ≤ A) (hw : 0 < w) (hwc : 0 < wc)
    (hfar : κ * w < |dx| ∨ κ * (A * wc * w) < |dy|) (hdx : |dx| < w) (hdy : |dy| < A * wc * w) :
    κ ≤ max |dx / w| |dy / (wc * w)| ∧ |dx / w| < 1 ∧ |dy / (wc * w)| < A := by
  have hww : 0 < wc * w := mul_pos hwc hw
  have eA : A * wc * w = A * (wc * w) := by ring
  rw [abs_div, abs_of_pos hw, abs_div, abs_of_pos hww]
  refine ⟨?_, by rw [div_lt_one hw]; exact hdx, by rw [div_lt_iff₀ hww]; linarith⟩
  rcases hfar with h | h
  · exact le_trans (by rw [le_div_iff₀ hw]; linarith) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hww]
    have h1 : κ * (wc * w) ≤ κ * (A * wc * w) := by
      rw [eA]
      calc κ * (wc * w) = (κ * (wc * w)) * 1 := by ring
        _ ≤ (κ * (wc * w)) * A := mul_le_mul_of_nonneg_left hA (by positivity)
        _ = κ * (A * (wc * w)) := by ring
    linarith

open Classical in
theorem Yof_eq (π : Proc N Φ C) (c : C) (p0 : Fin N) {w : ℝ} (hw : w ≠ 0) (hwc : π.wc c ≠ 0)
    (f : Φ) :
    Yof π (π.x p0) (π.y p0) f = π.wc c * w * ((π.S f - π.sc c) / π.wc c *
      ((π.x (π.P f) - π.x p0) / w) - (π.sy c (π.P f) - π.sy c p0) / (π.wc c * w)) := by
  unfold Yof Proc.sy
  field_simp; ring

variable [DecidableEq C]

open Classical in
theorem mem_class (π : Proc N Φ C) (l : ℕ) (g g' : Φ) :
    g' ∈ hAt π.model (l + 1) g ↔ π.hist (l + 1) g' = π.hist (l + 1) g :=
  (mem_hAt π.model).trans (π.obs3_eq (l + 1) g' g)

open Classical in
theorem class_fiber (π : Proc N Φ C) {l : ℕ} {g ω ω' : Φ}
    (hω : π.hist (l + 1) ω = π.hist (l + 1) g) (hP : π.P ω' = π.P ω) :
    π.hist (l + 1) ω' = π.hist (l + 1) g ↔ π.cell (l + 1) (π.S ω') = π.cOf l g := by
  constructor
  · intro h; exact congrArg Prod.fst h
  · intro h
    rw [← hω]
    have h2 : π.cell (l + 1) (π.S ω) = π.cOf l g := congrArg Prod.fst hω
    change (π.cell (l + 1) (π.S ω'), π.RecF (l + 1) (π.P ω') (π.cell (l + 1) (π.S ω'))) =
      (π.cell (l + 1) (π.S ω), π.RecF (l + 1) (π.P ω) (π.cell (l + 1) (π.S ω)))
    rw [h, h2, hP]

open Classical in
theorem recOf_sel_field (π : Proc N Φ C) (l : ℕ) (g : Φ) :
    (π.recOf l g).sel = π.sel (l + 1) (π.P g) (π.cOf l g) := by
  unfold Proc.recOf Proc.stepRec
  by_cases hs : π.sel (l + 1) (π.P g) (π.cOf l g) = true
  · rw [ite_eq_left hs]
    split_ifs with hg
    · unfold Proc.selRec
      split_ifs <;> exact hs.symm
    · exact hs.symm
  · rw [ite_eq_right hs]
    simp only [Bool.not_eq_true] at hs
    exact hs.symm

open Classical in
theorem class_basic (π : Proc N Φ C) {l : ℕ} {g ω : Φ} (hs : π.selected l g)
    (hω : π.hist (l + 1) ω = π.hist (l + 1) g) :
    π.selected l ω ∧ π.hist l ω = π.hist l g ∧ π.cOf l ω = π.cOf l g ∧
      π.vOf l ω = π.vOf l g ∧ π.recOf l ω = π.recOf l g := by
  obtain ⟨h1, h2, h3⟩ := π.hist_succ_inj hω
  refine ⟨?_, h1, h2, by rw [π.vOf_eq_rec, π.vOf_eq_rec, h3], h3⟩
  unfold Proc.selected
  rw [← recOf_sel_field, h3, recOf_sel_field]
  exact hs
open Classical in
/-- The disp cen data in the lemma6 3 construction. -/
def dispCen {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) : Fin N :=
  π.centre (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) (Proc.good_of_flag hH l g)

open Classical in
theorem class_tree (π : Proc N Φ C) (hH : π.Hyp) {l : ℕ} {g ω : Φ}
    (hO : Proc.Over hH l g)
    (hω : π.hist (l + 1) ω = π.hist (l + 1) g) (hp : π.P ω ∈ π.locOf l g) :
    (Proc.treeOf hH l g).mass ((Proc.treeOf hH l g).leafLevel (π.Dsc l g) ⟨π.P ω, hp⟩)
        ⟨π.P ω, hp⟩ < 2 ^ (-(π.Cc * π.Dsc l g)) ∧
      ((Proc.treeOf hH l g).cen (π.Dsc l g)
          ((Proc.treeOf hH l g).leafLevel (π.Dsc l g) ⟨π.P ω, hp⟩ - 1)
          ⟨π.P ω, hp⟩).val =
        dispCen hH l g ∧
      π.farX l (π.hist l g) (π.cOf l g) (π.vOf l g)
          ((Proc.treeOf hH l g).leafLevel (π.Dsc l g) ⟨π.P ω, hp⟩ - 1) (π.P ω) =
        π.farX l (π.hist l g) (π.cOf l g) (π.vOf l g) (Proc.leafDepth hH l g - 1) (π.P g) ∧
      π.farY l (π.hist l g) (π.cOf l g) (π.vOf l g)
          ((Proc.treeOf hH l g).leafLevel (π.Dsc l g) ⟨π.P ω, hp⟩ - 1) (π.P ω) =
        π.farY l (π.hist l g) (π.cOf l g) (π.vOf l g) (Proc.leafDepth hH l g - 1) (π.P g) := by
  obtain ⟨hsel, hh, hc, hv, hrec⟩ := class_basic π hO.1 hω
  have hg' : π.Good (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P ω) :=
    ⟨hp, (Proc.good_of_flag hH l g).2⟩
  have e1 : π.recOf l ω =
      π.selRec (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P ω) hg' :=
    (Proc.recOf_sel hH l ω hsel).trans
      (π.selRec_congr _ l (Proc.good_of_flag hH l ω) hg' hh hc hv)
  rw [e1, Proc.recOf_over hH l g hO] at hrec
  have hlab := congrArg SegRec.lab hrec
  unfold Proc.selRec at hlab
  split_ifs at hlab with hreg hle
  simp only [Lab.heavy.injEq] at hlab
  obtain ⟨hcen, hfx, hfy⟩ := hlab
  refine ⟨?_, hcen, hfx, hfy⟩
  unfold Proc.Reg at hreg
  exact not_le.1 (fun h => hreg ⟨hle, h⟩)

open Classical in
/-- The disp q given by `if hp : p ∈ π.locOf l g then ⟨p, hp⟩ else Proc.ptOf hH l g`. -/
def dispQ {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (p : Fin N) :
    {q // q ∈ π.locOf l g} :=
  if hp : p ∈ π.locOf l g then ⟨p, hp⟩ else Proc.ptOf hH l g

open Classical in
theorem dispQ_of_mem {π : Proc N Φ C} (hH : π.Hyp) {l : ℕ} {g : Φ} {p : Fin N}
    (hp : p ∈ π.locOf l g) : dispQ hH l g p = ⟨p, hp⟩ := dite_eq_left hp

open Classical in
/-- The disp j given by `(Proc.treeOf hH l g).leafLevel (π.Dsc l g) (dispQ hH l g p) - 1`. -/
def dispJ {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (p : Fin N) : ℕ :=
  (Proc.treeOf hH l g).leafLevel (π.Dsc l g) (dispQ hH l g p) - 1

open Classical in
/-- The disp w given by `rootW (π.hist l g) / 2 ^ dispJ hH l g p`. -/
def dispW {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (p : Fin N) : ℝ :=
  rootW (π.hist l g) / 2 ^ dispJ hH l g p

open Classical in
/-- The disp x given by `(π.x p - π.x (dispCen hH l g)) / dispW hH l g p`. -/
def dispX {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (p : Fin N) : ℝ :=
  (π.x p - π.x (dispCen hH l g)) / dispW hH l g p

open Classical in
/-- The numerical disp y used in the lemma6 3 estimate. -/
def dispY {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (p : Fin N) : ℝ :=
  (π.sy (π.cOf l g) p - π.sy (π.cOf l g) (dispCen hH l g)) /
    (π.wc (π.cOf l g) * dispW hH l g p)

open Classical in
theorem class_point {π : Proc N Φ C} (hH : π.Hyp) {l : ℕ} {g ω : Φ}
    (hO : Proc.Over hH l g)
    (hfarL : farLab (π.recOf l g).lab) (hω : π.hist (l + 1) ω = π.hist (l + 1) g)
    (hD0 : 0 ≤ π.Dsc l g) (hCD : 2 ≤ (π.Cc - 1) * π.Dsc l g) (hκ : 0 < π.κ) :
    π.P ω ∈ π.locOf l g ∧
      (Proc.treeOf hH l g).leafLevel (π.Dsc l g) (dispQ hH l g (π.P ω)) =
        dispJ hH l g (π.P ω) + 1 ∧
      (Proc.treeOf hH l g).mass
          ((Proc.treeOf hH l g).leafLevel (π.Dsc l g) (dispQ hH l g (π.P ω)))
          (dispQ hH l g (π.P ω)) < 2 ^ (-(π.Cc * π.Dsc l g)) ∧
      (Proc.treeOf hH l g).Heavy (π.Dsc l g) (dispJ hH l g (π.P ω)) (dispQ hH l g (π.P ω)) ∧
      ((Proc.treeOf hH l g).cen (π.Dsc l g) (dispJ hH l g (π.P ω))
          (dispQ hH l g (π.P ω))).val =
        dispCen hH l g ∧
      π.κ ≤ max |dispX hH l g (π.P ω)| |dispY hH l g (π.P ω)| ∧
      |dispX hH l g (π.P ω)| < 1 ∧ |dispY hH l g (π.P ω)| < π.A := by
  obtain ⟨hsel, hh, hc, hv, -⟩ := class_basic π hO.1 hω
  have hat : ω ∈ π.atom l g := (π.mem_atom l g ω).2 ⟨(π.obs32_eq l ω g).2 ⟨hh, hc, hv⟩, hsel⟩
  have hp : π.P ω ∈ π.locOf l g := Proc.atom_sub_loc hH l g ω hat
  have hq : dispQ hH l g (π.P ω) = ⟨π.P ω, hp⟩ := dispQ_of_mem hH hp
  obtain ⟨hlight, hcen, hfxω, hfyω⟩ := class_tree π hH hO hω hp
  rw [← hq] at hlight hcen hfxω hfyω
  have hq1 : (dispQ hH l g (π.P ω)).val = π.P ω := by rw [hq]
  have hCD' : π.Dsc l g + 2 ≤ π.Cc * π.Dsc l g := by
    have : π.Cc * π.Dsc l g = (π.Cc - 1) * π.Dsc l g + π.Dsc l g := by ring
    linarith
  have hlev1 : 1 ≤ (Proc.treeOf hH l g).leafLevel (π.Dsc l g) (dispQ hH l g (π.P ω)) := by
    by_contra h0
    have h00 : (Proc.treeOf hH l g).leafLevel (π.Dsc l g) (dispQ hH l g (π.P ω)) = 0 := by
      omega
    rw [h00, Proc.tree_mass_zero] at hlight
    have : (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    linarith
  have hlev : (Proc.treeOf hH l g).leafLevel (π.Dsc l g) (dispQ hH l g (π.P ω)) =
      dispJ hH l g (π.P ω) + 1 := by
    change _ = ((Proc.treeOf hH l g).leafLevel (π.Dsc l g) (dispQ hH l g (π.P ω)) - 1) + 1
    omega
  have hlight' : (Proc.treeOf hH l g).mass (dispJ hH l g (π.P ω) + 1) (dispQ hH l g (π.P ω)) <
      (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) := by rw [← hlev]; exact hlight
  obtain ⟨hHeavy, hmem, hnmem⟩ := (Proc.treeOf hH l g).center_not_mem_leaf (π.Dsc l g)
    (π.Cc * π.Dsc l g) hCD' (dispJ hH l g (π.P ω)) (dispQ hH l g (π.P ω)) hlev hlight'
  have hcen' : ((Proc.treeOf hH l g).cen (π.Dsc l g) (dispJ hH l g (π.P ω))
      (dispQ hH l g (π.P ω))).val =
        dispCen hH l g := hcen
  have hfXY : π.farX l (π.hist l g) (π.cOf l g) (π.vOf l g) (Proc.leafDepth hH l g - 1) (π.P g)
        = true ∧
      π.farY l (π.hist l g) (π.cOf l g) (π.vOf l g) (Proc.leafDepth hH l g - 1) (π.P g)
        = true := by
    have h := hfarL
    rw [Proc.recOf_over hH l g hO] at h
    exact h
  have hfx : π.farX l (π.hist l g) (π.cOf l g) (π.vOf l g) (dispJ hH l g (π.P ω)) (π.P ω)
      = true := hfxω.trans hfXY.1
  have hfy : π.farY l (π.hist l g) (π.cOf l g) (π.vOf l g) (dispJ hH l g (π.P ω)) (π.P ω)
      = true := hfyω.trans hfXY.2
  have hcj : π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (dispJ hH l g (π.P ω))
      (dispCen hH l g) = π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g)
        (dispJ hH l g (π.P ω)) (π.P ω) := by
    calc _ = π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (dispJ hH l g (π.P ω))
          ((Proc.treeOf hH l g).cen (π.Dsc l g) (dispJ hH l g (π.P ω))
            (dispQ hH l g (π.P ω))).val := by
          rw [hcen']
      _ = π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (dispJ hH l g (π.P ω))
          (dispQ hH l g (π.P ω)).val := Rectangles.Tree.mem_node.1 hmem
      _ = _ := by rw [hq1]
  have hcj1 : π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (dispJ hH l g (π.P ω) + 1)
      (dispCen hH l g) ≠ π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g)
        (dispJ hH l g (π.P ω) + 1) (π.P ω) := by
    intro h
    apply hnmem
    apply Rectangles.Tree.mem_node.2
    change π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (dispJ hH l g (π.P ω) + 1)
        ((Proc.treeOf hH l g).cen (π.Dsc l g) (dispJ hH l g (π.P ω))
          (dispQ hH l g (π.P ω))).val =
      π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (dispJ hH l g (π.P ω) + 1)
        (dispQ hH l g (π.P ω)).val
    rw [hcen', hq1]
    exact h
  have hg0 := Proc.good_of_flag hH l g
  have hW : 0 < rootW (π.hist l g) := π.rootW_pos hg0
  have hHt : 0 < π.rootH (π.hist l g) (π.cOf l g) := π.rootH_pos hg0
  obtain ⟨hfar2, hdx, hdy⟩ := cellAt_far π hW hHt hcj hcj1 hfx hfy
  have hwc : 0 < π.wc (π.cOf l g) := hH.wc_pos _
  have hw : 0 < dispW hH l g (π.P ω) := div_pos hW (by positivity)
  have hrW : rootW (π.hist l g) / 2 ^ dispJ hH l g (π.P ω) = dispW hH l g (π.P ω) := rfl
  have hrH : π.rootH (π.hist l g) (π.cOf l g) / 2 ^ dispJ hH l g (π.P ω) =
      π.A * π.wc (π.cOf l g) * dispW hH l g (π.P ω) := by
    unfold dispW Proc.rootH Proc.sh rootW; ring
  rw [hrW, hrH] at hfar2
  rw [hrW] at hdx
  rw [hrH] at hdy
  exact ⟨hp, hlev, hlight, hHeavy, hcen', scaled_far hκ hH.A_ge hw hwc hfar2 hdx hdy⟩

open Classical in
theorem sum_sigma_eq {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (hs : π.selected l g)
    (L : Finset {q // q ∈ π.locOf l g}) :
    ∑ q ∈ L, (Proc.treeOf hH l g).σ q =
      (∑ ω ∈ (π.atom l g).filter (fun ω => dispQ hH l g (π.P ω) ∈ L), π.μ ω) /
        ∑ ω ∈ π.atom l g, π.μ ω := by
  rw [sum_congr rfl fun q _ => Proc.sigmaE_eq hH l g hs q, ← sum_div]
  congr 1
  rw [← sum_fiberwise_of_maps_to (s := (π.atom l g).filter (fun ω => dispQ hH l g (π.P ω) ∈ L))
    (t := L) (g := fun ω => dispQ hH l g (π.P ω)) (fun ω hω => (mem_filter.1 hω).2)]
  refine sum_congr rfl fun q hq => ?_
  apply sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [mem_filter]
  constructor
  · rintro ⟨hat, hP⟩
    have hp := Proc.atom_sub_loc hH l g ω hat
    have hq' : dispQ hH l g (π.P ω) = q := by rw [dispQ_of_mem hH hp]; exact Subtype.ext hP
    exact ⟨⟨hat, by rw [hq']; exact hq⟩, hq'⟩
  · rintro ⟨⟨hat, -⟩, hq'⟩
    have hp := Proc.atom_sub_loc hH l g ω hat
    rw [dispQ_of_mem hH hp] at hq'
    exact ⟨hat, congrArg Subtype.val hq'⟩

open Classical in
/-- The disp weight given by `if ω ∈ π.atom l g then π.μ ω / ∑ g' ∈ π.atom l g, π.μ g' else 0`. -/
def dispSig (π : Proc N Φ C) (l : ℕ) (g : Φ) (ω : Φ) : ℝ :=
  if ω ∈ π.atom l g then π.μ ω / ∑ g' ∈ π.atom l g, π.μ g' else 0

open Classical in
/-- The disp leaf given by `(Proc.treeOf hH l g).leaf (π.Dsc l g) (dispQ hH l g (π.P ω))`. -/
def dispLeaf {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (ω : Φ) :
    Finset {q // q ∈ π.locOf l g} :=
  (Proc.treeOf hH l g).leaf (π.Dsc l g) (dispQ hH l g (π.P ω))

open Classical in
private theorem exists_separated_label_cells
    {N : ℕ}
    {Φ : Type}
    [Fintype Φ]
    {C : Type}
    [DecidableEq C]
    (π : Proc N Φ C)
    (hH : π.Hyp)
    {α γ : ℝ}
    (hγ : 0 < γ)
    (hκ : 0 < π.κ)
    (hgood : HypGoodPos π.toInput α γ)
    {l : ℕ}
    {g : Φ}
    (hO : Proc.Over hH l g)
    (hfarL : farLab (π.recOf l g).lab)
    (hD0 : 0 ≤ π.Dsc l g)
    (hCD : 2 ≤ (π.Cc - 1) * π.Dsc l g)
    (hs : π.selected l g)
    (Cl : Finset Φ)
    (hmemCl : ∀ (ω : Φ), ω ∈ Cl ↔ π.hist (l + 1) ω = π.hist (l + 1) g)
    (h12 : 1 + 2 / γ ≠ 0) :
    ∀ (p : Fin N),
      ∃ U : Set ℝ,
        p ∈ image π.P Cl →
          (∀ u ∈ U, 0 ≤ u → u ≤ 1 → π.κ / (1 + 2 / γ) ≤ |u * dispX hH l g p - dispY hH l g p|) ∧
            α * ∑ ω ∈ Cl with π.P ω = p, π.μ ω ≤
              ∑ ω ∈ {ω ∈ Cl | π.P ω = p} with (π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) ∈ U,
                  π.μ ω := by
  intro p
  by_cases hp : p ∈ Cl.image π.P
  swap
  · exact ⟨∅, fun h => absurd h hp⟩
  obtain ⟨ω, hωC, rfl⟩ := mem_image.1 hp
  have hω : π.hist (l + 1) ω = π.hist (l + 1) g := (hmemCl ω).1 hωC
  obtain ⟨hsel, -, hcω, -, -⟩ := class_basic π hs hω
  have hselp : π.sel (l + 1) (π.P ω) (π.cOf l g) = true := by
    have h1 : π.sel (l + 1) (π.P ω) (π.cOf l ω) = true := hsel
    rwa [hcω] at h1
  obtain ⟨U1, U2, hU1, hU2, hsep, hα1, hα2⟩ := hgood l (π.P ω) (π.cOf l g) hselp
  obtain ⟨-, -, -, -, -, hmax, -, -⟩ := class_point hH hO hfarL hω hD0 hCD hκ
  have ht : (1 + 2 / γ) * (π.κ / (1 + 2 / γ)) ≤ π.κ :=
    le_of_eq (by rw [mul_comm]; exact div_mul_cancel₀ π.κ h12)
  have hfib : ∀ ω', ω' ∈ Cl.filter (fun ω' => π.P ω' = π.P ω) ↔
      π.P ω' = π.P ω ∧ π.cell (l + 1) (π.S ω') = π.cOf l g := by
    intro ω'
    rw [mem_filter, hmemCl]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (class_fiber π hω h2).1 h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨(class_fiber π hω h1).2 h2, h1⟩
  have hconv : ∀ (U : Set ℝ) (A B : Finset Φ),
      (∀ ω', ω' ∈ A ↔ π.P ω' = π.P ω ∧ π.cell (l + 1) (π.S ω') = π.cOf l g) →
      (∀ ω', ω' ∈ B ↔ π.P ω' = π.P ω ∧ π.cell (l + 1) (π.S ω') = π.cOf l g ∧
        (π.S ω' - π.sc (π.cOf l g)) / π.wc (π.cOf l g) ∈ U) →
      α * ∑ f ∈ A, π.μ f ≤ ∑ f ∈ B, π.μ f →
      α * ∑ ω' ∈ Cl.filter (fun ω' => π.P ω' = π.P ω), π.μ ω' ≤
        ∑ ω' ∈ (Cl.filter (fun ω' => π.P ω' = π.P ω)).filter
          (fun ω' => (π.S ω' - π.sc (π.cOf l g)) / π.wc (π.cOf l g) ∈ U), π.μ ω' := by
    intro U A B hA hB hAB
    have e1 : Cl.filter (fun ω' => π.P ω' = π.P ω) = A := by
      ext ω'; rw [hfib, hA]
    have e2 : (Cl.filter (fun ω' => π.P ω' = π.P ω)).filter
        (fun ω' => (π.S ω' - π.sc (π.cOf l g)) / π.wc (π.cOf l g) ∈ U) = B := by
      ext ω'; rw [mem_filter, hfib, hB, and_assoc]
    rw [e2, e1]; exact hAB
  rcases one_cell_far hγ hmax ht U1 U2 hU1 hsep with hf | hf
  · exact ⟨U1, fun _ => ⟨fun u hu _ _ => hf u hu, hconv U1 _ _
      (fun ω' => by simp only [mem_filter, mem_univ, true_and])
      (fun ω' => by simp only [mem_filter, mem_univ, true_and]) hα1⟩⟩
  · exact ⟨U2, fun _ => ⟨fun u hu _ _ => hf u hu, hconv U2 _ _
      (fun ω' => by simp only [mem_filter, mem_univ, true_and])
      (fun ω' => by simp only [mem_filter, mem_univ, true_and]) hα2⟩⟩

open Classical in
theorem hypDisp_holds (π : Proc N Φ C) (hH : π.Hyp) {α γ : ℝ} (hγ : 0 < γ) (hκ : 0 < π.κ)
    (hgood : HypGoodPos π.toInput α γ) (Nb : ℕ)
    (hNb : 2 * (1 + π.A) ≤ π.κ / (1 + 2 / γ) * 2 ^ Nb)
    (hD : ∀ (l : ℕ) (g : Φ), 0 ≤ π.Dsc l g ∧ 2 ≤ (π.Cc - 1) * π.Dsc l g ∧
      4 * (Nb : ℝ) ≤ (2 : ℝ) ^ ((π.Cc / 2 - 2) * π.Dsc l g)) :
    HypDisp π hH α := by
  unfold HypDisp
  intro l g hμg hO hfarL hcl
  obtain ⟨hD0, hCD, hNC⟩ := hD l g
  have hs : π.selected l g := hO.1
  have hgat : g ∈ π.atom l g := Proc.self_mem_atom l g hs
  have hZ : 0 < ∑ g' ∈ π.atom l g, π.μ g' :=
    lt_of_lt_of_le hμg (single_le_sum (fun g' _ => (π.μ_pos g').le) hgat)
  obtain ⟨Cl, hCl⟩ : ∃ Cl, Cl = hAt π.model (l + 1) g := ⟨_, rfl⟩
  have hmemCl : ∀ ω, ω ∈ Cl ↔ π.hist (l + 1) ω = π.hist (l + 1) g := by
    intro ω; rw [hCl]; exact mem_class π l g ω
  have hClat : ∀ ω ∈ Cl, ω ∈ π.atom l g := by
    intro ω hω
    obtain ⟨hsel, hh, hc, hv, -⟩ := class_basic π hs ((hmemCl ω).1 hω)
    exact (π.mem_atom l g ω).2 ⟨(π.obs32_eq l ω g).2 ⟨hh, hc, hv⟩, hsel⟩
  have h12 : (1 + 2 / γ) ≠ 0 := by positivity
  have htt0 : 0 < π.κ / (1 + 2 / γ) := div_pos hκ (by positivity)
  have hchoice : ∀ p : Fin N, ∃ U : Set ℝ, p ∈ Cl.image π.P →
      (∀ u ∈ U, 0 ≤ u → u ≤ 1 →
        π.κ / (1 + 2 / γ) ≤ |u * dispX hH l g p - dispY hH l g p|) ∧
      α * ∑ ω ∈ Cl.filter (fun ω => π.P ω = p), π.μ ω ≤
        ∑ ω ∈ (Cl.filter (fun ω => π.P ω = p)).filter
          (fun ω => (π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) ∈ U), π.μ ω := by
    exact exists_separated_label_cells π hH hγ hκ hgood hO hfarL hD0 hCD hs Cl hmemCl h12
  choose Uf hUf using hchoice
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset Φ, Fs = Cl.filter (fun ω =>
      (π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) ∈ Uf (π.P ω)) := ⟨_, rfl⟩
  have hFsCl : Fs ⊆ Cl := by rw [hFs]; exact filter_subset _ _
  have hσ0 : ∀ ω, 0 ≤ dispSig π l g ω := by
    intro ω; unfold dispSig; split_ifs
    · exact div_nonneg (π.μ_pos ω).le hZ.le
    · exact le_rfl
  have hσCl : ∀ G ⊆ Cl, ∑ ω ∈ G, dispSig π l g ω =
      (∑ ω ∈ G, π.μ ω) / ∑ g' ∈ π.atom l g, π.μ g' := by
    intro G hG
    rw [sum_div]
    exact sum_congr rfl fun ω hω => by unfold dispSig; rw [ite_eq_left (hClat ω (hG hω))]
  have ham : π.model.toFilt.am (3 * (l + 1)) g = ∑ ω ∈ Cl, π.μ ω := by
    unfold Rectangles.Filt.am Rectangles.atomMass Rectangles.massOf
    apply sum_congr _ (fun _ _ => rfl)
    ext ω'
    rw [mem_filter, hCl]
    simp only [mem_univ, true_and]
    exact (mem_hAt π.model).symm
  have hClσ : (2 : ℝ) ^ (-(2 * π.Dsc l g)) ≤ ∑ ω ∈ Cl, dispSig π l g ω := by
    rw [hσCl Cl subset_rfl, ← ham]; exact hcl
  have hFα : α * ∑ ω ∈ Cl, dispSig π l g ω ≤ ∑ ω ∈ Fs, dispSig π l g ω := by
    rw [hσCl Cl subset_rfl, hσCl Fs hFsCl, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    rw [← sum_fiberwise_of_maps_to (s := Cl) (t := Cl.image π.P) (g := π.P)
        (fun ω hω => mem_image_of_mem _ hω),
      ← sum_fiberwise_of_maps_to (s := Fs) (t := Cl.image π.P) (g := π.P)
        (fun ω hω => mem_image_of_mem _ (hFsCl hω)), mul_sum]
    apply sum_le_sum
    intro p hp
    refine le_trans ((hUf p hp).2) (le_of_eq ?_)
    apply sum_congr _ (fun _ _ => rfl)
    ext ω
    rw [hFs]
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by rw [h2]; exact h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, by rw [← h2]; exact h3⟩
  have hwc : 0 < π.wc (π.cOf l g) := hH.wc_pos _
  have hW : 0 < rootW (π.hist l g) := π.rootW_pos (Proc.good_of_flag hH l g)
  have hs0 : 0 < π.wc (π.cOf l g) * rootW (π.hist l g) := mul_pos hwc hW
  have hval : ∀ ω ∈ Fs, π.κ / (1 + 2 / γ) * (π.wc (π.cOf l g) * rootW (π.hist l g)) ≤
        |Yof π (π.x (dispCen hH l g)) (π.y (dispCen hH l g)) ω| * 2 ^ dispJ hH l g (π.P ω) ∧
      |Yof π (π.x (dispCen hH l g)) (π.y (dispCen hH l g)) ω| * 2 ^ dispJ hH l g (π.P ω) ≤
        (1 + π.A) * (π.wc (π.cOf l g) * rootW (π.hist l g)) := by
    intro ω hωF
    have hωC : ω ∈ Cl := hFsCl hωF
    have hu : (π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) ∈ Uf (π.P ω) := by
      rw [hFs] at hωF; exact (mem_filter.1 hωF).2
    obtain ⟨hp, -, -, -, -, hmax, hX1, hYA⟩ :=
      class_point hH hO hfarL ((hmemCl ω).1 hωC) hD0 hCD hκ
    have hcellω : π.cell (l + 1) (π.S ω) = π.cOf l g :=
      congrArg Prod.fst ((hmemCl ω).1 hωC)
    have hmem := hH.mem_cell (l + 1) ω
    rw [hcellω] at hmem
    unfold Proc.Icell at hmem
    obtain ⟨hm1, hm2⟩ := Set.mem_Ico.1 hmem
    have hu0 : 0 ≤ (π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) :=
      div_nonneg (by linarith) hwc.le
    have hu1 : (π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) ≤ 1 := by
      rw [div_le_one hwc]; linarith
    have hlow := (hUf (π.P ω) (mem_image_of_mem _ hωC)).1 _ hu hu0 hu1
    have hw : 0 < dispW hH l g (π.P ω) := div_pos hW (by positivity)
    have hY := Yof_eq π (π.cOf l g) (dispCen hH l g) hw.ne' hwc.ne' ω
    have hw2 : dispW hH l g (π.P ω) * 2 ^ dispJ hH l g (π.P ω) = rootW (π.hist l g) :=
      div_mul_cancel₀ _ (by positivity)
    have habs : |Yof π (π.x (dispCen hH l g)) (π.y (dispCen hH l g)) ω| *
        2 ^ dispJ hH l g (π.P ω) = π.wc (π.cOf l g) * rootW (π.hist l g) *
          |(π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) * dispX hH l g (π.P ω) -
            dispY hH l g (π.P ω)| := by
      rw [hY, abs_mul, abs_mul, abs_of_pos hwc, abs_of_pos hw, ← hw2]
      unfold dispX dispY
      ring
    have hup : |(π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) * dispX hH l g (π.P ω) -
        dispY hH l g (π.P ω)| ≤ 1 + π.A := by
      calc _ ≤ |(π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) * dispX hH l g (π.P ω)| +
            |dispY hH l g (π.P ω)| := abs_sub _ _
        _ = (π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) * |dispX hH l g (π.P ω)| +
            |dispY hH l g (π.P ω)| := by rw [abs_mul, abs_of_nonneg hu0]
        _ ≤ 1 + π.A := by
          have : (π.S ω - π.sc (π.cOf l g)) / π.wc (π.cOf l g) * |dispX hH l g (π.P ω)| ≤ 1 := by
            calc _ ≤ 1 * 1 := mul_le_mul hu1 hX1.le (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          linarith
    rw [habs]
    constructor
    · rw [mul_comm (π.κ / (1 + 2 / γ))]
      exact mul_le_mul_of_nonneg_left hlow hs0.le
    · rw [mul_comm (1 + π.A)]
      exact mul_le_mul_of_nonneg_left hup hs0.le
  have hc0X : ((Proc.treeOf hH l g).cen (π.Dsc l g) (dispJ hH l g (π.P g))
      (dispQ hH l g (π.P g))).val =
        dispCen hH l g :=
    (class_point hH hO hfarL rfl hD0 hCD hκ).2.2.2.2.1
  have hleaf4 : ∀ j, ((Fs.filter fun ω => dispJ hH l g (π.P ω) = j).image
      (dispLeaf hH l g)).card ≤ 4 := by
    intro j
    obtain ⟨B, hB4, hBdef⟩ : ∃ B : Finset {q // q ∈ π.locOf l g},
        (B.image ((Proc.treeOf hH l g).cell (j + 1))).card ≤ 4 ∧
        ∀ x, x ∈ B ↔ (Proc.treeOf hH l g).Heavy (π.Dsc l g) j x ∧
          (Proc.treeOf hH l g).cen (π.Dsc l g) j x =
            (Proc.treeOf hH l g).cen (π.Dsc l g) (dispJ hH l g (π.P g))
              (dispQ hH l g (π.P g)) :=
      ⟨_, (Proc.treeOf hH l g).card_leaves_per_center_le (π.Dsc l g) j
          ((Proc.treeOf hH l g).cen (π.Dsc l g) (dispJ hH l g (π.P g))
            (dispQ hH l g (π.P g))),
        fun x => by simp only [mem_filter, mem_univ, true_and]⟩
    refine le_trans (card_le_card (t := (B.image ((Proc.treeOf hH l g).cell (j + 1))).image
      (fun a => univ.filter (fun y => (Proc.treeOf hH l g).cell (j + 1) y = a))) ?_)
      (le_trans card_image_le hB4)
    intro b hb
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hb
    obtain ⟨hωF, hj⟩ := mem_filter.1 hω
    obtain ⟨hp, hlev, -, hHeavy, hcen, -⟩ :=
      class_point hH hO hfarL ((hmemCl ω).1 (hFsCl hωF)) hD0 hCD hκ
    rw [hj] at hlev hHeavy hcen
    refine mem_image.2 ⟨(Proc.treeOf hH l g).cell (j + 1) (dispQ hH l g (π.P ω)),
      mem_image.2 ⟨dispQ hH l g (π.P ω), (hBdef _).2 ⟨hHeavy, Subtype.ext (hcen.trans hc0X.symm)⟩,
        rfl⟩, ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, dispLeaf, Rectangles.Tree.leaf, hlev,
      Rectangles.Tree.mem_node]
  have hleafm : ∀ ω ∈ Fs, fibMass (dispSig π l g) (dispLeaf hH l g) (dispLeaf hH l g ω) ≤
      (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) := by
    intro ω hωF
    obtain ⟨hp, -, hlight, -⟩ :=
      class_point hH hO hfarL ((hmemCl ω).1 (hFsCl hωF)) hD0 hCD hκ
    have h1 : fibMass (dispSig π l g) (dispLeaf hH l g) (dispLeaf hH l g ω) ≤
        ∑ q ∈ (Proc.treeOf hH l g).leaf (π.Dsc l g) (dispQ hH l g (π.P ω)),
          (Proc.treeOf hH l g).σ q := by
      rw [sum_sigma_eq hH l g hs, sum_div]
      unfold fibMass
      calc _ = ∑ ω' ∈ (univ.filter fun ω' => dispLeaf hH l g ω' = dispLeaf hH l g ω).filter
            (fun ω' => ω' ∈ π.atom l g), π.μ ω' / ∑ g' ∈ π.atom l g, π.μ g' :=
            (sum_filter _ _).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => div_nonneg (π.μ_pos _).le hZ.le)
      intro ω' hω'
      simp only [mem_filter, mem_univ, true_and] at hω' ⊢
      obtain ⟨hl, hat⟩ := hω'
      refine ⟨hat, ?_⟩
      have h2 := Rectangles.Tree.self_mem_leaf (T := Proc.treeOf hH l g) (π.Dsc l g)
        (dispQ hH l g (π.P ω'))
      have h3 : (Proc.treeOf hH l g).leaf (π.Dsc l g) (dispQ hH l g (π.P ω')) =
          (Proc.treeOf hH l g).leaf (π.Dsc l g) (dispQ hH l g (π.P ω)) := hl
      rw [h3] at h2
      exact h2
    exact le_trans h1 hlight.le
  have key := heavy_disp (dispSig π l g) hσ0 Cl Fs hFsCl π.Cc (π.Dsc l g) α hClσ hFα
    (Yof π (π.x (dispCen hH l g)) (π.y (dispCen hH l g))) (fun ω => dispJ hH l g (π.P ω))
    (π.κ / (1 + 2 / γ)) (1 + π.A) (π.wc (π.cOf l g) * rootW (π.hist l g)) htt0 hs0 Nb hNb
    hval (dispLeaf hH l g) hleaf4 hleafm hNC
  have hfun : condH π (l + 1) g =
      fun ω => if ω ∈ Cl then dispSig π l g ω / ∑ ω' ∈ Cl, dispSig π l g ω' else 0 := by
    funext ω
    simp only [condH]
    rw [← hCl]
    by_cases hω : ω ∈ Cl
    · rw [ite_eq_left hω, ite_eq_left hω, hσCl Cl subset_rfl, ham, show π.model.μ ω =
        π.μ ω from rfl]
      unfold dispSig
      rw [ite_eq_left (hClat ω hω), div_div_div_cancel_right₀ hZ.ne']
    · rw [ite_eq_right hω, ite_eq_right hω]
  refine ⟨π.x (dispCen hH l g), π.y (dispCen hH l g), Fs, ?_⟩
  rw [hfun]
  exact key

open Classical in
theorem exists_Nb (A t : ℝ) (ht : 0 < t) : ∃ Nb : ℕ, 2 * (1 + A) ≤ t * 2 ^ Nb := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (1 + A) / t) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ ht] at hn
  rw [mul_comm t]
  exact hn.le

open Classical in
theorem exists_D0 (Cc : ℝ) (hC : 4 < Cc) (Nb : ℕ) :
    ∃ D0 : ℝ, 0 ≤ D0 ∧ ∀ D : ℝ, D0 ≤ D →
      0 ≤ D ∧ 2 ≤ (Cc - 1) * D ∧ 4 * (Nb : ℝ) ≤ (2 : ℝ) ^ ((Cc / 2 - 2) * D) := by
  have hc : 0 < Cc / 2 - 2 := by linarith
  have hc1 : 0 < Cc - 1 := by linarith
  have h2c : 0 ≤ 2 / (Cc - 1) := div_nonneg (by norm_num) hc1.le
  refine ⟨max (2 / (Cc - 1)) (8 * Nb / (Cc / 2 - 2)), le_max_of_le_left h2c,
    fun D hD => ?_⟩
  have h1 : 2 / (Cc - 1) ≤ D := le_trans (le_max_left _ _) hD
  have h2 : 8 * (Nb : ℝ) / (Cc / 2 - 2) ≤ D := le_trans (le_max_right _ _) hD
  have hD0 : 0 ≤ D := le_trans h2c h1
  refine ⟨hD0, ?_, ?_⟩
  · rw [div_le_iff₀ hc1] at h1
    linarith [mul_comm D (Cc - 1)]
  · rw [div_le_iff₀ hc] at h2
    have hx : 0 ≤ (Cc / 2 - 2) * D := mul_nonneg hc.le hD0
    have hx8 : 8 * (Nb : ℝ) ≤ (Cc / 2 - 2) * D := by linarith [mul_comm D (Cc / 2 - 2)]
    have hexp : (Cc / 2 - 2) * D * Real.log 2 + 1 ≤ (2 : ℝ) ^ ((Cc / 2 - 2) * D) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
      exact Real.add_one_le_exp _
    have hlx : (Cc / 2 - 2) * D * (1 / 2) ≤ (Cc / 2 - 2) * D * Real.log 2 :=
      mul_le_mul_of_nonneg_left log_two_ge_half hx
    linarith

open Classical in
theorem hypDisp_of_scale {A κ γ Cc : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hC : 4 < Cc) :
    ∃ D0 : ℝ, ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C)
      (hH : π.Hyp) (α : ℝ), π.A = A → π.κ = κ → π.Cc = Cc → HypGoodPos π.toInput α γ →
      (∀ l g, D0 ≤ π.Dsc l g) → HypDisp π hH α := by
  obtain ⟨Nb, hNb⟩ := exists_Nb A (κ / (1 + 2 / γ)) (div_pos hκ (by positivity))
  obtain ⟨D0, -, hD0⟩ := exists_D0 Cc hC Nb
  refine ⟨D0, fun π hH α hA hκ' hC' hgood hD => ?_⟩
  refine hypDisp_holds π hH hγ (by rw [hκ']; exact hκ) hgood Nb (by rw [hA, hκ']; exact hNb)
    (fun l g => ?_)
  rw [hC']
  exact hD0 _ (hD l g)
end Lemma63
end Halving
