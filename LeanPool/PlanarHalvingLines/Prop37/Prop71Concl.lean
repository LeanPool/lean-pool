/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop37.Prop71Hyp

/-! # Transferring the conclusion of Proposition 7.1 -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37

open Finset Process HorizInfo

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

section End

variable {π : Proc N Φ C} (hH : π.Hyp) {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ}
  {ky : C → ℤ} (hL : Link π T θs dep ky)

open Classical in
include hL in
theorem link_end (l : ℕ) (g : Φ) :
    π.sc (π.cOf l g) = π.sc (c0 π l g) +
        (((ky (π.cOf l g) : ℝ) - 2 ^ nE π l g dep * ky (c0 π l g)) / 2 ^ nE π l g dep) *
          π.wc (c0 π l g) ∧
      π.wc (π.cOf l g) = π.wc (c0 π l g) / 2 ^ nE π l g dep := by
  have hle : dep (c0 π l g) ≤ dep (π.cOf l g) := hL.dep_le l g
  have hdc : dep (π.cOf l g) = dep (c0 π l g) + nE π l g dep := by unfold nE; omega
  rw [hL.sc_eq, hL.sc_eq, hL.wc_eq, hL.wc_eq, hdc, pow_add]
  constructor
  · field_simp
    ring
  · field_simp

open Classical in
include hH hL in
theorem dcell_end (l : ℕ) (g : Φ) :
    Covariance.dcell (nE π l g dep) (sN π l g g) = ky (π.cOf l g) - 2 ^ nE π l g dep * ky
        (c0 π l g) := by
  obtain ⟨hsc, hwc⟩ := link_end hL l g
  have hm := hH.mem_cell (l + 1) g
  have hc : π.cell (l + 1) (π.S g) = π.cOf l g := rfl
  rw [hc] at hm
  unfold Proc.Icell at hm
  rw [hsc, hwc] at hm
  have hw0 : 0 < π.wc (c0 π l g) := hH.wc_pos _
  have hp : (0 : ℝ) < 2 ^ nE π l g dep := by positivity
  unfold Covariance.dcell sN
  rw [Int.floor_eq_iff]
  set n := nE π l g dep
  set a : ℝ := (ky (π.cOf l g) : ℝ) - 2 ^ n * ky (c0 π l g) with ha
  have hcast : ((ky (π.cOf l g) - 2 ^ n * ky (c0 π l g) : ℤ) : ℝ) = a := by
    rw [ha]; push_cast; ring
  rw [hcast]
  obtain ⟨m1, m2⟩ := hm
  constructor
  · rw [show (2 : ℝ) ^ n * ((π.S g - π.sc (c0 π l g)) / π.wc (c0 π l g)) =
        2 ^ n * (π.S g - π.sc (c0 π l g)) / π.wc (c0 π l g) by ring, le_div_iff₀ hw0]
    have : a / 2 ^ n * π.wc (c0 π l g) ≤ π.S g - π.sc (c0 π l g) := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at this
    linarith
  · rw [show (2 : ℝ) ^ n * ((π.S g - π.sc (c0 π l g)) / π.wc (c0 π l g)) =
        2 ^ n * (π.S g - π.sc (c0 π l g)) / π.wc (c0 π l g) by ring, div_lt_iff₀ hw0]
    have : π.S g - π.sc (c0 π l g) < a / 2 ^ n * π.wc (c0 π l g) + π.wc (c0 π l g) / 2 ^ n := by
      linarith
    have e : a / 2 ^ n * π.wc (c0 π l g) + π.wc (c0 π l g) / 2 ^ n =
        (a + 1) * π.wc (c0 π l g) / 2 ^ n := by field_simp
    rw [e, lt_div_iff₀ hp] at this
    linarith

open Classical in
include hH hL in
theorem dleft_end (l : ℕ) (g : Φ) :
    Covariance.dleft (nE π l g dep) (sN π l g g) =
      (π.sc (π.cOf l g) - π.sc (c0 π l g)) / π.wc (c0 π l g) := by
  obtain ⟨hsc, -⟩ := link_end hL l g
  have hw0 : 0 < π.wc (c0 π l g) := hH.wc_pos _
  unfold Covariance.dleft
  rw [dcell_end hH hL, hsc]
  push_cast
  field_simp
  ring

end End

open Classical in
theorem Rset_hist {π : Proc N Φ C} {l : ℕ} {g g' : Φ} {j : ℕ} (h : g' ∈ Rset π l g j) :
    π.hist l g' = π.hist l g :=
  (mem_filter.1 h).2.1

open Classical in
theorem self_mem_Rset (π : Proc N Φ C) (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) :
    g ∈ Rset π l g j := by
  unfold Rset
  rw [mem_filter]
  refine ⟨mem_univ _, rfl, rfl, rfl, ?_⟩
  rw [sub_self, abs_zero]
  have := π.rootH_pos (Proc.good_of_flag hH l g)
  positivity

open Classical in
theorem Rset_sub {π : Proc N Φ C} (hH : π.Hyp) {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ}
    {ky : C → ℤ} (hL : Link π T θs dep ky) (lam0 : ℝ) {l : ℕ} {g g' : Φ} {j : ℕ}
    (hR : g' ∈ Rset π l g j) :
    (⟨g', Rset_hist hR⟩ : (sdOf π l T dep lam0).Om (π.hist l g)) ∈
      Prop71.Rset ((sdOf π l T dep lam0).xf (π.hist l g)) ((sdOf π l T dep lam0).yf (π.hist l g))
        ((sdOf π l T dep lam0).Sf (π.hist l g)) ((sdOf π l T dep lam0).nf (π.hist l g)) π.A j
        ⟨g, rfl⟩ := by
  have hR' := hR
  unfold Rset at hR'
  rw [mem_filter] at hR'
  obtain ⟨-, e, ec, eX, ey⟩ := hR'
  have hc0 : c0 π l g' = c0 π l g := by unfold c0; rw [e]
  have hn : nE π l g' dep = nE π l g dep := by unfold nE; rw [ec, hc0]
  have hsN : sN π l g' g' = sN π l g g' := by rw [sN_hist e]
  have hxN : xN π l g' g' = xN π l g g' := by rw [xN_hist e]
  have hyN : yN π l g' g' = yN π l g g' := by rw [yN_hist e]
  have hd1 := dcell_end hH hL l g
  have hd2 := dcell_end hH hL l g'
  rw [hn, ec, hc0, hsN] at hd2
  have hl1 := dleft_end hH hL l g
  have hl2 := dleft_end hH hL l g'
  rw [hn, ec, hc0, hsN] at hl2
  change Covariance.dcell (nE π l g dep) (sN π l g' g') = Covariance.dcell (nE π l g dep)
      (sN π l g g) ∧
    Covariance.dcell j (xN π l g' g') = Covariance.dcell j (xN π l g g) ∧
    |Covariance.Zfun (fun f : (sdOf π l T dep lam0).Om (π.hist l g) => sN π l f.val f.val)
        (fun f => xN π l f.val f.val) (fun f => yN π l f.val f.val) (nE π l g dep) ⟨g', e⟩ -
      Covariance.Zfun (fun f : (sdOf π l T dep lam0).Om (π.hist l g) => sN π l f.val f.val)
        (fun f => xN π l f.val f.val) (fun f => yN π l f.val f.val) (nE π l g dep) ⟨g, rfl⟩| ≤
      π.A / 2 ^ (nE π l g dep + j)
  refine ⟨by rw [hsN, hd2, hd1], ?_, ?_⟩
  · rw [hxN, ← Qc_fst_dcell, ← Qc_fst_dcell, eX]
  · unfold Covariance.Zfun
    simp only
    rw [hsN, hxN, hyN, hl2, hl1]
    obtain ⟨-, hwc⟩ := link_end hL l g
    have hw0 : 0 < π.wc (c0 π l g) := hH.wc_pos _
    obtain ⟨hρ0, -, -⟩ := Proc.hist_props hH l g
    have hW : 0 < rootW (π.hist l g) := by unfold rootW; linarith
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have hpn : (0 : ℝ) < 2 ^ nE π l g dep := by positivity
    have e1 : yN π l g g' - (π.sc (π.cOf l g) - π.sc (c0 π l g)) / π.wc (c0 π l g) * xN π l g g' -
        (yN π l g g - (π.sc (π.cOf l g) - π.sc (c0 π l g)) / π.wc (c0 π l g) * xN π l g g) =
        (π.sy (π.cOf l g) (π.P g') - π.sy (π.cOf l g) (π.P g)) /
          (π.wc (c0 π l g) * rootW (π.hist l g)) := by
      unfold yN xN Proc.sy
      field_simp
      ring
    rw [e1, abs_div, abs_of_pos (mul_pos hw0 hW), div_le_iff₀ (mul_pos hw0 hW)]
    refine ey.trans (le_of_eq ?_)
    unfold Proc.rootH Proc.sh rootW
    rw [hwc, pow_add]
    field_simp

open Classical in
theorem mass_Rset_le {π : Proc N Φ C} (hH : π.Hyp) {T : Segments.FlagTree Φ} {θs : ℝ}
    {dep : C → ℕ} {ky : C → ℤ} (hL : Link π T θs dep ky) (lam0 : ℝ) (l : ℕ) (g : Φ) (j : ℕ) :
    (∑ x ∈ Rset π l g j, π.μ x) / hm π l g ≤
      Covariance.mass ((sdOf π l T dep lam0).σ (π.hist l g))
        (Prop71.Rset ((sdOf π l T dep lam0).xf (π.hist l g)) ((sdOf π l T dep lam0).yf
            (π.hist l g))
          ((sdOf π l T dep lam0).Sf (π.hist l g)) ((sdOf π l T dep lam0).nf (π.hist l g)) π.A j
          ⟨g, rfl⟩) := by
  set d := sdOf π l T dep lam0
  set E := Prop71.Rset (d.xf (π.hist l g)) (d.yf (π.hist l g)) (d.Sf (π.hist l g))
    (d.nf (π.hist l g)) π.A j (⟨g, rfl⟩ : d.Om (π.hist l g))
  have hsub : Rset π l g j ⊆ univ.filter (fun x => π.hist l x = π.hist l g) := fun x hx =>
    mem_filter.2 ⟨mem_univ _, Rset_hist hx⟩
  have e1 : (∑ x ∈ Rset π l g j, π.μ x) / hm π l g =
      ∑ x ∈ univ.filter (fun x => π.hist l x = π.hist l g),
        (if x ∈ Rset π l g j then π.μ x / hm π l g else 0) := by
    rw [sum_div, ← sum_filter]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨Rset_hist h, h⟩, fun h => h.2⟩
  rw [e1]
  rw [Finset.sum_subtype (univ.filter (fun x => π.hist l x = π.hist l g))
    (p := fun x => d.hist x = π.hist l g)
    (fun x => by simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl)]
  swap
  · infer_instance
  unfold Covariance.mass
  refine sum_le_sum fun f _ => ?_
  by_cases hf : f.val ∈ Rset π l g j
  · rw [ite_eq_left hf]
    have hfE : f ∈ E := by
      have := Rset_sub hH hL lam0 hf
      exact this
    rw [Set.indicator_of_mem hfE]
    change π.μ f.val / hm π l g ≤ π.μ f.val / d.hm (π.hist l g)
    rw [hm_sdOf]
  · rw [ite_eq_right hf]
    exact Set.indicator_nonneg (fun f _ => div_nonneg (π.μ_pos f.val).le
      (d.hm_pos π.μ_pos g).le) f

open Classical in
theorem prop71At_of {π : Proc N Φ C} (hH : π.Hyp) {T : Segments.FlagTree Φ} {θs : ℝ}
    {dep : C → ℕ} {ky : C → ℤ} (hL : Link π T θs dep ky)
    {α γ gg κx Λ ε : ℝ} {r0 B : ℕ} {CB : ℝ} {K : ℕ}
    (hP : P71Concl α γ gg κx π.A Λ ε r0 B CB K) (lam0 : ℝ)
    (hHy : ∀ l g, (sdOf π l T dep lam0).Hy (π.hist l g) K)
    (h45 : ∀ l g, π.selected l g →
      gg * K ≤ ((Prop71.Gset ((sdOf π l T dep lam0).σ (π.hist l g))
        ((sdOf π l T dep lam0).Pf (π.hist l g)) ((sdOf π l T dep lam0).Sf (π.hist l g))
        ((sdOf π l T dep lam0).nf (π.hist l g)) ((sdOf π l T dep lam0).balanced (π.hist l g))
        α γ r0 ⟨g, rfl⟩).card : ℝ) ∧
      0 ≤ aSeg π T dep l g ∧ aSeg π T dep l g ≤ Λ * K ∧
      Prop71.Cover ((sdOf π l T dep lam0).σ (π.hist l g))
        ((sdOf π l T dep lam0).Pf (π.hist l g)) ((sdOf π l T dep lam0).Sf (π.hist l g))
        ((sdOf π l T dep lam0).nf (π.hist l g)) ((sdOf π l T dep lam0).balanced (π.hist l g))
        α γ r0 B (Prop71.nu α gg) Λ K ⟨g, rfl⟩ (aSeg π T dep l g)) :
    Prop71At π T dep (Prop71.nu α gg) Λ κx (K : ℝ) (Eset37 hP T dep lam0)
      (Xset37 hP T dep lam0) := by
  intro l g g' j hs hE hX hX' hc1 hc2 hR hsep
  set d := sdOf π l T dep lam0 with hd
  have e' : π.hist l g' = π.hist l g := Rset_hist hR
  obtain ⟨-, -, hmain⟩ := d.EX_spec hP (π.hist l g) (hHy l g)
  have hXf' : j ∉ (d.EX hP (π.hist l g)).2 ⟨g', e'⟩ := by
    have := d.Xg_eq hP (g := g) (g' := g') e'
    intro hj
    apply hX'
    change j ∈ d.Xg hP g'
    rw [this]; exact hj
  obtain ⟨hG, ha0, haΛ, hcov⟩ := h45 l g hs
  have hx0 := xN_mem_hist hH (l := l) (g := g) (g' := g) rfl
  have hdc0 : 0 ≤ Covariance.dcell j (xN π l g g) :=
    Int.floor_nonneg.2 (mul_nonneg (by positivity) hx0.1)
  have hXn : (Xn π l g j g : ℤ) = Covariance.dcell j (xN π l g g) := by
    unfold Xn ccell; rw [ite_eq_left hx0]; exact Int.toNat_of_nonneg hdc0
  have hb1 : 2 * Xn π l g j g = (2 * Covariance.dcell j (xN π l g g)).toNat := by omega
  have hb2 : 2 * Xn π l g j g + 1 = (2 * Covariance.dcell j (xN π l g g) + 1).toNat := by omega
  have hadm : Prop71.Admissible (d.σ (π.hist l g)) (d.xf (π.hist l g)) Λ K j ⟨g, rfl⟩ := by
    constructor
    · have := mass_Xn hH l T dep lam0 g j (2 * Covariance.dcell j (xN π l g g)) (by omega)
      rw [← hb1] at this
      rw [this] at hc1
      exact hc1
    · have := mass_Xn hH l T dep lam0 g j (2 * Covariance.dcell j (xN π l g g) + 1) (by omega)
      rw [← hb2] at this
      rw [this] at hc2
      exact hc2
  have hσ : ∀ x : d.Om (π.hist l g), d.σ (π.hist l g) x ≠ 0 := fun x =>
    (div_pos (π.μ_pos x.val) (d.hm_pos π.μ_pos g)).ne'
  have hsep' : κx / 2 ^ j ≤ |d.xf (π.hist l g) ⟨g, rfl⟩ - d.xf (π.hist l g) ⟨g', e'⟩| := by
    change κx / 2 ^ j ≤ |xN π l g g - xN π l g' g'|
    rw [xN_hist e']; exact hsep
  have key := hmain ⟨g, rfl⟩ (hσ _) hE hG (aSeg π T dep l g) ha0 haΛ hcov j hadm ⟨g', e'⟩ (hσ _)
    (Rset_sub hH hL lam0 hR) hsep' hX hXf'
  have hle := mass_Rset_le hH hL lam0 l g j
  have hpos : 0 < (∑ x ∈ Rset π l g j, π.μ x) / hm π l g :=
    div_pos (lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun x _ => (π.μ_pos x).le)
      (self_mem_Rset π hH l g j))) (hm_pos π l g)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hle
  linarith

end Prop37
end Halving
