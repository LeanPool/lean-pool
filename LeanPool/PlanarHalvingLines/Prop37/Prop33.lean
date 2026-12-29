/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop37.Prop71Concl
public import LeanPool.PlanarHalvingLines.Process.TreeInputLink

/-! # The mass comparison used in Proposition 3.7 -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37

open Finset Process HorizInfo TreeInput SlopeTree

section General

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
theorem dcell_sN_link {π : Proc N Φ C} {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ}
    {ky : C → ℤ} (hL : Link π T θs dep ky) (l : ℕ) (g y : Φ) (t : ℕ) :
    Covariance.dcell t (sN π l g y) = T.key (d0 π l g dep + t) y - 2 ^ t * ky (c0 π l g) := by
  unfold Covariance.dcell sN d0
  rw [hL.key_eq _ y, hL.sc_eq, hL.wc_eq]
  have e : (2 : ℝ) ^ t * ((π.S y - (θs + 2 * (ky (c0 π l g) : ℝ) / 2 ^ dep (c0 π l g))) /
      (2 / 2 ^ dep (c0 π l g))) =
      (π.S y - θs) / 2 * 2 ^ (dep (c0 π l g) + t) - (((2 : ℤ) ^ t * ky (c0 π l g) : ℤ) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
    ring
  rw [e, Int.floor_sub_intCast]

open Classical in
theorem mass_atom_A33 (π : Proc N Φ C) (l : ℕ) (T : Segments.FlagTree Φ) (dep : C → ℕ) (lam0 : ℝ)
    (g : Φ) (s : Finset Φ) (hs : ∀ x ∈ s, π.hist l x = π.hist l g) :
    Covariance.mass ((sdOf π l T dep lam0).σ (π.hist l g)) {f | f.val ∈ s} =
      (∑ x ∈ s, π.μ x) / hm π l g := by
  have key : ∀ f : (sdOf π l T dep lam0).Om (π.hist l g),
      {f : (sdOf π l T dep lam0).Om (π.hist l g) | f.val ∈ s}.indicator
        ((sdOf π l T dep lam0).σ (π.hist l g)) f =
        if f.val ∈ s then π.μ f.val / hm π l g else 0 := by
    intro f
    by_cases hf : f.val ∈ s
    · rw [Set.indicator_of_mem
        (show f ∈ {f : (sdOf π l T dep lam0).Om (π.hist l g) | f.val ∈ s} from hf), ite_eq_left hf]
      change π.μ f.val / (sdOf π l T dep lam0).hm (π.hist l g) = π.μ f.val / hm π l g
      rw [hm_sdOf]
    · rw [Set.indicator_of_notMem
        (show f ∉ {f : (sdOf π l T dep lam0).Om (π.hist l g) | f.val ∈ s} from hf), ite_eq_right hf]
  have e2 : ∑ x ∈ univ.filter (fun x => π.hist l x = π.hist l g),
      (if x ∈ s then π.μ x / hm π l g else 0) =
      ∑ f : (sdOf π l T dep lam0).Om (π.hist l g), (if f.val ∈ s then π.μ f.val / hm π l g else
          0) :=
    Finset.sum_subtype (univ.filter (fun x => π.hist l x = π.hist l g))
      (fun x => by simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl)
      (fun x => if x ∈ s then π.μ x / hm π l g else 0)
  have hne : ∀ x ∈ (univ : Finset Φ), (if x ∈ s then π.μ x / hm π l g else 0) ≠ 0 →
      π.hist l x = π.hist l g := by
    intro x _ hx
    by_contra hc
    exact hx (ite_eq_right (fun hxs => hc (hs x hxs)))
  unfold Covariance.mass
  rw [sum_congr rfl fun f _ => key f, ← e2, Finset.sum_filter_of_ne hne, Fintype.sum_ite_mem,
    sum_div]

end General

section A

variable {M : TreeModel} {σ : SegPar}

open Classical in
theorem cF_fst_A33 (l : ℕ) (g : M.Φ) : (cF M σ l g).1 = dpt M σ l g := rfl

open Classical in
theorem c0_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    c0 π l g = cF M σ l g := by
  unfold c0
  rw [Proc.hist_fst]
  exact cell_A π hI l g

open Classical in
theorem cOf_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    π.cOf l g = cF M σ (l + 1) g := by
  unfold Proc.cOf
  exact cell_A π hI (l + 1) g

open Classical in
theorem d0_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    d0 π l g Prod.fst = dpt M σ l g := by
  unfold d0
  rw [c0_A33 π hI, cF_fst_A33]

open Classical in
theorem nE_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    nE π l g Prod.fst = dpt M σ (l + 1) g - dpt M σ l g := by
  unfold nE
  rw [cOf_A33 π hI, c0_A33 π hI, cF_fst_A33, cF_fst_A33]

open Classical in
theorem end_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    d0 π l g Prod.fst + nE π l g Prod.fst = dpt M σ (l + 1) g := by
  rw [d0_A33 π hI, nE_A33 π hI]
  have := dpt_mono (σ := σ) l g
  omega

open Classical in
theorem hist_eq_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {l D : ℕ}
    {g g' : M.Φ} (hD : dpt M σ l g ≤ D) (hP : π.P g' = π.P g)
    (hk : M.flagTree.key D g' = M.flagTree.key D g) : π.hist l g' = π.hist l g := by
  have hk0 : M.flagTree.key (dpt M σ l g) g' = M.flagTree.key
      (dpt M σ l g) g := M.flagTree.key_eq_of_le hD hk
  have hd : dpt M σ l g' = dpt M σ l g := dpt_congr hk hD
  have hc : cF M σ l g' = cF M σ l g := by
    change (dpt M σ l g', M.flagTree.key (dpt M σ l g') g') = (dpt M σ l g, M.flagTree.key
        (dpt M σ l g) g)
    rw [hd, hk0]
  have hcell : π.cell l (π.S g') = π.cell l (π.S g) := by
    rw [cell_A π hI, cell_A π hI, hc]
  refine Prod.ext ?_ ?_
  · rw [Proc.hist_fst, Proc.hist_fst]
    exact hcell
  · rw [Proc.hist_snd, Proc.hist_snd, hP, hcell]
open Classical in
theorem dcell_sN_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ)
    (g y : M.Φ) (t : ℕ) :
    Covariance.dcell t (sN π l g y) = M.flagTree.key (dpt M σ l g + t) y - 2 ^ t *
        (cF M σ l g).2 := by
  rw [dcell_sN_link (link_A π hI), d0_A33 π hI, c0_A33 π hI]

open Classical in
theorem scell_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ)
    (f : (sdOf π l M.flagTree Prod.fst σ.lam0).Om (π.hist l g)) (t : ℕ) :
    Prop71.scell ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g)) t f =
      M.flagTree.key (dpt M σ l g + t) f.val - 2 ^ t * (cF M σ l g).2 := by
  have e : π.hist l f.val = π.hist l g := f.property
  change Covariance.dcell t (sN π l f.val f.val) = _
  rw [sN_hist e, dcell_sN_A33 π hI]

open Classical in
theorem itv_eq_A33 {l : ℕ} (hl : 1 ≤ l) {g : M.Φ} (hlt : dpt M σ (l + 1) g < M.stop g) :
    (pth M σ g).itv σ.K (dpt M σ (l + 1) g) = Ico (dpt M σ l g) (dpt M σ (l + 1) g) := by
  obtain ⟨-, hmc⟩ := dpt_maj (σ := σ) (l := l + 1) (by rw [bM_succ]; omega) hlt
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [bM_succ_succ] at hmc
  ext i
  rw [Segments.PathData.mem_itv, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(dpt_le_iff (σ := σ) (l := m + 1) (by omega)).2 (by omega), h1⟩
  · rintro ⟨h1, h2⟩
    have := (dpt_le_iff (σ := σ) (l := m + 1) (show i < M.stop g by omega)).1 h1
    exact ⟨h2, by omega⟩

open Classical in
theorem aSeg_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {l : ℕ} (hl : 1 ≤ l)
    {g : M.Φ} (hlt : dpt M σ (l + 1) g < M.stop g) :
    aSeg π M.flagTree Prod.fst l g = (pth M σ g).itvInfo σ.K (dpt M σ (l + 1) g) := by
  unfold aSeg Segments.PathData.itvInfo
  rw [itv_eq_A33 hl hlt, end_A33 π hI, d0_A33 π hI]
  rfl

open Classical in
theorem good_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {l : ℕ} {g : M.Φ}
    {i : ℕ} (hi : i < nE π l g Prod.fst)
    (hgood : M.good σ.lam0 σ.α σ.γ σ.r0 (dpt M σ l g + i) g) :
    Prop71.good ((sdOf π l M.flagTree Prod.fst σ.lam0).σ (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g))
            ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g))
                ((sdOf π l M.flagTree Prod.fst σ.lam0).balanced (π.hist l g))
      σ.α σ.γ σ.r0 i ⟨g, rfl⟩ := by
  have hg' : M.flagTree.GoodAt M.pt σ.lam0 σ.α σ.γ σ.r0 (dpt M σ l g + i) g := hgood
  obtain ⟨hlam, kL, kR, hkL, hkR, hmL, hmR, hsep⟩ := hg'
  have hP : π.P = M.pt := (fields_A π hI).2.2.1
  have hμ : ∀ x, π.μ x = M.flagTree.μ x := (link_A π hI).μ_eq
  have hpos : 0 < hm π l g := by
    rw [← hm_sdOf π l M.flagTree Prod.fst σ.lam0 g]
    exact (sdOf π l M.flagTree Prod.fst σ.lam0).hm_pos π.μ_pos g
  have hσ0 : ∀ f, 0 ≤ (sdOf π l M.flagTree Prod.fst σ.lam0).σ (π.hist l g) f := fun f =>
    div_nonneg (π.μ_pos f.val).le ((sdOf π l M.flagTree Prod.fst σ.lam0).hm_pos π.μ_pos g).le
  have hs0 : ∀ t, Prop71.scell ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g)) t ⟨g, rfl⟩ =
      M.flagTree.key (dpt M σ l g + t) g - 2 ^ t * (cF M σ l g).2 := fun t =>
    scell_A33 π hI l g ⟨g, rfl⟩ t
  have hA : ∀ f' : (sdOf π l M.flagTree Prod.fst σ.lam0).Om (π.hist l g),
      ((sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g) f' =
          (sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g) ⟨g,
              rfl⟩ ↔ M.pt f'.val = M.pt g) := by
    intro f'
    change π.P f'.val = π.P g ↔ _
    rw [hP]
  have hcellH : ∀ x ∈ M.flagTree.cellP M.pt (dpt M σ l g + i) g, π.hist l x = π.hist l g := by
    intro x hx
    rw [Segments.FlagTree.mem_cellP] at hx
    exact hist_eq_A33 π hI (Nat.le_add_right _ _) (by rw [hP]; exact hx.1) hx.2
  have hcoarse : {f' : (sdOf π l M.flagTree Prod.fst σ.lam0).Om (π.hist l g) |
      (sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g) f' =
          (sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g) ⟨g, rfl⟩ ∧
      Prop71.scell ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g)) i f' = Prop71.scell
          ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g)) i ⟨g, rfl⟩} =
      {f' | f'.val ∈ M.flagTree.cellP M.pt (dpt M σ l g + i) g} := by
    ext f'
    simp only [Set.mem_ofPred_eq, Segments.FlagTree.mem_cellP]
    rw [scell_A33 π hI l g f' i, hs0 i, sub_left_inj, hA f']
  have hmc : Covariance.mass ((sdOf π l M.flagTree Prod.fst σ.lam0).σ
      (π.hist l g)) {f' | f'.val ∈ M.flagTree.cellP M.pt (dpt M σ l g + i) g} =
      M.flagTree.cmP M.pt (dpt M σ l g + i) g / hm π l g := by
    rw [mass_atom_A33 π l M.flagTree Prod.fst σ.lam0 g _ hcellH]
    congr 1
    exact sum_congr rfl fun x _ => hμ x
  have hfine_eq : ∀ k : ℤ, Covariance.mass ((sdOf π l M.flagTree Prod.fst σ.lam0).σ (π.hist l g))
      {f' | f'.val ∈ (M.flagTree.cellP M.pt (dpt M σ l g + i) g).filter
        (fun ω' => M.flagTree.key (dpt M σ l g + i + 1 + σ.r0) ω' = k)} =
      M.flagTree.mass ((M.flagTree.cellP M.pt (dpt M σ l g + i) g).filter
        (fun ω' => M.flagTree.key (dpt M σ l g + i + 1 + σ.r0) ω' = k)) / hm π l g := by
    intro k
    rw [mass_atom_A33 π l M.flagTree Prod.fst σ.lam0 g _ (fun x hx => hcellH x (mem_filter.1 hx).1)]
    congr 1
    exact sum_congr rfl fun x _ => hμ x
  have hfine : ∀ k : ℤ, Covariance.mass ((sdOf π l M.flagTree Prod.fst σ.lam0).σ (π.hist l g))
      {f' | f'.val ∈ (M.flagTree.cellP M.pt (dpt M σ l g + i) g).filter
        (fun ω' => M.flagTree.key (dpt M σ l g + i + 1 + σ.r0) ω' = k)} ≤
      Covariance.mass ((sdOf π l M.flagTree Prod.fst σ.lam0).σ (π.hist l g))
        {f' | (sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g) f' =
            (sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g) ⟨g, rfl⟩ ∧
          Prop71.scell ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g)) (i + 1 + σ.r0) f' =
            k - 2 ^ (i + 1 + σ.r0) * (cF M σ l g).2} := by
    intro k
    refine Covariance.mass_mono hσ0 ?_
    intro f' hf'
    simp only [Set.mem_ofPred_eq, mem_filter, Segments.FlagTree.mem_cellP] at hf' ⊢
    rw [hA f', scell_A33 π hI l g f' (i + 1 + σ.r0),
      show dpt M σ l g + (i + 1 + σ.r0) = dpt M σ l g + i + 1 + σ.r0 by omega, hf'.2]
    exact ⟨hf'.1.1, rfl⟩
  have hmaj : (sdOf π l M.flagTree Prod.fst σ.lam0).balanced (π.hist l g) i (Prop71.scell
      ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g)) i ⟨g, rfl⟩) := by
    unfold SD.balanced
    refine ⟨⟨g, rfl⟩, rfl, ?_⟩
    change i < nE π l g Prod.fst ∧ σ.lam0 ≤ M.flagTree.sb (d0 π l g Prod.fst + i) g
    rw [d0_A33 π hI]
    exact ⟨hi, hlam⟩
  unfold Prop71.good
  refine ⟨hmaj, kL - 2 ^ (i + 1 + σ.r0) * (cF M σ l g).2,
    kR - 2 ^ (i + 1 + σ.r0) * (cF M σ l g).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs0 i]
    have e : kL - 2 ^ (i + 1 + σ.r0) * (cF M σ l g).2 =
        kL + -(2 ^ (i + 1) * (cF M σ l g).2) * 2 ^ σ.r0 := by ring
    rw [e, Int.add_mul_ediv_right _ _ (show (2 : ℤ) ^ σ.r0 ≠ 0 by positivity), hkL]
    ring
  · rw [hs0 i]
    have e : kR - 2 ^ (i + 1 + σ.r0) * (cF M σ l g).2 =
        kR + -(2 ^ (i + 1) * (cF M σ l g).2) * 2 ^ σ.r0 := by ring
    rw [e, Int.add_mul_ediv_right _ _ (show (2 : ℤ) ^ σ.r0 ≠ 0 by positivity), hkR]
    ring
  · rw [hcoarse, hmc]
    refine le_trans ?_ (hfine kL)
    rw [hfine_eq kL, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmL hpos.le
  · rw [hcoarse, hmc]
    refine le_trans ?_ (hfine kR)
    rw [hfine_eq kR, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmR hpos.le
  · push_cast
    linarith

open Classical in
theorem mem_Gset_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {l : ℕ}
    {g : M.Φ} {p : ℕ} (hp : p ∈ Ico (dpt M σ l g) (dpt M σ (l + 1) g))
    (hgood : (pth M σ g).good p) :
    p - dpt M σ l g ∈ (Prop71.Gset ((sdOf π l M.flagTree Prod.fst σ.lam0).σ (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g))
            ((sdOf π l M.flagTree Prod.fst σ.lam0).nf (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).balanced (π.hist l g)) σ.α σ.γ σ.r0 ⟨g, rfl⟩) := by
  obtain ⟨hd1, hd2⟩ := mem_Ico.1 hp
  have hi : p - dpt M σ l g < nE π l g Prod.fst := by
    rw [nE_A33 π hI]
    omega
  unfold Prop71.Gset
  rw [mem_filter, mem_range]
  refine ⟨hi, good_A33 π hI hi ?_⟩
  rw [show dpt M σ l g + (p - dpt M σ l g) = p by omega]
  exact hgood

open Classical in
theorem prop3_3_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) {l : ℕ} {g : M.Φ}
    (hsel : π.selected l g) (hΛ : 0 ≤ σ.Lam) :
    σ.g1 * σ.K ≤ ((Prop71.Gset ((sdOf π l M.flagTree Prod.fst σ.lam0).σ (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g))
            ((sdOf π l M.flagTree Prod.fst σ.lam0).nf (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).balanced (π.hist l g)) σ.α σ.γ σ.r0 ⟨g,
            rfl⟩).card : ℝ) ∧
      0 ≤ aSeg π M.flagTree Prod.fst l g ∧ aSeg π M.flagTree Prod.fst l g ≤ σ.Lam * σ.K ∧
      Prop71.Cover ((sdOf π l M.flagTree Prod.fst σ.lam0).σ (π.hist l g))
          ((sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g))
            ((sdOf π l M.flagTree Prod.fst σ.lam0).nf (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).balanced (π.hist l g))
        σ.α σ.γ σ.r0 σ.B (Prop71.nu σ.α σ.g1) σ.Lam σ.K ⟨g, rfl⟩
            (aSeg π M.flagTree Prod.fst l g) := by
  obtain ⟨hl, hlt0, -, -, hg, ha, hc⟩ := (sel_iff_A π hI l g).1 hsel
  have hlt : dpt M σ (l + 1) g < M.stop g := hlt0
  have hitv := itv_eq_A33 hl hlt
  have haS := aSeg_A33 π hI hl hlt
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hg.trans (Nat.cast_le.2 ?_)
    apply Finset.card_le_card_of_injOn (fun p => p - dpt M σ l g)
    · intro p hp0
      rw [Finset.mem_coe, mem_filter, hitv] at hp0
      exact mem_Gset_A33 π hI hp0.1 hp0.2
    · intro p hp0 p' hp0' he0
      rw [Finset.mem_coe, mem_filter, hitv, mem_Ico] at hp0 hp0'
      have he1 : p - dpt M σ l g = p' - dpt M σ l g := he0
      omega
  · unfold aSeg
    exact sum_nonneg fun p _ => M.flagTree.infoP_nonneg _ p g
  · rw [haS]
    exact ha
  · unfold Prop71.Cover
    intro E hE1 hE2
    have hEn : ∀ p ∈ E, p + σ.B + dpt M σ l g ≤ dpt M σ (l + 1) g := by
      intro p hp
      have h1 : p + σ.B ≤ nE π l g Prod.fst := hE1 p hp
      rw [nE_A33 π hI] at h1
      have := dpt_mono (σ := σ) l g
      omega
    have hF1 : ∀ t ∈ E.image (fun p => p + dpt M σ l g), ∀ i ∈ Ico t (t + σ.B),
        i ∈ (pth M σ g).itv σ.K (dpt M σ (l + 1) g) := by
      intro t ht i hi
      obtain ⟨p, hp, hpt⟩ := mem_image.1 ht
      have hpt' : p + dpt M σ l g = t := hpt
      have h1 := hEn p hp
      have hi' := mem_Ico.1 hi
      rw [hitv, mem_Ico]
      omega
    have hF2 : ∀ t ∈ E.image (fun p => p + dpt M σ l g),
        ∀ t' ∈ E.image (fun p => p + dpt M σ l g), t < t' → t + σ.B ≤ t' := by
      intro t ht t' ht' hlt'
      obtain ⟨p, hp, hpt⟩ := mem_image.1 ht
      obtain ⟨p', hp', hpt'⟩ := mem_image.1 ht'
      have e1 : p + dpt M σ l g = t := hpt
      have e2 : p' + dpt M σ l g = t' := hpt'
      have := hE2 p hp p' hp' (by omega)
      omega
    have h := hc (E.image fun p => p + dpt M σ l g) hF1 hF2
    rw [← haS, card_image_of_injective _ (add_left_injective _)] at h
    refine le_trans h (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hΛ))
    refine Nat.cast_le.2 ?_
    apply Finset.card_le_card_of_injOn (fun p => p - dpt M σ l g)
    · intro p hp0
      unfold Segments.PathData.uncov at hp0
      rw [Finset.mem_coe, mem_filter, hitv] at hp0
      obtain ⟨hin, hgd, hW⟩ := hp0
      have hdp := (mem_Ico.1 hin).1
      rw [Finset.mem_coe, mem_filter]
      refine ⟨mem_Gset_A33 π hI hin hgd, fun q hq
        (hqp : q ≤ p - dpt M σ l g ∧ p - dpt M σ l g < q + σ.B) => ?_⟩
      exact hW (q + dpt M σ l g) (mem_image.2 ⟨q, hq, rfl⟩) ⟨by omega, by omega⟩
    · intro p hp0 p' hp0' he0
      unfold Segments.PathData.uncov at hp0 hp0'
      rw [Finset.mem_coe, mem_filter, hitv, mem_Ico] at hp0 hp0'
      have he1 : p - dpt M σ l g = p' - dpt M σ l g := he0
      omega

open Classical in
theorem h33_A33 (π : Proc M.N M.Φ (ℕ × ℤ)) (hI : π.toInput = treeInput M σ) (hΛ : 0 ≤ σ.Lam) :
    ∀ l g, π.selected l g →
      σ.g1 * σ.K ≤ ((Prop71.Gset ((sdOf π l M.flagTree Prod.fst σ.lam0).σ (π.hist l g))
          ((sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g))
            ((sdOf π l M.flagTree Prod.fst σ.lam0).nf (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).balanced (π.hist l g)) σ.α σ.γ σ.r0 ⟨g,
            rfl⟩).card : ℝ) ∧
      0 ≤ aSeg π M.flagTree Prod.fst l g ∧ aSeg π M.flagTree Prod.fst l g ≤ σ.Lam * σ.K ∧
      Prop71.Cover ((sdOf π l M.flagTree Prod.fst σ.lam0).σ (π.hist l g))
          ((sdOf π l M.flagTree Prod.fst σ.lam0).Pf (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).Sf (π.hist l g))
            ((sdOf π l M.flagTree Prod.fst σ.lam0).nf (π.hist l g))
        ((sdOf π l M.flagTree Prod.fst σ.lam0).balanced (π.hist l g))
        σ.α σ.γ σ.r0 σ.B (Prop71.nu σ.α σ.g1) σ.Lam σ.K ⟨g, rfl⟩
            (aSeg π M.flagTree Prod.fst l g) :=
  fun _ _ hs => prop3_3_A33 π hI hs hΛ

end A

end Prop37
end Halving
