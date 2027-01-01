/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop37.Prop71Concl
public import LeanPool.PlanarHalvingLines.Process.TreeInputLink

/-! # Tree hypotheses for resampling -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37

open Finset Process HorizInfo

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
theorem dcell_sN_key {π : Proc N Φ C} {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ}
    {ky : C → ℤ} (hL : Link π T θs dep ky) (l : ℕ) (g g' : Φ) (i : ℕ) :
    Covariance.dcell i (sN π l g g') = T.key (dep (c0 π l g) + i) g' - 2 ^ i * ky (c0 π l g) := by
  rw [hL.key_eq, ← Int.floor_sub_intCast]
  unfold Covariance.dcell sN
  rw [hL.sc_eq, hL.wc_eq]
  congr 1
  push_cast
  rw [pow_add]
  field_simp
  ring
open Classical in
theorem bM_sub_le {o K : ℕ} (hoK : o < K) (l : ℕ) :
    (TreeInput.bM o K (l + 1) - 1) - (TreeInput.bM o K l - 1) ≤ K := by
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h
    rw [TreeInput.bM_succ, TreeInput.bM_zero]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [TreeInput.bM_succ_succ]
    omega

section Model

variable {M : SlopeTree.TreeModel} {σ : TreeInput.SegPar} {π : Proc M.N M.Φ (ℕ × ℤ)}

open Classical in
theorem c0_A (hI : π.toInput = TreeInput.treeInput M σ) (l : ℕ) (g : M.Φ) :
    c0 π l g = TreeInput.cF M σ l g := by
  unfold c0
  rw [Proc.hist_fst]
  exact TreeInput.cell_A π hI l g

open Classical in
theorem cOf_A (hI : π.toInput = TreeInput.treeInput M σ) (l : ℕ) (g : M.Φ) :
    π.cOf l g = TreeInput.cF M σ (l + 1) g :=
  TreeInput.cell_A π hI (l + 1) g

open Classical in
theorem d0_A (hI : π.toInput = TreeInput.treeInput M σ) (l : ℕ) (g : M.Φ) :
    d0 π l g Prod.fst = TreeInput.dpt M σ l g := by
  unfold d0
  rw [c0_A hI]
  rfl

open Classical in
theorem nE_A (hI : π.toInput = TreeInput.treeInput M σ) (l : ℕ) (g : M.Φ) :
    nE π l g Prod.fst = TreeInput.dpt M σ (l + 1) g - TreeInput.dpt M σ l g := by
  unfold nE
  rw [cOf_A hI, c0_A hI]
  rfl

open Classical in
theorem dpt_hist (hI : π.toInput = TreeInput.treeInput M σ) {l : ℕ} {g₀ f : M.Φ}
    (e : π.hist l f = π.hist l g₀) : TreeInput.dpt M σ l f = TreeInput.dpt M σ l g₀ := by
  have h : c0 π l f = c0 π l g₀ := by unfold c0; rw [e]
  rw [c0_A hI, c0_A hI] at h
  exact congrArg Prod.fst h

open Classical in
theorem dcell_sN_A (hI : π.toInput = TreeInput.treeInput M σ) {l : ℕ} {g₀ f : M.Φ}
    (e : π.hist l f = π.hist l g₀) (i : ℕ) :
    Covariance.dcell i (sN π l f f) =
      M.flagTree.key (TreeInput.dpt M σ l g₀ + i) f - 2 ^ i * (TreeInput.cF M σ l g₀).2 := by
  rw [sN_hist e, dcell_sN_key (TreeInput.link_A π hI) l g₀ f i, c0_A hI l g₀]
  rfl

open Classical in
theorem dcell_sN_eq_iff (hI : π.toInput = TreeInput.treeInput M σ) {l : ℕ} {g₀ f f' : M.Φ}
    (e : π.hist l f = π.hist l g₀) (e' : π.hist l f' = π.hist l g₀) (i : ℕ) :
    Covariance.dcell i (sN π l f f) = Covariance.dcell i (sN π l f' f') ↔
      M.flagTree.key (TreeInput.dpt M σ l g₀ + i) f = M.flagTree.key (TreeInput.dpt M σ l g₀ +
          i) f' := by
  rw [dcell_sN_A hI e, dcell_sN_A hI e']
  exact sub_left_inj

open Classical in
theorem lt_dpt_iff {l D : ℕ} {f f' : M.Φ} (h : M.flagTree.key D f = M.flagTree.key D f') :
    D < TreeInput.dpt M σ l f ↔ D < TreeInput.dpt M σ l f' := by
  constructor
  · intro h1
    by_contra h2
    have := TreeInput.dpt_congr (σ := σ) (l := l) (g := f') (g' := f) h (not_lt.1 h2)
    omega
  · intro h1
    by_contra h2
    have := TreeInput.dpt_congr (σ := σ) (l := l) (g := f) (g' := f') h.symm (not_lt.1 h2)
    omega

open Classical in
theorem Hy_A (hI : π.toInput = TreeInput.treeInput M σ) (hA : 1 ≤ π.A) (hoK : σ.o < σ.K) :
    ∀ l g, (sdOf π l M.flagTree Prod.fst σ.lam0).Hy (π.hist l g) σ.K := by
  intro l g
  have hstop : ∀ f f' : (sdOf π l M.flagTree Prod.fst σ.lam0).Om (π.hist l g), ∀ i,
      Covariance.dcell i (sN π l f.val f.val) = Covariance.dcell i (sN π l f'.val f'.val) →
        (i < nE π l f.val Prod.fst ↔ i < nE π l f'.val Prod.fst) := by
    intro f f' i hc
    have e : π.hist l f.val = π.hist l g := f.property
    have e' : π.hist l f'.val = π.hist l g := f'.property
    have hk := (dcell_sN_eq_iff hI e e' i).1 hc
    have h1 := lt_dpt_iff (σ := σ) (l := l + 1) hk
    rw [nE_A hI, nE_A hI, dpt_hist hI e, dpt_hist hI e']
    constructor
    · intro h
      have := h1.1 (by omega)
      omega
    · intro h
      have := h1.2 (by omega)
      omega
  have hmaj' : ∀ (f : (sdOf π l M.flagTree Prod.fst σ.lam0).Om (π.hist l g)) (i : ℕ),
      (sdOf π l M.flagTree Prod.fst σ.lam0).balanced (π.hist l g) i (Covariance.dcell i
          (sN π l f.val f.val)) →
        i < nE π l f.val Prod.fst ∧ σ.lam0 ≤ M.flagTree.sb (TreeInput.dpt M σ l g + i) f.val := by
    intro f i hmj
    have e : π.hist l f.val = π.hist l g := f.property
    have hmj' : ∃ f' : (sdOf π l M.flagTree Prod.fst σ.lam0).Om (π.hist l g),
        Covariance.dcell i (sN π l f'.val f'.val) = Covariance.dcell i (sN π l f.val f.val) ∧
          (i < nE π l f'.val Prod.fst ∧ σ.lam0 ≤ M.flagTree.sb (d0 π l f'.val Prod.fst +
              i) f'.val) := hmj
    obtain ⟨f', hc, hn, hsb⟩ := hmj'
    have e' : π.hist l f'.val = π.hist l g := f'.property
    refine ⟨(hstop f' f i hc).1 hn, ?_⟩
    have hk := (dcell_sN_eq_iff hI e' e i).1 hc
    rw [d0_A hI, dpt_hist hI e'] at hsb
    exact le_of_le_of_eq hsb (M.flagTree.sb_congr hk)
  refine Hy_of (TreeInput.hyp_A π hI hA) l M.flagTree Prod.fst σ.lam0 σ.K g
    (fun f i hmj => (hmaj' f i hmj).1) ?_
  intro f
  have e : π.hist l f.val = π.hist l g := f.property
  have hD : TreeInput.dpt M σ l f.val = TreeInput.dpt M σ l g := dpt_hist hI e
  have hpos : ∀ i, i < nE π l f.val Prod.fst →
      (sdOf π l M.flagTree Prod.fst σ.lam0).balanced (π.hist l g) i (Covariance.dcell i
          (sN π l f.val f.val)) →
        TreeInput.dpt M σ l g + i < TreeInput.dpt M σ (l + 1) f.val ∧
          (TreeInput.pth M σ f.val).maj (TreeInput.dpt M σ l g + i) := by
    intro i hi hmj
    have h2 := (hmaj' f i hmj).2
    rw [nE_A hI, hD] at hi
    exact ⟨by omega, h2⟩
  refine le_trans (Finset.card_le_card_of_injOn
    (t := Ico (TreeInput.bM σ.o σ.K l - 1) (TreeInput.bM σ.o σ.K (l + 1) - 1))
    (fun i => (TreeInput.pth M σ f.val).mc (TreeInput.dpt M σ l g + i)) ?_ ?_) ?_
  · intro i hi
    obtain ⟨hi1, hi2⟩ := mem_filter.1 (Finset.mem_coe.1 hi)
    obtain ⟨h1, hm⟩ := hpos i (mem_range.1 hi1) hi2
    have hs : TreeInput.dpt M σ l g + i < M.stop f.val :=
      lt_of_lt_of_le h1 (TreeInput.dpt_le_stop (σ := σ) (l + 1) f.val)
    have e1 := (TreeInput.pth M σ f.val).mc_succ_of_maj hm
    have h3 := (TreeInput.dpt_le_iff (σ := σ) (l := l) hs).1 (by omega)
    simp only [Finset.mem_coe, mem_Ico]
    constructor
    · omega
    · by_contra hc
      have := (TreeInput.dpt_le_iff (σ := σ) (l := l + 1) hs).2 (by omega)
      omega
  · intro i hi i' hi' he
    obtain ⟨hi1, hi2⟩ := mem_filter.1 (Finset.mem_coe.1 hi)
    obtain ⟨hi1', hi2'⟩ := mem_filter.1 (Finset.mem_coe.1 hi')
    have := (TreeInput.pth M σ f.val).eq_of_mc_eq (hpos i (mem_range.1 hi1) hi2).2
      (hpos i' (mem_range.1 hi1') hi2').2 he
    omega
  · rw [Nat.card_Ico]
    exact bM_sub_le hoK l

end Model

end Prop37
end Halving
