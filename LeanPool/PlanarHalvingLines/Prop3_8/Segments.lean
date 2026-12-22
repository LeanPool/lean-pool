/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_8.Hyp

/-! # Growth conditions across successive segments -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop38

open Finset Process SlopeTree TreeInput

section Proc

variable {M : TreeModel} {σ : SegPar} (π : Proc M.N M.Φ (ℕ × ℤ))

open Classical in
theorem seg_angAm (hI : π.toInput = treeInput M σ) (k : ℕ) (g : M.Φ) :
    π.model.angF.am k g = M.flagTree.cm (dpt M σ k g) g := by
  have hμ := mu_A π hI
  have hc := cell_A π hI
  unfold Rectangles.Filt.am Rectangles.atomMass Rectangles.massOf
  unfold Segments.FlagTree.cm Segments.FlagTree.cmP Segments.FlagTree.mass Segments.FlagTree.cellP
  refine Finset.sum_congr ?_ (fun g' _ => hμ g')
  ext g'
  simp only [mem_filter, mem_univ, true_and, Segments.FlagTree.triv]
  change π.cell k (π.S g') = π.cell k (π.S g) ↔
    M.flagTree.key (dpt M σ k g) g' = M.flagTree.key (dpt M σ k g) g
  rw [hc, hc]
  exact cF_eq_iff_key k g g'

open Classical in
theorem seg_al_eq (hI : π.toInput = treeInput M σ) (k : ℕ) (g : M.Φ) :
    π.model.al k g = ∑ i ∈ Ico (dpt M σ k g) (dpt M σ (k + 1) g), M.flagTree.J i g := by
  have hpos : 0 < π.model.angF.μ g := by
    change 0 < π.μ g
    rw [mu_A π hI]; exact M.flagTree.μ_pos g
  change π.model.angF.info k g = _
  rw [Rectangles.Filt.info_eq _ k hpos, seg_angAm π hI k g, seg_angAm π hI (k + 1) g]
  have hab := dpt_mono (σ := σ) k g
  have h1 : ∑ i ∈ range (dpt M σ k g), M.flagTree.J i g =
      Real.logb 2 (M.flagTree.cm 0 g) - Real.logb 2 (M.flagTree.cm (dpt M σ k g) g) :=
    M.flagTree.sum_infoP Segments.FlagTree.triv _ g
  have h2 : ∑ i ∈ range (dpt M σ (k + 1) g), M.flagTree.J i g =
      Real.logb 2 (M.flagTree.cm 0 g) - Real.logb 2 (M.flagTree.cm (dpt M σ (k + 1) g) g) :=
    M.flagTree.sum_infoP Segments.FlagTree.triv _ g
  have h3 : ∑ i ∈ range (dpt M σ k g), M.flagTree.J i g +
      ∑ i ∈ Ico (dpt M σ k g) (dpt M σ (k + 1) g), M.flagTree.J i g =
        ∑ i ∈ range (dpt M σ (k + 1) g), M.flagTree.J i g :=
    Finset.sum_range_add_sum_Ico _ hab
  linarith

open Classical in
theorem seg_al_succ_ge (hI : π.toInput = treeInput M σ) {l : ℕ} {g : M.Φ}
    (hlt : dpt M σ (l + 1 + 1) g < M.stop g) :
    -Real.logb 2 (1 - σ.lam0) * σ.K ≤ π.model.al (l + 1) g := by
  have h12 := dpt_mono (σ := σ) (l + 1) g
  have e1 := (dpt_maj (σ := σ) (l := l + 1) (g := g) (by rw [bM_succ]; omega) (by omega)).2
  have e2 := (dpt_maj (σ := σ) (l := l + 1 + 1) (by rw [bM_succ]; omega) hlt).2
  rw [bM_succ_succ] at e2
  have h := (pth M σ g).sum_Ico_ge (c0 := -Real.logb 2 (1 - σ.lam0))
    (fun i => M.flagTree.infoP_nonneg _ i g) (fun i hi => M.flagTree.J_ge_of_sb hi) h12
  rw [show (pth M σ g).mc (dpt M σ (l + 1 + 1) g) - (pth M σ g).mc (dpt M σ (l + 1) g) = σ.K
    by omega] at h
  rw [seg_al_eq π hI (l + 1) g]
  exact h
end Proc

open Classical in
theorem nextSeg_holds : NextSegStmt := by
  intro M σ π hI n g
  have key : ∀ a b : ℕ, a < b →
      π.model.al (a + 1) g < -Real.logb 2 (1 - σ.lam0) * σ.K → π.selected b g → False := by
    intro a b hab ha hb
    have h1 : M.stop g ≤ dpt M σ (a + 1 + 1) g := by
      by_contra h
      have := seg_al_succ_ge π hI (l := a) (not_le.1 h)
      linarith
    have h2 : dpt M σ (b + 1) g < M.stop g := ((sel_iff_A π hI b g).1 hb).2.1
    have h3 := dpt_mono' (σ := σ) (show a + 1 + 1 ≤ b + 1 by omega) g
    omega
  rw [Finset.sum_boole]
  have hcard : ((range n).filter (fun l => π.selected l g ∧ π.model.al (l + 1) g <
      -Real.logb 2 (1 - σ.lam0) * σ.K)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h ha.2.2 hb.2.1
    · exact key b a h hb.2.2 ha.2.1
  exact_mod_cast hcard

end Prop38
end Halving
