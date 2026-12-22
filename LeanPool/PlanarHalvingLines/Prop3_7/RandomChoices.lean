/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_7
public import LeanPool.PlanarHalvingLines.Process.RandomChoices

/-! # Averaging resampling bounds over shift choices -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37

open Finset Process HorizInfo Choices

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
theorem Qat_succ_sub_sameV {π : Proc N Φ C} (l : ℕ) (g : Φ) (j : ℕ) :
    Eq37.Qat π l g (j + 1) ⊆ sameV π l g j := by
  intro x hx
  unfold Eq37.Qat at hx
  rw [mem_filter] at hx
  unfold sameV
  rw [mem_filter]
  exact ⟨hx.1, Rectangles.dyadicCell_nest _ _ _ _ _ j _ _ hx.2, congrArg Prod.fst hx.2⟩

open Classical in
theorem nearMid_le_bnd {π : Proc N Φ C} (hH : π.Hyp) (hδ : 0 < π.δK) (hC : 0 ≤ π.Cc) {κx : ℝ}
    {l J Jt : ℕ} (hJ : J ≤ Jt) (g : Φ) :
    ∑ j ∈ range J, (if NearMid π κx l g j then HorizInfo.hw hH l g j else 0) ≤
      if π.selected l g then Choices.bnd π κx Jt l g else 0 := by
  by_cases hs : π.selected l g
  swap
  · rw [ite_eq_right hs]
    refine le_of_eq (sum_eq_zero fun j _ => ?_)
    unfold HorizInfo.hw
    by_cases h2 : Proc.Regular hH l g ∧ j < Proc.leafDepth hH l g
    · exact absurd h2.1.1 hs
    · simp [h2]
  rw [ite_eq_left hs]
  have hD0 : 0 ≤ π.Dsc l g := π.Dsc_nonneg hδ.le l g
  have hct : ∀ j, 0 ≤ Boundary.countedTrunc
      (Choices.σN π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g)) π.Cc (π.Dsc l g) κx
      (Choices.nshift (π.J + 1) (Choices.svec ((π.θ l (π.hist l g)).1, (π.θ l (π.hist l g)).2.1)))
      (Choices.zN π l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)) j := fun j =>
    Choices.countedTrunc_nonneg (Choices.σN_mono π _ _ _ _ _)
        (Choices.σN_nonneg π _ _ _ _ _) hC hD0 _ _ j
  have hext : ∑ j ∈ range J, (if NearMid π κx l g j then HorizInfo.hw hH l g j else 0) ≤
      ∑ j ∈ range Jt, (if NearMid π κx l g j then HorizInfo.hw hH l g j else 0) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hJ) (fun j _ _ => by
      split_ifs
      · exact hw_nonneg hH l g j
      · exact le_rfl)
  refine hext.trans ?_
  unfold Choices.bnd Choices.Bterm
  refine sum_le_sum fun j _ => ?_
  by_cases hnm : NearMid π κx l g j
  swap
  · rw [ite_eq_right hnm]; exact hct j
  rw [ite_eq_left hnm]
  unfold HorizInfo.hw
  by_cases hr : Proc.Regular hH l g ∧ j < Proc.leafDepth hH l g
  swap
  · rw [ite_eq_right hr]; exact hct j
  rw [ite_eq_left hr]
  have hg := Proc.good_of_flag hH l g
  have hm := Choices.tree_mass_eq π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) hg
  set T := Proc.treeOf hH l g with hT
  set x := Proc.ptOf hH l g with hx
  have hmj : T.mass j x = Choices.σN π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g)
      (Boundary.cell (Choices.gshift π l (π.hist l g)) j
        (Choices.zN π l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g))) := hm j x
  have hmj1 : T.mass (j + 1) x = Choices.σN π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g)
      (Boundary.cell (Choices.gshift π l (π.hist l g)) (j + 1)
        (Choices.zN π l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g))) := hm (j + 1) x
  have hgs : Choices.gshift π l (π.hist l g) =
      Choices.nshift (π.J + 1) (Choices.svec ((π.θ l (π.hist l g)).1, (π.θ l (π.hist l g)).2.1)) :=
    rfl
  have hmass : (2 : ℝ) ^ (-π.Dsc l g) ≤ T.mass j x := by
    have hns := Rectangles.Tree.not_stops_of_lt (T := T) hr.2
    unfold Rectangles.Tree.Stops at hns
    push Not at hns
    exact hns.1.le
  have hnear : Boundary.NearBdry κx (Choices.gshift π l (π.hist l g)) j
      (Choices.zN π l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)) := by
    apply Choices.nearBdry_of_xmid π l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
      (π.rootW_pos hg) j
    have := hnm
    unfold NearMid xN Covariance.dleft Covariance.dcell at this
    exact this.le
  unfold Boundary.countedTrunc
  rw [← hgs, ← hmj, ite_eq_left ⟨hmass, hnear⟩]
  unfold Boundary.truncInfo
  rw [← hmj, ← hmj1]
  have hb := Eq37.uInfo_bounds hH hr.1 hr.2
  by_cases h0 : T.mass (j + 1) x = 0
  · rw [ite_eq_left h0]; exact hb.2
  rw [ite_eq_right h0]
  refine le_min ?_ hb.2
  have hs' := hr.1.1
  have hZ := Eq37.atom_mass_pos hs'
  have hq := Eq37.mass_eq hH hs' j
  have hq1 := Eq37.mass_eq hH hs' (j + 1)
  have hQpos : 0 < ∑ y ∈ Eq37.Qat π l g j, π.μ y :=
    lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun y _ => (π.μ_pos y).le)
      (show g ∈ Eq37.Qat π l g j from mem_filter.2 ⟨π.self_mem_atom l g hs', rfl⟩))
  have hQ1pos : 0 < ∑ y ∈ Eq37.Qat π l g (j + 1), π.μ y :=
    lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun y _ => (π.μ_pos y).le)
      (show g ∈ Eq37.Qat π l g (j + 1) from mem_filter.2 ⟨π.self_mem_atom l g hs', rfl⟩))
  have hsub : ∑ y ∈ Eq37.Qat π l g (j + 1), π.μ y ≤ ∑ y ∈ sameV π l g j, π.μ y :=
    sum_le_sum_of_subset_of_nonneg (Qat_succ_sub_sameV l g j) (fun y _ _ => (π.μ_pos y).le)
  have hratio : T.mass (j + 1) x / T.mass j x ≤ px hH l g j := by
    rw [hq, hq1, Eq37.px_eq hH hs']
    rw [div_div_div_cancel_right₀ hZ.ne']
    exact div_le_div_of_nonneg_right hsub hQpos.le
  have hrpos : 0 < T.mass (j + 1) x / T.mass j x := by
    rw [hq, hq1, div_div_div_cancel_right₀ hZ.ne']
    exact div_pos hQ1pos hQpos
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hrpos hratio
  rw [Eq37.uInfo_eq]
  have e : Real.logb 2 (T.mass j x / T.mass (j + 1) x) =
      -Real.logb 2 (T.mass (j + 1) x / T.mass j x) := by
    rw [← Real.logb_inv, inv_div]
  rw [e]
  linarith

section Fam

variable (I : Input N Φ C) (Pa : Params) {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ) [NeZero L]

open Classical in
theorem avg_choiceFam (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) {n : ℕ} (hn : n ≤ L) :
    Avg (wθ L Pa.δK) (choiceFam I Pa L) n where
  nonneg := wθ_nonneg hδ hR
  total := sum_wθ hδ hR
  resample := by
    intro l hl G hG
    have hlL : l < L := lt_of_lt_of_le hl hn
    set k : Fin L := ⟨l, hlL⟩ with hk
    have hsame1 : ∀ ω : Draw L Pa.nR Pa.J,
        SameUpTo l (updS (choiceFam I Pa L ω) l (ω.1 k)) (choiceFam I Pa L ω) := by
      intro ω
      have eθ := fun h => Eq37.θ_updS (choiceFam I Pa L ω) l (ω.1 k) h
      refine ⟨⟨rfl, rfl, Eq37.RecF_updS (choiceFam I Pa L ω) l (ω.1 k) l le_rfl, fun h => ?_,
        fun h => ?_⟩, fun h => ?_⟩
      · rw [eθ h]
      · rw [eθ h]
      · rw [eθ h, scale_choiceFam, scl_of_lt _ hlL]
    have hsame2 : ∀ (ω : Draw L Pa.nR Pa.J) (d d' : Fin Pa.nR),
        SameUpTo l (updS (choiceFam I Pa L (Function.update ω.1 k d', ω.2)) l d)
          (updS (choiceFam I Pa L ω) l d) := by
      intro ω d d'
      have e1 := fun h => Eq37.θ_updS (choiceFam I Pa L (Function.update ω.1 k d', ω.2)) l d h
      have e2 := fun h => Eq37.θ_updS (choiceFam I Pa L ω) l d h
      refine ⟨⟨rfl, rfl, ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
      · rw [Eq37.RecF_updS (choiceFam I Pa L (Function.update ω.1 k d', ω.2)) l d l le_rfl,
          Eq37.RecF_updS (choiceFam I Pa L ω) l d l le_rfl]
        exact RecF_update I Pa L ω hlL d'
      · rfl
      · rfl
      · rw [e1 h, e2 h]
    have e1 : ∀ ω, G (choiceFam I Pa L ω) = G (updS (choiceFam I Pa L ω) l (ω.1 k)) :=
      fun ω => (hG _ _ (hsame1 ω)).symm
    have hres := resample_scale (J := Pa.J) hδ hR k
      (fun ω d => G (updS (choiceFam I Pa L ω) l d))
      (fun ω d d' => hG _ _ (hsame2 ω d d'))
    simp only [e1]
    exact hres

open Classical in
theorem hNear_choiceFam (hH : ∀ ω, (choiceFam I Pa L ω).Hyp) (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR)
    (hC : 0 ≤ Pa.Cc) {J : ℕ} (hJ : J ≤ Jt) (hJt : Jt ≤ Pa.J) (i : Fin m) (hκ0 : 0 < κs i)
    (hκ1 : κs i ≤ 1 / 2) {n : ℕ} (hn : n ≤ L) :
    Hbad (wθ L Pa.δK) (choiceFam I Pa L) hH n J
        (fun ω l g j => NearMid (choiceFam I Pa L ω) (κs i) l g j) ≤
      (m * Kgrid (κs i) Pa.Cc Jt Pa.J) * EDsel (wθ L Pa.δK) (choiceFam I Pa L) n := by
  have h1 : Hbad (wθ L Pa.δK) (choiceFam I Pa L) hH n J
        (fun ω l g j => NearMid (choiceFam I Pa L ω) (κs i) l g j) ≤
      Packing.avg (wθ L Pa.δK) (fun ω => Packing.Ex (choiceFam I Pa L ω) (fun g =>
        ∑ l ∈ range n, if (choiceFam I Pa L ω).selected l g then
          Choices.bnd (choiceFam I Pa L ω) (κs i) Jt l g else 0)) := by
    unfold Hbad Packing.avg Packing.Ex
    refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) ((choiceFam I Pa L ω).μ_pos g).le)
      (wθ_nonneg hδ hR ω)
    exact nearMid_le_bnd (hH ω) hδ hC hJ g
  refine h1.trans ((bnd_total I Pa κs Jt L hδ hR hC hJt i hκ0 hκ1 hn).trans (le_of_eq ?_))
  rfl

open Classical in
theorem prop3_7_choiceFam (hH : ∀ ω, (choiceFam I Pa L ω).Hyp) (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR)
    (hC1 : 1 ≤ Pa.Cc) {n J : ℕ} (hn : n ≤ L) (hJJ : J ≤ Jt) (hJt : Jt ≤ Pa.J)
    (hJ : ∀ ω l g, Proc.leafDepth (hH ω) l g ≤ J)
    (i : Fin m) (hκ0 : 0 < κs i) (hκ1 : κs i ≤ 1 / 2)
    {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ} {ky : C → ℤ}
    (hL : ∀ ω, Link (choiceFam I Pa L ω) T θs dep ky)
    {ν K ca Λ ε CB : ℝ} (hν : 0 < ν) (hK : 0 < K) (hδν : Pa.δK ≤ ν * K)
    (ha : ∀ ω l g, (choiceFam I Pa L ω).selected l g →
      aSeg (choiceFam I Pa L ω) T dep l g ≤ ca * K)
    (hΛ : ca * K + ν * K + (Pa.Cc + 1) * Pa.δK ≤ Λ * K)
    {Eset : Proc N Φ C → ℕ → Φ → Prop} {Xset : Proc N Φ C → ℕ → Φ → Finset ℕ}
    (hEinv : ∀ l (π₁ π₂ : Proc N Φ C), SameShift l π₁ π₂ → Eset π₁ l = Eset π₂ l)
    (hXinv : ∀ l (π₁ π₂ : Proc N Φ C), SameShift l π₁ π₂ → Xset π₁ l = Xset π₂ l)
    (hEmass : ∀ ω, ∀ l < n, ∑ g, (choiceFam I Pa L ω).μ g *
      (if Eset (choiceFam I Pa L ω) l g then (1 : ℝ) else 0) ≤ ε)
    (hXmass : ∀ ω, ∀ l < n, ∑ g, (choiceFam I Pa L ω).μ g *
      ((Xset (choiceFam I Pa L ω) l g).card : ℝ) ≤ CB)
    (hP : ∀ ω, Prop71At (choiceFam I Pa L ω) T dep ν Λ (κs i) K Eset Xset)
    {W Ncal Cs Cv ζ : ℝ} (hW : W = Rectangles.Dbar Pa.δK Pa.nR * Ncal) (hN : 0 < Ncal)
    (hnC : (n : ℝ) ≤ Cs * Ncal) (hEv : HorizInfo.Ev (wθ L Pa.δK) (choiceFam I Pa L) n ≤ Cv * W)
    (hCB : 0 ≤ CB)
    (h1 : m * Kgrid (κs i) Pa.Cc Jt Pa.J * Cs ≤ ζ / 6)
    (h2 : 3 * Pa.Cc * Cs * (2 : ℝ) ^ (-(ν * K / 3)) ≤ ζ / 6)
    (h3 : 3 * Pa.Cc * Cv * Rectangles.Dbar Pa.δK Pa.nR / (ν * K) ≤ ζ / 6)
    (h4 : Pa.Cc * Cs * ε ≤ ζ / 6) (h5 : 2 * Pa.Cc * CB * Cs / Pa.nR ≤ ζ / 6)
    (h6 : Cs * (1 + CB) / (Rectangles.Dbar Pa.δK Pa.nR * Real.log 2) ≤ ζ / 6) :
    Packing.avg (wθ L Pa.δK) (fun ω => Packing.Hsum (hH ω) n) ≤ ζ * W := by
  have hρ1 : 0 ≤ m * Kgrid (κs i) Pa.Cc Jt Pa.J :=
    mul_nonneg (Nat.cast_nonneg m) (Kgrid_nonneg hκ0 hκ1 (by linarith) Jt Pa.J)
  exact prop3_7 (avg_choiceFam I Pa L hδ hR hn) hJ hL (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hC1 hδ hR hν hK hδν ha hΛ hEinv hXinv hEmass hXmass hP
    (hNear_choiceFam I Pa κs Jt L hH hδ hR (by linarith) hJJ hJt i hκ0 hκ1 hn)
    hW hN hnC hEv hρ1 hCB h1 h2 h3 h4 h5 h6

end Fam

end Prop37
end Halving
