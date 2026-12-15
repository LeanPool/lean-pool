/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.PowSave.Cost
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Copy
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Contact.Prefixes
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Crude.Minima

/-! Transferring an optimal route controls the shifted joint minimum for every fresh field. -/

public section

open SimpleGraph
open scoped NNReal ENNReal BigOperators

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem powSave_famMin_le_exit {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    {I : Finset ℤ} (hI : I.Nonempty) (g f : ℤ → ℝ) (y : ℤ) :
    famMin n ω I g f ≤ famArrival n ω I g (vtx n y) + (f y : EReal) := by
  have hn' : (0 : ℤ) + 2 ≤ n := by exact_mod_cast hn
  have hx : InStrip 0 n (vtx n y) := ⟨Int.natCast_nonneg _, le_rfl⟩
  obtain ⟨i, hi⟩ := hI
  have hst := stripTime_lt_top hn' ω (crude_inStrip_vtx_left (by omega) i) hx
  have hfin := (famArrival_le_offer (n : ℤ) ω g hi (vtx n y)).trans_lt
    (EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ennreal_eq_top_iff.not.mpr hst.ne))
  have hf : termCost n ω f (vtx n y) ≤ (f y : EReal) := by
    have h := iInf_le (fun l : ℤ => (stripTime 0 n ω (vtx n y) (vtx n l) : EReal) + (f l : EReal)) y
    unfold termCost
    simpa only [stripTime_self, EReal.coe_ennreal_zero, zero_add] using h
  exact (famMin_le_famArrival_add_termCost (n : ℤ) ω I g f _ hfin).trans (add_le_add_right hf _)

private theorem powSave_winner_strict {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    {I J : Finset ℤ} (hI : I.Nonempty) (hJ : J.Nonempty) {g h f : ℤ → ℝ}
    {i y : ℤ} (hi : i ∈ I) (q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y))
    (hq : IsStripWalk 0 n q)
    (hmin : famMin n ω I g f = ((g i + (walkCost ω q : ℝ) + f y : ℝ) : EReal))
    (hwin : famMin n ω I g f ≤ famMin n ω J h f)
    (hnt : famArrival n ω I g (vtx n y) ≠ famArrival n ω J h (vtx n y)) :
    ∀ x ∈ q.support, famArrival n ω I g x < famArrival n ω J h x := by
  have h₁ := powSave_famMin_le_exit hn ω hI g f y
  have h₂ := powSave_famMin_le_exit hn ω hJ h f y
  have hreach : famArrival n ω I g (vtx n y) ≤ (g i : EReal) + ((walkCost ω q : ℝ≥0∞) : EReal) :=
    (famArrival_le_offer (n : ℤ) ω g hi (vtx n y)).trans (add_le_add_right
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost 0 n ω q hq)) _)
  have hle : (g i : EReal) + ((walkCost ω q : ℝ≥0∞) : EReal) ≤ famArrival n ω I g (vtx n y) := by
    rw [hmin, EReal.coe_add, EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real] at h₁
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h₁
  have hsl : famArrival n ω I g (vtx n y) < famArrival n ω J h (vtx n y) := by
    refine le_of_not_gt (fun hl => ?_) |>.lt_of_ne hnt
    have hh := hwin.trans h₂
    rw [hmin, EReal.coe_add, EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real] at hh
    exact hl.not_ge (hreach.trans ((EReal.addLECancellable_coe _).add_le_add_iff_right.mp hh))
  let C := powCompetition n I J g h f
  have hsl' : C.A₁ ω (vtx n y) < C.A₂ ω 0 (vtx n y) := by
    change famArrival n ω I g (vtx n y) < famArrival n ω J (fun i => h i + 0) (vtx n y)
    simpa only [add_zero] using hsl
  intro x hx
  have hh := C.A₁_lt_A₂_of_mem_support ω 0 hi q hq (le_antisymm hle hreach) hsl' hx
  change famArrival n ω I g x < famArrival n ω J (fun i => h i + 0) x at hh
  simpa only [add_zero] using hh

/-- The nonincrease estimate before using any switch saving. -/
theorem powSave_nonincrease {n m : ℕ} (hn : 2 ≤ n)
    {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} (lag : ℝ) (ω ρ : Config 1) (L : ℝ≥0∞)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hnt : OfferNoTies 0 n ω (I.image (vtx 0)) (fun w => g₁ (w.2 0))
      (J.image (vtx 0)) (fun w => g₂ (w.2 0) + lag))
    (hmin₁ : ∃ i ∈ I, ∃ y : ℤ, ∃ q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y),
      IsStripWalk 0 n q ∧ q.IsPath ∧ famMin n ω I g₁ f = ((g₁ i + (walkCost ω q : ℝ) + f y : ℝ) :
        EReal))
    (hmin₂ : ∃ i ∈ J, ∃ y : ℤ, ∃ q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y),
      IsStripWalk 0 n q ∧ q.IsPath ∧ famMin n ω J (fun i => g₂ i + lag) f =
        ((g₂ i + lag + (walkCost ω q : ℝ) + f y : ℝ) : EReal))
    (hexcess : ∀ (move : Bool) (i y : ℤ) (q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)),
        i ∈ (if move then I else J) → IsStripWalk 0 n q →
        (∀ x, q.support.count x ≤ 2) →
        (∀ x ∈ q.support, if move then PowStrictFirst n I J g₁ g₂ lag ω x
          else PowStrictSecond n I J g₁ g₂ lag ω x) →
        (((if move then g₁ i else g₂ i + lag) + (walkCost ω q : ℝ) + f y : ℝ) : EReal) ≤
          (powCompetition n I J g₁ g₂ f).U ω lag + 3 →
        (∑ j ∈ Finset.range q.length, powEdgeExcess move m ω ρ (q.getVert j) (q.getVert (j + 1))) ≤
          L) :
    powShiftedTwoMin n m ρ I J g₁ g₂ f lag ≤ (powCompetition n I J g₁ g₂ f).U ω lag + (L : EReal)
      := by
  classical
  let C := powCompetition n I J g₁ g₂ f
  have hnt' (y : ℤ) : C.A₁ ω (vtx n y) ≠ C.A₂ ω lag (vtx n y) := by
    have hs : InStrip 0 n (vtx n y) := ⟨Int.natCast_nonneg _, le_rfl⟩
    have h := hnt (vtx n y) (vtx n y) hs hs
    rw [(powTransfer_offer_eq n I J g₁ g₂ f lag ω _).1,
      (powTransfer_offer_eq n I J g₁ g₂ f lag ω _).2] at h
    exact h
  have run (move : Bool) (i y : ℤ) (q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y))
      (hi : i ∈ (if move then I else J)) (hq : IsStripWalk 0 n q) (hpath : q.IsPath)
      (hstrict : ∀ x ∈ q.support, if move then PowStrictFirst n I J g₁ g₂ lag ω x
        else PowStrictSecond n I J g₁ g₂ lag ω x)
      (hopt : (((if move then g₁ i else g₂ i + lag) + (walkCost ω q : ℝ) + f y : ℝ) : EReal) =
        C.U ω lag) :
      powShiftedTwoMin n m ρ I J g₁ g₂ f lag ≤ C.U ω lag + (L : EReal) := by
    have hcount x : q.support.count x ≤ 2 := (List.nodup_iff_count_le_one.mp hpath.support_nodup
      x).trans (by omega)
    have hcost : (((if move then g₁ i else g₂ i + lag) + (walkCost ω q : ℝ) + f y : ℝ) : EReal) ≤
        C.U ω lag + 3 := hopt.le.trans (le_add_of_nonneg_right (by norm_num))
    have hE := hexcess move i y q hi hq hcount hstrict hcost
    have hcostNew := powSave_cost_le_edgeExcess move ω ρ q hE
    let ρ' := if move then translate (vtx 0 (-(m : ℤ))) ρ else ρ
    let g := if move then g₁ i else g₂ i + lag
    change ((walkCost ρ' q : ℝ) : EReal) ≤ _ at hcostNew
    have hV := powSave_shifted_min_le_route (m := m) (g₁ := g₁) (g₂ := g₂) (f := f)
      ρ lag move q hi hq
    calc
      _ ≤ ((g + (walkCost ρ' q : ℝ) + f y : ℝ) : EReal) := hV
      _ ≤ ((g + (walkCost ω q : ℝ) + f y : ℝ) : EReal) + (L : EReal) := by
        simp only [EReal.coe_add]
        calc
          _ ≤ (g : EReal) + (((walkCost ω q : ℝ) : EReal) + (L : EReal)) + (f y : EReal) :=
            add_le_add_left (add_le_add_right hcostNew _) _
          _ = _ := by ac_rfl
      _ = _ := by rw [hopt]
  rcases le_total (famMin n ω I g₁ f) (famMin n ω J (fun i => g₂ i + lag) f) with hwin | hwin
  · obtain ⟨i, hi, y, q, hq, hp, hopt⟩ := hmin₁
    have hs := powSave_winner_strict hn ω hI hJ hi q hq hopt hwin (hnt' y)
    refine run true i y q hi hq hp (fun x hx => ?_) (hopt.symm.trans (min_eq_left hwin).symm)
    change PowStrictFirst n I J g₁ g₂ lag ω x
    simpa only [PowStrictFirst, powPatch_famArrival_add_lag] using hs x hx
  · obtain ⟨i, hi, y, q, hq, hp, hopt⟩ := hmin₂
    have hs := powSave_winner_strict hn ω hJ hI hi q hq hopt hwin (hnt' y).symm
    refine run false i y q hi hq hp (fun x hx => ?_) (hopt.symm.trans (min_eq_right hwin).symm)
    change PowStrictSecond n I J g₁ g₂ lag ω x
    simpa only [PowStrictSecond, powPatch_famArrival_add_lag] using hs x hx

end FPPLattice
