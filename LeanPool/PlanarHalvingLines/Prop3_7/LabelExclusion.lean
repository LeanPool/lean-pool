/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_7.Averages

/-! # Recursion with selected labels excluded -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37

open Finset Process HorizInfo

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

namespace LabelExcl

open Classical in
theorem stepRec_with (π : Proc N Φ C)
    (θ' : ℕ → C × List (SegRec N) → Fin (2 ^ π.J) × Fin (2 ^ π.J) × Fin π.nR) {m : ℕ}
    (hθ : θ' m = π.θ m) (prev : Fin N → C → List (SegRec N)) (hh : C × List (SegRec N))
    (p : Fin N) (c : C) :
    ({ π with θ := θ' } : Proc N Φ C).stepRec m prev hh p c = π.stepRec m prev hh p c := by
  have e1 : ({ π with θ := θ' } : Proc N Φ C).stepRec m prev hh p c =
      ({ π with θ := fun _ => θ' m } : Proc N Φ C).stepRec m prev hh p c := rfl
  have e3 : ({ π with θ := fun _ => π.θ m } : Proc N Φ C).stepRec m prev hh p c =
      π.stepRec m prev hh p c := rfl
  rw [e1, hθ, e3]

open Classical in
theorem RecF_with (π : Proc N Φ C)
    (θ' : ℕ → C × List (SegRec N) → Fin (2 ^ π.J) × Fin (2 ^ π.J) × Fin π.nR) (l : ℕ)
    (hθ : ∀ m < l, θ' m = π.θ m) :
    ∀ m, m ≤ l → ({ π with θ := θ' } : Proc N Φ C).RecF m = π.RecF m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    funext p c
    rw [Proc.RecF_succ, Proc.RecF_succ, ih (by omega), stepRec_with π θ' (hθ m (by omega))]

open Classical in
theorem hist_with (π : Proc N Φ C)
    (θ' : ℕ → C × List (SegRec N) → Fin (2 ^ π.J) × Fin (2 ^ π.J) × Fin π.nR) (l : ℕ)
    (hθ : ∀ m < l, θ' m = π.θ m) :
    ({ π with θ := θ' } : Proc N Φ C).hist l = π.hist l := by
  funext g
  unfold Proc.hist Proc.histW
  rw [RecF_with π θ' l hθ l le_rfl]

open Classical in
theorem updS_hist (π : Proc N Φ C) (l : ℕ) (s : Fin π.nR) : (updS π l s).hist l = π.hist l :=
  hist_with π (fun l' h => ((π.θ l' h).1, (π.θ l' h).2.1, if l' = l then s else (π.θ l' h).2.2))
    l (fun m hm => by
      funext h
      show ((π.θ m h).1, (π.θ m h).2.1, if m = l then s else (π.θ m h).2.2) = π.θ m h
      rw [ite_eq_right (show ¬ m = l by omega)])

open Classical in
theorem Dsc_updS (π : Proc N Φ C) (l : ℕ) (g : Φ) (s : Fin π.nR) :
    (updS π l s).Dsc l g = Rectangles.Dh π.δK (s : ℕ) := by
  unfold Proc.Dsc Proc.scale
  rw [updS_hist]
  change Rectangles.Dh π.δK ((if l = l then s else (π.θ l (π.hist l g)).2.2 : Fin π.nR) : ℕ) = _
  rw [ite_eq_left rfl]
open Classical in
theorem sigEl_updS (π : Proc N Φ C) (l : ℕ) (s : Fin π.nR) (g : Φ) :
    sigEl (updS π l s) l g = sigEl π l g := by
  have e := updS_hist π l s
  unfold sigEl HorizInfo.sig hm Proc.vOf
  rw [e]
  rfl

open Classical in
theorem aSeg_updS (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (l : ℕ)
    (s : Fin π.nR) (g : Φ) : aSeg (updS π l s) T dep l g = aSeg π T dep l g := by
  have e := updS_hist π l s
  unfold aSeg nE d0 c0
  rw [e]
  rfl

open Classical in
theorem beBig_updS (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (ε₁ K : ℝ) (l : ℕ)
    (s : Fin π.nR) (g : Φ) :
    BeBig (updS π l s) T dep ε₁ K l g ↔ BeBig π T dep ε₁ K l g := by
  unfold BeBig
  rw [sigEl_updS, aSeg_updS]

open Classical in
theorem hist_eq_of_same {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameUpTo l π₁ π₂) :
    π₁.hist l = π₂.hist l := by
  funext g
  unfold Proc.hist Proc.histW
  rw [h.recs, h.input]

open Classical in
theorem Dsc_eq_of_same {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameUpTo l π₁ π₂) (g : Φ) :
    π₁.Dsc l g = π₂.Dsc l g := by
  unfold Proc.Dsc Proc.scale
  rw [hist_eq_of_same h, congrArg Params.δK h.params, h.sc]

open Classical in
theorem selected_iff_of_same {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameUpTo l π₁ π₂) (g : Φ) :
    π₁.selected l g ↔ π₂.selected l g := by
  unfold Proc.selected Proc.cOf
  rw [h.input]

open Classical in
theorem μ_eq_of_same {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameUpTo l π₁ π₂) (g : Φ) :
    π₁.μ g = π₂.μ g := by
  rw [h.input]

open Classical in
theorem sigEl_eq_of_same {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameUpTo l π₁ π₂) (g : Φ) :
    sigEl π₁ l g = sigEl π₂ l g := by
  have e := hist_eq_of_same h
  unfold sigEl HorizInfo.sig hm Proc.vOf Proc.vIdx Proc.sy Proc.sh Proc.selected Proc.cOf
  rw [e, congrArg Params.A h.params, h.input]

open Classical in
theorem aSeg_eq_of_same {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameUpTo l π₁ π₂)
    (T : Segments.FlagTree Φ) (dep : C → ℕ) (g : Φ) :
    aSeg π₁ T dep l g = aSeg π₂ T dep l g := by
  have e := hist_eq_of_same h
  unfold aSeg nE d0 c0 Proc.cOf
  rw [e, h.input]

open Classical in
theorem segInv_E (l : ℕ) (g : Φ) :
    SegInv l (fun π' : Proc N Φ C => π'.μ g * (if π'.selected l g then π'.Dsc l g else 0)) := by
  intro π₁ π₂ h
  change π₁.μ g * (if π₁.selected l g then π₁.Dsc l g else 0) =
    π₂.μ g * (if π₂.selected l g then π₂.Dsc l g else 0)
  rw [μ_eq_of_same h, Dsc_eq_of_same h]
  by_cases hs : π₁.selected l g
  · rw [ite_eq_left hs, ite_eq_left ((selected_iff_of_same h g).1 hs)]
  · rw [ite_eq_right hs, ite_eq_right (fun h' => hs ((selected_iff_of_same h g).2 h'))]

open Classical in
theorem segInv_B (T : Segments.FlagTree Φ) (dep : C → ℕ) (ε₁ K : ℝ) (l : ℕ) (g : Φ) :
    SegInv l (fun π' : Proc N Φ C => π'.μ g *
      (if BeBig π' T dep ε₁ K l g ∧ π'.selected l g then π'.Cc * π'.Dsc l g else 0)) := by
  intro π₁ π₂ h
  change π₁.μ g * (if BeBig π₁ T dep ε₁ K l g ∧ π₁.selected l g then π₁.Cc * π₁.Dsc l g else 0) =
    π₂.μ g * (if BeBig π₂ T dep ε₁ K l g ∧ π₂.selected l g then π₂.Cc * π₂.Dsc l g else 0)
  have hB : BeBig π₁ T dep ε₁ K l g ↔ BeBig π₂ T dep ε₁ K l g := by
    unfold BeBig
    rw [sigEl_eq_of_same h, aSeg_eq_of_same h]
  have hb : (BeBig π₁ T dep ε₁ K l g ∧ π₁.selected l g) ↔
      (BeBig π₂ T dep ε₁ K l g ∧ π₂.selected l g) :=
    and_congr hB (selected_iff_of_same h g)
  rw [μ_eq_of_same h, Dsc_eq_of_same h, congrArg Params.Cc h.params]
  by_cases hs : BeBig π₁ T dep ε₁ K l g ∧ π₁.selected l g
  · rw [ite_eq_left hs, ite_eq_left (hb.1 hs)]
  · rw [ite_eq_right hs, ite_eq_right (fun h' => hs (hb.2 h'))]

open Classical in
theorem prD_mul_Dh {δK : ℝ} (hδ : 0 < δK) (R h : ℕ) :
    Rectangles.prD δK R h * Rectangles.Dh δK h = 1 / Rectangles.Zsc δK R := by
  unfold Rectangles.prD
  have := Rectangles.Dh_pos hδ h
  rw [one_div_mul_eq_div, mul_comm, ← div_div, div_self this.ne', one_div]

open Classical in
theorem sum_prD_Dh {δK : ℝ} (hδ : 0 < δK) (R : ℕ) :
    ∑ s : Fin R, Rectangles.prD δK R (s : ℕ) * Rectangles.Dh δK (s : ℕ) = Rectangles.Dbar δK R := by
  simp only [prD_mul_Dh hδ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Rectangles.Dbar
  rw [mul_one_div]

open Classical in
theorem sum_hw_le (π : Proc N Φ C) (hH : π.Hyp) (hδ : 0 ≤ π.δK) (hC : 0 ≤ π.Cc) (l : ℕ)
    (g : Φ) (Jmax : ℕ) :
    ∑ j ∈ range Jmax, hw hH l g j ≤ if π.selected l g then π.Cc * π.Dsc l g else 0 := by
  by_cases hr : Proc.Regular hH l g
  · rw [ite_eq_left hr.1]
    have hs : π.selected l g := hr.1
    set T := Proc.treeOf hH l g with hT
    set x := Proc.ptOf hH l g with hx
    set L := Proc.leafDepth hH l g with hLd
    have hσx : 0 < T.σ x := by
      rw [hT, hx, Proc.sigmaE_eq hH l g hs]
      have hgA := π.self_mem_atom l g hs
      apply div_pos
      · exact lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun g' _ => (π.μ_pos g').le)
          (mem_filter.2 ⟨hgA, rfl⟩))
      · exact lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun g' _ => (π.μ_pos g').le) hgA)
    have hmpos : ∀ j, 0 < T.mass j x := fun j =>
      lt_of_lt_of_le hσx (single_le_sum (fun y _ => T.nonneg y) (Rectangles.Tree.self_mem_node j x))
    set num : ℕ → ℝ := fun j => ∑ q ∈ univ.filter (fun q => T.cell j q = T.cell j x ∧
      (T.cell (j + 1) q).1 = (T.cell (j + 1) x).1), T.σ q with hnum
    have hlo : ∀ j, T.mass (j + 1) x ≤ num j := by
      intro j
      unfold Rectangles.Tree.mass
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => T.nonneg y)
      intro q hq
      rw [Rectangles.Tree.mem_node] at hq
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨T.nest j q x hq, by rw [hq]⟩
    have hhi : ∀ j, num j ≤ T.mass j x := by
      intro j
      unfold Rectangles.Tree.mass
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => T.nonneg y)
      intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      exact Rectangles.Tree.mem_node.2 hq.1
    have hu : ∀ j, Proc.uInfo hH l g j = -Real.logb 2 (num j / T.mass j x) := fun j => rfl
    have hnpos : ∀ j, 0 < num j := fun j => lt_of_lt_of_le (hmpos (j + 1)) (hlo j)
    have hu0 : ∀ j, 0 ≤ Proc.uInfo hH l g j := by
      intro j
      rw [hu]
      have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (div_pos (hnpos j) (hmpos j)).le
        ((div_le_one (hmpos j)).2 (hhi j))
      linarith
    have hu1 : ∀ j, Proc.uInfo hH l g j ≤
        Real.logb 2 (T.mass j x) - Real.logb 2 (T.mass (j + 1) x) := by
      intro j
      rw [hu, Real.logb_div (hnpos j).ne' (hmpos j).ne']
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (hmpos (j + 1)) (hlo j)
      linarith
    have hm0 : T.mass 0 x = 1 := by
      unfold Rectangles.Tree.mass
      have : T.node 0 x = univ := by
        ext y; simp only [Rectangles.Tree.mem_node, mem_univ, iff_true]; exact T.root y x
      rw [this]; exact T.total
    have hsum : ∑ j ∈ range L, Proc.uInfo hH l g j ≤ -Real.logb 2 (T.mass L x) := by
      calc ∑ j ∈ range L, Proc.uInfo hH l g j
          ≤ ∑ j ∈ range L, (Real.logb 2 (T.mass j x) - Real.logb 2 (T.mass (j + 1) x)) :=
            sum_le_sum fun j _ => hu1 j
        _ = Real.logb 2 (T.mass 0 x) - Real.logb 2 (T.mass L x) :=
            Finset.sum_range_sub' (fun j => Real.logb 2 (T.mass j x)) L
        _ = -Real.logb 2 (T.mass L x) := by rw [hm0, Real.logb_one]; ring
    have hleaf : -Real.logb 2 (T.mass L x) ≤ π.Cc * π.Dsc l g := by
      have h := hr.2.2
      have hlm : Proc.leafMass hH l g = T.mass L x := rfl
      rw [hlm] at h
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
      linarith
    calc ∑ j ∈ range Jmax, hw hH l g j
        = ∑ j ∈ (range Jmax).filter (· < L), Proc.uInfo hH l g j := by
          rw [Finset.sum_filter]
          refine sum_congr rfl fun j _ => ?_
          unfold hw
          by_cases hj : j < L
          · rw [ite_eq_left ⟨hr, hj⟩, ite_eq_left hj]
          · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj]
      _ ≤ ∑ j ∈ range L, Proc.uInfo hH l g j := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hu0 j)
          intro j hj
          simp only [mem_filter, mem_range] at hj ⊢
          exact hj.2
      _ ≤ π.Cc * π.Dsc l g := hsum.trans hleaf
  · have h0 : ∀ j, hw hH l g j = 0 := fun j => by unfold hw; rw [ite_eq_right (fun h => hr h.1)]
    simp only [h0, sum_const_zero]
    split_ifs
    · exact mul_nonneg hC (π.Dsc_nonneg hδ l g)
    · exact le_rfl

section Count

variable (π : Proc N Φ C) (l : ℕ)

open Classical in
/-- The sum defining the m2 in the label excl calculation. -/
def M2 (g : Φ) : ℝ :=
  ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g), π.μ g'

open Classical in
/-- The sum defining the m3 in the label excl calculation. -/
def M3 (g : Φ) : ℝ :=
  ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
    π.vOf l g' = π.vOf l g), π.μ g'
open Classical in
/-- The sum defining the m4 in the label excl calculation. -/
def M4 (g : Φ) : ℝ :=
  ∑ g' ∈ univ.filter (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
    π.vOf l g' = π.vOf l g ∧ (π.selected l g' ↔ π.selected l g)), π.μ g'

open Classical in
/-- The sum defining the ecl in the label excl calculation. -/
def Ecl (g : Φ) : ℝ := ∑ g' ∈ univ.filter (fun g' => π.cOf l g' = π.cOf l g), π.μ g'

open Classical in
/-- The sum defining the s0 in the label excl calculation. -/
def S0 (g : Φ) : ℝ :=
  ∑ g' ∈ univ.filter (fun g' => π.cell l (π.S g') = π.cell l (π.S g)), π.μ g'

open Classical in
omit [DecidableEq C] in
theorem pos_of_mem (p : Φ → Prop) [DecidablePred p] {g : Φ}
    (hg : p g) : 0 < ∑ g' ∈ univ.filter p, π.μ g' :=
  lt_of_lt_of_le (π.μ_pos g)
    (single_le_sum (fun g' _ => (π.μ_pos g').le) (mem_filter.2 ⟨mem_univ g, hg⟩))

open Classical in
theorem M2_pos (g : Φ) : 0 < M2 π l g := by
  unfold M2; exact pos_of_mem π (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g)
    ⟨rfl, rfl⟩
open Classical in
theorem M3_pos (g : Φ) : 0 < M3 π l g := by
  unfold M3; exact pos_of_mem π (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
    π.vOf l g' = π.vOf l g) ⟨rfl, rfl, rfl⟩
open Classical in
theorem M4_pos (g : Φ) : 0 < M4 π l g := by
  unfold M4; exact pos_of_mem π (fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
    π.vOf l g' = π.vOf l g ∧ (π.selected l g' ↔ π.selected l g)) ⟨rfl, rfl, rfl, Iff.rfl⟩
open Classical in
theorem Ecl_pos (g : Φ) : 0 < Ecl π l g := by
  unfold Ecl; exact pos_of_mem π (fun g' => π.cOf l g' = π.cOf l g) rfl
open Classical in
theorem S0_pos (g : Φ) : 0 < S0 π l g := by
  unfold S0; exact pos_of_mem π (fun g' => π.cell l (π.S g') = π.cell l (π.S g)) rfl
open Classical in
theorem hm_pos' (g : Φ) : 0 < hm π l g := by
  unfold hm; exact pos_of_mem π (fun g' => π.hist l g' = π.hist l g) rfl

open Classical in
omit [DecidableEq C] in
theorem fiber_le_one (p : Φ → Prop) [DecidablePred p] (M : Φ → ℝ)
    (hM : ∀ g, p g → M g = ∑ g' ∈ univ.filter p, π.μ g') :
    ∑ g, (if p g then π.μ g / M g else 0) ≤ 1 := by
  rw [← Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun g hg => by rw [hM g (mem_filter.1 hg).2])]
  rw [← Finset.sum_div]
  exact div_self_le_one _

open Classical in
theorem sigEl_eq (g : Φ) : sigEl π l g = M4 π l g / hm π l g := by
  unfold sigEl M4
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun g' hg' => ?_
  rw [mem_filter] at hg'
  unfold HorizInfo.sig
  rw [ite_eq_left hg'.2.1]

open Classical in
theorem vInfo_eq (g : Φ) : vInfo π l g = -Real.logb 2 (M3 π l g / M2 π l g) := rfl

open Classical in
theorem M3_le_M2 (g : Φ) : M3 π l g ≤ M2 π l g := by
  unfold M3 M2
  refine sum_le_sum_of_subset_of_nonneg (fun g' hg' => ?_) (fun _ _ _ => (π.μ_pos _).le)
  simp only [mem_filter, mem_univ, true_and] at hg' ⊢
  exact ⟨hg'.1, hg'.2.1⟩

open Classical in
theorem vInfo_nonneg (g : Φ) : 0 ≤ vInfo π l g := by
  rw [vInfo_eq]
  have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (div_pos (M3_pos π l g) (M2_pos π l g)).le
    ((div_le_one (M2_pos π l g)).2 (M3_le_M2 π l g))
  linarith

open Classical in
theorem floor_key_iff (t θs : ℝ) (d : ℕ) (k : ℤ) :
    ⌊(t - θs) / 2 * 2 ^ d⌋ = k ↔
      θs + 2 * (k : ℝ) / 2 ^ d ≤ t ∧ t < θs + 2 * (k : ℝ) / 2 ^ d + 2 / 2 ^ d := by
  have hq : (0 : ℝ) < 2 ^ d := by positivity
  rw [Int.floor_eq_iff, show (t - θs) / 2 * 2 ^ d = (t - θs) * 2 ^ d / 2 by ring,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have b1 : θs + 2 * (k : ℝ) / 2 ^ d ≤ t ↔ (k : ℝ) * 2 ≤ (t - θs) * 2 ^ d := by
    rw [show θs + 2 * (k : ℝ) / 2 ^ d ≤ t ↔ 2 * (k : ℝ) / 2 ^ d ≤ t - θs from
      ⟨fun h => by linarith, fun h => by linarith⟩, div_le_iff₀ hq]
    constructor <;> intro h <;> linarith
  have b2 : t < θs + 2 * (k : ℝ) / 2 ^ d + 2 / 2 ^ d ↔ (t - θs) * 2 ^ d < ((k : ℝ) + 1) * 2 := by
    rw [show θs + 2 * (k : ℝ) / 2 ^ d + 2 / 2 ^ d = θs + (2 * (k : ℝ) + 2) / 2 ^ d by ring,
      show t < θs + (2 * (k : ℝ) + 2) / 2 ^ d ↔ t - θs < (2 * (k : ℝ) + 2) / 2 ^ d from
        ⟨fun h => by linarith, fun h => by linarith⟩, lt_div_iff₀ hq]
    constructor <;> intro h <;> linarith
  rw [b1, b2]

variable {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ} {ky : C → ℤ}

omit [DecidableEq C] in
open Classical in
theorem key_iff (hH : π.Hyp) (hL : Link π T θs dep ky) (m : ℕ) (g g' : Φ) :
    T.key (dep (π.cell m (π.S g))) g' = T.key (dep (π.cell m (π.S g))) g ↔
      π.cell m (π.S g') = π.cell m (π.S g) := by
  rw [Proc.cell_eq_iff_mem hH m g g']
  have hmem : ∀ t, t ∈ π.Icell (π.cell m (π.S g)) ↔
      ⌊(t - θs) / 2 * 2 ^ (dep (π.cell m (π.S g)))⌋ = ky (π.cell m (π.S g)) := by
    intro t
    rw [floor_key_iff]
    unfold Proc.Icell
    rw [Set.mem_Ico, hL.sc_eq, hL.wc_eq]
  rw [hL.key_eq, hL.key_eq, (hmem (π.S g)).1 (hH.mem_cell m g), ← hmem]

open Classical in
theorem cm_eq (hH : π.Hyp) (hL : Link π T θs dep ky) (m : ℕ) (g : Φ) :
    T.cmP Segments.FlagTree.triv (dep (π.cell m (π.S g))) g =
      ∑ g' ∈ univ.filter (fun g' => π.cell m (π.S g') = π.cell m (π.S g)), π.μ g' := by
  unfold Segments.FlagTree.cmP Segments.FlagTree.mass Segments.FlagTree.cellP
  refine Finset.sum_congr ?_ (fun g' _ => (hL.μ_eq g').symm)
  ext g'
  simp only [mem_filter, mem_univ, true_and]
  exact key_iff π hH hL m g g'

open Classical in
theorem aSeg_eq (hH : π.Hyp) (hL : Link π T θs dep ky) (g : Φ) :
    aSeg π T dep l g = Real.logb 2 (S0 π l g) - Real.logb 2 (Ecl π l g) := by
  have hle : d0 π l g dep ≤ d0 π l g dep + nE π l g dep := Nat.le_add_right _ _
  have hn : d0 π l g dep + nE π l g dep = dep (π.cell (l + 1) (π.S g)) := by
    have := hL.dep_le l g
    change dep (π.cell l (π.S g)) + (dep (π.cell (l + 1) (π.S g)) - dep (π.cell l (π.S g))) =
      dep (π.cell (l + 1) (π.S g))
    omega
  have h0 : d0 π l g dep = dep (π.cell l (π.S g)) := rfl
  unfold aSeg
  rw [Finset.sum_Ico_eq_sub _ hle, hn, h0, T.sum_infoP Segments.FlagTree.triv,
    T.sum_infoP Segments.FlagTree.triv, cm_eq π hH hL (l + 1) g, cm_eq π hH hL l g]
  unfold S0 Ecl Proc.cOf
  ring

open Classical in
theorem exp_neg_aSeg (hH : π.Hyp) (hL : Link π T θs dep ky) (g : Φ) :
    (2 : ℝ) ^ (-aSeg π T dep l g) = Ecl π l g / S0 π l g := by
  rw [aSeg_eq π l hH hL, neg_sub, Real.rpow_sub two_pos,
    Real.rpow_logb two_pos (by norm_num) (Ecl_pos π l g),
    Real.rpow_logb two_pos (by norm_num) (S0_pos π l g)]

open Classical in
theorem beBig_cases (hH : π.Hyp) (hL : Link π T θs dep ky) {ε₁ K : ℝ} (g : Φ)
    (hB : BeBig π T dep ε₁ K l g) :
    M2 π l g / hm π l g < (2 : ℝ) ^ (-(ε₁ * K / 3)) * (Ecl π l g / S0 π l g) ∨
      M4 π l g < (2 : ℝ) ^ (-(ε₁ * K / 3)) * M3 π l g ∨ ε₁ * K / 3 < vInfo π l g := by
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hM2 := M2_pos π l g
  have hM3 := M3_pos π l g
  have hhm := hm_pos' π l g
  have hq : 0 < (2 : ℝ) ^ (-(ε₁ * K / 3)) := by positivity
  have h3' : (2 : ℝ) ^ (-(ε₁ * K / 3)) * M2 π l g ≤ M3 π l g := by
    rw [vInfo_eq] at h3
    have h4 : -(ε₁ * K / 3) ≤ Real.logb 2 (M3 π l g / M2 π l g) := by linarith
    have h5 := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (div_pos hM3 hM2)).1 h4
    rw [le_div_iff₀ hM2] at h5
    linarith
  unfold BeBig at hB
  rw [sigEl_eq] at hB
  have hexp : (2 : ℝ) ^ (-(aSeg π T dep l g + ε₁ * K)) = (2 : ℝ) ^ (-(ε₁ * K / 3)) *
      ((2 : ℝ) ^ (-(ε₁ * K / 3)) * ((2 : ℝ) ^ (-(ε₁ * K / 3)) * (Ecl π l g / S0 π l g))) := by
    rw [← exp_neg_aSeg π l hH hL, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos]
    congr 1
    ring
  rw [hexp] at hB
  have hc : (2 : ℝ) ^ (-(ε₁ * K / 3)) * ((2 : ℝ) ^ (-(ε₁ * K / 3)) *
      ((2 : ℝ) ^ (-(ε₁ * K / 3)) * (Ecl π l g / S0 π l g))) ≤ M4 π l g / hm π l g := by
    have s1 := mul_le_mul_of_nonneg_left h1 hq.le
    have s2 : (2 : ℝ) ^ (-(ε₁ * K / 3)) * (M2 π l g / hm π l g) ≤ M3 π l g / hm π l g := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h3' hhm.le
    have s3 : (2 : ℝ) ^ (-(ε₁ * K / 3)) * (M3 π l g / hm π l g) ≤ M4 π l g / hm π l g := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 hhm.le
    calc _ ≤ (2 : ℝ) ^ (-(ε₁ * K / 3)) * ((2 : ℝ) ^ (-(ε₁ * K / 3)) * (M2 π l g / hm π l g)) :=
          mul_le_mul_of_nonneg_left s1 hq.le
      _ ≤ (2 : ℝ) ^ (-(ε₁ * K / 3)) * (M3 π l g / hm π l g) := mul_le_mul_of_nonneg_left s2 hq.le
      _ ≤ _ := s3
  linarith

end Count

section Count2

variable (π : Proc N Φ C) (l : ℕ)

open Classical in
theorem sum_ratio_T_le :
    ∑ g, π.μ g * (Ecl π l g * hm π l g / (S0 π l g * M2 π l g)) ≤ 1 := by
  have hS0 : ∀ g g'' : Φ, π.cOf l g = π.cOf l g'' → S0 π l g = S0 π l g'' := by
    intro g g'' h
    have e : π.cell l (π.S g) = π.cell l (π.S g'') := by
      rw [π.cell_parent l (π.S g), π.cell_parent l (π.S g'')]
      exact congrArg (π.parent l) h
    unfold S0; rw [e]
  have hfib : ∀ g'' g''' : Φ, ∑ g, (if π.cOf l g = π.cOf l g'' ∧ π.hist l g = π.hist l g'''
      then π.μ g / M2 π l g else 0) ≤ if π.cell l (π.S g''') = π.cell l
          (π.S g'') then 1 else 0 := by
    intro g'' g'''
    split_ifs with hc
    · apply fiber_le_one π
      intro g hg
      unfold M2
      refine Finset.sum_congr (Finset.filter_congr fun g' _ => ?_) fun _ _ => rfl
      rw [hg.1, hg.2]; exact and_comm
    · apply le_of_eq
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hc
      have e1 : π.cell l (π.S g) = π.cell l (π.S g''') := congrArg Prod.fst h2
      have e2 : π.cell l (π.S g) = π.cell l (π.S g'') := by
        rw [π.cell_parent l (π.S g), π.cell_parent l (π.S g'')]
        exact congrArg (π.parent l) h1
      rw [← e1, e2]
  have hmid : ∀ g'' : Φ, ∑ g, (if π.cOf l g = π.cOf l g'' then π.μ g * hm π l g / M2 π l g
      else 0) ≤ S0 π l g'' := by
    intro g''
    have e1 : ∀ g, (if π.cOf l g = π.cOf l g'' then π.μ g * hm π l g / M2 π l g else 0) =
        ∑ g''', (if π.cOf l g = π.cOf l g'' ∧ π.hist l g = π.hist l g''' then
          π.μ g''' * (π.μ g / M2 π l g) else 0) := by
      intro g
      by_cases hc : π.cOf l g = π.cOf l g''
      · rw [ite_eq_left hc]
        unfold hm
        rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun g''' _ => ?_
        by_cases hh : π.hist l g''' = π.hist l g
        · rw [ite_eq_left hh, ite_eq_left ⟨hc, hh.symm⟩]; ring
        · rw [ite_eq_right hh, ite_eq_right (fun h => hh h.2.symm)]; ring
      · rw [ite_eq_right hc]
        symm
        exact Finset.sum_eq_zero fun g''' _ => by rw [ite_eq_right (fun h => hc h.1)]
    rw [Finset.sum_congr rfl fun g _ => e1 g, Finset.sum_comm]
    calc ∑ g''', ∑ g, (if π.cOf l g = π.cOf l g'' ∧ π.hist l g = π.hist l g''' then
          π.μ g''' * (π.μ g / M2 π l g) else 0)
        = ∑ g''', π.μ g''' * ∑ g, (if π.cOf l g = π.cOf l g'' ∧ π.hist l g = π.hist l g''' then
            π.μ g / M2 π l g else 0) := by
          refine Finset.sum_congr rfl fun g''' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ g''', π.μ g''' * (if π.cell l (π.S g''') = π.cell l (π.S g'') then 1 else 0) :=
          Finset.sum_le_sum fun g''' _ =>
            mul_le_mul_of_nonneg_left (hfib g'' g''') (π.μ_pos g''').le
      _ = S0 π l g'' := by
          unfold S0
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun g''' _ => ?_
          split_ifs <;> ring
  calc ∑ g, π.μ g * (Ecl π l g * hm π l g / (S0 π l g * M2 π l g))
      = ∑ g, ∑ g'', (if π.cOf l g'' = π.cOf l g then
          π.μ g'' * (π.μ g * hm π l g / (S0 π l g * M2 π l g)) else 0) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        unfold Ecl
        rw [Finset.sum_filter, show ∀ X : ℝ, π.μ g * (X * hm π l g / (S0 π l g * M2 π l g)) =
          X * (π.μ g * hm π l g / (S0 π l g * M2 π l g)) from fun X => by ring, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g'' _ => ?_
        split_ifs <;> ring
    _ = ∑ g'', ∑ g, (if π.cOf l g'' = π.cOf l g then
          π.μ g'' * (π.μ g * hm π l g / (S0 π l g * M2 π l g)) else 0) := Finset.sum_comm
    _ ≤ ∑ g'', π.μ g'' * 1 := by
        refine Finset.sum_le_sum fun g'' _ => ?_
        have hS := S0_pos π l g''
        calc ∑ g, (if π.cOf l g'' = π.cOf l g then
              π.μ g'' * (π.μ g * hm π l g / (S0 π l g * M2 π l g)) else 0)
            = π.μ g'' * ((∑ g, (if π.cOf l g = π.cOf l g'' then π.μ g * hm π l g / M2 π l g
                else 0)) / S0 π l g'') := by
              rw [Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ => ?_
              by_cases hc : π.cOf l g = π.cOf l g''
              · rw [ite_eq_left hc.symm, ite_eq_left hc, hS0 g g'' hc]; ring
              · rw [ite_eq_right (fun h => hc h.symm), ite_eq_right hc]; ring
          _ ≤ π.μ g'' * (S0 π l g'' / S0 π l g'') :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hmid g'') hS.le)
                (π.μ_pos g'').le
          _ = π.μ g'' * 1 := by rw [div_self hS.ne']
    _ = 1 := by simp only [mul_one]; exact π.μ_sum

open Classical in
theorem sum_CT_le {q : ℝ} (hq : 0 ≤ q) :
    ∑ g, π.μ g * (if M2 π l g / hm π l g < q * (Ecl π l g / S0 π l g) then (1 : ℝ) else 0) ≤
      q := by
  calc _ ≤ ∑ g, q * (π.μ g * (Ecl π l g * hm π l g / (S0 π l g * M2 π l g))) := by
        refine Finset.sum_le_sum fun g _ => ?_
        have hM2 := M2_pos π l g
        have hhm := hm_pos' π l g
        have hE := Ecl_pos π l g
        have hS := S0_pos π l g
        have hμ := π.μ_pos g
        split_ifs with h
        · have key : 1 ≤ q * (Ecl π l g * hm π l g / (S0 π l g * M2 π l g)) := by
            rw [div_lt_iff₀ hhm] at h
            rw [show q * (Ecl π l g * hm π l g / (S0 π l g * M2 π l g)) =
              q * (Ecl π l g / S0 π l g) * hm π l g / M2 π l g by ring, le_div_iff₀ hM2]
            linarith
          nlinarith [mul_le_mul_of_nonneg_left key hμ.le]
        · rw [mul_zero]
          exact mul_nonneg hq (mul_nonneg hμ.le
            (div_nonneg (mul_nonneg hE.le hhm.le) (mul_nonneg hS.le hM2.le)))
    _ = q * ∑ g, π.μ g * (Ecl π l g * hm π l g / (S0 π l g * M2 π l g)) := by
        rw [Finset.mul_sum]
    _ ≤ q * 1 := mul_le_mul_of_nonneg_left (sum_ratio_T_le π l) hq
    _ = q := mul_one q

open Classical in
theorem sum_ratio_S_le : ∑ g, π.μ g * (M3 π l g / M4 π l g) ≤ 2 := by
  have hK : ∀ g g' : Φ, (π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
      π.vOf l g' = π.vOf l g) ↔ (π.hist l g = π.hist l g' ∧ π.cOf l g = π.cOf l g' ∧
      π.vOf l g = π.vOf l g') := by
    intro g g'
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a.symm, b.symm, c.symm⟩
  have hfibT : ∀ g' : Φ, ∑ g, (if (π.hist l g = π.hist l g' ∧ π.cOf l g = π.cOf l g' ∧
      π.vOf l g = π.vOf l g') ∧ π.selected l g then π.μ g / M4 π l g else 0) ≤ 1 := by
    intro g'
    apply fiber_le_one π
    intro g hg
    unfold M4
    refine Finset.sum_congr (Finset.filter_congr fun g'' _ => ?_) fun _ _ => rfl
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hg
    rw [h1, h2, h3]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b, c⟩, d.2 h4⟩
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, b, c, ⟨fun _ => h4, fun _ => d⟩⟩
  have hfibF : ∀ g' : Φ, ∑ g, (if (π.hist l g = π.hist l g' ∧ π.cOf l g = π.cOf l g' ∧
      π.vOf l g = π.vOf l g') ∧ ¬ π.selected l g then π.μ g / M4 π l g else 0) ≤ 1 := by
    intro g'
    apply fiber_le_one π
    intro g hg
    unfold M4
    refine Finset.sum_congr (Finset.filter_congr fun g'' _ => ?_) fun _ _ => rfl
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hg
    rw [h1, h2, h3]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b, c⟩, fun hs => h4 (d.1 hs)⟩
    · rintro ⟨⟨a, b, c⟩, d⟩
      exact ⟨a, b, c, ⟨fun hs => absurd hs d, fun hs => absurd hs h4⟩⟩
  calc ∑ g, π.μ g * (M3 π l g / M4 π l g)
      = ∑ g, ∑ g', (if π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
          π.vOf l g' = π.vOf l g then π.μ g' * (π.μ g / M4 π l g) else 0) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        unfold M3
        rw [Finset.sum_filter, show ∀ X : ℝ, π.μ g * (X / M4 π l g) = X * (π.μ g / M4 π l g)
          from fun X => by ring, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g' _ => ?_
        split_ifs <;> ring
    _ = ∑ g', ∑ g, (if π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
          π.vOf l g' = π.vOf l g then π.μ g' * (π.μ g / M4 π l g) else 0) := Finset.sum_comm
    _ ≤ ∑ g', π.μ g' * 2 := by
        refine Finset.sum_le_sum fun g' _ => ?_
        calc ∑ g, (if π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
              π.vOf l g' = π.vOf l g then π.μ g' * (π.μ g / M4 π l g) else 0)
            = π.μ g' * (∑ g, (if (π.hist l g = π.hist l g' ∧ π.cOf l g = π.cOf l g' ∧
                π.vOf l g = π.vOf l g') ∧ π.selected l g then π.μ g / M4 π l g else 0) +
              ∑ g, (if (π.hist l g = π.hist l g' ∧ π.cOf l g = π.cOf l g' ∧
                π.vOf l g = π.vOf l g') ∧ ¬ π.selected l g then π.μ g / M4 π l g else 0)) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ => ?_
              by_cases hk : π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
                  π.vOf l g' = π.vOf l g
              · have hk' := (hK g g').1 hk
                by_cases hs : π.selected l g
                · rw [ite_eq_left hk, ite_eq_left ⟨hk', hs⟩, ite_eq_right (fun h => h.2 hs)]; ring
                · rw [ite_eq_left hk, ite_eq_right (fun h => hs h.2), ite_eq_left ⟨hk', hs⟩]; ring
              · have hk' : ¬ (π.hist l g = π.hist l g' ∧ π.cOf l g = π.cOf l g' ∧
                    π.vOf l g = π.vOf l g') := fun h => hk ((hK g g').2 h)
                rw [ite_eq_right hk, ite_eq_right (fun h => hk' h.1),
                  ite_eq_right (fun h => hk' h.1)]
                ring
          _ ≤ π.μ g' * (1 + 1) :=
              mul_le_mul_of_nonneg_left (add_le_add (hfibT g') (hfibF g')) (π.μ_pos g').le
          _ = π.μ g' * 2 := by norm_num
    _ = 2 := by rw [← Finset.sum_mul, π.μ_sum, one_mul]

open Classical in
theorem sum_CS_le {q : ℝ} (hq : 0 ≤ q) :
    ∑ g, π.μ g * (if M4 π l g < q * M3 π l g then (1 : ℝ) else 0) ≤ 2 * q := by
  calc _ ≤ ∑ g, q * (π.μ g * (M3 π l g / M4 π l g)) := by
        refine Finset.sum_le_sum fun g _ => ?_
        have hM3 := M3_pos π l g
        have hM4 := M4_pos π l g
        have hμ := π.μ_pos g
        split_ifs with h
        · have key : 1 ≤ q * (M3 π l g / M4 π l g) := by
            rw [← mul_div_assoc, le_div_iff₀ hM4]; linarith
          nlinarith [mul_le_mul_of_nonneg_left key hμ.le]
        · rw [mul_zero]; exact mul_nonneg hq (mul_nonneg hμ.le (div_nonneg hM3.le hM4.le))
    _ = q * ∑ g, π.μ g * (M3 π l g / M4 π l g) := by rw [Finset.mul_sum]
    _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_ratio_S_le π l) hq
    _ = 2 * q := by ring

variable {T : Segments.FlagTree Φ} {θs : ℝ} {dep : C → ℕ} {ky : C → ℤ}

open Classical in
theorem mass_beBig_le (hH : π.Hyp) (hL : Link π T θs dep ky) {ε₁ K : ℝ} (hεK : 0 < ε₁ * K) :
    ∑ g, π.μ g * (if BeBig π T dep ε₁ K l g then (1 : ℝ) else 0) ≤
      3 * (2 : ℝ) ^ (-(ε₁ * K / 3)) + 3 / (ε₁ * K) * ∑ g, π.μ g * vInfo π l g := by
  have hq : 0 ≤ (2 : ℝ) ^ (-(ε₁ * K / 3)) := by positivity
  have hpt : ∀ g, π.μ g * (if BeBig π T dep ε₁ K l g then (1 : ℝ) else 0) ≤
      π.μ g * (if M2 π l g / hm π l g < (2 : ℝ) ^ (-(ε₁ * K / 3)) * (Ecl π l g / S0 π l g)
        then (1 : ℝ) else 0) +
      π.μ g * (if M4 π l g < (2 : ℝ) ^ (-(ε₁ * K / 3)) * M3 π l g then (1 : ℝ) else 0) +
      3 / (ε₁ * K) * (π.μ g * vInfo π l g) := by
    intro g
    have hμ := π.μ_pos g
    have hv := vInfo_nonneg π l g
    have hvμ : 0 ≤ 3 / (ε₁ * K) * (π.μ g * vInfo π l g) :=
      mul_nonneg (div_nonneg (by norm_num) hεK.le) (mul_nonneg hμ.le hv)
    have h1 : 0 ≤ π.μ g * (if M2 π l g / hm π l g < (2 : ℝ) ^ (-(ε₁ * K / 3)) *
        (Ecl π l g / S0 π l g) then (1 : ℝ) else 0) :=
      mul_nonneg hμ.le (by split_ifs <;> norm_num)
    have h2 : 0 ≤ π.μ g * (if M4 π l g < (2 : ℝ) ^ (-(ε₁ * K / 3)) * M3 π l g
        then (1 : ℝ) else 0) :=
      mul_nonneg hμ.le (by split_ifs <;> norm_num)
    by_cases hB : BeBig π T dep ε₁ K l g
    · rw [ite_eq_left hB, mul_one]
      rcases beBig_cases π l hH hL g hB with h | h | h
      · rw [ite_eq_left h, mul_one]; linarith
      · rw [ite_eq_left h, mul_one]; linarith
      · have hv' : 1 ≤ 3 / (ε₁ * K) * vInfo π l g := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hεK]; linarith
        have : π.μ g ≤ 3 / (ε₁ * K) * (π.μ g * vInfo π l g) := by
          nlinarith [mul_le_mul_of_nonneg_left hv' hμ.le]
        linarith
    · rw [ite_eq_right hB, mul_zero]; linarith
  have hT := sum_CT_le π l hq
  have hS := sum_CS_le π l hq
  calc _ ≤ ∑ g, (π.μ g * (if M2 π l g / hm π l g < (2 : ℝ) ^ (-(ε₁ * K / 3)) *
          (Ecl π l g / S0 π l g) then (1 : ℝ) else 0) +
        π.μ g * (if M4 π l g < (2 : ℝ) ^ (-(ε₁ * K / 3)) * M3 π l g then (1 : ℝ) else 0) +
        3 / (ε₁ * K) * (π.μ g * vInfo π l g)) := Finset.sum_le_sum fun g _ => hpt g
    _ = ∑ g, π.μ g * (if M2 π l g / hm π l g < (2 : ℝ) ^ (-(ε₁ * K / 3)) *
          (Ecl π l g / S0 π l g) then (1 : ℝ) else 0) +
        ∑ g, π.μ g * (if M4 π l g < (2 : ℝ) ^ (-(ε₁ * K / 3)) * M3 π l g then (1 : ℝ) else 0) +
        3 / (ε₁ * K) * ∑ g, π.μ g * vInfo π l g := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith

end Count2

end LabelExcl
variable {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C} {hH : ∀ θ, (π θ).Hyp}

namespace LabelExcl
open Classical in
omit [DecidableEq C] in
theorem rearr (L : ℕ) (F : Θ → Φ → ℕ → ℝ) :
    ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range L, F θ g l =
      ∑ g, ∑ l ∈ range L, ∑ θ, pθ θ * ((π θ).μ g * F θ g l) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]

end LabelExcl
open Classical in
theorem EDsel_eq {Lmax : ℕ} (hAvg : Avg pθ π Lmax) {δK : ℝ} {nR : ℕ}
    (hδK : ∀ θ, (π θ).δK = δK) (hnR : ∀ θ, (π θ).nR = nR) (hδ : 0 < δK) :
    EDsel pθ π Lmax = Rectangles.Dbar δK nR * ENsel pθ π Lmax := by
  have key : ∀ g, ∀ l ∈ range Lmax,
      ∑ θ, pθ θ * ((π θ).μ g * (if (π θ).selected l g then (π θ).Dsc l g else 0)) =
        ∑ θ, pθ θ * ((π θ).μ g * (if (π θ).selected l g then Rectangles.Dbar δK nR * 1 else 0))
            := by
    intro g l hl
    refine (hAvg.resample l (mem_range.1 hl)
      (fun π' => π'.μ g * (if π'.selected l g then π'.Dsc l g else 0))
          (LabelExcl.segInv_E l g)).trans ?_
    refine Finset.sum_congr rfl fun θ _ => ?_
    congr 1
    change ∑ s : Fin (π θ).nR, Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * ((π θ).μ g *
      (if (π θ).selected l g then (updS (π θ) l s).Dsc l g else 0)) = _
    simp_rw [LabelExcl.Dsc_updS]
    by_cases hs : (π θ).selected l g
    · simp only [ite_eq_left hs, mul_one]
      have e : ∀ s : Fin (π θ).nR, Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) *
          ((π θ).μ g * Rectangles.Dh (π θ).δK (s : ℕ)) =
          (π θ).μ g * (Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * Rectangles.Dh (π θ).δK (s : ℕ)) :=
        fun s => by ring
      rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum,
        LabelExcl.sum_prD_Dh (by rw [hδK θ]; exact hδ), hδK θ, hnR θ]
    · simp only [ite_eq_right hs, mul_zero, Finset.sum_const_zero]
  calc EDsel pθ π Lmax
      = ∑ g, ∑ l ∈ range Lmax, ∑ θ, pθ θ *
          ((π θ).μ g * (if (π θ).selected l g then (π θ).Dsc l g else 0)) := LabelExcl.rearr _ _
    _ = ∑ g, ∑ l ∈ range Lmax, ∑ θ, pθ θ *
          ((π θ).μ g * (if (π θ).selected l g then Rectangles.Dbar δK nR * 1 else 0)) :=
        Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun l hl => key g l hl
    _ = ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
          (if (π θ).selected l g then Rectangles.Dbar δK nR * 1 else 0) :=
              (LabelExcl.rearr _ _).symm
    _ = Rectangles.Dbar δK nR * ENsel pθ π Lmax := by
        unfold ENsel
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun g _ =>
          Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

open Classical in
theorem Hbad_beBig_le {Lmax Jmax : ℕ} (hAvg : Avg pθ π Lmax) (T : Segments.FlagTree Φ) {θs : ℝ}
    {dep : C → ℕ} {ky : C → ℤ} (hL : ∀ θ, Link (π θ) T θs dep ky) {Cc δK : ℝ} {nR : ℕ}
    (hCc : ∀ θ, (π θ).Cc = Cc) (hδK : ∀ θ, (π θ).δK = δK) (hnR : ∀ θ, (π θ).nR = nR)
    (hC1 : 1 ≤ Cc) (hδ : 0 < δK) (hR : 1 ≤ nR) {ε₁ K : ℝ} (hε₁ : 0 < ε₁) (hK : 0 < K) :
    Hbad pθ π hH Lmax Jmax (fun θ l g _ => BeBig (π θ) T dep ε₁ K l g) ≤
      Cc * Rectangles.Dbar δK nR *
        (Lmax * (3 * (2 : ℝ) ^ (-(ε₁ * K / 3))) + 3 * Ev pθ π Lmax / (ε₁ * K)) := by
  have hεK : 0 < ε₁ * K := mul_pos hε₁ hK
  have hDbar : 0 ≤ Rectangles.Dbar δK nR :=
    div_nonneg (Nat.cast_nonneg _) (Rectangles.Zsc_pos hδ hR).le
  have hCD : 0 ≤ Cc * Rectangles.Dbar δK nR := mul_nonneg (by linarith) hDbar
  have h1 : Hbad pθ π hH Lmax Jmax (fun θ l g _ => BeBig (π θ) T dep ε₁ K l g) ≤
      ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
        (if BeBig (π θ) T dep ε₁ K l g ∧ (π θ).selected l g then (π θ).Cc * (π θ).Dsc l g
          else 0) := by
    unfold Hbad
    refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) ((π θ).μ_pos g).le)
      (hAvg.nonneg θ)
    by_cases hB : BeBig (π θ) T dep ε₁ K l g
    · simp only [hB, ite_true, true_and]
      exact LabelExcl.sum_hw_le (π θ) (hH θ) (by rw [hδK θ]; exact hδ.le) (by rw [hCc θ]; linarith)
        l g Jmax
    · simp only [hB, ite_false, false_and, Finset.sum_const_zero, le_refl]
  have key : ∀ g, ∀ l ∈ range Lmax,
      ∑ θ, pθ θ * ((π θ).μ g * (if BeBig (π θ) T dep ε₁ K l g ∧ (π θ).selected l g then
        (π θ).Cc * (π θ).Dsc l g else 0)) =
      ∑ θ, pθ θ * ((π θ).μ g * (if BeBig (π θ) T dep ε₁ K l g ∧ (π θ).selected l g then
        Cc * Rectangles.Dbar δK nR else 0)) := by
    intro g l hl
    refine (hAvg.resample l (mem_range.1 hl) (fun π' => π'.μ g *
      (if BeBig π' T dep ε₁ K l g ∧ π'.selected l g then π'.Cc * π'.Dsc l g else 0))
      (LabelExcl.segInv_B T dep ε₁ K l g)).trans ?_
    refine Finset.sum_congr rfl fun θ _ => ?_
    congr 1
    change ∑ s : Fin (π θ).nR, Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * ((π θ).μ g *
      (if BeBig (updS (π θ) l s) T dep ε₁ K l g ∧ (π θ).selected l g then
        (π θ).Cc * (updS (π θ) l s).Dsc l g else 0)) = _
    simp_rw [LabelExcl.beBig_updS, LabelExcl.Dsc_updS]
    by_cases hb : BeBig (π θ) T dep ε₁ K l g ∧ (π θ).selected l g
    · simp only [ite_eq_left hb]
      have e : ∀ s : Fin (π θ).nR, Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) *
          ((π θ).μ g * ((π θ).Cc * Rectangles.Dh (π θ).δK (s : ℕ))) =
          (π θ).μ g * (π θ).Cc * (Rectangles.prD (π θ).δK (π θ).nR (s : ℕ) * Rectangles.Dh
              (π θ).δK (s : ℕ)) :=
        fun s => by ring
      rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum,
        LabelExcl.sum_prD_Dh (by rw [hδK θ]; exact hδ), hδK θ, hnR θ, hCc θ]
      ring
    · simp only [ite_eq_right hb, mul_zero, Finset.sum_const_zero]
  have hcount : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
      (if BeBig (π θ) T dep ε₁ K l g then (1 : ℝ) else 0) ≤
      Lmax * (3 * (2 : ℝ) ^ (-(ε₁ * K / 3))) +
        3 / (ε₁ * K) * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, vInfo (π θ) l g := by
    intro θ
    calc ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, (if BeBig (π θ) T dep ε₁ K l g then (1 : ℝ) else 0)
        = ∑ l ∈ range Lmax, ∑ g, (π θ).μ g *
            (if BeBig (π θ) T dep ε₁ K l g then (1 : ℝ) else 0) := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ l ∈ range Lmax, (3 * (2 : ℝ) ^ (-(ε₁ * K / 3)) +
            3 / (ε₁ * K) * ∑ g, (π θ).μ g * vInfo (π θ) l g) :=
          Finset.sum_le_sum fun l _ => LabelExcl.mass_beBig_le (π θ) l (hH θ) (hL θ) hεK
      _ = Lmax * (3 * (2 : ℝ) ^ (-(ε₁ * K / 3))) +
            3 / (ε₁ * K) * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, vInfo (π θ) l g := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.mul_sum]
  calc Hbad pθ π hH Lmax Jmax (fun θ l g _ => BeBig (π θ) T dep ε₁ K l g)
      ≤ ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
          (if BeBig (π θ) T dep ε₁ K l g ∧ (π θ).selected l g then (π θ).Cc * (π θ).Dsc l g
            else 0) := h1
    _ = ∑ g, ∑ l ∈ range Lmax, ∑ θ, pθ θ * ((π θ).μ g *
          (if BeBig (π θ) T dep ε₁ K l g ∧ (π θ).selected l g then (π θ).Cc * (π θ).Dsc l g
            else 0)) := LabelExcl.rearr _ _
    _ = ∑ g, ∑ l ∈ range Lmax, ∑ θ, pθ θ * ((π θ).μ g *
          (if BeBig (π θ) T dep ε₁ K l g ∧ (π θ).selected l g then Cc * Rectangles.Dbar δK nR
            else 0)) :=
        Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun l hl => key g l hl
    _ = ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
          (if BeBig (π θ) T dep ε₁ K l g ∧ (π θ).selected l g then Cc * Rectangles.Dbar δK nR
            else 0) := (LabelExcl.rearr _ _).symm
    _ ≤ ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
          Cc * Rectangles.Dbar δK nR * (if BeBig (π θ) T dep ε₁ K l g then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) ((π θ).μ_pos g).le)
          (hAvg.nonneg θ)
        by_cases hB : BeBig (π θ) T dep ε₁ K l g
        · rw [ite_eq_left hB, mul_one]; split_ifs <;> linarith
        · rw [ite_eq_right hB, mul_zero, ite_eq_right (fun h => hB h.1)]
    _ = Cc * Rectangles.Dbar δK nR * ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
          (if BeBig (π θ) T dep ε₁ K l g then (1 : ℝ) else 0) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun g _ =>
          Finset.sum_congr rfl fun l _ => by ring
    _ ≤ Cc * Rectangles.Dbar δK nR *
          (Lmax * (3 * (2 : ℝ) ^ (-(ε₁ * K / 3))) + 3 * Ev pθ π Lmax / (ε₁ * K)) := by
        apply mul_le_mul_of_nonneg_left _ hCD
        have e : ∀ (A B : ℝ) (V : Θ → ℝ), ∑ θ, pθ θ * (A + B * V θ) =
            A * ∑ θ, pθ θ + B * ∑ θ, pθ θ * V θ := by
          intro A B V
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun θ _ => by ring
        calc ∑ θ, pθ θ * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax,
              (if BeBig (π θ) T dep ε₁ K l g then (1 : ℝ) else 0)
            ≤ ∑ θ, pθ θ * (Lmax * (3 * (2 : ℝ) ^ (-(ε₁ * K / 3))) +
                3 / (ε₁ * K) * ∑ g, (π θ).μ g * ∑ l ∈ range Lmax, vInfo (π θ) l g) :=
              Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hcount θ) (hAvg.nonneg θ)
          _ = Lmax * (3 * (2 : ℝ) ^ (-(ε₁ * K / 3))) * ∑ θ, pθ θ +
                3 / (ε₁ * K) * Ev pθ π Lmax := by
              rw [e]; rfl
          _ = Lmax * (3 * (2 : ℝ) ^ (-(ε₁ * K / 3))) + 3 * Ev pθ π Lmax / (ε₁ * K) := by
              rw [hAvg.total]; ring

end Prop37
end Halving
