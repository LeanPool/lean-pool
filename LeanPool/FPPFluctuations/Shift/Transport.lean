/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
public import Mathlib.Data.Set.Card
import LeanPool.FPPFluctuations.Shift.Transport.Copy
import LeanPool.FPPFluctuations.Shift.Transport.Charge
import LeanPool.FPPFluctuations.Strip.Counting
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.NearOptimal
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Isometry
import Mathlib.Tactic.Linarith

/-! # Deterministic copy transport for Proposition `shift`

Source: `paper/growth.tex` l.139–143. A near-optimal path is moved by the winning
source's translation. Every density discrepancy on that path is covered by a
contact ball, and the length charged to each ball is uniformly bounded.
-/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open IsotropicVariance.Infra
open IsotropicVariance.Paper.Proofs.Classical (cost_full_subcurve)
open scoped ENNReal

namespace FPPFluctuations.Shift

open Strip FPPFluctuations.Array

universe u

private theorem transport_infDist_faces (q : Bool) (n : ℝ) (x : Pt 1) :
    infDist (latticeShift (transportStep q) x) (e1Slab (m := 1) 0 n).faces =
      infDist x (e1Slab (m := 1) 0 n).faces := by
  let g := latticeShift (transportStep q)
  have he : ∀ y, g y ∈ (e1Slab (m := 1) 0 n).faces ↔ y ∈ (e1Slab (m := 1) 0 n).faces := by
    intro y
    simp only [Slab.faces, e1Slab, zero_smul, AffineIsometryEquiv.constVAdd_zero,
      AffineIsometryEquiv.coe_refl, image_id, mem_ofPred_eq, g,
      transport_lon_shift, transportStep_fst, Int.cast_zero, zero_add]
  have hi : g '' (e1Slab (m := 1) 0 n).faces = (e1Slab (m := 1) 0 n).faces := by
    ext y
    obtain ⟨z, rfl⟩ := g.surjective y
    refine ⟨?_, fun hz => ⟨z, (he z).1 hz, rfl⟩⟩
    rintro ⟨w, hw, hwz⟩
    exact hwz ▸ (he w).2 hw
  change infDist (g x) _ = _
  calc
    infDist (g x) _ = infDist (g x) (g '' (e1Slab (m := 1) 0 n).faces) := by rw [hi]
    _ = _ := infDist_image g.isometry

private theorem transport_contact_of_bad {m M : ℝ} (Fr : Frame m M) {c : ℝ} {x y : Pt 1}
    (hx : x ∈ strip Fr.n) (hy : y ∈ strip Fr.n) (hyx : dist y x ≤ 11)
    (htime : Fr.D c x + Fr.V x ≤ Fr.U c + 1)
    (hTypes : (Fr.IsTypeA c x ∧ Fr.IsTypeB c y) ∨ (Fr.IsTypeB c x ∧ Fr.IsTypeA c y)) :
    ∃ p ∈ Fr.contacts (14 + 4 * M) c, x ∈ closedBall (label p) 2 := by
  obtain ⟨p, hp, hpS⟩ := transport_exists_strip_cell hx
  have hxp := transport_dist_label_of_mem_cell hp
  have hpx : dist (label p) x ≤ 2 := (dist_comm _ _).le.trans hxp
  have hdp := (stripDist_le_mul_dist Fr.bounds hx hpS).trans
    (mul_le_mul_of_nonneg_left hxp Fr.bounds.upper_pos.le)
  have hdx := (stripDist_le_mul_dist Fr.bounds hpS hx).trans
    (mul_le_mul_of_nonneg_left hpx Fr.bounds.upper_pos.le)
  have hD := Fr.D_le_add c hpS hx
  have hV := toTerminal_le_add Fr.bounds hpS hx
  have hyp : dist y (label p) ≤ 13 :=
    (dist_triangle _ x _).trans (by linarith only [hyx, hxp])
  have hM := Fr.bounds.upper_pos
  refine ⟨p, ⟨hpS, ?_, ?_⟩, hxp⟩
  · change Fr.V (label p) ≤ Fr.d (label p) x + Fr.V x at hV
    change Fr.d x (label p) ≤ M * 2 at hdp
    change Fr.d (label p) x ≤ M * 2 at hdx
    linarith only [hD, hV, hdp, hdx, htime]
  · rcases hTypes with ⟨hA, hB⟩ | ⟨hB, hA⟩
    · exact ⟨⟨x, hx, by linarith only [hxp, hM], hA⟩,
        ⟨y, hy, by linarith only [hyp, hM], hB⟩⟩
    · exact ⟨⟨y, hy, by linarith only [hyp, hM], hA⟩,
        ⟨x, hx, by linarith only [hxp, hM], hB⟩⟩

private theorem transport_path_times {m M : ℝ} (Fr : Frame m M) (q : Bool) (c : ℝ)
    (γ : RectifiableCurve (Pt 1)) (hStart : γ.toFun 0 = pt 0 (if q then Fr.a else Fr.b))
    (hEnd : γ.toFun 1 ∈ terminal Fr.n) (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n)
    (hWin : (γ.cost (transportDensity M Fr.n Fr.σ)).toReal + (if q then 0 else c) <
      (if q then Fr.Fb + c else Fr.Fa)) (ε : ℝ)
    (hNear : (γ.cost (transportDensity M Fr.n Fr.σ)).toReal + (if q then 0 else c) ≤ Fr.U c + ε)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (if q then Fr.IsTypeA c (γ.toFun t) else Fr.IsTypeB c (γ.toFun t)) ∧
      Fr.D c (γ.toFun t) + Fr.V (γ.toFun t) ≤ Fr.U c + ε := by
  have hSplit := transport_cost_split (n := Fr.n) Fr.bounds γ le_rfl ht.1 ht.2 le_rfl
  rw [cost_full_subcurve] at hSplit
  have hLeft := transport_dist_le_subcurve_cost Fr.bounds γ hS le_rfl ht.1 ht.2
  have hRight := transport_dist_le_subcurve_cost Fr.bounds γ hS ht.1 ht.2 le_rfl
  have hV := transport_terminal_le_dist Fr.bounds (hS t ht) hEnd
  change Fr.V (γ.toFun t) ≤ Fr.d (γ.toFun t) (γ.toFun 1) at hV
  have hA := toTerminal_le_add Fr.bounds
    (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.a) (hS t ht)
  have hB := toTerminal_le_add Fr.bounds
    (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.b) (hS t ht)
  change Fr.Fa ≤ Fr.A (γ.toFun t) + Fr.V (γ.toFun t) at hA
  change Fr.Fb ≤ Fr.B (γ.toFun t) + Fr.V (γ.toFun t) at hB
  have hD₁ : Fr.D c (γ.toFun t) ≤ Fr.A (γ.toFun t) := min_le_left _ _
  have hD₂ : Fr.D c (γ.toFun t) ≤ Fr.B (γ.toFun t) + c := min_le_right _ _
  cases q
  · simp only [Bool.false_eq_true, ite_false] at hStart hWin hNear ⊢
    rw [hStart] at hLeft
    change Fr.B (γ.toFun t) ≤ _ at hLeft
    change Fr.d _ _ ≤ _ at hRight
    exact ⟨by unfold Frame.IsTypeB; linarith only [hSplit, hLeft, hRight, hV, hA, hWin],
      by linarith only [hSplit, hLeft, hRight, hV, hD₂, hNear]⟩
  · simp only [ite_true, add_zero] at hStart hWin hNear ⊢
    rw [hStart] at hLeft
    change Fr.A (γ.toFun t) ≤ _ at hLeft
    change Fr.d _ _ ≤ _ at hRight
    exact ⟨by unfold Frame.IsTypeA; linarith only [hSplit, hLeft, hRight, hV, hB, hWin],
      by linarith only [hSplit, hLeft, hRight, hV, hD₁, hNear]⟩

-- Keep the stipulated names of hypotheses used by the proof but absent from the conclusion.
/-- Copying the cells along the winning source's route increases the best arrival time by
at most a fixed cost per contact. -/
theorem U_copy_le (m M : ℝ) : ∃ h₀ C : ℝ, 1 ≤ h₀ ∧ 0 < C ∧
    ∀ (X : Setting.{u} 1) (A : Array.SquareArray X.toNoiseModel) (hm : 0 < m)
      (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
      (hab1 : a + 1 < b) (c : ℝ) (ξ ξ' : ℤ × ℤ → A.Ξ) (_hξ : ∀ i, ξ i ∈ A.goodCell)
      (_hξ' : ∀ i, ξ' i ∈ A.goodCell) (lab : ℤ × ℤ → Bool)
      (_hA : ∀ i, relevantCell n i → lab i = true →
        ∃ x ∈ cellK n i, (frameOf X hm hX n a b hn hab (A.glue ξ)).IsTypeA c x)
      (_hB : ∀ i, relevantCell n i → lab i = false →
        ∃ x ∈ cellK n i, (frameOf X hm hX n a b hn hab (A.glue ξ)).IsTypeB c x)
      (_hcopy : ∀ i, relevantCell n i →
        ξ' (dest lab i) = ξ i ∨ lab (i + (0, 1)) ≠ lab i ∨ lab (i - (0, 1)) ≠ lab i)
      (_hstrict : (frameOf X hm hX n a b hn hab (A.glue ξ)).Fa ≠
        (frameOf X hm hX n a b hn hab (A.glue ξ)).Fb + c),
      (frameOf X hm hX n (a + 1) b hn hab1 (A.glue ξ')).U c ≤
        (frameOf X hm hX n a b hn hab (A.glue ξ)).U c +
          C * ((frameOf X hm hX n a b hn hab (A.glue ξ)).contacts h₀ c).ncard := by
  classical
  by_cases hbounds : 0 < m ∧ 0 < M
  swap
  · refine ⟨1, 1, le_rfl, zero_lt_one, ?_⟩
    intro X A hm hX n a b hn hab _hab1 _c ξ _ξ' _hξ _hξ' _lab _hA _hB _hcopy _hstrict
    exact (hbounds ⟨hm, (frameOf X hm hX n a b hn hab (A.glue ξ)).bounds.upper_pos⟩).elim
  obtain ⟨hm₀, hM⟩ := hbounds
  let H := 14 + 4 * M
  let C := M * ((M * 4 + 1) / m)
  have hH : 1 ≤ H := by dsimp [H]; linarith only [hM]
  refine ⟨H, C, hH, by dsimp [C]; positivity, ?_⟩
  intro X A hm hX n a b hn hab hab1 c ξ ξ' hξ hξ' lab hA hB hcopy hstrict
  let Fr := frameOf X hm hX n a b hn hab (A.glue ξ)
  let New := frameOf X hm hX n (a + 1) b hn hab1 (A.glue ξ')
  change New.U c ≤ Fr.U c + C * ((Fr.contacts H c).ncard : ℝ)
  let q : Bool := decide (Fr.Fa < Fr.Fb + c)
  let start := pt 0 (if q then a else b)
  let offset := if q then 0 else c
  let other := if q then Fr.Fb + c else Fr.Fa
  have hwinner : toTerminal M Fr.σ n start + offset = Fr.U c ∧ Fr.U c < other := by
    by_cases hw : Fr.Fa < Fr.Fb + c
    · have hq : q = true := decide_eq_true hw
      simp only [Frame.U, min_eq_left hw.le, start, offset, other, hq, ite_true, add_zero]
      exact ⟨rfl, hw⟩
    · have hw' : Fr.Fb + c < Fr.Fa := lt_of_le_of_ne (le_of_not_gt hw) (Ne.symm hstrict)
      have hq : q = false := decide_eq_false hw
      simp only [Frame.U, min_eq_right hw'.le, start, offset, other, hq, Bool.false_eq_true,
        ite_false]
      exact ⟨rfl, hw'⟩
  obtain ⟨_, _, hfinite⟩ := crude_contacts m M
  have hf := (hfinite Fr H c hH).1
  let s := hf.toFinset
  have hsc : s.card = (Fr.contacts H c).ncard := (ncard_eq_toFinset_card _ hf).symm
  have hs₀ : start ∈ strip n := pt_zero_mem_strip (zero_le_one.trans hn) _
  let g := latticeShift (transportStep q)
  let ρ' := fun x => transportDensity M n New.σ (g x)
  by_contra! hfail
  let ε := min 1 (min (other - Fr.U c) (New.U c - (Fr.U c + C * (s.card : ℝ)))) / 2
  have hgap : 0 < New.U c - (Fr.U c + C * (s.card : ℝ)) := by rw [hsc]; linarith only [hfail]
  have ho : 0 < other - Fr.U c := sub_pos.mpr hwinner.2
  have hε : 0 < ε := div_pos (lt_min zero_lt_one (lt_min ho hgap)) (by norm_num)
  have hε₁ : ε ≤ 1 := by
    have hh := min_le_left (1 : ℝ) (min (other - Fr.U c) (New.U c - (Fr.U c + C * (s.card : ℝ))))
    dsimp [ε]
    linarith only [hh]
  have hεo : Fr.U c + ε < other := by
    have hh := (min_le_right (1 : ℝ) _).trans (min_le_left (other - Fr.U c) (New.U c - (Fr.U c + C *
    (s.card : ℝ))))
    dsimp [ε]
    linarith only [hh, ho]
  have hεg : Fr.U c + C * (s.card : ℝ) + ε < New.U c := by
    have hh := (min_le_right (1 : ℝ) _).trans (min_le_right (other - Fr.U c)
      (New.U c - (Fr.U c + C * (s.card : ℝ))))
    dsimp [ε]
    linarith only [hh, hgap]
  obtain ⟨γ, h0, h1, hS, hγ⟩ := transport_exists_terminal_curve Fr.bounds hs₀ hε
  have hcostU : (γ.cost (transportDensity M n Fr.σ)).toReal + offset ≤ Fr.U c + ε := by
    linarith only [hγ, hwinner.1]
  have hterminal := transport_terminal_le_dist Fr.bounds hs₀ h1
  have hnear : (γ.cost (transportDensity M n Fr.σ)).toReal ≤
      stripDist M Fr.σ n (γ.toFun 0) (γ.toFun 1) + 1 := by
    rw [h0]
    linarith only [hγ, hterminal, hε₁]
  have hcharge := transport_cost_le_of_ball_cover Fr.bounds γ hS hnear s ρ'
    (fun x => transport_density_le New.bounds (g x)) (by
      intro t ht hbad
      have ⟨htype, htime⟩ := transport_path_times Fr q c γ h0 h1 hS
        (hcostU.trans_lt hεo) ε hcostU ht
      have he : ∃ y ∈ strip n, dist y (γ.toFun t) ≤ 11 ∧
          (if q then Fr.IsTypeB c y else Fr.IsTypeA c y) := by
        by_contra! hnopp
        have hρ := transport_density_eq_of_no_opposite X A hm hX hn hab c ξ ξ' hξ hξ' lab
          hA hB hcopy q (hS t ht) hnopp
        apply hbad
        change transportDensity M n New.σ (g (γ.toFun t)) = transportDensity M n Fr.σ (γ.toFun t)
        unfold transportDensity Slab.density
        rw [show infDist (g (γ.toFun t)) (e1Slab (m := 1) 0 n).faces =
          infDist (γ.toFun t) (e1Slab (m := 1) 0 n).faces from transport_infDist_faces q n _]
        change New.σ (g (γ.toFun t)) = Fr.σ (γ.toFun t) at hρ
        rw [hρ]
      obtain ⟨y, hy, hyd, hytype⟩ := he
      have htypes : (Fr.IsTypeA c (γ.toFun t) ∧ Fr.IsTypeB c y) ∨
          (Fr.IsTypeB c (γ.toFun t) ∧ Fr.IsTypeA c y) := by
        cases hq : q
        · simp only [hq, Bool.false_eq_true, ite_false] at htype hytype
          exact Or.inr ⟨htype, hytype⟩
        · simp only [hq, ite_true] at htype hytype
          exact Or.inl ⟨htype, hytype⟩
      obtain ⟨p, hp, hball⟩ := transport_contact_of_bad Fr (hS t ht) hy hyd
        (htime.trans (add_le_add_right hε₁ _)) htypes
      exact ⟨p, hf.mem_toFinset.mpr hp, hball⟩)
  let γ' := TimeConstant.mapCurve g.toIsometryEquiv γ
  have hγ'S : ∀ t ∈ Icc (0 : ℝ) 1, γ'.toFun t ∈ strip n := fun t ht =>
    (transport_shift_mem_strip (transportStep_fst q)).2 (hS t ht)
  have hγ'₁ : γ'.toFun 1 ∈ terminal n := by
    change Pt.lon (g (γ.toFun 1)) = n
    change Pt.lon (γ.toFun 1) = n at h1
    simp only [g, transport_lon_shift, transportStep_fst, Int.cast_zero, zero_add, h1]
  have hγ'₀ : γ'.toFun 0 = pt 0 (if q then a + 1 else b) := by
    change g (γ.toFun 0) = _
    rw [h0]
    dsimp only [g, start]
    rw [transport_shift_pt]
    cases q
    · simp [transportStep]
    · simp [transportStep, add_comm]
  have hNew := (transport_terminal_le_dist New.bounds (hγ'S 0 ⟨le_rfl, zero_le_one⟩) hγ'₁).trans
    (transport_dist_le_cost New.bounds γ' hγ'S)
  rw [TimeConstant.cost_mapCurve] at hNew
  change toTerminal M New.σ n (γ'.toFun 0) ≤ (γ.cost ρ').toReal at hNew
  rw [hγ'₀] at hNew
  have hUw : New.U c ≤ (γ.cost ρ').toReal + offset := by
    cases hq : q
    · simp only [hq, Bool.false_eq_true, ite_false] at hNew
      simp only [offset, hq, Bool.false_eq_true, ite_false]
      exact (min_le_right _ _).trans (add_le_add_left hNew c)
    · simp only [hq, ite_true] at hNew
      simp only [offset, hq, ite_true, add_zero]
      exact (min_le_left _ _).trans hNew
  change (γ.cost ρ').toReal ≤
    (γ.cost (transportDensity M n Fr.σ)).toReal + C * (s.card : ℝ) at hcharge
  linarith only [hUw, hcharge, hcostU, hεg]

end FPPFluctuations.Shift
