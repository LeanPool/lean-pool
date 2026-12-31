/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop38.Hyp

/-! # Verifying separation and depth across segments -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop38

open Finset Process SlopeTree TreeInput

open Classical in
theorem stepRec_X_snd {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]
    (π : Proc N Φ C) (l : ℕ) (prev : Fin N → C → List (SegRec N)) (h : C × List (SegRec N))
    (p : Fin N) (c : C) :
    (π.stepRec l prev h p c).X = hcell h.2 ∨
      ∃ k : ℕ, π.b0 ≤ k ∧ (π.stepRec l prev h p c).X.2 = rootW h / 2 ^ k := by
  unfold Proc.stepRec
  by_cases hs : π.sel (l + 1) p c = true
  · rw [ite_eq_left hs]
    by_cases hg : π.Good h c (π.vIdx (hρ h) c p) p
    · rw [dite_eq_left hg]
      unfold Proc.selRec
      by_cases hr : π.Reg prev l h c (π.vIdx (hρ h) c p) p hg
      · rw [ite_eq_left hr]
        right
        exact ⟨π.lvl prev l h c (π.vIdx (hρ h) c p) p hg + π.b0, Nat.le_add_left _ _, rfl⟩
      · rw [ite_eq_right hr]; left; rfl
    · rw [dite_eq_right hg]; left; rfl
  · rw [ite_eq_right hs]; left; rfl

open Classical in
theorem hcell_snd_mem {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]
    (π : Proc N Φ C) (hb : 1 ≤ π.b0) :
    ∀ (l : ℕ) (p : Fin N) (c : C),
      0 ≤ (hcell (π.RecF l p c)).2 ∧ (hcell (π.RecF l p c)).2 ≤ 1 := by
  intro l
  induction l with
  | zero =>
    intro p c
    rw [π.RecF_zero, hcell_nil]
    norm_num
  | succ l ih =>
    intro p c
    rw [π.RecF_succ, hcell_concat]
    obtain ⟨h0, h1⟩ := ih p (π.parent l c)
    rcases stepRec_X_snd π l (π.RecF l) (π.parent l c, π.RecF l p (π.parent l c)) p c with
      hX | ⟨k, hk, hX⟩
    · rw [hX]; exact ⟨h0, h1⟩
    · rw [hX]
      have hW : rootW (π.parent l c, π.RecF l p (π.parent l c)) =
          2 * (hcell (π.RecF l p (π.parent l c))).2 := rfl
      have h2 : (2 : ℝ) ≤ 2 ^ k := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (hb.trans hk)
      rw [hW]
      constructor
      · exact div_nonneg (by linarith) (by positivity)
      · rw [div_le_one (by positivity)]
        linarith

open Classical in
theorem sep_x (M : TreeModel) :
    ∃ ND : ℕ, ∀ p q : Fin M.N, p ≠ q → (2 : ℝ) ≤ 2 ^ ND * |M.F.x p - M.F.x q| := by
  have key : ∀ pq : Fin M.N × Fin M.N, ∃ j : ℕ,
      pq.1 ≠ pq.2 → (2 : ℝ) ≤ 2 ^ j * |M.F.x pq.1 - M.F.x pq.2| := by
    intro pq
    by_cases h : pq.1 = pq.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · have hd : 0 < |M.F.x pq.1 - M.F.x pq.2| :=
        abs_pos.2 (sub_ne_zero.2 (fun e => h (M.F.hx e)))
      obtain ⟨j, hj⟩ :=
        pow_unbounded_of_one_lt (2 / |M.F.x pq.1 - M.F.x pq.2|) (by norm_num : (1 : ℝ) < 2)
      refine ⟨j, fun _ => ?_⟩
      rw [div_lt_iff₀ hd] at hj
      linarith
  choose f hf using key
  refine ⟨univ.sup f, fun p q hpq => ?_⟩
  have h1 : (2 : ℝ) ≤ 2 ^ f (p, q) * |M.F.x p - M.F.x q| := hf (p, q) hpq
  have hle : f (p, q) ≤ univ.sup f := le_sup (mem_univ _)
  have h2 : (2 : ℝ) ^ f (p, q) ≤ 2 ^ univ.sup f := pow_le_pow_right₀ (by norm_num) hle
  have h3 : 0 ≤ |M.F.x p - M.F.x q| := abs_nonneg _
  nlinarith

open Classical in
theorem depth_holds : DepthStmt := by
  intro M A hA
  obtain ⟨ND, hND⟩ := sep_x M
  refine ⟨ND, ?_⟩
  intro σ π hI hAπ hb hH l g
  obtain ⟨hx, -⟩ := fields_A π hI
  have hρ0 : 0 < hρ (π.hist l g) := (Proc.hist_props hH l g).1
  have hρ1 : hρ (π.hist l g) ≤ 1 := (hcell_snd_mem π hb l (π.P g) (π.cell l (π.S g))).2
  have hW : rootW (π.hist l g) = 2 * hρ (π.hist l g) := rfl
  have hw : 0 < rootW (π.hist l g) := by rw [hW]; linarith
  have hstop : (Proc.treeOf hH l g).Stops (π.Dsc l g) ND (Proc.ptOf hH l g) := by
    unfold Rectangles.Tree.Stops
    right
    rw [Finset.card_le_one]
    intro a ha b hb'
    rw [Rectangles.Tree.mem_node] at ha hb'
    have hab : (Proc.treeOf hH l g).cell ND a = (Proc.treeOf hH l g).cell ND b :=
      ha.trans hb'.symm
    have h1 : ⌊(2 : ℝ) ^ ND * (π.x a.val - π.rootX l (π.hist l g)) / rootW (π.hist l g)⌋ =
        ⌊(2 : ℝ) ^ ND * (π.x b.val - π.rootX l (π.hist l g)) / rootW (π.hist l g)⌋ :=
      congrArg Prod.fst hab
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
    have e : (2 : ℝ) ^ ND * (π.x a.val - π.rootX l (π.hist l g)) / rootW (π.hist l g) -
        (2 : ℝ) ^ ND * (π.x b.val - π.rootX l (π.hist l g)) / rootW (π.hist l g) =
        (2 : ℝ) ^ ND * (π.x a.val - π.x b.val) / rootW (π.hist l g) := by ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ND), abs_of_pos hw,
      div_lt_one hw, hW] at h2
    by_contra hne
    have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
    have h3 := hND a.val b.val hne'
    rw [← hx] at h3
    linarith
  unfold Proc.leafDepth
  by_contra hlt
  exact Rectangles.Tree.not_stops_of_lt (not_le.1 hlt) hstop

end Prop38
end Halving
