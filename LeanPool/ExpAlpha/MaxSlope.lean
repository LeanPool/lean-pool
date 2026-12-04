/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.ZeroCore
public import LeanPool.ExpAlpha.FinrankPos

/-!
# Existence of a graded subspace of maximal slope (paper, Lemma 3.7(i)); the slope bound it gives.
-/

@[expose] public section

open Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι γ : Type*} [Fintype ι] [Fintype γ]

/-- `Cm` is injective on vectors supported on a single exponent class -/
def ClassInj (ω : ι → K) (Cm : Matrix γ ι K) : Prop :=
  ∀ v : ι → K, ∀ u : K, (∀ a, ω a ≠ u → v a = 0) → Cm.mulVec v = 0 → v = 0

omit [CharZero K] [Fintype γ] in
theorem finrank_map_pos_of_graded [Finite γ] (ω : ι → K) (Cm : Matrix γ ι K) (hinj : ClassInj ω Cm)
    (S : Submodule K (ι → K)) (hS : IsGraded ω S) (hne : S ≠ ⊥) :
    0 < finrank K (S.map Cm.mulVecLin) := by
  classical
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff S).mp hne
  have hex : ∃ a, v a ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  obtain ⟨a, ha⟩ := hex
  have hvu := hS v hv (ω a)
  have hne2 : (fun a' => if ω a' = ω a then v a' else 0) ≠ 0 := by
    intro h
    have h1 : (if ω a = ω a then v a else 0) = (0 : K) := congrFun h a
    rw [ite_eq_left rfl] at h1
    exact ha h1
  have hC : Cm.mulVec (fun a' => if ω a' = ω a then v a' else 0) ≠ 0 := by
    intro h
    exact hne2 (hinj _ (ω a) (fun a' ha' => ite_eq_right ha') h)
  exact finrank_pos_of_mem _ (Cm.mulVecLin (fun a' => if ω a' = ω a then v a' else 0))
    (Submodule.mem_map_of_mem hvu) hC

omit [Fintype γ] in
/-- a graded subspace of maximal slope `dim S / dim C(S)` (cross-multiplied form) -/
theorem exists_max_slope [Finite γ] (ω : ι → K) (Cm : Matrix γ ι K) (hinj : ClassInj ω Cm)
    [Nonempty ι] :
    ∃ Sg : Submodule K (ι → K), IsGraded ω Sg ∧ 0 < finrank K (Sg.map Cm.mulVecLin) ∧
      ∀ S : Submodule K (ι → K), IsGraded ω S →
        finrank K S * finrank K (Sg.map Cm.mulVecLin)
          ≤ finrank K Sg * finrank K (S.map Cm.mulVecLin) := by
  classical
  let : Fintype γ := Fintype.ofFinite γ
  let s : Finset (ℕ × ℕ) :=
    ((Finset.range (Fintype.card ι + 1)) ×ˢ (Finset.range (Fintype.card γ + 1))).filter
      (fun p => ∃ S : Submodule K (ι → K), IsGraded ω S ∧ S ≠ ⊥ ∧ finrank K S = p.1 ∧
        finrank K (S.map Cm.mulVecLin) = p.2)
  have hmem : ∀ S : Submodule K (ι → K), IsGraded ω S → S ≠ ⊥ →
      (finrank K S, finrank K (S.map Cm.mulVecLin)) ∈ s := by
    intro S hS hne
    have h1 := Submodule.finrank_le S
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 := Submodule.finrank_le (S.map Cm.mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card] at h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, S, hS, hne, rfl, rfl⟩
  have htop : IsGraded ω (⊤ : Submodule K (ι → K)) := fun v _ u => Submodule.mem_top
  have htne : (⊤ : Submodule K (ι → K)) ≠ ⊥ := by
    intro h
    have h1 : (fun _ : ι => (1 : K)) ∈ (⊥ : Submodule K (ι → K)) := by
      rw [← h]
      exact Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    have h2 : (1 : K) = 0 := congrFun h1 (Classical.arbitrary ι)
    exact one_ne_zero h2
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image s (fun p => (p.1 : ℚ) / (p.2 : ℚ))
    ⟨_, hmem ⊤ htop htne⟩
  obtain ⟨_, Sg, hSg, hSgne, hd, he⟩ := Finset.mem_filter.mp hp
  have hepos := finrank_map_pos_of_graded ω Cm hinj Sg hSg hSgne
  refine ⟨Sg, hSg, hepos, ?_⟩
  intro S hS
  by_cases hne : S = ⊥
  · rw [hne]
    simp
  · have hpos' := finrank_map_pos_of_graded ω Cm hinj S hS hne
    have h' : (finrank K S : ℚ) / (finrank K (S.map Cm.mulVecLin) : ℚ) ≤ (p.1 : ℚ) / (p.2 : ℚ) :=
      hmax _ (hmem S hS hne)
    rw [← hd, ← he] at h'
    have hc := cross_of_div_le _ _ _ _ (by exact_mod_cast hpos') (by exact_mod_cast hepos) h'
    exact_mod_cast hc

omit [CharZero K] [Fintype γ] in
/-- the slope hypothesis of `zero_estimate_core`, with `μ = dim Sg / dim C(Sg)` -/
theorem slope_bound_of_max (Cm : Matrix γ ι K) (Sg S : Submodule K (ι → K))
    (hpos : 0 < finrank K (Sg.map Cm.mulVecLin))
    (h : finrank K S * finrank K (Sg.map Cm.mulVecLin)
      ≤ finrank K Sg * finrank K (S.map Cm.mulVecLin)) :
    (finrank K S : ℚ) ≤ ((finrank K Sg : ℚ) / (finrank K (Sg.map Cm.mulVecLin) : ℚ))
      * (finrank K (S.map Cm.mulVecLin) : ℚ) := by
  classical
  apply le_div_mul_of_cross
  · exact_mod_cast hpos
  · exact_mod_cast h

end ExpAlpha
