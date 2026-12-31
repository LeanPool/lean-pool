/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxBasics
public import LeanPool.DegreeFibreSwitches.BoxMinDefs

/-! # Feasibility, permutations, and cancellation of common copies -/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {α : Type} {c : Caps n} {G H : Graph n}

theorem clean_perm (h : G.Perm H) : Clean G ↔ Clean H := by
  unfold Clean
  simp only [h.mem_iff]

theorem clean_append : Clean (G ++ H) ↔ Clean G ∧ Clean H := by
  simp only [Clean, List.mem_append]
  grind

theorem fits_perm (h : G.Perm H) : Fits c G ↔ Fits c H := by
  unfold Fits
  simp only [clean_perm h, h.count_eq]

theorem fits_left (h : Fits c (G ++ H)) : Fits c G := by
  refine ⟨(clean_append.mp h.1).1, fun e => ?_⟩
  have he := h.2 e
  rw [List.count_append] at he
  omega

theorem fits_right (h : Fits c (G ++ H)) : Fits c H := by
  exact fits_left ((fits_perm List.perm_append_comm).mp h)

theorem same_append (U : Graph n) (h : Same G H) : Same (U ++ G) (U ++ H) := by
  intro v
  rw [deg_append, deg_append, h v]

theorem switch_symm (s : Switch G H) : Switch H G := by
  obtain ⟨a,b,d,e,U,nd,p,q⟩ := s
  refine ⟨b,d,e,a,U,?_,q,p.trans (List.Perm.swap _ _ _)⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at nd ⊢
  grind

theorem reach_symm {P : Graph n → Prop} (s : Reach P G H) : Reach P H G := by
  induction s with
  | perm x y p => exact .perm y x p.symm
  | step x y h => exact .step y x (switch_symm h)
  | trans _ _ a b => exact .trans b a

theorem apart_symm {R B : List α} (h : Apart R B) : Apart B R :=
  fun e he hr => h e hr he

private theorem cancel (R B : Graph n) :
    ∃ (V S T : Graph n), R.Perm (V ++ S) ∧ B.Perm (V ++ T) ∧ Apart S T := by
  induction R generalizing B with
  | nil => exact ⟨[], [], B, List.Perm.refl _, List.Perm.refl _, by simp [Apart]⟩
  | cons a R ih =>
    by_cases ha : a ∈ B
    · obtain ⟨V,S,T,p,q,d⟩ := ih (B.erase a)
      exact ⟨a :: V,S,T,p.cons a,(List.perm_cons_erase ha).trans (q.cons a),d⟩
    · obtain ⟨V,S,T,p,q,d⟩ := ih B
      refine ⟨V,a :: S,T,(p.cons a).trans ?_,q,?_⟩
      · exact List.perm_middle.symm
      · intro e he ht
        rcases List.mem_cons.mp he with rfl | hs
        · exact ha (q.mem_iff.mpr (List.mem_append_right _ ht))
        · exact d e hs ht

theorem within_append (U R B : Graph n) :
    Within (U ++ R) (U ++ B) (R.length + B.length) := by
  obtain ⟨V,S,T,p,q,d⟩ := cancel R B
  refine ⟨U ++ V,S,T,?_,?_,d,?_⟩
  · rw [List.append_assoc]; exact p.append_left U
  · rw [List.append_assoc]; exact q.append_left U
  · rw [p.length_eq, q.length_eq, List.length_append, List.length_append]
    omega

theorem broken_of_pair (U R B : Graph n) {k : Nat} (hx : Fits c (U ++ R))
    (hy : Fits c (U ++ B)) (hs : Same R B)
    (hb : ¬ Reach (Fits c) (U ++ R) (U ++ B)) (hle : R.length + B.length ≤ k) :
    Broken (Fits c) k := by
  obtain ⟨V,S,T,p,q,d,le⟩ := within_append U R B
  exact ⟨U ++ R,U ++ B,hx,hy,same_append U hs,hb,V,S,T,p,q,d,Nat.le_trans le hle⟩

end DegreeBox
