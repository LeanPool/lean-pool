/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Cuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Splice
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks

/-! Partitions of the option core at the cuts where it is trimmed or restored. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Split at three specified cuts, keeping the sites and the layered walks on each side.
The endpoint columns may lie inside layers, as they do at the end of a row segment. -/
theorem restore_partition_three_cuts {L : ℕ} (hL : 1 ≤ L)
    {a b c₁ c₂ c₃ : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p)
    (hu : u.1 ≤ c₁ * L) (h12 : c₁ ≤ c₂) (h23 : c₂ ≤ c₃) (hv : c₃ * L ≤ v.1) :
    ∃ (y₁ y₂ y₃ : ℤ)
      (p₁ : (latticeGraph 1).Walk u (cutSite L c₁ y₁))
      (p₂ : (latticeGraph 1).Walk (cutSite L c₁ y₁) (cutSite L c₂ y₂))
      (p₃ : (latticeGraph 1).Walk (cutSite L c₂ y₂) (cutSite L c₃ y₃))
      (p₄ : (latticeGraph 1).Walk (cutSite L c₃ y₃) v),
      p = p₁.append (p₂.append (p₃.append p₄)) ∧
      IsLayeredWalk L a c₁ p₁ ∧ IsLayeredWalk L c₁ c₂ p₂ ∧
      IsLayeredWalk L c₂ c₃ p₃ ∧ IsLayeredWalk L c₃ b p₄ ∧
      walkCutHeight L c₁ p = y₁ ∧ walkCutHeight L c₂ p = y₂ ∧ walkCutHeight L c₃ p = y₃ := by
  have hL₀ : 0 ≤ (L : ℤ) := Int.natCast_nonneg L
  have hc23 := mul_le_mul_of_nonneg_right h23 hL₀
  obtain ⟨p₁, tail₁, he₁, hp₁, ht₁⟩ :=
    restore_split_at_cut hL p hp hu
      ((mul_le_mul_of_nonneg_right h12 hL₀).trans (hc23.trans hv))
  obtain ⟨p₂, tail₂, he₂, hp₂, ht₂⟩ :=
    restore_split_at_cut hL tail₁ ht₁ (by exact mul_le_mul_of_nonneg_right h12 hL₀) (hc23.trans hv)
  obtain ⟨p₃, p₄, he₃, hp₃, hp₄⟩ :=
    restore_split_at_cut hL tail₂ ht₂ (by exact hc23) hv
  refine ⟨_, _, _, p₁, p₂, p₃, p₄, he₁.trans ?_, hp₁, hp₂, hp₃, hp₄, rfl, ?_, ?_⟩
  · exact congrArg (p₁.append ·) (he₂.trans (congrArg (p₂.append ·) he₃))
  · exact congrArg (fun x : Vertex 1 => x.2 0)
      ((congrArg (fun q => cutPoint L c₂ q) he₁).trans
        (sep_cutPoint_append_suffix p₁ tail₁ hp₁ h12))
  · exact congrArg (fun x : Vertex 1 => x.2 0)
      ((congrArg (fun q => cutPoint L c₃ q) he₁).trans
        ((sep_cutPoint_append_suffix p₁ tail₁ hp₁ (h12.trans h23)).trans
          ((congrArg (fun q => cutPoint L c₃ q) he₂).trans
            (sep_cutPoint_append_suffix p₂ tail₂ hp₂ h23))))

/-- The suffix after a transition cut reads the same cut heights at all later cuts. -/
theorem restore_height_append_suffix {L : ℕ} {a b c : ℤ} {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (hp : IsLayeredWalk L a b p) (hbc : b ≤ c) :
    walkCutHeight L c (p.append q) = walkCutHeight L c q := by
  exact congrArg (fun x : Vertex 1 => x.2 0) (sep_cutPoint_append_suffix p q hp hbc)

/-- The prefix before a transition cut reads the same cut heights at all earlier cuts. -/
theorem restore_height_append_prefix {L : ℕ} {b c : ℤ} {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (hq : IsLayeredWalk L b c q) {i : ℤ} (hib : i ≤ b) :
    walkCutHeight L i (p.append q) = walkCutHeight L i p := by
  exact congrArg (fun x : Vertex 1 => x.2 0) (restore_cutPoint_append_prefix p q hq hib)

end FPPCurvature
