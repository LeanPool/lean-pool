/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Virtual.Execute
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Virtual.Mesh

/-!
# Horizontal recovery
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

open scoped Classical in
lemma recover (hx : W.Eval x z) (hy : W.Eval y z)
    (h : F.Window U) {b : ℝ}
    (known : ∀ V, IsCell V → V ⊆ U → ∀ t : ℝ, (∀ k ∈ V, t ≤ b+(y-x)*k.fst) →
      ‖W.e x F V (W.val x z)‖ ≤ exp (-t)) :
    ‖W.e y F U (W.val y z)‖ ≤ exp (-b) := by
  refine le_exp_slack fun ε he => ?_
  obtain ⟨i,hi⟩ := h.bounded
  obtain ⟨T,m⟩ := mesh F i (by cash : 0 < (ε/2)/(|y-x|+1))
  let := W.ultra y
  refine m.use (glue (W.action y) F (W.val y z) _) h.cell hi ?_
  intro j hj V hV vu vj
  have osc (k) (hk : k ∈ V) : |(y-x)*(k.fst - j.a)| ≤ ε/2 := by
    cash [(m.tiny j hj).2.2,(vj hk).1,(vj hk).2]
  exact transport_bound hx hy hV
    (known V hV vu (b+(y-x)*j.a-ε/2) (fun k hk => by cash [osc k hk]))
    (fun k hk => by cash [osc k hk])

open scoped Classical in
lemma across (F : Frame S) {lo hi : ℝ} (l : 0 < lo) (r : 0 < hi)
    {P} (g : Glues F P) {U} (h : IsCell U)
    (out : ∀ V, IsCell V → V ⊆ U → (∀ k ∈ V, k.fst ∉ Ioo lo hi) → P V)
    (inside : ∀ V, lo < hi → IsCell V → V ⊆ U → (∀ k ∈ V, k.fst ∈ Ioo lo hi) → P V) :
    P U := by
  rcases lt_or_ge lo hi with m|m
  · have c : IsCut U F.H lo := ⟨h,F.H_ne_zero,fun _ => l.ne'⟩
    refine g c (out _ c.left inter_subset_left ?_) ?_
    · simp only [mem_inter_iff,mem_half,F.inner_H]; exact fun _ hk b => hk.2.not_gt b.1
    have d : IsCut (U ∩ half (-F.H) (-lo)) F.H hi :=
      ⟨c.flip.left,F.H_ne_zero,fun _ => r.ne'⟩
    apply g d
    · refine inside _ m d.left (fun _ hk => hk.1.1) ?_
      simp only [mem_inter_iff,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
      exact fun _ hk => ⟨hk.1.2,hk.2⟩
    · refine out _ d.flip.left (fun _ hk => hk.1.1) ?_
      simp only [mem_inter_iff,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
      exact fun _ hk b => hk.2.not_gt b.2
  · exact out _ h subset_rfl (by simp [Ioo_eq_empty_of_le m])

end World
end OAI.NumberTheory.RankCircuits.Virtual
