/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.RigidBetaD
public import LeanPool.VertexGuards.Corners.Core.RigidIdle

/-! # The smallest fragment that is not trivial is rigid

Lemma 9.5, and Proposition 9.2 (`MinS.rigid`), which puts the three cases together.
The definitions are in `RigidDefs`, the inequality (9.2) in `RigidGate`, Lemma 9.6 in
`RigidBeta` and `RigidBetaD`, and Lemma 9.7 in `RigidFA`, `RigidFB`, and `RigidIdle`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c s s' u x y : D} {k : ℕ}
  {X : Finset D} {p v c₁ c₂ : V} {A : Finset V}

/-! ## 1. No critical pair in `X` -/

/-- without critical pairs, φ(X) = 0, r(X) = 0, and there are no reflex pairs that are not counted
-/
theorem noflag_sums (M : Min r S d k) (hX : S.TSet X) (hd : d ∉ X) (h1 : S.NoFF d X)
    (h2 : S.NoDF d X) :
    S.phi X = 0 ∧ S.DD X = 0 ∧ ∀ v, ¬ S.Unc d X v ∧ ¬ S.mir.Unc d X v := by
  classical
  have e1 : S.cntF d X = ∅ := Finset.filter_eq_empty_iff.2 fun c hc k => (h1 c hc).1 k.1
  have e2 : S.mir.cntF d X = ∅ := Finset.filter_eq_empty_iff.2 fun c hc k => (h1 c hc).2 k.1
  have e3 : S.cntD d X = ∅ := Finset.filter_eq_empty_iff.2 fun c hc k => (h2 c hc).1 k.1
  have e4 : S.mir.cntD d X = ∅ := Finset.filter_eq_empty_iff.2 fun c hc k => (h2 c hc).2 k.1
  refine ⟨?_, ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [M.phi_eq hX hd, e1, e2]
    rfl
  · rw [M.DD_eq hX hd, e3, e4]
    rfl
  · rintro ⟨c, hc, f, -⟩
    exact (h2 c hc).1 f
  · rintro ⟨c, hc, f, -⟩
    exact (h2 c hc).2 f

/-- **Lemma 9.5**: if there is no critical pair in `X`, then `X` is rigid -/
theorem MinS.rigid_none (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (h1 : S.NoFF d X) (h2 : S.NoDF d X) : S.IsRigid X p := by
  classical
  obtain ⟨a1, a2, a3⟩ := noflag_sums M (h.ts M) h.nd h1 h2
  refine h.rigid_last M hi (F := ∅) (fun v hv => absurd hv (Finset.notMem_empty v)) ?_ a3
    (fun v A _ _ _ => Finset.disjoint_empty_right A)
    fun u _ hu => absurd hu (Finset.notMem_empty _)
  have h3 := h.sum_rest M hi
  rw [a1, a2] at h3
  rw [Finset.sdiff_empty, h3]
  norm_num

/-! ## 2. All cases -/

/-- if there is a flippable pair in `X`, then `X` is rigid -/
theorem MinS.rigid_flip (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) (hc : c ∈ X)
    (f : S.FFlag d c) : S.IsRigid X p := by
  have hJ := (h.inner_nb M hi hc f.wt).1
  rcases (h.flag_inside M rfl (Or.inl f) hc hJ).2 with k | k
  · exact h.idle_flip M hi hc k f
  · exact h.rigid_beta M hi hc k (Or.inl f)

/-- if there is a reflex pair in `X`, but no flippable pair, then `X` is rigid -/
theorem MinS.rigid_doubled (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) (hc : c ∈ X)
    (f : S.DFlag d c) (hn : S.NoFF d X) : S.IsRigid X p := by
  have hJ := (h.inner_nb M hi hc f.wt).1
  rcases (h.flag_inside M rfl (Or.inr f) hc hJ).2 with k | k
  · exact h.idle_doubled M hi hc k f hn
  · exact h.rigid_beta M hi hc k (Or.inr f)

/-- **Proposition 9.2**: `X` is rigid -/
theorem MinS.rigid (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) : S.IsRigid X p := by
  have hg := M.glued
  have hX := h.ts M
  have h' : MinS r.mir S.mir d X p 0 := mir_minS.2 h
  have hi' : S.mir.Inn X p := (mir_inn hg hX).2 hi
  by_cases f1 : ∃ c ∈ X, S.FFlag d c
  · obtain ⟨c, hc, f⟩ := f1
    exact h.rigid_flip M hi hc f
  by_cases f2 : ∃ c ∈ X, S.mir.FFlag d c
  · obtain ⟨c, hc, f⟩ := f2
    exact (mir_isRigid hg hX).1 (h'.rigid_flip M.mir hi' hc f)
  have hn : S.NoFF d X := fun c hc => ⟨fun f => f1 ⟨c, hc, f⟩, fun f => f2 ⟨c, hc, f⟩⟩
  have hn' : S.mir.NoFF d X := fun c hc => by
    rw [mir_mir]
    exact (hn c hc).symm
  by_cases f3 : ∃ c ∈ X, S.DFlag d c
  · obtain ⟨c, hc, f⟩ := f3
    exact h.rigid_doubled M hi hc f hn
  by_cases f4 : ∃ c ∈ X, S.mir.DFlag d c
  · obtain ⟨c, hc, f⟩ := f4
    exact (mir_isRigid hg hX).1 (h'.rigid_doubled M.mir hi' hc f hn')
  exact h.rigid_none M hi hn fun c hc => ⟨fun f => f3 ⟨c, hc, f⟩, fun f => f4 ⟨c, hc, f⟩⟩

end Reg
end VertexGuards
