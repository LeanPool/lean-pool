/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimGridData

/-!
# Gluing a cyclic family of paths and a family of homotopies

A finite disjoint union of closed arcs presents the rim as a quotient.
Currying in the homotopy parameter reduces the second gluing to the first.
-/

@[expose] public section

open Set Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.RimGrid

variable {n : ℕ} (g : RimGrid n) {Y : Type*} [TopologicalSpace Y]

/-- Glue the parametrized rim intervals into their common boundary circle. -/
def q : C((Σ _ : Fin n, I), Period.S) :=
  ⟨fun z => g.arc z.1 z.2,continuous_sigma_iff.mpr fun i => (g.arc i).continuous⟩

theorem surj : IsQuotientMap ⇑g.q := by
  apply IsQuotientMap.of_surjective_continuous _ g.q.continuous
  intro z
  obtain ⟨i,t,h⟩ := g.onto z
  exact ⟨⟨i,t⟩,h⟩

theorem glue (f : Fin n → C(I, Y)) (join : ∀ i, f i 1 = f (g.next i) 0) :
    ∃ r : C(Period.S,Y), ∀ i t, r (g.arc i t) = f i t := by
  let F : C((Σ _ : Fin n, I),Y) :=
    ⟨fun z => f z.1 z.2,continuous_sigma_iff.mpr fun i => (f i).continuous⟩
  have fact : Function.FactorsThrough F g.q := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    rcases g.unique i j s t h with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rfl
    · exact join i
    · exact (join j).symm
  exact ⟨g.surj.lift F fact,fun i t =>
    DFunLike.congr_fun (g.surj.lift_comp F fact) ⟨i,t⟩⟩

theorem glueInterval (f : Fin n → C(I × I, Y))
    (join : ∀ i t, f i (1, t) = f (g.next i) (0, t)) :
    ∃ r : C(I × Period.S,Y), ∀ i s t, r (t,g.arc i s) = f i (s,t) := by
  obtain ⟨r,h⟩ := g.glue (fun i => (f i).curry) (fun i => ContinuousMap.ext (join i))
  refine ⟨⟨fun z => r z.2 z.1,continuous_eval.comp
    ((r.continuous.comp continuous_snd).prodMk continuous_fst)⟩,?_⟩
  exact fun i s t => DFunLike.congr_fun (h i s) t

end WhiteheadDirect.RimGrid
