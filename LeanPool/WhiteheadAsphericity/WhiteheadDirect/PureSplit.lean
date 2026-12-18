/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PureAmbient
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RelabelModel
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordRose
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SplitCounts

/-!
# Splitting a letter without mixed edges

When no edge needs both names, the source and its attaching maps stay
fixed. Both names occur on edges. The parallel bigon appears only in
the ambient presentation, and contributes no position to the model.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m}

namespace Relabel
variable (N : Relabel m) (P : Polygon m)
    (B : WordRose.{u} (Fin m.faces) (Fin N.l) (N.word P))
    {g : C(m.src.carrier, B.stage.carrier)} (h : N.Realizes P B g) (edge : Fin m.edges)

/-- Match the occurrences of a generator when no extra copies are introduced. -/
def zeroExtra (a : Fin N.l) (S : Finset (Fin m.positions))
    (eq : ∀ p, N.occ p = a ↔ p ∈ S) :
    OccurrenceReindex m (N.model P B h edge) a S 0 := by
  let n := N.model P B h edge
  have mem (p : Fin m.positions) : p ∈ n.X.occ a ↔ p ∈ S := by
    refine (n.W.occurs a p).trans ?_
    change (N.dir (N.dir.symm (N.pair p))).1 = a ↔ _
    rw [N.dir.apply_symm_apply]
    exact eq p
  let f : ↥(n.X.occ a) ≃ ↥S := Equiv.subtypeEquivRight mem
  exact ⟨f.trans (Equiv.sumEmpty _ (Fin 0)).symm, fun _ => rfl⟩

/-- Record the count correspondence for a split with no mixed edges. -/
def reindex (i : Fin m.dirs) (H : Finset (Fin m.positions))
    (pure : (mixedEdges m.X i H).card = 0)
    (e : Option (Fin m.letters) ≃ Fin N.l) (eq : ∀ p, N.occ p = e (m.rename i H p)) :
    SplitReindex m (N.model P B h edge) i H := by
  refine ⟨e, ?_, ?_, ?_⟩
  · intro a ha
    apply N.zeroExtra P B h edge
    intro p
    erw [eq, e.apply_eq_iff_eq, rename]
    simp only [Finset.mem_sdiff, m.W.occurs]
    split
    · rename_i hx
      simp [hx.1, Ne.symm ha]
    · simp
  · rw [pure]
    apply N.zeroExtra P B h edge
    intro p
    erw [eq, e.apply_eq_iff_eq, rename]
    simp only [Finset.mem_inter, Finset.mem_sdiff, m.W.occurs]
    split <;> simp_all only [Option.some.injEq, reduceCtorEq] <;> tauto
  · rw [pure]
    apply N.zeroExtra P B h edge
    intro p
    erw [eq, e.apply_eq_iff_eq, rename]
    split <;> simp_all

end Relabel

theorem split_pure (P : Polygon m) (i : Fin m.dirs) (H : Finset (Fin m.positions))
    (sub : H ⊆ m.X.occ (m.X.letter i)) (early : H.Nonempty)
    (late : (m.X.occ (m.X.letter i) \ H).Nonempty) (pure : (mixedEdges m.X i H).card = 0) :
    ∃ n : Model.{u}, Marked n ∧ Nonempty (SplitReindex m n i H) ∧ Projects m n := by
  obtain ⟨N, e, eq, amb⟩ := P.pureRelabel i H sub early late pure
  obtain ⟨B⟩ := wordRose.{u} (N.word P) (N.word_ne P)
  obtain ⟨g, h⟩ := N.realize P B
  obtain ⟨p, _⟩ := early
  let edge := (m.disks.endAt p 0).1
  exact ⟨N.model P B h edge, N.marked P B h edge amb,
    ⟨N.reindex P B h edge i H pure e eq⟩, N.projects P B h edge⟩

end WhiteheadDirect.Model.Polygon
