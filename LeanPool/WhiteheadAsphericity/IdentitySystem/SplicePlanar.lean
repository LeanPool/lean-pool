/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Splice
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Planar

/-! Discharge the uncolored hypotheses of the marked-diagram product. -/
@[expose] public section

namespace IdentitySystem.Diagrams
open OAI.KervaireRibbon

variable {G : Type*} [Group G] {m : ℕ} {D E V W : Type} {rows : Fin m → Row G m}

theorem MarkedDiagram.spliceData_nonempty [Finite D] [Finite E]
    (M : MarkedDiagram rows D V) (N : MarkedDiagram rows E W) :
    Nonempty (M.SpliceData N) := by
  let := Fintype.ofFinite D
  let := Fintype.ofFinite E
  classical
  refine ⟨{
    σ := OAI.KervaireRibbon.splice M.ribbon.σ N.ribbon.σ M.marker N.marker
    left := ?_
    right := ?_
    deleted := splice_marker _ _ _ _
    circle := circle_splice M.ribbon.σ N.ribbon.σ M.marker N.marker M.outer N.outer
      M.circle N.circle (List.nodup_cons.mp M.nodup).1 (List.nodup_cons.mp N.nodup).1
    planar := ?_ }⟩
  · intro d hd
    rw [splice_inl, ite_eq_right hd]
  · intro d hd hn
    rw [splice_inr _ _ _ _ d hd, ite_eq_right hn]
  · apply (Ribbon.planar_iff _).mpr
    exact planar_splice M.ribbon.σ M.ribbon.θ N.ribbon.σ N.ribbon.θ M.marker N.marker
      (M.ribbon.planar_iff.mp M.planar) (N.ribbon.planar_iff.mp N.planar)

theorem Realized.mul {x y : Word G m} (hx : Realized rows x) (hy : Realized rows y) :
    Realized rows (x * y) := by
  refine Realized.mul_of_splice ?_ hx hy
  intro D E V W _ _ M N
  exact M.spliceData_nonempty N

end IdentitySystem.Diagrams
