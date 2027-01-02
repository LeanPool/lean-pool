/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Moment.GroupCols
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.ColumnMaps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.Bundle
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.Amp
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkCols
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.ColHom
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.BundleAPI
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.BundleMk
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Compatibility of grouped columns

Chart, grading, limit, endomorphisms.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

namespace Chart.Columns

variable {C : Sheet} {W : C.Ob} {c : Chart W.columnShell ℝ}
variable {ι : Type} [Finite ι]

theorem stable_groupCols (h : c.Columns) (hc : c.Law) (J : ι → Type) [∀ i, Finite (J i)] :
    c.Stable (W.groupCols J) (fun i => W.colsCol (J i)) (W.colsCol (Sigma J)) where
  ok := (h.stable _).ok
  total := rfl
  inc i := by
    rw [Ob.groupCols_inc]
    exact (h.stable (W.colsCol (J i))).integral_desc hc (h.stable _).ok
      (fun j => (h.stable (W.colsCol (Sigma J))).inc ⟨i,j⟩)
  pr i := by
    rw [Ob.groupCols_pr]
    exact (h.stable (W.colsCol (J i))).integral_lift hc (h.stable _).ok
      (fun j => (h.stable (W.colsCol (Sigma J))).pr ⟨i,j⟩)

end Chart.Columns

namespace Sheet

variable {ι : Type*} [Finite ι]
variable (J : ι → Type*) [∀ i, Finite (J i)]

theorem Fil.Valid.bundle_groupCols {C : Sheet} {γ : Type} [Finite γ]
    {f : C.Fil γ} (h : f.Valid) :
    Bundle (fun i => f.cols (J i)) (f.cols (Sigma J))
      (f.base.groupCols J) (f.gr.groupCols J) where
  valid _ := (h.cols_spec _).total
  total := (h.cols_spec _).total
  base := rfl
  gr := rfl
  base_part _ := rfl
  gr_part _ := rfl
  inc i := by
    rw [Ob.groupCols_inc, Ob.groupCols_inc]
    exact (h.cols_spec (J i)).over_desc (h.cols_spec _).total
      (fun j => (h.cols_spec (Sigma J)).inc ⟨i,j⟩)
  pr i := by
    rw [Ob.groupCols_pr, Ob.groupCols_pr]
    exact (h.cols_spec (J i)).over_lift (h.cols_spec _).total
      (fun j => (h.cols_spec (Sigma J)).pr ⟨i,j⟩)

namespace Map.UPLink

open Filter

variable {Ω : Type*} {U : Ultrafilter Ω} [Small.{1} Ω]
variable {C : Ω → Sheet} [∀ n, (C n).Length] {D : Sheet} {F : (UP U C).Map D}

theorem stacked_groupCols (l : F.UPLink) :
    Stacked (fun i => l.cols (J i)) (fun n => (l.src n).groupCols J)
      (l.tgt.groupCols J) (l.cols (Sigma J)) where
  part_src _ := Eventually.of_forall (fun _ => rfl)
  src := Eventually.of_forall (fun _ => rfl)
  part_tgt _ := rfl
  tgt := rfl
  inc i := by
    simp only [Ob.groupCols_inc]
    exact (l.stacked_cols (J i)).desc (fun j => (l.stacked_cols (Sigma J)).inc ⟨i,j⟩)

end Map.UPLink

namespace Ob.Hom

variable {C : Sheet} {V W : C.Ob}

theorem cols_sigma (f : V.Hom W) :
    (f.cols (Sigma J)).arr =
      (V.groupCols J).diag (W.groupCols J) (fun i => (f.cols (J i)).arr) := by
  rw [arr_cols, colsMap, ← V.sigma_groupCols, ← W.sigma_groupCols]
  exact Stack.sigma_diag ..

theorem map_cols_sigma (f : V.Hom W) (U : ι → C.Cut) :
    (f.cols (Sigma J)).arr.map ((V.groupCols J).box U) =
      (W.groupCols J).box (fun i => (f.cols (J i)).arr.map (U i)) := by
  rw [cols_sigma]
  exact Stack.map_diag_box _ _ (fun _ => on _) _

end Ob.Hom
end Sheet
end OAI.NumberTheory.BSD.RADCOM
