/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Theorem
public import LeanPool.LiYau.Form.TheoremCD

/-! # All the uniform conditions of C and D on the three-page book -/

@[expose] public section

open Set LiYau LiYau.FormData.IsDirichlet
namespace LiYau.Book

theorem threePageTest :
    let h := dirichlet 3 1
    let d := dominant 3 1
    (h.HasLY d heat 10 0 4) ∧ h.UniformElliptic d univ ∧
    UniformGradient (μ 3 1) univ (h.HasWBE d heat) ∧
    UniformGradient (μ 3 1) univ (h.HasGGB d heat) ∧
    UniformGradient (μ 3 1) univ (h.HasQBE d heat) ∧
    UniformGradient (μ 3 1) univ (h.HasQBE2 d heat) ∧
    h.UniformHub d univ ∧ h.UniformHG d univ ∧ h.UniformLocalLY d univ := by
  let h := dirichlet 3 1
  let d := dominant 3 1
  let m := intrinsic 3 1
  have K := isKernel 1 (by decide : 2 ≤ 3)
  have L := (sharp 1 (by decide : 2 ≤ 3) (by norm_num [threshold] : threshold 3 ≤ 4)).1
  rw [show cost 1 3 4 = 10 by norm_num [cost, dim]] at L
  have U : h.UniformLY d heat univ :=
    (K.LY_infinite_iff h d m).mpr ⟨10,4,by norm_num,by norm_num,L⟩
  obtain ⟨e,w,g,q,j⟩ := K.theoremC h d m univ
  obtain ⟨a,b,c⟩ := K.theoremD h d m univ
  exact ⟨L,e.mp U,w.mp U,g.mp U,q.mp U,j.mp U,a.mp U,b.mp U,c.mp U⟩

end LiYau.Book
