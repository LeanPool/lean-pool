/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.QuotientFold

/-! Basis-free three-step recurrence for an arbitrary orientation-preserving
projective guest transformation, not only one already in dilation coordinates. -/

@[expose] public section

namespace A62U5.Deck
open A62U5.Verify Matrix UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private def q (u v : ℍ) (A : Mat2 ℝ) := topQ (A 0 0) (A 0 1) (A 1 0) (A 1 1) u.re u.im v.re v.im

private theorem square_identity (u v : ℍ) (A B : Mat2 ℝ) (t : ℝ) :
    q u v ((t^2-1) • A-t • B)-q u v B =
      (t^2-1)*(q u v (t • A-B)-q u v A) := by
  simp only [q,topQ,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem cayley_two (g : RGL) (hg : g.det.val = 1) :
    (g^2).val=g.val.trace • g.val-1 := by
  have h : g 0 0*g 1 1-g 0 1*g 1 0=1 := by simpa [GeneralLinearGroup.val_det_apply,det_fin_two]
    using hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two]
    <;> linarith

private theorem cayley_three (g : RGL) (hg : g.det.val = 1) :
    (g^3).val=(g.val.trace^2-1) • g.val-g.val.trace • (1:Mat2 ℝ) := by
  rw [show 3=2+1 by decide,pow_succ,Units.val_mul,cayley_two g hg,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.one_mul,←Units.val_mul,←pow_two,cayley_two g hg,smul_sub,smul_smul]
  rw [sub_smul,one_smul,pow_two]
  abel

/-- The trace coefficient is tr(g)^2-1. No eigenbasis, axis, or distinctness
premise enters this recurrence, which even holds for parabolic or elliptic g. -/
theorem powers_fourpoint (g : RGL) (hg : g.det.val = 1) (u v : ℍ) (k : ℕ) :
    Real.cosh (dist u (g^(k+3) • v))-Real.cosh (dist u (g^k • v)) =
    (g.val.trace^2-1)*(Real.cosh (dist u (g^(k+2) • v))-Real.cosh (dist u (g^(k+1) • v))) := by
  let w : ℍ := g^k • v
  have ep (i : ℕ) : g^(k+i) • v=g^i • w := by rw [Nat.add_comm,pow_add,mul_smul]
  have valAt (i : ℕ) : Real.cosh (dist u (g^i • w))=q u w (g^i).val/(2*u.im*w.im) :=
    actual_port_ratio _ (by simp only [map_pow,Units.val_pow_eq_pow_val,hg,one_pow,abs_one]) _ _
  rw [ep 3,ep 2,ep 1]
  change _- Real.cosh (dist u w)=_
  have at0 : Real.cosh (dist u w)=q u w (1:Mat2 ℝ)/(2*u.im*w.im) := by simpa using valAt 0
  rw [valAt,valAt,valAt,at0,pow_one,cayley_two g hg,cayley_three g hg]
  linear_combination (1/(2*u.im*w.im)) * square_identity u w g.val 1 g.val.trace

local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

/-- An arbitrary positive PGL guest, not assumed normalized and not necessarily
fixed before the host ports. -/
theorem guest_trace (g : PGL(2,ℝ)) (hg : ProjGenLinGroup.signDet g=1) :
    ∃ τ : ℝ, ∀ u v : ℍ, ∀ k : ℕ,
    Real.cosh (dist u (g^(k+3) • v))-Real.cosh (dist u (g^k • v)) =
      τ*(Real.cosh (dist u (g^(k+2) • v))-Real.cosh (dist u (g^(k+1) • v))) := by
  obtain ⟨G,hn,hG⟩ := exists_normalized g
  have hs := congrArg Units.val hg
  rw [←hG,ProjGenLinGroup.val_signDet_mk] at hs
  have hd : G.det.val=1 := by
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hn with h|h
    · exact h
    · rw [h] at hs; norm_num at hs
  refine ⟨G.val.trace^2-1,?_⟩
  intro u v k
  simp only [←hG,←map_pow,pglMk_smul]
  exact powers_fourpoint G hd u v k

theorem no_guest_powers (Γ : Subgroup PGL(2,ℝ)) {u v : ℍ} (hf : FoldFree Γ u v)
    (g : PGL(2,ℝ)) (hg : ProjGenLinGroup.signDet g=1) (a b : ℍ)
    (labels : ℕ → Γ) (j L : ℕ) (hj : 2≤j) (mode : L=4 ∨ (L=2 ∧ PositiveHost Γ))
    (hd : Function.Injective (fun i : Fin (L+3) => dist a (g^i.val • b))) :
    ¬ ∀ i, i<L+3 → dist a (g^i • b) = (j:ℝ)*dist u (labels i • v) := by
  obtain ⟨τ,hτ⟩ := guest_trace g hg
  exact hf labels j L _ τ hj mode hd (fun i => hτ a b i.val)

end
end A62U5.Deck
