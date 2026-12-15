/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.QuotientChart

/-! # Rational Gate

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open C179 A62U5.Deck A62U5.Verify UpperHalfPlane MeasureTheory MeasureTheory.Measure Set Matrix
open scoped MatrixGroups UpperHalfPlane
noncomputable section
local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩
/-- The window width for the twelve-sample gate, in the oriented and general cases. -/
def width12 (o : Bool) (D : ℝ) := if o then 24*D else 46*D
theorem width12_eq (o : Bool) (D : ℝ) : gateWidth o 9 D=width12 o D := by
  cases o <;> simp [gateWidth,stepCost,width12] <;> ring
/-- No forward Ax premise: an anonymous COMPLETE physical gate rules out every
nonidentity positive rational affine comparison and every nonzero real bias. -/
theorem rational_gate (Γ : Subgroup PGL(2, ℝ)) {u v : ℍ} (G : Qualified Γ u v)
    (Δ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
    [CompactSpace (HostSurface Δ)] {D t : ℝ} (hD : DiamLe Δ D) (h0 : 0 ≤ D) (ht : 0 ≤ t)
    (o : Bool) (orient : o = true → PositiveHost Δ) (a b : ℍ) (m q : ℕ)
    (hm : 0 < m) (hq : 0 < q) (cop : m.Coprime q) (h : ℝ)
    (gate : ∀ w : Δ, dist a (w • b) ∈ Icc t (t+width12 o D) →
      ∃ k : Γ, dist a (w • b)=((m:ℝ)/q)*dist u (k • v)+h) : m=1 ∧ q=1 ∧ h=0 := by
  classical
  obtain ⟨g,w,sg,up,loc⟩ := acquire_gate Δ hD h0 ht o orient a b 9
  simp only [width12_eq] at loc
  let y (n : ℕ) := dist a (g^n • (w • b))
  have fits (i : Cell) : ∃ k : Γ, y i.val=((m:ℝ)/q)*dist u (k • v)+h := by
    obtain ⟨k,hk⟩ := gate (g^i.val*w) (by simpa only [mul_smul] using loc i.val i.isLt)
    exact ⟨k,by simpa only [mul_smul] using hk⟩
  choose k branch using fits
  let x (i : Cell) := dist u (k i • v)
  have hs : 0<(m:ℝ)/q := by positivity
  have mono : StrictMono x := by
    intro i j lt
    have hh : y i.val < y j.val := up lt
    rw [branch i,branch j] at hh
    exact (mul_lt_mul_iff_right₀ hs).mp (lt_of_add_lt_add_right hh)
  obtain ⟨τ,rec⟩ := guest_trace g.val sg
  have hc (n : ℕ) : Real.cosh (y (n+3))-Real.cosh (y n)=τ*(Real.cosh (y (n+2))-Real.cosh (y (n+1)))
    :=
    rec a (w • b) n
  have trace : fourRowTrace (fun i => Real.cosh (((m:ℝ)/q)*x i+h)) τ := by
    have he : (fun i => Real.cosh (((m:ℝ)/q)*x i+h))=(fun i : Cell => Real.cosh (y i.val)) :=
      funext fun i => congrArg Real.cosh (branch i).symm
    rw [he]; exact traces_on_twelve (fun n => Real.cosh (y n)) τ hc
  obtain ⟨sign,root⟩ := G.2 k mono
  have one : q=1 := by
    by_contra e
    exact rootInput_excludes (root q hq) (by omega) hm cop mono h τ trace
  subst q
  simp only [Nat.cast_one,div_one] at trace branch gate
  obtain ⟨ss⟩ := sign
  have zero := signChart_elimination (signChartAtMultiple ss m hm) hm mono (fun _ => dist_nonneg)
    h τ trace
  subst h
  refine ⟨?_,rfl,rfl⟩
  by_contra ne
  apply no_complete_gate_fold Γ G.1 Δ hD h0 ht o orient a b m 4 (by omega) (Or.inl rfl)
  intro j hj
  have width : gateWidth o 4 D ≤ width12 o D := by
    cases o <;> simp [gateWidth,stepCost,width12] <;> linarith
  obtain ⟨k,hk⟩ := gate j ⟨hj.1,hj.2.trans (add_le_add_right width t)⟩
  exact ⟨k,by simpa using hk⟩
end
end C179F
