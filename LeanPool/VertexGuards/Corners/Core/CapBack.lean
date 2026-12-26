/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.CapLift

/-! # Going back: the links between `X` and the rest

Lemma 10.3(a). Flips in the rest lead from `S` to `T`. Then flips in `X` that do not change `E_x`
and `E_y` lead to `W`, which is the complex `S''` of the paper. `CapOf.gate_mark` says: where a
link between
the rest and `E` is not reflex, the link between the rest and `X` is not reflex in `W`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S T U W T₀ : Reg D V} {d x y o z : D} {k : ℕ}
  {X : Finset D} {κ : Gate D} {c₁ c₂ v : V} {α β γ : ℝ} {G G₀ G₁ : Finset V}

/-- a single angle at `v` is at most the sum of all angles at `v` -/
theorem Piece.ang_le {ln : V → ℕ} {i₀ : ℕ} (hP : S.Piece ln i₀) {B : Finset D} (hB : B ⊆ S.A)
    (hz : z ∈ B) (e : S.org z = v) : S.ang z ≤ (S.res B).tot v := by
  rw [tot_outs]
  exact Finset.single_le_sum (f := S.ang) (fun w hw => (hP.pos w (hB (mem_outs.1 hw).1)).le)
    (mem_outs.2 ⟨hz, e⟩)

section Back
variable (Q : CapOf r S d k X x y κ c₁ c₂ o α β γ) (hT : Reach r d S T) (hTs : Same X S T)
include Q hT hTs

/-- after flips outside `X`, an angle of the rest at `v` is at most the angle of the rest at `v`
in `S`; see
equation (10.3) -/
theorem CapOf.rest_tot (hz : z ∈ S.A \ X) (e : T.org z = v) :
    T.ang z ≤ (S.res (S.A \ X)).tot v := by
  classical
  obtain ⟨ln, i₀, hP⟩ := hT.ok Q.M.ok
  have hsub : S.A \ X ⊆ T.A := by
    rw [hT.A]
    exact Finset.sdiff_subset
  refine (hP.ang_le hsub hz e).trans (le_of_eq ?_)
  have h1 := hT.tot Q.M.ok v
  rw [tot_eq, tot_eq, Finset.sum_filter, Finset.sum_filter, hT.A, ← Finset.sum_sdiff Q.H.ts.1,
    ← Finset.sum_sdiff Q.H.ts.1] at h1
  have h2 : ∑ w ∈ X, (if T.org w = v then T.ang w else 0) =
      ∑ w ∈ X, if S.org w = v then S.ang w else 0 :=
    Finset.sum_congr rfl fun w hw => by rw [hTs.org w hw, hTs.ang w hw]
  rw [h2] at h1
  rw [tot_eq, tot_eq, Finset.sum_filter, Finset.sum_filter]
  exact add_right_cancel h1

variable (hW : Reach r d T W) (hWs : Same (S.A \ X) T W) (hWt : Same (S.tri x ∪ S.tri y) S W)
include hW hWs hWt

/-- **Lemma 10.3(a)** for both links and both their ends: if the link is not reflex there in the
complex with `E`, it is not reflex there in `W`. At `p`, the angle of `E` is the whole angle of
`X`; at `x'`
and `y'` this follows from equation (10.1) or from the inequality (9.2) -/
theorem CapOf.gate_mark :
    (¬ (T.capReg X x o y α β γ).Mk x → ¬ W.Mk x) ∧
      (¬ (T.capReg X x o y α β γ).Mk (S.lk x) → ¬ W.Mk (S.lk x)) ∧
      (¬ (T.capReg X x o y α β γ).Mk y → ¬ W.Mk y) ∧
      (¬ (T.capReg X x o y α β γ).Mk (S.lk y) → ¬ W.Mk (S.lk y)) := by
  have M := Q.M
  have H := Q.H
  have h := M.glued
  have P := Q.capG' hT hTs
  have hA := Q.ang
  obtain ⟨ln, i₀, hP⟩ := M.ok
  obtain ⟨n1, n2, n3⟩ := H.three_names M
  have hTA := hT.A
  have eT : T.lk = S.lk := hT.lk
  have eW : W.lk = S.lk := hW.lk.trans hT.lk
  have xX := H.x_mem.1
  have yX := H.y_mem.1
  have lx : S.lk x ∈ S.A \ X := Q.capG.x_mem.2.2
  have ly : S.lk y ∈ S.A \ X := Q.capG.y_mem.2.2
  have lx' : S.lk x ∈ T.A \ X := by rw [hTA]; exact lx
  have ly' : S.lk y ∈ T.A \ X := by rw [hTA]; exact ly
  have nxR : T.nx (S.lk x) ∈ S.A \ X := by rw [← hTA]; exact P.tR.2 _ lx'
  have nyR : T.nx (S.lk y) ∈ S.A \ X := by rw [← hTA]; exact P.tR.2 _ ly'
  have cs := P.same (α := α) (β := β) (γ := γ)
  have cR : ∀ w ∈ S.A \ X, (T.capReg X x o y α β γ).ang w = T.ang w := fun w hw =>
    cs.ang w (by rw [hTA]; exact hw)
  have cN : ∀ w ∈ S.A \ X, (T.capReg X x o y α β γ).nx w = T.nx w := fun w hw =>
    cs.nx w (by rw [hTA]; exact hw)
  have cl : ∀ w, (T.capReg X x o y α β γ).lk w = S.lk w := fun w => by rw [← eT]; rfl
  have llx := h.lk2 _ (H.ts.1 xX)
  have lly := h.lk2 _ (H.ts.1 yX)
  have tx : x ∈ S.tri x ∪ S.tri y := Finset.mem_union_left _ Reg.mem_tri_self
  have tx' : S.nx x ∈ S.tri x ∪ S.tri y := Finset.mem_union_left _ Reg.nx_mem_tri
  have ty : y ∈ S.tri x ∪ S.tri y := Finset.mem_union_right _ Reg.mem_tri_self
  have ty' : S.nx y ∈ S.tri x ∪ S.tri y := Finset.mem_union_right _ Reg.nx_mem_tri
  -- the links of the complex with `E`
  have Lx : (T.capReg X x o y α β γ).Link x := P.link_x
  have Ly : (T.capReg X x o y α β γ).Link y := P.link_y
  have Lx' : (T.capReg X x o y α β γ).Link (S.lk x) := by
    have := Lx.symm P.glued
    rwa [cl] at this
  have Ly' : (T.capReg X x o y α β γ).Link (S.lk y) := by
    have := Ly.symm P.glued
    rwa [cl] at this
  -- the ends `x'` and `y'`
  have gate : ∀ u ∈ X, (u ∈ S.exits X ∨ S.pv u ∈ S.exits X) → S.org u ≠ S.org x → ∀ ε : ℝ,
      (S.org u = c₁ ∨ S.org u = c₂ → (S.res X).tot (S.org u) ≤ ε) →
      ∀ w ∈ S.A \ X, T.org w = S.org u → 1 ≤ S.ang u + T.ang w → 1 ≤ ε + T.ang w := by
    intro u hu h1 h2 ε h3 w hw e h4
    rcases or_assoc.2 (Q.rig.gate u ⟨hu, h1, h2⟩) with h5 | h5
    · have h6 := h3 h5
      have h7 := hP.ang_le H.ts.1 hu rfl
      linarith
    · have h6 := Q.rest_tot hT hTs hw e
      have h7 : (S.res (S.A \ X)).tot (S.org u) + S.ang u < 1 := h5
      linarith
  have ex : x ∈ S.exits X := by rw [H.ex]; exact Finset.mem_insert_self _ _
  have ey : y ∈ S.exits X := by
    rw [H.ex]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have px : S.pv (S.nx x) = x := h.pv_nx (H.ts.1 xX)
  have hTg := P.h
  have Tx : T.Link x := P.x_mem.2.1
  have Ty : T.Link y := P.y_mem.2.1
  refine ⟨fun h1 h2 => h1 ⟨Lx, ?_⟩, fun h1 h2 => h1 ⟨Lx', ?_⟩, fun h1 h2 => h1 ⟨Ly, ?_⟩,
    fun h1 h2 => h1 ⟨Ly', ?_⟩⟩
  · have h3 := h2.2
    rw [eW, hWs.nx _ lx, hWs.ang _ nxR, hWt.ang _ tx] at h3
    rw [cl, cN _ lx, cR _ nxR, CapG.ang_x, hA.a0]
    have := hP.ang_le H.ts.1 xX rfl
    linarith
  · have h3 := h2.2
    rw [eW, llx, hWs.ang _ lx, hWt.nx _ tx, hWt.ang _ tx'] at h3
    rw [cl, llx, cR _ lx, CapG.nx_x, P.ang_o]
    have e : T.org (S.lk x) = S.org (S.nx x) := by
      rw [← eT, hTg.org_lk Tx, hTs.dst H.ts.2 xX]
      rfl
    have := gate (S.nx x) (H.ts.2 _ xX) (Or.inr (by rw [px]; exact ex)) n1.symm β hA.bx _ lx e
      (by linarith)
    linarith
  · have h3 := h2.2
    rw [eW, hWs.nx _ ly, hWs.ang _ nyR, hWt.ang _ ty] at h3
    rw [cl, cN _ ly, cR _ nyR, P.ang_y]
    have e : T.org (T.nx (S.lk y)) = S.org y := by
      have := hTg.dst_lk Ty
      rw [eT, hTs.org _ yX] at this
      exact this
    exact gate y yX (Or.inl ey) n2.symm γ hA.gy _ nyR e h3
  · have h3 := h2.2
    rw [eW, lly, hWs.ang _ ly, hWt.nx _ ty, hWt.ang _ ty'] at h3
    rw [cl, lly, cR _ ly, P.nx_y, CapG.ang_x, hA.a0]
    have := hP.ang_le H.ts.1 (H.ts.2 _ yX) (show S.org (S.nx y) = S.org x from H.at_p)
    linarith

end Back

end Reg
end VertexGuards
