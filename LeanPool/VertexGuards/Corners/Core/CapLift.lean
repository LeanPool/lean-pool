/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.CapOk

/-! # Flips of the new complex are flips of `S`

This is the text after Lemma 10.1. The triangle `E = (x, o, y)` is loaded, so no allowed flip
changes it. Every other link of the new complex lies in the rest, with both its triangles. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S T T₀ : Reg D V} {d x y o s z : D} {k : ℕ}
  {X : Finset D} {κ : Gate D} {c₁ c₂ v : V} {α β γ : ℝ}

namespace CapG
variable (P : S.CapG X x o y)
include P

/-- a triangle of the rest is loaded in the new complex if and only if it is loaded in `S` -/
theorem front_R (hz : z ∈ S.A \ X) : (S.capReg X x o y α β γ).Front z ↔ S.Front z := by
  unfold Front
  rw [P.tri_R hz]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  rw [P.same.dm w (P.tR.tri_sub hz hw)]

theorem front_E (hz : z = x ∨ z = o ∨ z = y) : (S.capReg X x o y α β γ).Front z := by
  refine ⟨o, ?_, ?_⟩
  · rw [P.tri_E hz]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · rw [dm_o]
    exact Nat.one_pos

/-- if a link of the new complex may be flipped, both its triangles lie in the rest -/
theorem free_R (hs : (S.capReg X x o y α β γ).Flp s) (hf : (S.capReg X x o y α β γ).Free d s) :
    s ∈ S.A \ X ∧ S.lk s ∈ S.A \ X := by
  have hl := hs.1
  constructor
  · rcases mem_A.1 hl.1 with h1 | h1
    · exact h1
    · exact absurd (P.front_E h1) (hf s (Or.inl rfl)).2.1
  · rcases mem_A.1 hl.2.1 with h1 | h1
    · exact h1
    · exact absurd (P.front_E h1) (hf _ (Or.inr rfl)).2.1

theorem flp_R (hs : (S.capReg X x o y α β γ).Flp s) (h1 : s ∈ S.A \ X) (h2 : S.lk s ∈ S.A \ X) :
    S.Flp s := by
  have h3 : ((S.capReg X x o y α β γ).res (S.A \ X)).Flp s := Flp.res R_sub h1 h2 hs
  exact Flp.lift P.h P.tR.1 (P.twin_R.symm.flp_imp h3)

/-- it does not matter whether a link in the rest is flipped before or after `X` is replaced by
`E` -/
theorem flip_cap (hs : (S.capReg X x o y α β γ).Flp s) (h1 : s ∈ S.A \ X)
    (h2 : S.lk s ∈ S.A \ X) :
    (S.capReg X x o y α β γ).flip r s = (S.flip r s).capReg X x o y α β γ := by
  have hl : (S.res (S.A \ X)).Link s :=
    (link_res P.tR.1).2 ⟨h1, (P.flp_R hs h1 h2).1, h2⟩
  have ht := (P.twin_R (α := α) (β := β) (γ := γ)).flip (r := r) hl
  have out : ∀ z, z ∉ S.A \ X → z ∉ S.tri s ∧ z ∉ S.tri (S.lk s) := fun z hz =>
    ⟨fun h3 => hz (P.tR.tri_sub h1 h3), fun h3 => hz (P.tR.tri_sub h2 h3)⟩
  have out' : ∀ z, z ∉ S.A \ X → z ∉ (S.capReg X x o y α β γ).tri s ∧
      z ∉ (S.capReg X x o y α β γ).tri ((S.capReg X x o y α β γ).lk s) := by
    intro z hz
    rw [P.tri_R h1, show (S.capReg X x o y α β γ).lk s = S.lk s from rfl, P.tri_R h2]
    exact out z hz
  have hE : ∀ z, (z = x ∨ z = o ∨ z = y) → z ∉ S.A \ X := fun z hz h3 => by
    obtain ⟨n1, n2, n3⟩ := P.ne_R (Finset.mem_sdiff.1 h3).2
    tauto
  have hd : (S.flip r s).dst x = S.dst x := by
    have hx := P.x_mem.1
    have a1 := (flip_out (r := r) (out x (hE x (Or.inl rfl))).1 (out x (hE x (Or.inl rfl))).2).1
    have a2 : S.nx x ∉ S.A \ X := fun h3 => (Finset.mem_sdiff.1 h3).2 (P.ts.2 x hx)
    change (S.flip r s).org ((S.flip r s).nx x) = _
    rw [a1]
    exact (flip_out (r := r) (out _ a2).1 (out _ a2).2).2.1
  have hsame : ∀ z ∈ S.A \ X,
      ((S.capReg X x o y α β γ).flip r s).nx z = (S.flip r s).nx z ∧
      ((S.capReg X x o y α β γ).flip r s).org z = (S.flip r s).org z ∧
      ((S.capReg X x o y α β γ).flip r s).ang z = (S.flip r s).ang z := fun z hz =>
    ⟨ht.same.nx z hz, ht.same.org z hz, ht.same.ang z hz⟩
  refine Reg.ext rfl ?_ rfl ?_ ?_ rfl rfl
  · funext z
    change _ = (if z = x then o else if z = o then y else if z = y then x else (S.flip r s).nx z)
    by_cases hz : z ∈ S.A \ X
    · obtain ⟨n1, n2, n3⟩ := P.ne_R (Finset.mem_sdiff.1 hz).2
      rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3]
      exact (hsame z hz).1
    · rw [(flip_out (r := r) (out z hz).1 (out z hz).2).1]
      exact (flip_out (r := r) (out' z hz).1 (out' z hz).2).1
  · funext z
    change _ = (if z = o then (S.flip r s).dst x else (S.flip r s).org z)
    by_cases hz : z ∈ S.A \ X
    · obtain ⟨n1, n2, n3⟩ := P.ne_R (Finset.mem_sdiff.1 hz).2
      rw [ite_eq_right n2]
      exact (hsame z hz).2.1
    · rw [(flip_out (r := r) (out z hz).1 (out z hz).2).2.1, hd]
      exact (flip_out (r := r) (out' z hz).1 (out' z hz).2).2.1
  · funext z
    change _ = (if z = x then α else if z = o then β else if z = y then γ else (S.flip r s).ang z)
    by_cases hz : z ∈ S.A \ X
    · obtain ⟨n1, n2, n3⟩ := P.ne_R (Finset.mem_sdiff.1 hz).2
      rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3]
      exact (hsame z hz).2.2
    · rw [(flip_out (r := r) (out z hz).1 (out z hz).2).2.2]
      exact (flip_out (r := r) (out' z hz).1 (out' z hz).2).2.2

end CapG

/-- **Every complex `T₀` that is reached from the new complex** by allowed flips comes from a
complex `T` that
is reached from `S` by the same flips. They leave `X` unchanged, and `T₀` is `T` with `E` in the
place of
`X` -/
theorem CapOf.lift (Q : CapOf r S d k X x y κ c₁ c₂ o α β γ)
    (hT : Reach r d (S.capReg X x o y α β γ) T₀) :
    ∃ T, Reach r d S T ∧ Same X S T ∧ T.TSet X ∧ T₀ = T.capReg X x o y α β γ := by
  induction hT with
  | refl => exact ⟨S, .refl, Same.refl _ _, Q.H.ts, rfl⟩
  | @step T₁ s h1 hs hf ih =>
    obtain ⟨T, hT, hsX, hTX, rfl⟩ := ih
    have P := Q.capG' hT hsX
    obtain ⟨m1, m2⟩ := P.free_R hs hf
    have hs' := P.flp_R hs m1 m2
    have hfree : T.Free d s := by
      intro w hw
      have hwR : w ∈ T.A \ X := by
        rcases hw with rfl | rfl
        · exact m1
        · exact m2
      obtain ⟨k1, k2, -⟩ := hf w hw
      exact ⟨by rwa [P.tri_R hwR] at k1, fun h3 => k2 ((P.front_R hwR).2 h3),
        (Q.M.reach hT).no_leaf w⟩
    have hsX' : Same X S (T.flip r s) := by
      refine hsX.flip fun z hz => ⟨fun h3 => ?_, fun h3 => ?_⟩
      · exact (Finset.mem_sdiff.1 (P.tR.tri_sub m1 h3)).2 hz
      · exact (Finset.mem_sdiff.1 (P.tR.tri_sub m2 h3)).2 hz
    exact ⟨T.flip r s, hT.step hs' hfree, hsX',
      hsX'.tset Q.H.ts hT.A, P.flip_cap hs m1 m2⟩

end Reg
end VertexGuards
