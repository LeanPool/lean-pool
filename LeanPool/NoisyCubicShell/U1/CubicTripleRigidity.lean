/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeParity
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Cubic Triple Rigidity -/

@[expose] public section

namespace U1.Chi.Descent
open Module
noncomputable section

/-- Product equality remembers the full signed displacement, including boundary coordinates.
-/
theorem product_displacement {p r p' r' : Site}
    (e : siteM p * siteM r' = siteM p' * siteM r) : p - r = p' - r' :=
  by
  have h a := congrArg (valLog (shellValuation a)) e
  have hx := h .x
  have hy := h .y
  have hz := h .z
  change valLog _ (_ * _) = valLog _ (_ * _) at hx hy hz
  simp only [valLog_mul _ (siteM_nonzero _) (siteM_nonzero _),
    shell_label_log_valuation] at hx hy hz
  apply Prod.ext <;> dsimp
  · omega
  · apply Prod.ext <;> dsimp <;> omega

/-- A primitive ordered triple admits at most one pair of relative displacements
per ordered parity pattern. Neither the ambient shell nor its radius enters. -/
theorem primitive_triple_rigid {p q r p' q' r' : Site} (hm : siteM p + siteM q + siteM r = 0)
    (hm' : siteM p' + siteM q' + siteM r' = 0) (mix : siteResidue 1 p ≠ siteResidue 1 q)
    (hp : siteResidue 1 p' = siteResidue 1 p) (hq : siteResidue 1 q' = siteResidue 1 q)
    (hr : siteResidue 1 r' = siteResidue 1 r) : p - r = p' - r' ∧ q - r = q' - r' :=
  by
  let H := fun x : Site => squareIso (hi x)
  have hp' : lo p' = lo p := congrArg siteM hp
  have hq' : lo q' = lo q := congrArg siteM hq
  have hr' : lo r' = lo r := congrArg siteM hr
  have hA : H p • lo p + H q • lo q + H r • lo r = 0 := by
    simpa only [H, squareFactor] using hm
  have hB : H p' • lo p + H q' • lo q + H r' • lo r = 0 :=
    by
    rw [← hp', ← hq', ← hr']
    simpa only [H, squareFactor] using hm'
  have res : (H r' * H p - H r * H p') • lo p + (H r' * H q - H r * H q') • lo q = 0 :=
    by
    have hA' := congrArg (fun z : RF => H r' • z) hA
    have hB' := congrArg (fun z : RF => H r • z) hB
    simp only [smul_add, smul_zero, smul_smul] at hA' hB'
    rw [mul_comm (H r') (H r)] at hA'
    simp only [sub_smul]
    linear_combination hA' - hB'
  have hne : lo p ≠ lo q := fun e => mix (siteM_injective e)
  obtain ⟨A, B⟩ := (LinearIndepOn.pair_iff id hne).mp (parity_pair_independent mix) _ _ res
  have toSite (x y : Site) (eL : lo y = lo x) (he : H r' * H x = H r * H y) :
    x - r = y - r' := by
    apply product_displacement
    have he' := congrArg (fun z : Sq => (z : RF)) he
    simp only [Subfield.coe_mul] at he'
    rw [← squareFactor x, ← squareFactor y, ← squareFactor r, ← squareFactor r']
    change (↑(H x) * lo x) * (↑(H r') * lo r') = (↑(H y) * lo y) * (↑(H r) * lo r)
    rw [hr', eL]
    calc
      _ = ((H r' : RF) * (H x : RF)) * (lo x * lo r) := by ring
      _ = _ := by rw [he']; ring
  exact ⟨toSite p p' hp' (sub_eq_zero.mp A), toSite q q' hq' (sub_eq_zero.mp B)⟩

end
end U1.Chi.Descent
