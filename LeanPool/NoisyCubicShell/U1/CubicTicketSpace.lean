/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceTicketNativeHigh
public import LeanPool.NoisyCubicShell.U1.TicketAllPatterns

/-! # Cubic Ticket Space -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The six oriented faces, including separate tickets for their common edges. -/
abbrev CubicFace :=
  Fin 3 × Bool

/-- Uniform tickets are a face and two independent tangent coordinates. -/
abbrev CubicTicket (L : ℕ) :=
  CubicFace × Fin L × Fin L

/-- A face's normal axis, indexed by its position in the three cubic coordinates. -/
def cubicFaceAxis (f : CubicFace) : CubicPrime :=
  ![CubicPrime.x, .y, .z] f.1

/-- The signed normal coordinate of an oriented shell face. -/
def cubicFaceNormal (R : ℕ) (f : CubicFace) : ℤ :=
  if f.2 then R else -(R : ℤ)

/-- Physical site carried by a ticket, independent of the dyadic resolution. -/
def cubicTicketSite (R L : ℕ) (t : CubicTicket L) : Site :=
  faceTicketSite (cubicFaceAxis t.1) (cubicFaceNormal R t.1) R t.2.1 t.2.2

/-- Reveal the entire face and the dyadic residues, but no high coordinate. -/
def cubicTicketProfile (n R L : ℕ) (t : CubicTicket L) : CubicFace × Site :=
  (t.1, siteResidue n (cubicTicketSite R L t))

/-- The Frobenius lift of the original site label's quotient coordinates. -/
def cubicTicketHigh (n R L : ℕ) (t : CubicTicket L) : frobeniusSubfield (K := RF) n :=
  ⟨siteM (siteQuotient n (cubicTicketSite R L t)) ^ (2 ^ n : ℕ), lift_scalar_in_frobenius n _⟩

/-- Per-ticket arithmetic factorization in the original label field. -/
theorem cubicTicket_factor (n R L : ℕ) (t : CubicTicket L) :
    cubicTicketHigh n R L t • siteM (cubicTicketProfile n R L t).2 =
      siteM (cubicTicketSite R L t) :=
  by
  change (cubicTicketHigh n R L t : RF) * siteM (cubicTicketProfile n R L t).2 = _
  rw [mul_comm]
  exact (shell_label_dyadic_factor n _).symm

theorem cubicTicket_card (L : ℕ) : Fintype.card (CubicTicket L) = 6 * L ^ 2 := by
  simp [CubicTicket, CubicFace, Fintype.card_prod, pow_two]

theorem cubicTicket_tangents_inj (R L : ℕ) {t u : CubicTicket L} (hf : t.1 = u.1)
    (hp : cubicTicketSite R L t = cubicTicketSite R L u) : t = u :=
  by
  rcases t with ⟨f, a, b⟩
  rcases u with ⟨g, c, d⟩
  change f = g at hf
  subst g
  have he :=
    faceTicketSite_inj (cubicFaceAxis f) (cubicFaceNormal R f) (R : ℤ) (a₁ := (a.val, b.val))
      (a₂ := (c.val, d.val)) hp
  exact
    Prod.ext rfl (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))

/-- High scalars are injective in every exact revealed profile, even though the
unconditioned tickets may represent a boundary-edge site more than once. -/
theorem cubicTicketHigh_injOn (n R L : ℕ) (q : CubicFace × Site) :
    Set.InjOn (cubicTicketHigh n R L) (↑(profileTicketFiber (cubicTicketProfile n R L) q)) :=
  by
  intro t ht u hu e
  have htu := (mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm
  have hf : t.1 = u.1 := congrArg (fun a : CubicFace × Site => a.1) htu
  exact
    cubicTicket_tangents_inj R L hf
      (lift_scalar_inj_if_residue n (congrArg (fun a : CubicFace × Site => a.2) htu)
        (congrArg Subtype.val e))

/-- A single actual fixed face contributes at most its native two-tangent probability. -/
theorem cubicTicket_low_face_count (n R L : ℕ) (hL : 2 ^ n ≤ L)
    (W : Submodule (frobeniusSubfield (K := RF) n) RF)
    [Module.Finite (frobeniusSubfield (K := RF) n) W] (f : CubicFace) :
    (((univ : Finset (CubicTicket L)).filter
            (fun t => siteM (cubicTicketProfile n R L t).2 ∈ W ∧ t.1 = f)).card :
        ℝ) ≤
      (2 * (Module.finrank (frobeniusSubfield (K := RF) n) W : ℝ) / ((2 : ℕ) ^ n : ℝ)) ^ 2 *
        (L : ℝ) ^ 2 :=
  by
  classical
  let A :=
    (univ : Finset (CubicTicket L)).filter
      (fun t => siteM (cubicTicketProfile n R L t).2 ∈ W ∧ t.1 = f)
  let B := faceLowCandidates (cubicFaceAxis f) (cubicFaceNormal R f) R L n W
  let e : ↥A → ↥B := fun t =>
    ⟨(t.val.2.1.val, t.val.2.2.val),
      by
      obtain ⟨ht, hf⟩ := (mem_filter.mp t.property).2
      refine
        mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr t.val.2.1.isLt, mem_range.mpr t.val.2.2.isLt⟩, ?_⟩
      simpa [cubicTicketProfile, cubicTicketSite, hf] using ht⟩
  have hinj : Function.Injective e := by
    intro t u h
    have hf := ((mem_filter.mp t.property).2.2).trans ((mem_filter.mp u.property).2.2).symm
    apply Subtype.ext
    have he := congrArg Subtype.val h
    exact
      Prod.ext hf (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))
  have hcard : A.card ≤ B.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e hinj
  have hP := faceLowCandidates_probability (cubicFaceAxis f) (cubicFaceNormal R f) R L n hL W
  have hl : 0 < (L : ℝ) ^ 2 :=
    by
    have hn : 0 < 2 ^ n := by positivity
    have hp : 0 < (L : ℝ) := by exact_mod_cast hn.trans_le hL
    positivity
  exact
    (show (A.card : ℝ) ≤ (B.card : ℝ) by exact_mod_cast hcard).trans ((div_le_iff₀ hl).mp hP)

/-- The actual six-face low-ticket bound with no edge or corner independence hypothesis. -/
theorem cubicTicket_low_count (n R L : ℕ) (hL : 2 ^ n ≤ L)
    (W : Submodule (frobeniusSubfield (K := RF) n) RF)
    [Module.Finite (frobeniusSubfield (K := RF) n) W] :
    (((univ : Finset (CubicTicket L)).filter
            (fun t => siteM (cubicTicketProfile n R L t).2 ∈ W)).card :
        ℝ) ≤
      (2 * (Module.finrank (frobeniusSubfield (K := RF) n) W : ℝ) / ((2 : ℕ) ^ n : ℝ)) ^ 2 *
        (Fintype.card (CubicTicket L) : ℝ) :=
  by
  classical
  have he :
    (↑((univ : Finset (CubicTicket L)).filter
              (fun t => siteM (cubicTicketProfile n R L t).2 ∈ W)) :
          Set (CubicTicket L)).MapsTo
      Prod.fst (↑(univ : Finset CubicFace)) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise he, Nat.cast_sum]
  calc
    _ ≤
        ∑ _f : CubicFace,
          (2 * (Module.finrank (frobeniusSubfield (K := RF) n) W : ℝ) / ((2 : ℕ) ^ n : ℝ)) ^
              2 *
            (L : ℝ) ^ 2 :=
      by
      apply sum_le_sum
      intro f _
      rw [filter_filter]
      exact cubicTicket_low_face_count n R L hL W f
    _ = _ := by
      simp [CubicFace, sum_const, nsmul_eq_mul, Nat.cast_mul]
      ring

end
end U1.Chi
