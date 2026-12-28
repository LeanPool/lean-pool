/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZH
public import LeanPool.MandelbrotLocalConnectivity.SdH
public import LeanPool.MandelbrotLocalConnectivity.FlK

/-! # The half collars of two bushes of one level are disjoint

Package B9 of `notes-review/PartB-blueprint.md`, for the field `sib` of `Re.Side` (MLC/ReB.lean).
The proof is that of `Bd.closed_embed`: a path from one half collar to the other would lift to
the covers of both rings, `CanonProof.Sys.triv`. -/

public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.CanonProof
open MLC.Delay (Om)
open MLC.Rg (Bsh)
open MLC.PBw (Lit)

noncomputable section
namespace MLC.Pt

namespace Fam
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (F : Fam K b c n t t' ρ y)
include F

/-- the bushes of one level, as holes in `Om c 0` -/
lemma holes {N : ℕ} [NeZero (n N)] (h2 : 2 ≤ n N) :
    Holes (Om c 0) (fun i : ZMod (n N) => Bs c n N i.val) :=
  by
  have C := F.chain (N + 1) (by omega)
  obtain ⟨H, -, -⟩ := Wd.level_cyc C (Nat.lt_succ_self N)
  rw [← om_vg] at H
  refine
    ⟨h2, Tw.om_unif ?_ 0, fun i => (H.cont i).cpt, fun i => (H.cont i).conn, fun i =>
      (H.cont i).ntr, fun i => (H.cont i).full, H.sub, H.disj⟩
  exact zero_gr C

/-- **the half collars of two bushes of one level are disjoint** -/
theorem sib {N i i' : ℕ} (hi : i % n N ≠ i' % n N) {PX PX' : ℂ → ℂ} (A : IsRing c n N i PX)
    (A' : IsRing c n N i' PX') {s : ℝ} (hs : s ≤ 1 / (2 * K)) :
    Disjoint (D (Bs c n N i) PX s) (D (Bs c n N i') PX' s) :=
  by
  have K0 := F.Kpos
  have : NeZero (n N) := ⟨(F.pos N).ne'⟩
  have h2 : 2 ≤ n N := by
    by_contra h
    have h1 : n N = 1 := by have := F.pos N; omega
    rw [h1, Nat.mod_one, Nat.mod_one] at hi; exact hi rfl
  have C := F.chain (N + 1) (by omega)
  obtain ⟨H, e1, -⟩ := Wd.level_cyc C (Nat.lt_succ_self N)
  have HH := F.holes h2
  have e1 : Lit c (n (N + 1)) = ⋃ j : ZMod (n N), Bs c n N j.val := e1
  rw [← om_vg] at H
  choose h P hA using H.covers
  have AA := Sd.ac_of HH hA
  obtain ⟨h₀, P₀, Sy⟩ := Fl.exists_sys HH hA
  have ev : ∀ j : ℕ, Bs c n N ((j : ZMod (n N))).val = Bs c n N j := fun j =>
    congr (by rw [ZMod.val_natCast, Nat.mod_mod])
  have hK : ∀ j, s ≤ h j / 2 := fun j =>
    by
    have := F.ring_h (N := N) (i := j.val) (e1 ▸ AA j)
    have h3 : 1 / (2 * K) = 1 / K / 2 := by field_simp
    rw [h3] at hs;
    linarith
      -- the collars of the system
  have sub :
    ∀ (j : ℕ) (Q : ℂ → ℂ),
      IsRing c n N j Q →
        D (Bs c n N j) Q s ⊆ D (Bs c n N j) (P (j : ZMod (n N))) (h (j : ZMod (n N)) / 2) :=
    fun j Q ⟨hQ, B⟩ => by
    have h4 := F.ring_h B
    have h5 : 1 / (2 * K) = 1 / K / 2 := by field_simp
    have h6 : 0 < 1 / K := by positivity
    have B' :
      AC (Bs c n N j) (Om c 0 \ Lit c (n (N + 1))) (P (j : ZMod (n N)))
        (h (j : ZMod (n N))) :=
      by have := AA (j : ZMod (n N)); rwa [ev, ← e1] at this
    exact
      (F.ring_eq B B' (by rw [h5] at hs; linarith)).trans
        (union_subset_union_right _ (image_mono (S_mono (hK _))))
  have off : ∀ (j : ZMod (n N)), ∀ z ∈ S (h j / 2), ∀ l, P j z ∉ Bs c n N l :=
    fun j z hz l hl =>
    ((AA j).maps (S_mono (by linarith [(AA j).h_pos]) hz)).2 (e1 ▸ F.lit N l hl)
  have ne : (i : ZMod (n N)) ≠ (i' : ZMod (n N)) := fun e =>
    hi ((ZMod.natCast_eq_natCast_iff' _ _ _).1 e)
  refine Disjoint.mono (sub i PX A) (sub i' PX' A') (disjoint_left.2 ?_)
  rintro x (hx | ⟨z, hz, rfl⟩) (hx' | ⟨w, hw, e⟩)
  · exact hi ((F.mem hx).1 hx')
  · exact off _ w hw i (e ▸ hx)
  · exact off _ z hz i' hx'
  · exact
      ne
        (Option.some.inj
          (CoreA.embed Sy (e := some (i : ZMod (n N))) (f := some (i' : ZMod (n N))) hz hw
              e.symm).1)

end Fam
end MLC.Pt
