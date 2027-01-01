/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # What a flip does to the sides, vertices, and angles

For the flip of a link `s`. Here the choice `sw` in the `Rule` is always `false`, so `s` becomes the
side `w → z` and its partner the side `z → w`. The six sides of the two triangles are `s : x → y`,
`nx s : y → z`, `pv s : z → x`, `lk s : y → x`, `nx (lk s) : x → w`, `pv (lk s) : w → y`. The
statements are in the namespace `VertexGuards.Room` and do not use `VertexGuards.Core.Flip`. -/

@[expose] public section

namespace VertexGuards

namespace Room

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {s : D}

/-- the two triangles beside a link `s`, and the table of the flip: the next side, the first vertex,
and the angle for each of the six sides -/
structure Turned (S : Reg D V) (r : Rule V) (s : D) : Prop where
  link : S.Link s
  ms : s ∈ S.A
  ma : S.nx s ∈ S.A
  mb : S.pv s ∈ S.A
  mt : S.lk s ∈ S.A
  mc : S.nx (S.lk s) ∈ S.A
  me : S.pv (S.lk s) ∈ S.A
  nb : S.nx (S.pv s) = s
  ne : S.nx (S.pv (S.lk s)) = S.lk s
  oc : S.org (S.nx (S.lk s)) = S.org s
  ot : S.org (S.lk s) = S.org (S.nx s)
  /-- the other sides form triangles among themselves, and the flip does not change them -/
  other : ∀ x ∈ S.A, x ≠ s → x ≠ S.nx s → x ≠ S.pv s → x ≠ S.lk s → x ≠ S.nx (S.lk s) → x ≠ S.pv
    (S.lk s) →
    (S.nx x ≠ s ∧ S.nx x ≠ S.nx s ∧ S.nx x ≠ S.pv s ∧ S.nx x ≠ S.lk s ∧ S.nx x ≠ S.nx (S.lk s) ∧
      S.nx x ≠ S.pv (S.lk s)) ∧ (S.flip r s).nx x = S.nx x ∧ (S.flip r s).org x = S.org x ∧
      (S.flip r s).ang x = S.ang x
  nsa : s ≠ S.nx s
  nsb : s ≠ S.pv s
  nst : s ≠ S.lk s
  nsc : s ≠ S.nx (S.lk s)
  nse : s ≠ S.pv (S.lk s)
  nab : S.nx s ≠ S.pv s
  nat : S.nx s ≠ S.lk s
  nac : S.nx s ≠ S.nx (S.lk s)
  nae : S.nx s ≠ S.pv (S.lk s)
  nbt : S.pv s ≠ S.lk s
  nbc : S.pv s ≠ S.nx (S.lk s)
  nbe : S.pv s ≠ S.pv (S.lk s)
  ntc : S.lk s ≠ S.nx (S.lk s)
  nte : S.lk s ≠ S.pv (S.lk s)
  nce : S.nx (S.lk s) ≠ S.pv (S.lk s)
  xs : (S.flip r s).nx (s) = S.pv s
  xa : (S.flip r s).nx (S.nx s) = S.lk s
  xb : (S.flip r s).nx (S.pv s) = S.nx (S.lk s)
  xt : (S.flip r s).nx (S.lk s) = S.pv (S.lk s)
  xc : (S.flip r s).nx (S.nx (S.lk s)) = s
  xe : (S.flip r s).nx (S.pv (S.lk s)) = S.nx s
  os' : (S.flip r s).org (s) = S.org (S.pv (S.lk s))
  oa' : (S.flip r s).org (S.nx s) = S.org (S.nx s)
  ob' : (S.flip r s).org (S.pv s) = S.org (S.pv s)
  ot' : (S.flip r s).org (S.lk s) = S.org (S.pv s)
  oc' : (S.flip r s).org (S.nx (S.lk s)) = S.org s
  oe' : (S.flip r s).org (S.pv (S.lk s)) = S.org (S.pv (S.lk s))
  gs : (S.flip r s).ang (s) = 1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s
  ga : (S.flip r s).ang (S.nx s) = S.ang (S.nx s) + S.ang (S.lk s)
  gb : (S.flip r s).ang (S.pv s) = S.gz r s
  gt : (S.flip r s).ang (S.lk s) = S.ang (S.pv s) - S.gz r s
  gc : (S.flip r s).ang (S.nx (S.lk s)) = S.ang s + S.ang (S.nx (S.lk s))
  ge : (S.flip r s).ang (S.pv (S.lk s)) = S.ang (S.pv (S.lk s)) - (1 - (S.ang s + S.ang (S.nx
    (S.lk s))) - S.gz r s)

theorem turned (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) (hr : S.swb r s = false) :
    Turned S r s := by
  have hsA := hs.1
  have htA := hs.2.1
  have hts : S.lk (S.lk s) = s := h.lk2 s hsA
  have ht : S.Link (S.lk s) := ⟨htA, by rw [hts]; exact hsA, by rw [hts]; exact hs.2.2.symm⟩
  have haA := h.nxA s hsA
  have hbA : S.pv s ∈ S.A := h.nxA _ haA
  have hcA := h.nxA _ htA
  have heA : S.pv (S.lk s) ∈ S.A := h.nxA _ hcA
  have xa : S.nx (S.nx s) = S.pv s := rfl
  have xc : S.nx (S.nx (S.lk s)) = S.pv (S.lk s) := rfl
  have xb : S.nx (S.pv s) = s := h.nx3 s hsA
  have xe : S.nx (S.pv (S.lk s)) = S.lk s := h.nx3 _ htA
  simp only [Reg.mem_tri, not_or] at hne
  obtain ⟨n1, n2, n3⟩ := hne
  -- the map `nx` is injective on the sides in use
  have inj : ∀ x ∈ S.A, ∀ y ∈ S.A, S.nx x = S.nx y → x = y := fun x hx y hy e => by
    rw [← h.nx3 x hx, ← h.nx3 y hy, e]
  have nsa : s ≠ S.nx s := (h.nx1 s hsA).symm
  have nab : S.nx s ≠ S.pv s := (h.nx1 _ haA).symm
  have nsb : s ≠ S.pv s := fun e => h.nx1 _ hbA (by rw [xb]; exact e)
  have ntc : S.lk s ≠ S.nx (S.lk s) := (h.nx1 _ htA).symm
  have nce : S.nx (S.lk s) ≠ S.pv (S.lk s) := (h.nx1 _ hcA).symm
  have nte : S.lk s ≠ S.pv (S.lk s) := fun e => h.nx1 _ heA (by rw [xe]; exact e)
  have nst : s ≠ S.lk s := fun e => n1 e.symm
  have nat : S.nx s ≠ S.lk s := fun e => n2 e.symm
  have nbt : S.pv s ≠ S.lk s := fun e => n3 e.symm
  have nsc : s ≠ S.nx (S.lk s) := fun e => n3 (inj _ htA _ hbA (by rw [xb]; exact e.symm))
  have nac : S.nx s ≠ S.nx (S.lk s) := fun e => nst (inj _ hsA _ htA e)
  have nbc : S.pv s ≠ S.nx (S.lk s) := fun e => n2 (inj _ htA _ haA (by rw [xa]; exact e.symm))
  have nse : s ≠ S.pv (S.lk s) := fun e => nbc (inj _ hbA _ hcA (by rw [xb, xc]; exact e))
  have nae : S.nx s ≠ S.pv (S.lk s) := fun e => nsc (inj _ hsA _ hcA (by rw [xc]; exact e))
  have nbe : S.pv s ≠ S.pv (S.lk s) := fun e => nac (inj _ haA _ hcA (by rw [xa, xc]; exact e))
  have oc : S.org (S.nx (S.lk s)) = S.org s := by
    have := h.ends _ ht; rw [hts] at this; exact this.symm
  have ot : S.org (S.lk s) = S.org (S.nx s) := h.ends _ hs
  have e1 : S.s1 r s = s := by simp [Reg.s1, hr]
  have e2 : S.s2 r s = S.lk s := by simp [Reg.s2, hr]
  refine ⟨hs, hsA, haA, hbA, htA, hcA, heA, xb, xe, oc, ot, ?_, nsa, nsb, nst, nsc, nse, nab, nat,
    nac, nae, nbt, nbc, nbe, ntc, nte, nce,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx k1 k2 k3 k4 k5 k6
    refine ⟨⟨fun e => k3 (inj _ hx _ hbA (by rw [xb]; exact e)), fun e => k1 (inj _ hx _ hsA e),
      fun e => k2 (inj _ hx _ haA (by rw [xa]; exact e)),
      fun e => k6 (inj _ hx _ heA (by simpa only [xe] using e)),
      fun e => k4 (inj _ hx _ htA e), fun e => k5 (inj _ hx _ hcA (by rw [xc]; exact e))⟩, ?_, ?_,
        ?_⟩ <;>
    simp only [Reg.flip, e1, e2, k1, k2, k3, k4, k5, k6, ite_false]
  all_goals simp only [Reg.flip, e1, e2, nsa, nsa.symm, nsb, nsb.symm, nst, nst.symm, nsc,
    nsc.symm, nse, nse.symm, nab, nab.symm, nat, nat.symm, nac, nac.symm, nae, nae.symm, nbt,
    nbt.symm, nbc, nbc.symm, nbe, nbe.symm, ntc, ntc.symm, nte, nte.symm, nce, nce.symm, oc,
    ite_true, ite_false]

end Room

end VertexGuards
