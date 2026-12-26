/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Turn

/-! # A flip keeps the gluing and the angle at every vertex

`glued_turn`: after the flip the triangles are glued along their sides as `Glued` asks for.
`tot_turn`:
the sum of the angles at a vertex does not change. -/

@[expose] public section

namespace VertexGuards

namespace Room

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {s : D}

/-- every side is one of the six, or another one -/
theorem Turned.cases (_turn : Turned S r s) {q : D → Prop}
    (h1 : q s) (h2 : q (S.nx s)) (h3 : q (S.pv s))
    (h4 : q (S.lk s)) (h5 : q (S.nx (S.lk s))) (h6 : q (S.pv (S.lk s)))
    (h7 : ∀ x ∈ S.A, x ≠ s → x ≠ S.nx s → x ≠ S.pv s → x ≠ S.lk s → x ≠ S.nx (S.lk s) →
      x ≠ S.pv (S.lk s) → q x) : ∀ x ∈ S.A, q x := by
  intro x hx
  by_cases k1 : x = s
  · rw [k1]; exact h1
  by_cases k2 : x = S.nx s
  · rw [k2]; exact h2
  by_cases k3 : x = S.pv s
  · rw [k3]; exact h3
  by_cases k4 : x = S.lk s
  · rw [k4]; exact h4
  by_cases k5 : x = S.nx (S.lk s)
  · rw [k5]; exact h5
  by_cases k6 : x = S.pv (S.lk s)
  · rw [k6]; exact h6
  exact h7 x hx k1 k2 k3 k4 k5 k6

/-- the other sides keep their triangle -/
theorem Turned.other3 (H : Turned S r s) {x : D} (hx : x ∈ S.A) (k1 : x ≠ s) (k2 : x ≠ S.nx s)
    (k3 : x ≠ S.pv s) (k4 : x ≠ S.lk s) (k5 : x ≠ S.nx (S.lk s)) (k6 : x ≠ S.pv (S.lk s))
    (hG : S.Glued) :
    (S.flip r s).nx x = S.nx x ∧ (S.flip r s).pv x = S.pv x ∧ (S.flip r s).org x = S.org x ∧
      (S.flip r s).dst x = S.dst x ∧ (S.flip r s).org (S.pv x) = S.org (S.pv x) := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, _⟩ := H.other x hx k1 k2 k3 k4 k5 k6
  obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, d1, d2, _⟩ := H.other _ (hG.nxA x hx) a1 a2 a3 a4 a5 a6
  obtain ⟨_, _, f2, _⟩ := H.other _ (hG.nxA _ (hG.nxA x hx)) c1 c2 c3 c4 c5 c6
  refine ⟨b1, ?_, b2, ?_, f2⟩
  · change (S.flip r s).nx ((S.flip r s).nx x) = _; rw [b1, d1]; rfl
  · change (S.flip r s).org ((S.flip r s).nx x) = _; rw [b1, d2]; rfl

theorem glued_turn (hG : S.Glued) (H : Turned S r s) : (S.flip r s).Glued where
  nxA := by
    refine H.cases ?_ ?_ ?_ ?_ ?_ ?_ fun x hx k1 k2 k3 k4 k5 k6 => ?_
    · rw [H.xs]; exact H.mb
    · rw [H.xa]; exact H.mt
    · rw [H.xb]; exact H.mc
    · rw [H.xt]; exact H.me
    · rw [H.xc]; exact H.ms
    · rw [H.xe]; exact H.ma
    · rw [(H.other3 hx k1 k2 k3 k4 k5 k6 hG).1]; exact hG.nxA x hx
  nx3 := by
    refine H.cases ?_ ?_ ?_ ?_ ?_ ?_ fun x hx k1 k2 k3 k4 k5 k6 => ?_
    · rw [H.xs, H.xb, H.xc]
    · rw [H.xa, H.xt, H.xe]
    · rw [H.xb, H.xc, H.xs]
    · rw [H.xt, H.xe, H.xa]
    · rw [H.xc, H.xs, H.xb]
    · rw [H.xe, H.xa, H.xt]
    · obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, _⟩ := H.other x hx k1 k2 k3 k4 k5 k6
      have h2 := (H.other3 (hG.nxA x hx) a1 a2 a3 a4 a5 a6 hG).2.1
      change (S.flip r s).pv ((S.flip r s).nx x) = x
      rw [b1, h2]; exact hG.nx3 x hx
  nx1 := by
    refine H.cases ?_ ?_ ?_ ?_ ?_ ?_ fun x hx k1 k2 k3 k4 k5 k6 => ?_
    · rw [H.xs]; exact H.nsb.symm
    · rw [H.xa]; exact H.nat.symm
    · rw [H.xb]; exact H.nbc.symm
    · rw [H.xt]; exact H.nte.symm
    · rw [H.xc]; exact H.nsc
    · rw [H.xe]; exact H.nae
    · rw [(H.other3 hx k1 k2 k3 k4 k5 k6 hG).1]; exact hG.nx1 x hx
  lk2 := hG.lk2
  ends := by
    have hts : S.lk (S.lk s) = s := hG.lk2 s H.ms
    -- the partner of a side that is not one of the six is neither `s` nor `lk s`
    have hlk : ∀ x, S.Link x → x ≠ s → x ≠ S.lk s → (S.flip r s).org (S.lk x) = S.org (S.lk x) := by
      intro x hx k1 k4
      have e1 : S.lk x ≠ s := fun e => k4 (by rw [← e, hG.lk2 x hx.1])
      have e4 : S.lk x ≠ S.lk s := fun e => k1 (by rw [← hG.lk2 x hx.1, e, hts])
      revert e1 e4
      refine H.cases (q := fun y => y ≠ s → y ≠ S.lk s → (S.flip r s).org y = S.org y) (fun h =>
        (h rfl).elim)
        (fun _ _ => H.oa') (fun _ _ => H.ob') (fun _ h => (h rfl).elim) (fun _ _ => H.oc'.trans
          H.oc.symm)
        (fun _ _ => H.oe') (fun y hy k1 k2 k3 k4 k5 k6 _ _ => (H.other3 hy k1 k2 k3 k4 k5 k6
          hG).2.2.1) _ hx.2.1
    intro x hx
    have hx : S.Link x := hx
    have hxA := hx.1
    revert hx
    refine H.cases (q := fun x => S.Link x → (S.flip r s).org (S.lk x) = (S.flip r s).org ((S.flip
      r s).nx x))
      ?_ ?_ ?_ ?_ ?_ ?_ (fun x hxA k1 k2 k3 k4 k5 k6 => ?_) x hxA <;> intro hx
    · rw [H.ot', H.xs, H.ob']
    · rw [hlk _ hx H.nsa.symm H.nat, H.xa, H.ot']; exact hG.ends _ hx
    · rw [hlk _ hx H.nsb.symm H.nbt, H.xb, H.oc', hG.ends _ hx, Reg.dst, H.nb]
    · rw [hts, H.os', H.xt, H.oe']
    · rw [hlk _ hx H.nsc.symm H.ntc.symm, H.xc, H.os']; exact hG.ends _ hx
    · rw [hlk _ hx H.nse.symm H.nte.symm, H.xe, H.oa', hG.ends _ hx, Reg.dst, H.ne, H.ot]
    · rw [hlk _ hx k1 k4, hG.ends _ hx]
      exact (H.other3 hxA k1 k2 k3 k4 k5 k6 hG).2.2.2.1.symm
  dmW := hG.dmW
  amW := hG.amW

/-- the angle at every vertex is the same after a flip -/
theorem tot_turn (H : Turned S r s) (v : V) : (S.flip r s).tot v = S.tot v := by
  classical
  rw [Reg.tot_eq, Reg.tot_eq, Finset.sum_filter, Finset.sum_filter, ← sub_eq_zero, Reg.flip_A,
    ← Finset.sum_sub_distrib]
  have hX : ({s, S.nx s, S.pv s, S.lk s, S.nx (S.lk s), S.pv (S.lk s)} : Finset D) ⊆ S.A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [H.ms, H.ma, H.mb, H.mt, H.mc, H.me]
  rw [← Finset.sum_subset hX]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert,
      Finset.sum_singleton, H.os', H.oa', H.ob', H.ot', H.oc', H.oe', H.gs, H.ga, H.gb, H.gt,
        H.gc, H.ge,
      H.oc, H.ot]
    · split_ifs <;> ring
    · simp only [Finset.mem_singleton]; exact H.nce
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨H.ntc, H.nte⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨H.nbt, H.nbc, H.nbe⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨H.nab, H.nat, H.nac,
        H.nae⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨H.nsa, H.nsb, H.nst, H.nsc, H.nse⟩
  · intro x hx hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨_, _, b2, b3⟩ := H.other x hx hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
    rw [b2, b3, sub_self]

end Room

end VertexGuards
