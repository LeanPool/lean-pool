/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.RigidDefs

/-! # One triangle in place of `X`: the definitions

Section 10. `X` is the smallest fragment that is not trivial. It is an M_j or an inner A
(`κ.jins = 0`), and it is rigid; `R` is the rest of `S`. The darts `x : p → x'` and `y : y' → p`
are the two
sides of `X` at the links to `R`. So `x' = S.dst x` and `y' = S.org y` are the vertices `x` and
`y` of the
paper.

**The new complex** `S.capReg X x o y α β γ` is the complex `S₀` of the paper. It consists of `R`
and the
triangle `E = (x, o, y)` with the loaded wall `o : x' → y'` and the angles `α`, `β`, `γ` at `p`,
`x'`, `y'`.
No new darts are needed: `E` uses three darts of `X`, and `o` is any third one.

**Two kinds of flips.** Flips of the new complex take place in `R`, and they are flips of `S`
(`CapOf.lift`);
they lead from `S` to a complex `T`. Flips inside `X` come from the induction for the part `X`
(`Inside`);
they lead from `S` to a complex `U`. The field `Inside.part` keeps them as flips of the part,
because
`Reach.join` makes the same flips again in `T`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

/-! ## 1. The definitions -/
section Words
variable {D V : Type} [DecidableEq D]

/-- the complex `S₀`: the rest of `X`, and the triangle `(x, o, y)` with the loaded wall `o` -/
def capReg (S : Reg D V) (X : Finset D) (x o y : D) (α β γ : ℝ) : Reg D V where
  A := (S.A \ X) ∪ {x, o, y}
  nx := fun z => if z = x then o else if z = o then y else if z = y then x else S.nx z
  lk := S.lk
  org := fun z => if z = o then S.dst x else S.org z
  ang := fun z => if z = x then α else if z = o then β else if z = y then γ else S.ang z
  dm := fun z => if z = o then 1 else if z = x ∨ z = y then 0 else S.dm z
  am := fun z => if z = x ∨ z = o ∨ z = y then 0 else S.am z

/-- **Equation (10.1)**: the angles `α`, `β`, `γ` of `E` are positive and have the sum 180
degrees; the
angle at `p` is that of `X`; the angle at `x'` or `y'` is at least that of `X`, if this vertex is
`c₁` or
`c₂` -/
structure CapAng (S : Reg D V) (X : Finset D) (x y : D) (c₁ c₂ : V) (α β γ : ℝ) : Prop where
  a0 : α = (S.res X).tot (S.org x)
  b0 : 0 < β
  g0 : 0 < γ
  sum : α + β + γ = 1
  bx : S.dst x = c₁ ∨ S.dst x = c₂ → (S.res X).tot (S.dst x) ≤ β
  gy : S.org y = c₁ ∨ S.org y = c₂ → (S.res X).tot (S.org y) ≤ γ

/-- everything that is given in Section 10: the smallest counterexample `S`, the rigid fragment
`X`, which is an M_j or an inner A and not a single triangle, a third dart `o` of `X`, and the
angles of
`E` -/
structure CapOf (r : Rule V) (S : Reg D V) (d : D) (k : ℕ) (X : Finset D) (x y : D) (κ : Gate D)
    (c₁ c₂ : V) (o : D) (α β γ : ℝ) : Prop where
  M : Min r S d k
  H : S.Side d X x y κ
  hj : κ.jins = 0
  hi : S.Inn X (S.org x)
  big : X.card ≠ 3
  rig : S.Rigid X (S.org x) c₁ c₂
  oX : o ∈ X
  ox : o ≠ x
  oy : o ≠ y
  ang : S.CapAng X x y c₁ c₂ α β γ

/-- `U` is reached from `S` by flips inside `X`, and these flips were found by the induction for
the part `X`
with some additional demands -/
structure Inside (r : Rule V) (S : Reg D V) (d : D) (X : Finset D) (U : Reg D V) : Prop where
  part : ∃ (e : D) (u v : D → ℕ), Reach r e ((S.res X).more u v) ((U.res X).more u v)
  reach : Reach r d S U
  same : Same (S.A \ X) S U
  ts : U.TSet X

end Words

variable {D V : Type} [DecidableEq D] {r : Rule V} {S T U W T₀ : Reg D V} {d x y o z : D} {k : ℕ}
  {X : Finset D} {κ : Gate D} {c₁ c₂ a b : V} {α β γ : ℝ} {G G₀ G₁ : Finset V}

/-! ## 2. The three vertices and the third dart -/

/-- a fragment has a dart other than `x` and `y` -/
theorem Side.third (H : S.Side d X x y κ) (M : Min r S d k) : ∃ o ∈ X, o ≠ x ∧ o ≠ y := by
  have hg := M.glued
  have hx := H.x_mem.1
  have hxA := H.ts.1 hx
  by_cases e : S.nx x = y
  · exact ⟨S.pv x, H.ts.pv_mem hx, hg.pv_ne hxA, fun e' => hg.nx_ne_pv hxA (e.trans e'.symm)⟩
  · exact ⟨S.nx x, H.ts.2 x hx, hg.nx1 x hxA, e⟩

/-- the vertices `p`, `x'`, `y'` are different -/
theorem Side.three_names (H : S.Side d X x y κ) (M : Min r S d k) :
    S.org x ≠ S.dst x ∧ S.org x ≠ S.org y ∧ S.dst x ≠ S.org y := by
  refine ⟨M.ends_ne (H.ts.1 H.x_mem.1), fun e => ?_, H.ends M⟩
  exact M.ends_ne (H.ts.1 H.y_mem.1) (e.symm.trans H.at_p.symm)

/-- **There are angles as in equation (10.1)**: since `X` is rigid, only `p`, `c₁`, `c₂` are
convex in
`X`, and by Lemma 2.3(b) their angles have a sum of at most 180 degrees -/
theorem MinSide.cap_angles (h : MinSide r S d X x y κ) (M : Min r S d k) (hj : κ.jins = 0)
    (hi : S.Inn X (S.org x)) (hr : S.Rigid X (S.org x) c₁ c₂) :
    ∃ α β γ, S.CapAng X x y c₁ c₂ α β γ := by
  have H := h.side
  have h0 : MinS r S d X (S.org x) 0 := hj ▸ h.minS
  obtain ⟨-, -, n3⟩ := H.three_names M
  obtain ⟨ln, o, hP⟩ := M.ok.part H.ts (H.connX M)
  have pos : ∀ v ∈ S.nms X, 0 < (S.res X).tot v := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := mem_nms.1 hv
    exact hP.tot_pos (x := z) hz
  have pp := pos _ hr.pm
  have p1 := pos _ hr.m1
  have p2 := pos _ hr.m2
  have hsum : (S.res X).tot (S.org x) + (S.res X).tot c₁ + (S.res X).tot c₂ ≤ 1 := by
    obtain ⟨a, ha, b, hb, c, hc, m1, m2, m3, ta, tb, tc, hs⟩ := h0.three M hi
    have h1 := hs fun v hv tv => by
      have k1 := (hr.conv a ha).1 ta
      have k2 := (hr.conv b hb).1 tb
      have k3 := (hr.conv c hc).1 tc
      have k4 := (hr.conv v hv).1 tv
      grind
    have k1 := (hr.conv a ha).1 ta
    have k2 := (hr.conv b hb).1 tb
    have k3 := (hr.conv c hc).1 tc
    rcases k1 with rfl | rfl | rfl <;> rcases k2 with rfl | rfl | rfl <;>
      rcases k3 with rfl | rfl | rfl <;>
      first
      | exact (m1 rfl).elim
      | exact (m2 rfl).elim
      | exact (m3 rfl).elim
      | linarith
  by_cases e1 : S.dst x = c₁ ∨ S.dst x = c₂
  · refine ⟨_, (S.res X).tot (S.dst x), 1 - (S.res X).tot (S.org x) - (S.res X).tot (S.dst x),
      rfl, ?_, ?_, by ring, fun _ => le_refl _, fun e2 => ?_⟩
    · rcases e1 with e1 | e1 <;> rw [e1] <;> assumption
    · rcases e1 with e1 | e1 <;> rw [e1] <;> linarith
    · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · exact absurd (e1.trans e2.symm) n3
      · rw [e1, e2]
        linarith
      · rw [e1, e2]
        linarith
      · exact absurd (e1.trans e2.symm) n3
  · by_cases e2 : S.org y = c₁ ∨ S.org y = c₂
    · refine ⟨_, 1 - (S.res X).tot (S.org x) - (S.res X).tot (S.org y), (S.res X).tot (S.org y),
        rfl, ?_, ?_, by ring, fun e => absurd e e1, fun _ => le_refl _⟩
      · rcases e2 with e2 | e2 <;> rw [e2] <;> linarith
      · rcases e2 with e2 | e2 <;> rw [e2] <;> assumption
    · refine ⟨_, (1 - (S.res X).tot (S.org x)) / 2, (1 - (S.res X).tot (S.org x)) / 2,
        rfl, ?_, ?_, by ring, fun e => absurd e e1, fun e => absurd e e2⟩ <;> linarith

/-! ## 3. The wall of `E` -/

section Cap
variable (Q : CapOf r S d k X x y κ c₁ c₂ o α β γ)
include Q

/-- the wall `o` of `E` goes from `x'` to `y'` -/
theorem CapOf.corners : (S.capReg X x o y α β γ).org o = S.dst x ∧
    (S.capReg X x o y α β γ).dst o = S.org y := by
  have e1 : (S.capReg X x o y α β γ).nx o = y := by
    change (if o = x then o else if o = o then y else if o = y then x else S.nx o) = y
    rw [ite_eq_right Q.ox, ite_eq_left rfl]
  refine ⟨ite_eq_left rfl, ?_⟩
  change (S.capReg X x o y α β γ).org ((S.capReg X x o y α β γ).nx o) = _
  rw [e1]
  exact ite_eq_right Q.oy.symm

end Cap

end Reg
end VertexGuards
