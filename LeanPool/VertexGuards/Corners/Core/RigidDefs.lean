/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Net

/-! # Rigid fragments: the definitions

Section 9. `X` is the smallest fragment that is not trivial. It is inner and not a Z, so it is
an M_j or an inner A: `h : MinS r S d X p 0`, `hi : S.Inn X p`. The result is `MinS.rigid`,
Proposition 9.2. All definitions are the same for `S` and its mirror image, so we may take a
critical pair in the orientation in which `J` lies behind the side `pv c` of `t`.

**The two links.** The links between `X` and the rest `R` of `S` lead from `p` to the vertices `x`
and `y` of
the paper. For `c = x` and `c = y`, the triangle of `X` at this link is `E_c`. The statement
`GateD S X p u`
says that the dart `u` is a side of such a triangle and starts at `c`, and `GateOK S X u` is the
inequality
(9.2).

**The two lemmas with which every case ends.** `MinS.rigid_of`: if no vertices but `p`, `c₁`, `c₂`
are convex
and the inequality holds where it is needed, then `X` is rigid. `MinS.last_two`: if what is left
has together
a charge of at most 2, then its convex vertices are the two ends of one loaded wall. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

/-! ## 1. The definitions -/
section Words
variable {D V : Type} [DecidableEq D]

/-- `u` is a side of the triangle `E_c` of `X` at one of the two links, and it starts at the end
`c` of this
link other than `p` -/
def GateD (S : Reg D V) (X : Finset D) (p : V) (u : D) : Prop :=
  u ∈ X ∧ (u ∈ S.exits X ∨ S.pv u ∈ S.exits X) ∧ S.org u ≠ p

/-- **The inequality (9.2)**: the angle of the rest `S - X` at `c` and the angle of `E_c` at `c`
have together less than 180 degrees -/
def GateOK (S : Reg D V) (X : Finset D) (u : D) : Prop :=
  (S.res (S.A \ X)).tot (S.org u) + S.ang u < 1

/-- **Rigid** (Definition 9.1): exactly `p`, `c₁`, `c₂` are convex in `X`; and each of the two
vertices `x` and `y` is `c₁` or `c₂`, or satisfies the inequality (9.2) -/
structure Rigid (S : Reg D V) (X : Finset D) (p c₁ c₂ : V) : Prop where
  pm : p ∈ S.nms X
  m1 : c₁ ∈ S.nms X
  m2 : c₂ ∈ S.nms X
  ne : c₁ ≠ c₂
  n1 : c₁ ≠ p
  n2 : c₂ ≠ p
  conv : ∀ v ∈ S.nms X, (S.res X).tot v < 1 ↔ v = p ∨ v = c₁ ∨ v = c₂
  gate : ∀ u, S.GateD X p u → S.org u = c₁ ∨ S.org u = c₂ ∨ S.GateOK X u

/-- `X` is rigid with some two vertices `c₁` and `c₂` -/
def IsRigid (S : Reg D V) (X : Finset D) (p : V) : Prop := ∃ c₁ c₂, S.Rigid X p c₁ c₂

/-- no triangle of `X` is the plain triangle of a flippable pair, in either orientation -/
def NoFF (S : Reg D V) (d : D) (X : Finset D) : Prop :=
  ∀ c ∈ X, ¬ S.FFlag d c ∧ ¬ S.mir.FFlag d c
/-- no triangle of `X` is the plain triangle of a reflex pair, in either orientation -/
def NoDF (S : Reg D V) (d : D) (X : Finset D) : Prop :=
  ∀ c ∈ X, ¬ S.DFlag d c ∧ ¬ S.mir.DFlag d c
/-- every critical pair whose plain triangle lies in `X` has the wall `c`, and no pair in the other
orientation has its plain triangle in `X` -/
def OnlyFlag (S : Reg D V) (d : D) (X : Finset D) (c : D) : Prop :=
  (∀ c' ∈ X, (S.FFlag d c' ∨ S.DFlag d c') → c' = c) ∧
    ∀ c' ∈ X, ¬ S.mir.FFlag d c' ∧ ¬ S.mir.DFlag d c'

end Words

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c s s' u x y : D} {k : ℕ}
  {X : Finset D} {p v c₁ c₂ : V} {A : Finset V}

/-! ## 2. The mirror image -/

theorem mir_gateD (h : S.Glued) (hX : S.TSet X) (hu : u ∈ X) :
    S.mir.GateD X p (S.pv u) ↔ S.GateD X p u := by
  have huA := hX.1 hu
  have hpA := h.pvA huA
  unfold GateD
  rw [mir_exits, mir_org h hpA, mir_pv h hpA, h.nx_pv huA, h.dst_pv huA]
  constructor
  · rintro ⟨_, h2, h3⟩
    exact ⟨hu, h2.symm, h3⟩
  · rintro ⟨_, h2, h3⟩
    exact ⟨hX.pv_mem hu, h2.symm, h3⟩

theorem mir_gateOK (h : S.Glued) (hX : S.TSet X) (hu : u ∈ X) :
    S.mir.GateOK X (S.pv u) ↔ S.GateOK X u := by
  have huA := hX.1 hu
  have hpA := h.pvA huA
  have e : (S.mir.res (S.mir.A \ X)).tot (S.org u) = (S.res (S.A \ X)).tot (S.org u) :=
    mir_tot (S := S.res (S.A \ X)) (h.res (TSet.compl h hX)) _
  unfold GateOK
  rw [mir_org h hpA, h.dst_pv huA, e, mir_ang h hpA, h.nx_pv huA]

theorem mir_rigid (h : S.Glued) (hX : S.TSet X) :
    S.mir.Rigid X p c₁ c₂ ↔ S.Rigid X p c₁ c₂ := by
  have hn : S.mir.nms X = S.nms X := mir_nms h hX
  have ht : ∀ v, (S.mir.res X).tot v = (S.res X).tot v := fun v =>
    mir_tot (S := S.res X) (h.res hX) v
  constructor
  · intro k
    refine ⟨hn ▸ k.pm, hn ▸ k.m1, hn ▸ k.m2, k.ne, k.n1, k.n2, ?_, ?_⟩
    · intro v hv
      rw [← ht]
      exact k.conv v (hn ▸ hv)
    · intro u hu
      have h1 := k.gate _ ((mir_gateD h hX hu.1).2 hu)
      rw [mir_gateOK h hX hu.1, mir_org h (h.pvA (hX.1 hu.1)), h.dst_pv (hX.1 hu.1)] at h1
      exact h1
  · intro k
    refine ⟨hn ▸ k.pm, hn ▸ k.m1, hn ▸ k.m2, k.ne, k.n1, k.n2, ?_, ?_⟩
    · intro v hv
      rw [ht]
      exact k.conv v (hn ▸ hv)
    · intro u hu
      have huA := hX.1 hu.1
      have hw : S.nx u ∈ X := hX.2 u hu.1
      have e : S.pv (S.nx u) = u := h.pv_nx huA
      have h0 : S.mir.GateD X p (S.pv (S.nx u)) := by rw [e]; exact hu
      have h1 := k.gate _ ((mir_gateD h hX hw).1 h0)
      rw [← mir_gateOK h hX hw, e] at h1
      rw [mir_org h huA]
      exact h1

theorem mir_isRigid (h : S.Glued) (hX : S.TSet X) : S.mir.IsRigid X p ↔ S.IsRigid X p :=
  exists_congr fun _ => exists_congr fun _ => mir_rigid h hX

/-! ## 3. Convex vertices and sums -/

/-- **Lemma 2.3(b) for `X`**: at least three vertices are convex in `X`; if there are only three,
their angles have a sum of at most 180 degrees -/
theorem MinS.three (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) :
    ∃ a ∈ S.nms X, ∃ b ∈ S.nms X, ∃ c ∈ S.nms X, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (S.res X).tot a < 1 ∧ (S.res X).tot b < 1 ∧ (S.res X).tot c < 1 ∧
      ((∀ v ∈ S.nms X, (S.res X).tot v < 1 → v = a ∨ v = b ∨ v = c) →
        (S.res X).tot a + (S.res X).tot b + (S.res X).tot c ≤ 1) := by
  obtain ⟨ln, o, hP⟩ := M.ok.part (h.ts M) (h.connX M)
  have hE := h.exact M hi
  have h1 : ∀ x y, (S.res X).Wall x → (S.res X).Wall y → (S.res X).org x = (S.res X).org y →
      ln ((S.res X).org x) = o → x = y := fun x y hx hy e _ => hE x y hx hy e
  have hn : ∀ v, v ∈ (S.res X).names ln o → v ∈ S.nms X := by
    intro v hv
    obtain ⟨z, hz, -, e⟩ := mem_names.1 hv
    exact mem_nms.2 ⟨z, hz, e⟩
  obtain ⟨a, ha, b, hb, c, hc, n1, n2, n3, ta, tb, tc⟩ := hP.convex3 h1
  exact ⟨a, hn a ha, b, hn b hb, c, hn c hc, n1, n2, n3, ta, tb, tc,
    fun hall => hP.convex3_sum h1 n1 n2 n3 ha hb hc fun v hv tv => hall v (hn v hv) tv⟩

/-- **Equation (9.1)**: the sum of the charges of all vertices other than `p` is 2 + φ(X) +
r(X) -/
theorem MinS.sum_rest (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) [DecidableEq V] :
    ∑ v ∈ (S.nms X).erase p, S.net X v = 2 + S.phi X + S.DD X := by
  have h1 := M.net_sum (h.ts M)
  obtain ⟨h2, h3⟩ := h.inner_net M hi
  have h4 := Finset.add_sum_erase (S.nms X) (S.net X) (mem_nms.2 (h.p_mem M))
  rw [h.card_exits, h2] at h1
  rw [h3] at h4
  push_cast at h1
  linarith

/-- **The first of the two lemmas.** If no vertex other than `p`, `c₁`, `c₂` is convex, then these
three are,
and `X` is rigid as soon as the inequality (9.2) holds at `x` and at `y`, if they are neither `c₁`
nor `c₂` -/
theorem MinS.rigid_of (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hc : ∀ v ∈ S.nms X, v ≠ p → (S.res X).tot v < 1 → v = c₁ ∨ v = c₂)
    (hg : ∀ u, S.GateD X p u → S.org u ≠ c₁ → S.org u ≠ c₂ → S.GateOK X u) :
    S.Rigid X p c₁ c₂ := by
  obtain ⟨a, ha, b, hb, c, hc', n1, n2, n3, ta, tb, tc, -⟩ := h.three M hi
  have hall : ∀ v ∈ S.nms X, (S.res X).tot v < 1 → v = p ∨ v = c₁ ∨ v = c₂ := by
    intro v hv tv
    by_cases e : v = p
    · exact Or.inl e
    · exact Or.inr (hc v hv e tv)
  -- three different vertices among `p`, `c₁`, `c₂`, so all of them
  have key : ∀ w, w = p ∨ w = c₁ ∨ w = c₂ → w = a ∨ w = b ∨ w = c := by
    have k1 := hall a ha ta
    have k2 := hall b hb tb
    have k3 := hall c hc' tc
    intro w hw
    grind
  have hin : ∀ w, w = p ∨ w = c₁ ∨ w = c₂ → w ∈ S.nms X ∧ (S.res X).tot w < 1 := by
    intro w hw
    rcases key w hw with rfl | rfl | rfl
    · exact ⟨ha, ta⟩
    · exact ⟨hb, tb⟩
    · exact ⟨hc', tc⟩
  have hd : c₁ ≠ c₂ ∧ c₁ ≠ p ∧ c₂ ≠ p := by
    have k1 := hall a ha ta
    have k2 := hall b hb tb
    have k3 := hall c hc' tc
    grind
  refine ⟨(hin p (Or.inl rfl)).1, (hin c₁ (Or.inr (Or.inl rfl))).1,
    (hin c₂ (Or.inr (Or.inr rfl))).1, hd.1, hd.2.1, hd.2.2, ?_, ?_⟩
  · exact fun v hv => ⟨hall v hv, fun e => (hin v e).2⟩
  · intro u hu
    by_cases e1 : S.org u = c₁
    · exact Or.inl e1
    · by_cases e2 : S.org u = c₂
      · exact Or.inr (Or.inl e2)
      · exact Or.inr (Or.inr (hg u hu e1 e2))

end Reg
end VertexGuards
