/-
Copyright (c) 2026 Jason Cantarella and Seth Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Cantarella and Seth Nelson
-/

/-
Modified from designbynumbers/samc-lean for Lean Pool.
The original MIT copyright and permission notice follows.

MIT License

Copyright (c) 2026 Jason Cantarella and Seth Nelson

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
-/

module

public import LeanPool.Samc.EdgeSwapsBasics
public import LeanPool.Samc.GapTransportBasics

/-! # When a cycle with a gap admits no slide -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- At a boundary between endpoints and degree-two vertices on an F-cycle,
the gap before the endpoint can slide toward the degree-two vertex. This
is the local content of the paper's intended "stuck" criterion. -/
lemma slide_at_endpoint_boundary {G F Γ : SimpleGraph V} {k : ℕ}
    (hG : G.IsBipartite) (hF : IsTwoFactor G F) (hΓ : IsState G k Γ)
    (hsub : Γ ≤ F) (C : F.ConnectedComponent)
    {a b : V} (haC : a ∈ C.supp) (hab : F.Adj a b)
    (ha : Endpoint Γ a) (hb : ¬ Endpoint Γ b) :
    ∃ Δ, SlideOnCycle G F k C Γ Δ := by
  have hb2 : Γ.degree b = 2 := (hΓ.2.1 b).resolve_left hb
  have habΓ : Γ.Adj a b := (factor_edges_occupied_at_degree_two hF hsub hb2 hab.symm).symm
  obtain ⟨x, hax, hxb⟩ := factor_other_neighbor hF a b
  have hgap : ¬ Γ.Adj x a := by
    intro h
    exact hxb (ha.unique_neighbor h.symm habΓ)
  have hx := (endpoints_of_factor_gap hF hΓ hsub hax.symm hgap).1
  obtain ⟨c, hbc, hca⟩ := factor_other_neighbor hF b a
  have hbcΓ := factor_edges_occupied_at_degree_two hF hsub hb2 hbc
  have hxc : x ≠ c := by
    intro heq
    subst c
    exact bipartite_no_triangle hG (hF.1 hax.symm) (hF.1 hab) (hF.1 hbc)
  have hdistinct : [x, a, b, c].Nodup := by
    simp [hax.ne.symm, hxb, hxc, hab.ne, hca.symm, hbc.ne]
  have hs := slideAt_exchange hΓ hdistinct hx (hF.1 hax.symm) hgap habΓ hbcΓ
  have hxC := C.mem_supp_of_adj_mem_supp haC hax
  have hbC := C.mem_supp_of_adj_mem_supp haC hab
  exact ⟨exchange Γ x a b, x, a, b, c, hs,
    cycleEdge_of_adj C hxC hax.symm, cycleEdge_of_adj C haC hab,
    cycleEdge_of_adj C hbC hbc⟩

/-- If all vertices of the cycle are endpoints, the two occupied edges
required for a slide cannot meet there. -/
lemma stuck_implies_noSlides {G F Γ : SimpleGraph V} {k : ℕ}
    {C : F.ConnectedComponent} (h : Stuck G F k Γ C) : NoSlides G F k Γ C := by
  rintro ⟨Δ, a, b, c, d, hs, _, hbc, _⟩
  have hc : Endpoint Γ c := h c (hbc.2 c (Sym2.mem_mk_right b c))
  have hEq : b = d := hc.unique_neighbor hs.2.1.2.2.2.2.2.1.symm hs.2.2
  have hd := hs.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff,
    List.nodup_nil, not_or, not_false_eq_true, and_true] at hd
  exact hd.2.1.2 hEq

/-- With no slides available, endpoint status propagates along each F-edge.
The preceding local lemma supplies the contradiction at a first boundary. -/
lemma noSlides_endpoint_along_walk {G F Γ : SimpleGraph V} {k : ℕ}
    (hG : G.IsBipartite) (hF : IsTwoFactor G F) (hΓ : IsState G k Γ)
    (hsub : Γ ≤ F) (C : F.ConnectedComponent) (hn : NoSlides G F k Γ C)
    {a b : V} (P : F.Walk a b) (haC : a ∈ C.supp) (ha : Endpoint Γ a) : Endpoint Γ b := by
  induction P with
  | nil => exact ha
  | @cons x y z hab P ih =>
    have hbC := C.mem_supp_of_adj_mem_supp haC hab
    have hb : Endpoint Γ y := by
      by_contra hb
      exact hn (slide_at_endpoint_boundary hG hF hΓ hsub C haC hab ha hb)
    exact ih hbC hb

/-- A gap supplies an endpoint, so no slides forces every vertex of its
component to be an endpoint. Full cycles are deliberately excluded here. -/
lemma noSlides_implies_stuck_of_gap {G F Γ : SimpleGraph V} {k : ℕ}
    (hG : G.IsBipartite) (hF : IsTwoFactor G F) (hΓ : IsState G k Γ)
    (hsub : Γ ≤ F) (C : F.ConnectedComponent)
    (hgap : ∃ e, CycleEdge F C e ∧ Gap G Γ e)
    (hn : NoSlides G F k Γ C) : Stuck G F k Γ C := by
  obtain ⟨e, heC, hegap⟩ := hgap
  induction e using Sym2.inductionOn with
  | _ a b =>
    have haC : a ∈ C.supp := heC.2 a (Sym2.mem_mk_left a b)
    have ha := (endpoints_of_factor_gap hF hΓ hsub heC.1 hegap.2).1
    intro v hv
    obtain ⟨P⟩ := C.reachable_of_mem_supp haC hv
    exact noSlides_endpoint_along_walk hG hF hΓ hsub C hn P haC ha

end Samc
