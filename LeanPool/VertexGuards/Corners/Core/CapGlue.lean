/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.CapLean

/-! # Going back: the good set

The end of Section 10. `G₀` is a good set of the complex with `E`, after flips in the rest;
`G₁` is a solution for `X`, after flips in `X`. `CapOf.join` makes the flips in the rest first and
then those
in `X`; the result is `W`. `CapOf.finish` shows that a set `G` of at most `k` vertices that
contains `G₀` and
`G₁` is good in `W`, if the two triangles of the rest behind `x` and `y` are hit or supported.
Every other
triangle of the rest has the same neighbors as in the complex with `E`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S T U W T₀ : Reg D V} {d x y o z w : D} {k : ℕ}
  {X : Finset D} {κ : Gate D} {c₁ c₂ v : V} {α β γ : ℝ} {G G₀ G₁ : Finset V}

theorem Leans.turn (h : S.Glued) (hz : z ∈ S.A) (hw : w ∈ S.tri z) (hl : S.Leans G z) :
    S.Leans G w := by
  unfold Leans at hl ⊢
  rwa [h.tri_eq hz hw]

theorem Hit.turn (h : S.Glued) (hz : z ∈ S.A) (hw : w ∈ S.tri z) (hl : S.Hit G z) :
    S.Hit G w := by
  unfold Hit at hl ⊢
  rwa [h.tri_eq hz hw]

section Glue
variable (Q : CapOf r S d k X x y κ c₁ c₂ o α β γ) (hT : Reach r d S T) (hTs : Same X S T)
include Q hT hTs

/-- first the flips in the rest, then those in `X`: both are flips of `S`, and they do not
interfere with each
other -/
theorem CapOf.join (hU : S.Inside r d X U) :
    ∃ W, Reach r d T W ∧ Same (S.A \ X) T W ∧ Same X U W := by
  obtain ⟨⟨e, u, v, hp⟩, hr, -, -⟩ := hU
  obtain ⟨W, hW, tw, hs, -⟩ := Reach.join Q.M.ok Q.H.ts hT hTs (fun hd => absurd hd Q.H.nd) hp
  refine ⟨W, hW, hs, ⟨tw.same.nx, tw.same.lk, tw.same.org, tw.same.ang, ?_, ?_⟩⟩
  · intro z _
    rw [hW.dm, hT.dm, hr.dm]
  · intro z _
    rw [hW.am, hT.am, hr.am]

variable (hW : Reach r d T W) (hWs : Same (S.A \ X) T W) (hUW : Same X U W)
include hW hWs

omit hW in
/-- if `p` or `x'` lies in `G`, the triangle of the rest behind `x` is hit -/
theorem CapOf.hit_x (h1 : S.org x ∈ G ∨ S.dst x ∈ G) : W.Hit G (S.lk x) := by
  have h := Q.M.glued
  have xR := Q.capG.x_mem.2.2
  have P := Q.capG' hT hTs
  have tR := P.tR.2
  rw [hT.A] at tR
  have Tx := P.x_mem.2.1
  have xX := Q.H.x_mem.1
  rcases h1 with h1 | h1
  · refine ⟨W.nx (S.lk x), Reg.nx_mem_tri, ?_⟩
    change W.dst (S.lk x) ∈ G
    rwa [hWs.dst tR xR, ← hT.lk, P.h.dst_lk Tx, hTs.org _ xX]
  · refine ⟨S.lk x, Reg.mem_tri_self, ?_⟩
    rwa [hWs.org _ xR, ← hT.lk, P.h.org_lk Tx, hTs.dst Q.H.ts.2 xX]

omit hW in
/-- if `p` or `y'` lies in `G`, the triangle of the rest behind `y` is hit -/
theorem CapOf.hit_y (h1 : S.org x ∈ G ∨ S.org y ∈ G) : W.Hit G (S.lk y) := by
  have h := Q.M.glued
  have yR := Q.capG.y_mem.2.2
  have P := Q.capG' hT hTs
  have tR := P.tR.2
  rw [hT.A] at tR
  have Ty := P.y_mem.2.1
  have yX := Q.H.y_mem.1
  rcases h1 with h1 | h1
  · refine ⟨S.lk y, Reg.mem_tri_self, ?_⟩
    rwa [hWs.org _ yR, ← hT.lk, P.h.org_lk Ty, hTs.dst Q.H.ts.2 yX, Q.H.at_p]
  · refine ⟨W.nx (S.lk y), Reg.nx_mem_tri, ?_⟩
    change W.dst (S.lk y) ∈ G
    rwa [hWs.dst tR yR, ← hT.lk, P.h.dst_lk Ty, hTs.org _ yX]

include hUW

/-- if the triangles of the rest behind `x` and `y` are hit or supported by `G` in `W` whenever
they were
supported by `G₀`, then `G` is a good set of `W` with at most `k` vertices; this is a
contradiction -/
theorem CapOf.finish (hts : U.TSet X) (hG : (T.capReg X x o y α β γ).Good G₀ d)
    (hf : ∀ z ∈ X, (U.res X).Fed G₁ z) (h0 : G₀ ⊆ G) (h1 : G₁ ⊆ G) (hk : G.card ≤ k)
    (kx : (T.capReg X x o y α β γ).Leans G₀ (S.lk x) → W.Hit G (S.lk x) ∨ W.Leans G (S.lk x))
    (ky : (T.capReg X x o y α β γ).Leans G₀ (S.lk y) → W.Hit G (S.lk y) ∨ W.Leans G (S.lk y)) :
    False := by
  have M := Q.M
  have H := Q.H
  have P := Q.capG' hT hTs
  have hSW := hT.trans hW
  have MW := M.reach hSW
  have hWg := MW.glued
  have hWA := hW.A
  have hTA := hT.A
  rw [← hTA] at hWs
  have tR := P.tR
  have hs' := P.same (α := α) (β := β) (γ := γ)
  have hC := P.glued (α := α) (β := β) (γ := γ)
  refine M.bad ⟨W, hSW, G, hk, ?_, fun z hz => ?_⟩
  · exact P.hit_W hWs (Finset.mem_sdiff.2 ⟨by rw [hTA]; exact M.hd, H.nd⟩) h0 hG.1
  by_cases hzX : z ∈ X
  · have h2 := Fed.congr hUW hts hzX (hf z hzX)
    have h3 : X ⊆ W.A := by
      rw [hSW.A]
      exact H.ts.1
    exact Fed.mono h1 (Fed.lift hWg h3 hzX h2)
  have hzR : z ∈ T.A \ X := Finset.mem_sdiff.2 ⟨by rw [← hWA]; exact hz, hzX⟩
  obtain ⟨f1, -, f3, f4⟩ := hG.2 z (CapG.R_sub hzR)
  have e1 : W.org z = (T.capReg X x o y α β γ).org z := (hWs.org z hzR).trans (hs'.org z hzR).symm
  have e2 : W.dst z = (T.capReg X x o y α β γ).dst z :=
    (hWs.dst tR.2 hzR).trans (hs'.dst tR.2 hzR).symm
  have e3 : W.dm z = (T.capReg X x o y α β γ).dm z := (hWs.dm z hzR).trans (hs'.dm z hzR).symm
  have e4 : W.am z = (T.capReg X x o y α β γ).am z := (hWs.am z hzR).trans (hs'.am z hzR).symm
  refine ⟨?_, fun hl => absurd hl (MW.no_leaf z), ?_, ?_⟩
  rotate_left
  · rw [e1, e2, e3]
    exact fun h2 => (f3 h2).imp (fun h3 => h0 h3) fun h3 => h0 h3
  · rw [e1, e4]
    exact fun h2 => h0 (f4 h2)
  rcases f1 with f1 | f1
  · exact Or.inl (P.hit_W hWs hzR h0 f1)
  have eT : T.lk = S.lk := hT.lk
  have wtri : W.tri z = T.tri z := hWs.tri tR.2 hzR
  have ctri := P.tri_R (α := α) (β := β) (γ := γ) hzR
  have zW : z ∈ W.A := hz
  -- `q` is a side of the triangle of `z` at the link of `x` or `y`
  have via : ∀ q, q ∈ T.tri z →
      ((T.capReg X x o y α β γ).Leans G₀ q → W.Hit G q ∨ W.Leans G q) →
      W.Hit G z ∨ W.Leans G z := by
    intro q hq h2
    have h3 : q ∈ (T.capReg X x o y α β γ).tri z := by rwa [ctri]
    have h4 : q ∈ W.tri z := by rwa [wtri]
    have h5 : z ∈ W.tri q := hWg.mem_tri_symm zW h4
    have h6 := hWg.tri_sub zW h4
    exact (h2 (f1.turn hC (CapG.R_sub hzR) h3)).imp (fun h7 => h7.turn hWg h6 h5)
      fun h7 => h7.turn hWg h6 h5
  by_cases cx : S.lk x ∈ T.tri z
  · exact via _ cx kx
  by_cases cy : S.lk y ∈ T.tri z
  · exact via _ cy ky
  have back : ∀ u ∈ T.tri z, (T.capReg X x o y α β γ).Link u → T.lk u ∈ T.A \ X := by
    intro u hu hl
    by_contra hc
    rcases P.lk_E hl (tR.tri_sub hzR hu) hc with e | e
    · exact cx (by rw [← eT, ← e]; exact hu)
    · exact cy (by rw [← eT, ← e]; exact hu)
  refine Or.inr ?_
  rcases f1 with ⟨u, hu, hf1, hh⟩ | ⟨u, hu, m1, m2, h2, h3⟩
  · rw [ctri] at hu
    have huR := tR.tri_sub hzR hu
    have h2 := back u hu hf1.1
    refine Or.inl ⟨u, by rwa [wtri], P.flp_W hWA hWs hWg huR h2 hf1, ?_⟩
    rw [hWs.lk _ huR]
    exact P.hit_W hWs h2 h0 hh
  · rw [ctri] at hu
    have huR := tR.tri_sub hzR hu
    have hw : T.pv u ∈ T.tri z := by
      rw [← P.h.tri_eq (tR.1 hzR) hu]
      exact Reg.pv_mem_tri
    have hwR := tR.tri_sub hzR hw
    have erot : (T.capReg X x o y α β γ).rot u = T.lk (T.pv u) := by
      change T.lk ((T.capReg X x o y α β γ).pv u) = _
      rw [hs'.pv tR.2 huR]
    have erotW : W.rot u = T.lk (T.pv u) := by
      change W.lk (W.pv u) = _
      rw [hWs.pv tR.2 huR, hWs.lk _ hwR]
    rw [erot] at m2 h3
    have llw : T.lk (T.lk (T.pv u)) = T.pv u := P.h.lk2 _ (tR.1 hwR)
    have hlw : (T.capReg X x o y α β γ).Link (T.pv u) := by
      have := m2.1.symm hC
      rwa [show (T.capReg X x o y α β γ).lk (T.lk (T.pv u)) = T.pv u from llw] at this
    have k1 := back u hu m1.1
    have k2 := back _ hw hlw
    refine Or.inr ⟨u, by rwa [wtri], P.mk_W hWA hWs huR k1 m1, ?_, ?_, ?_⟩
    · rw [erotW]
      exact P.mk_W hWA hWs k2 (by rwa [llw]) m2
    · rw [hWs.lk _ huR]
      exact P.hit_W hWs k1 h0 h2
    · rw [erotW]
      exact P.hit_W hWs k2 h0 h3

end Glue

/-- **The end of the proof when only `x'` or only `y'` lies in `G₀`.** By `hx`, the triangle of
the rest
behind `x` is hit by `G`, or the triangle of `X` at this link is hit by `G₁`; `hy` is the same for
`y`. The
flips in `X` do not change `E_x` and `E_y`. So `CapOf.lean_x` and `CapOf.lean_y` apply, and
`CapOf.finish`
gives a contradiction -/
theorem CapOf.glue (Q : CapOf r S d k X x y κ c₁ c₂ o α β γ) (hT : Reach r d S T)
    (hTs : Same X S T) (_hTX : T.TSet X) (hG : (T.capReg X x o y α β γ).Good G₀ d)
    (hU : S.Inside r d X U) (hUt : Same (S.tri x ∪ S.tri y) S U)
    (hf : ∀ z ∈ X, (U.res X).Fed G₁ z) (h0 : G₀ ⊆ G) (h1 : G₁ ⊆ G) (hk : G.card ≤ k)
    (hx : S.org x ∈ G ∨ S.dst x ∈ G ∨ U.Hit G₁ x)
    (hy : S.org x ∈ G ∨ S.org y ∈ G ∨ U.Hit G₁ y) : False := by
  obtain ⟨W, hW, hWs, hUW⟩ := Q.join hT hTs hU
  have H := Q.H
  have hts := hU.ts
  have hsub : S.tri x ∪ S.tri y ⊆ X :=
    Finset.union_subset (H.ts.tri_sub H.x_mem.1) (H.ts.tri_sub H.y_mem.1)
  have hWt : Same (S.tri x ∪ S.tri y) S W := hUt.trans (hUW.mono hsub)
  have over : ∀ z ∈ X, U.Hit G₁ z → W.Hit G z := by
    intro z hz h2
    have h3 : (U.res X).Hit G₁ z := h2
    have h4 : (W.res X).Hit G₁ z := (Twin.of_same hUW hts).hit_imp hz h3
    exact Hit.mono h1 h4
  refine Q.finish hT hTs hW hWs hUW hts hG hf h0 h1 hk (fun hl => ?_) fun hl => ?_
  · rcases hx with hx | hx | hx
    · exact Or.inl (Q.hit_x hT hTs hWs (Or.inl hx))
    · exact Or.inl (Q.hit_x hT hTs hWs (Or.inr hx))
    · exact Q.lean_x hT hTs hW hWs hWt hl h0 (over _ H.x_mem.1 hx)
  · rcases hy with hy | hy | hy
    · exact Or.inl (Q.hit_y hT hTs hWs (Or.inl hy))
    · exact Or.inl (Q.hit_y hT hTs hWs (Or.inr hy))
    · exact Q.lean_y hT hTs hW hWs hWt hl h0 (over _ H.y_mem.1 hy)

/-- **The end of the proof when at least two of `p`, `x'`, `y'` lie in `G₀`**: each of the two
links has an
end in `G`. So the triangles of the rest behind them are hit, and the flips in `X` may change
`E_x` and
`E_y` -/
theorem CapOf.glue_two (Q : CapOf r S d k X x y κ c₁ c₂ o α β γ) (hT : Reach r d S T)
    (hTs : Same X S T) (_hTX : T.TSet X) (hG : (T.capReg X x o y α β γ).Good G₀ d)
    (hU : S.Inside r d X U) (hf : ∀ z ∈ X, (U.res X).Fed G₁ z)
    (h0 : G₀ ⊆ G) (h1 : G₁ ⊆ G) (hk : G.card ≤ k)
    (hx : S.org x ∈ G ∨ S.dst x ∈ G) (hy : S.org x ∈ G ∨ S.org y ∈ G) : False := by
  obtain ⟨W, hW, hWs, hUW⟩ := Q.join hT hTs hU
  exact Q.finish hT hTs hW hWs hUW hU.ts hG hf h0 h1 hk
    (fun _ => Or.inl (Q.hit_x hT hTs hWs hx)) fun _ => Or.inl (Q.hit_y hT hTs hWs hy)

end Reg
end VertexGuards
