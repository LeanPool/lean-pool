/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.CapBack

/-! # Going back: the two triangles behind the links

Lemma 10.3(b) at `x'` and at `y'`. The first part of the file is stated for a complex `S` in which
the flips in the rest have been done already, and for a complex `W` that agrees with `S` on the
rest.

One case is shorter than in the paper. Two links of the triangle behind `x` cannot both be reflex
at `x'`,
because the rest has less than 180 degrees there. So in (S2) their common vertex is `p`. The same
holds at
`y'`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S T U W T₀ : Reg D V} {d x y o z u : D} {k : ℕ}
  {X : Finset D} {κ : Gate D} {c₁ c₂ v : V} {α β γ : ℝ} {G G₀ G₁ : Finset V} {ln : V → ℕ} {i₀ : ℕ}

namespace CapG
variable (P : S.CapG X x o y)
include P

theorem lk_lk_x : S.lk (S.lk x) = x := P.h.lk2 _ P.x_mem.2.1.1
theorem lk_lk_y : S.lk (S.lk y) = y := P.h.lk2 _ P.y_mem.2.1.1

/-- the only links between the rest and `E` -/
theorem lk_E (hl : (S.capReg X x o y α β γ).Link u) (hu : u ∈ S.A \ X) (h1 : S.lk u ∉ S.A \ X) :
    u = S.lk x ∨ u = S.lk y := by
  have huA := (Finset.mem_sdiff.1 hu).1
  have h2 : (S.capReg X x o y α β γ).Link (S.lk u) := hl.symm P.glued
  have e : S.lk (S.lk u) = u := P.h.lk2 _ huA
  rcases (P.link_iff.1 h2).2 with h3 | h3 | h3
  · exact absurd h3 h1
  · exact Or.inl (by rw [← h3, e])
  · exact Or.inr (by rw [← h3, e])

theorem mk_x (h1 : (S.capReg X x o y α β γ).Mk x) : 1 ≤ α + S.ang (S.nx (S.lk x)) := by
  have h2 := h1.2
  have hs := P.same (α := α) (β := β) (γ := γ)
  have e : (S.capReg X x o y α β γ).lk x = S.lk x := rfl
  rwa [e, hs.nx _ P.x_mem.2.2, hs.ang _ (P.tR.2 _ P.x_mem.2.2), ang_x] at h2

theorem mk_x' (h1 : (S.capReg X x o y α β γ).Mk (S.lk x)) : 1 ≤ S.ang (S.lk x) + β := by
  have h2 := h1.2
  have hs := P.same (α := α) (β := β) (γ := γ)
  have e : (S.capReg X x o y α β γ).lk (S.lk x) = x := P.lk_lk_x
  rwa [e, hs.ang _ P.x_mem.2.2, nx_x, P.ang_o] at h2

theorem mk_y (h1 : (S.capReg X x o y α β γ).Mk y) : 1 ≤ γ + S.ang (S.nx (S.lk y)) := by
  have h2 := h1.2
  have hs := P.same (α := α) (β := β) (γ := γ)
  have e : (S.capReg X x o y α β γ).lk y = S.lk y := rfl
  rwa [e, hs.nx _ P.y_mem.2.2, hs.ang _ (P.tR.2 _ P.y_mem.2.2), P.ang_y] at h2

theorem mk_y' (h1 : (S.capReg X x o y α β γ).Mk (S.lk y)) : 1 ≤ S.ang (S.lk y) + α := by
  have h2 := h1.2
  have hs := P.same (α := α) (β := β) (γ := γ)
  have e : (S.capReg X x o y α β γ).lk (S.lk y) = y := P.lk_lk_y
  rwa [e, hs.ang _ P.y_mem.2.2, P.nx_y, ang_x] at h2

/-- if `E` is hit, one of its vertices `p`, `x'`, `y'` lies in `G` -/
theorem hit_E (hz : z = x ∨ z = o ∨ z = y) (h1 : (S.capReg X x o y α β γ).Hit G z) :
    S.org x ∈ G ∨ S.dst x ∈ G ∨ S.org y ∈ G := by
  obtain ⟨w, hw, h2⟩ := h1
  rw [P.tri_E hz] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · rw [P.org_x] at h2
    exact Or.inl h2
  · rw [org_o] at h2
    exact Or.inr (Or.inl h2)
  · rw [P.org_y] at h2
    exact Or.inr (Or.inr h2)

/-! ### From the complex with `E` to `W` -/
section over
variable (hWA : W.A = S.A) (hs : Same (S.A \ X) S W)
include hWA hs

omit hWA in
theorem to_W : Twin ((S.capReg X x o y α β γ).res (S.A \ X)) (W.res (S.A \ X)) :=
  P.twin_R.symm.trans (Twin.of_same hs P.tR)

omit P hs in
theorem sub_W : S.A \ X ⊆ W.A := by
  rw [hWA]
  exact Finset.sdiff_subset

omit hWA in
theorem hit_W (hz : z ∈ S.A \ X) (h0 : G₀ ⊆ G) (h1 : (S.capReg X x o y α β γ).Hit G₀ z) :
    W.Hit G z := by
  have h2 : ((S.capReg X x o y α β γ).res (S.A \ X)).Hit G₀ z := h1
  have h3 : (W.res (S.A \ X)).Hit G₀ z := (P.to_W hs).hit_imp hz h2
  exact Hit.mono h0 h3

theorem mk_W (hz : z ∈ S.A \ X) (hz' : S.lk z ∈ S.A \ X)
    (h1 : (S.capReg X x o y α β γ).Mk z) : W.Mk z := by
  have h2 : ((S.capReg X x o y α β γ).res (S.A \ X)).Mk z :=
    ⟨(link_res R_sub).2 ⟨hz, h1.1, hz'⟩, h1.2⟩
  exact Mk.lift (sub_W hWA) ((P.to_W hs).mk_imp h2)

theorem flp_W (hWg : W.Glued) (hz : z ∈ S.A \ X) (hz' : S.lk z ∈ S.A \ X)
    (h1 : (S.capReg X x o y α β γ).Flp z) : W.Flp z :=
  Flp.lift hWg (sub_W hWA) ((P.to_W hs).flp_imp (Flp.res R_sub hz hz' h1))

/-- if the triangles of the rest behind `x` and `y` are the same, it has the vertices `p`, `x'`,
`y'`, so it
is hit. The paper shows that this case does not occur -/
theorem hit_both (hWg : W.Glued) (h1 : S.lk y ∈ S.tri (S.lk x))
    (h2 : S.org x ∈ G ∨ S.dst x ∈ G ∨ S.org y ∈ G) : W.Hit G (S.lk x) ∧ W.Hit G (S.lk y) := by
  have xR := P.x_mem.2.2
  have yR := P.y_mem.2.2
  have hyW : S.lk y ∈ W.tri (S.lk x) := by rwa [hs.tri P.tR.2 xR]
  have xA := sub_W hWA xR
  have e : W.tri (S.lk y) = W.tri (S.lk x) := hWg.tri_eq xA hyW
  have key : W.Hit G (S.lk x) := by
    rcases h2 with h2 | h2 | h2
    · refine ⟨S.lk y, hyW, ?_⟩
      rwa [hs.org _ yR, P.h.org_lk P.y_mem.2.1, P.at_p]
    · refine ⟨S.lk x, Reg.mem_tri_self, ?_⟩
      rwa [hs.org _ xR, P.h.org_lk P.x_mem.2.1]
    · refine ⟨W.nx (S.lk y), by rw [← e]; exact Reg.nx_mem_tri, ?_⟩
      have h3 : W.dst (S.lk y) = S.org y := by
        rw [hs.dst P.tR.2 yR]
        exact P.h.dst_lk P.y_mem.2.1
      change W.dst (S.lk y) ∈ G
      rwa [h3]
  refine ⟨key, ?_⟩
  obtain ⟨w, hw, h3⟩ := key
  exact ⟨w, by rw [e]; exact hw, h3⟩

variable (hP : S.Piece ln i₀) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1)
include hP hα hβ hγ hsum

omit hα hβ in
/-- Lemma 10.3(b) at `x'`, after the flips in the rest: if the triangle behind `x` is supported in
the complex with `E`, and the triangle of `x` is hit in `W`, then the triangle behind `x` is hit
or supported
in `W` -/
theorem lean_x (hWg : W.Glued) (rx : (S.res (S.A \ X)).tot (S.dst x) < 1)
    (g1 : ¬ (S.capReg X x o y α β γ).Mk x → ¬ W.Mk x)
    (g2 : ¬ (S.capReg X x o y α β γ).Mk (S.lk x) → ¬ W.Mk (S.lk x))
    (hl : (S.capReg X x o y α β γ).Leans G₀ (S.lk x)) (h0 : G₀ ⊆ G) (hE : W.Hit G x) :
    W.Hit G (S.lk x) ∨ W.Leans G (S.lk x) := by
  have h := P.h
  have tR := P.tR
  have xR := P.x_mem.2.2
  have xA := tR.1 xR
  have hs' := P.same (α := α) (β := β) (γ := γ)
  have llx := P.lk_lk_x
  have hWl : W.lk (S.lk x) = x := (hs.lk _ xR).trans llx
  have wtri : W.tri (S.lk x) = S.tri (S.lk x) := hs.tri tR.2 xR
  have hLW : W.Link (S.lk x) := by
    refine ⟨sub_W hWA xR, ?_, ?_⟩
    · rw [hWl, hWA]
      exact P.x_mem.2.1.1
    · rw [hWl]
      exact fun e => (Finset.mem_sdiff.1 xR).2 (e ▸ P.x_mem.1)
  -- when the link of `x` is flippable in `W`
  have flpx : ¬ (S.capReg X x o y α β γ).Mk (S.lk x) → ¬ W.Mk x → W.Flp (S.lk x) :=
    fun a b => ⟨hLW, g2 a, by rwa [hWl]⟩
  rcases hl with ⟨u, hu, hf, hh⟩ | ⟨u, hu, m1, m2, h1, h2⟩
  · rw [P.tri_R xR] at hu
    have huR := tR.tri_sub xR hu
    by_cases hlu : S.lk u ∈ S.A \ X
    · refine Or.inr (Or.inl ⟨u, by rwa [wtri], P.flp_W hWA hs hWg huR hlu hf, ?_⟩)
      rw [hs.lk _ huR]
      exact P.hit_W hs hlu h0 hh
    · rcases P.lk_E hf.1 huR hlu with rfl | rfl
      · have hf2 : ¬ (S.capReg X x o y α β γ).Mk x := by
          have := hf.2.2
          rwa [show (S.capReg X x o y α β γ).lk (S.lk x) = x from llx] at this
        refine Or.inr (Or.inl ⟨_, by rwa [wtri], flpx hf.2.1 (g1 hf2), ?_⟩)
        rwa [hWl]
      · have hh' : (S.capReg X x o y α β γ).Hit G₀ y := by
          rwa [show (S.capReg X x o y α β γ).lk (S.lk y) = y from P.lk_lk_y] at hh
        refine Or.inl (P.hit_both hWA hs hWg hu ?_).1
        rcases P.hit_E (Or.inr (Or.inr rfl)) hh' with h3 | h3 | h3
        · exact Or.inl (h0 h3)
        · exact Or.inr (Or.inl (h0 h3))
        · exact Or.inr (Or.inr (h0 h3))
  · rw [P.tri_R xR] at hu
    have huR := tR.tri_sub xR hu
    have huA := tR.1 huR
    have hwR : S.pv u ∈ S.A \ X := tR.pv_mem huR
    have hw : S.pv u ∈ S.tri (S.lk x) := by
      rw [← h.tri_eq xA hu]
      exact Reg.pv_mem_tri
    have erot : (S.capReg X x o y α β γ).rot u = S.lk (S.pv u) := by
      change S.lk ((S.capReg X x o y α β γ).pv u) = _
      rw [hs'.pv tR.2 huR]
    have erotW : W.rot u = S.lk (S.pv u) := by
      change W.lk (W.pv u) = _
      rw [hs.pv tR.2 huR, hs.lk _ hwR]
    rw [erot] at m2 h2
    have hlw : (S.capReg X x o y α β γ).Link (S.pv u) := by
      have := m2.1.symm P.glued
      rwa [show (S.capReg X x o y α β γ).lk (S.lk (S.pv u)) = S.pv u from
        h.lk2 _ (tR.1 hwR)] at this
    have sameT : S.lk y ∈ S.tri (S.lk x) → (S.capReg X x o y α β γ).Hit G₀ y →
        W.Hit G (S.lk x) := fun a b => by
      refine (P.hit_both hWA hs hWg a ?_).1
      rcases P.hit_E (Or.inr (Or.inr rfl)) b with h3 | h3 | h3
      · exact Or.inl (h0 h3)
      · exact Or.inr (Or.inl (h0 h3))
      · exact Or.inr (Or.inr (h0 h3))
    by_cases c1 : u = S.lk y
    · refine Or.inl (sameT (c1 ▸ hu) ?_)
      rwa [c1, show (S.capReg X x o y α β γ).lk (S.lk y) = y from P.lk_lk_y] at h1
    by_cases c2 : S.pv u = S.lk y
    · refine Or.inl (sameT (c2 ▸ hw) ?_)
      rwa [c2, P.lk_lk_y] at h2
    by_cases c3 : u = S.lk x
    · -- both links are reflex at `x'`: their angles would be too large for the rest
      exfalso
      have c4 : S.pv u ≠ S.lk x := fun e => h.pv_ne huA (e.trans c3.symm)
      have hlwR : S.lk (S.pv u) ∈ S.A \ X := by
        by_contra hc
        rcases P.lk_E hlw hwR hc with e | e
        · exact c4 e
        · exact c2 e
      have hSl : S.Link (S.pv u) := (P.link_R hwR).1 hlw
      have h3 := m2.2
      rw [show (S.capReg X x o y α β γ).lk (S.lk (S.pv u)) = S.pv u from h.lk2 _ (tR.1 hwR),
        hs'.nx _ hwR, h.nx_pv huA, hs'.ang _ hlwR, hs'.ang _ huR] at h3
      have hne : S.lk (S.pv u) ≠ u := by
        intro e
        refine hP.lk_not_mem_tri hSl ?_
        rw [h.tri_pv huA, e]
        exact Reg.mem_tri_self
      have o1 : S.org (S.lk (S.pv u)) = S.dst x := by
        rw [h.org_lk hSl, h.dst_pv huA, c3, h.org_lk P.x_mem.2.1]
      have o2 : S.org u = S.dst x := by rw [c3, h.org_lk P.x_mem.2.1]
      have h4 : S.ang (S.lk (S.pv u)) + S.ang u ≤ (S.res (S.A \ X)).tot (S.dst x) := by
        rw [tot_outs, ← Finset.sum_pair (f := S.ang) hne]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
          fun w hw _ => (hP.pos w (tR.1 (mem_outs.1 hw).1)).le
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact mem_outs.2 ⟨hlwR, o1⟩
        · rw [Finset.mem_singleton.1 hw]
          exact mem_outs.2 ⟨huR, o2⟩
      linarith
    have hluR : S.lk u ∈ S.A \ X := by
      by_contra hc
      rcases P.lk_E m1.1 huR hc with e | e
      · exact c3 e
      · exact c1 e
    have a1 := P.mk_W hWA hs huR hluR m1
    have a2 : W.Hit G (W.lk u) := by
      rw [hs.lk _ huR]
      exact P.hit_W hs hluR h0 h1
    by_cases c4 : S.pv u = S.lk x
    · -- both links are reflex at `p`
      rw [c4, llx] at m2 erotW
      by_cases hm : W.Mk x
      · exact Or.inr (Or.inr ⟨u, by rwa [wtri], a1, by rwa [erotW], a2, by rwa [erotW]⟩)
      · refine Or.inr (Or.inl ⟨_, Reg.mem_tri_self, flpx (fun hc => ?_) hm, by rwa [hWl]⟩)
        have b1 := P.mk_x m2
        have b2 := P.mk_x' hc
        have b3 := hP.sum1 _ xA
        have b4 := hP.pos _ (h.pvA xA)
        linarith
    · have hlwR : S.lk (S.pv u) ∈ S.A \ X := by
        by_contra hc
        rcases P.lk_E hlw hwR hc with e | e
        · exact c4 e
        · exact c2 e
      refine Or.inr (Or.inr ⟨u, by rwa [wtri], a1, ?_, a2, ?_⟩)
      · rw [erotW]
        refine P.mk_W hWA hs hlwR ?_ m2
        rwa [h.lk2 _ (tR.1 hwR)]
      · rw [erotW]
        exact P.hit_W hs hlwR h0 h2

omit hα hγ in
/-- Lemma 10.3(b) at `y'`, after the flips in the rest -/
theorem lean_y (hWg : W.Glued) (ry : (S.res (S.A \ X)).tot (S.org y) < 1)
    (g1 : ¬ (S.capReg X x o y α β γ).Mk y → ¬ W.Mk y)
    (g2 : ¬ (S.capReg X x o y α β γ).Mk (S.lk y) → ¬ W.Mk (S.lk y))
    (hl : (S.capReg X x o y α β γ).Leans G₀ (S.lk y)) (h0 : G₀ ⊆ G) (hE : W.Hit G y) :
    W.Hit G (S.lk y) ∨ W.Leans G (S.lk y) := by
  have h := P.h
  have tR := P.tR
  have xR := P.x_mem.2.2
  have yR := P.y_mem.2.2
  have yA := tR.1 yR
  have hs' := P.same (α := α) (β := β) (γ := γ)
  have lly := P.lk_lk_y
  have hWl : W.lk (S.lk y) = y := (hs.lk _ yR).trans lly
  have wtri : W.tri (S.lk y) = S.tri (S.lk y) := hs.tri tR.2 yR
  have hLW : W.Link (S.lk y) := by
    refine ⟨sub_W hWA yR, ?_, ?_⟩
    · rw [hWl, hWA]
      exact P.y_mem.2.1.1
    · rw [hWl]
      exact fun e => (Finset.mem_sdiff.1 yR).2 (e ▸ P.y_mem.1)
  have flpy : ¬ W.Mk (S.lk y) → ¬ (S.capReg X x o y α β γ).Mk y → W.Flp (S.lk y) :=
    fun a b => ⟨hLW, a, by rw [hWl]; exact g1 b⟩
  have sameT : S.lk x ∈ S.tri (S.lk y) → (S.capReg X x o y α β γ).Hit G₀ x →
      W.Hit G (S.lk y) := fun a b => by
    refine (P.hit_both hWA hs hWg (h.mem_tri_symm yA a) ?_).2
    rcases P.hit_E (Or.inl rfl) b with h3 | h3 | h3
    · exact Or.inl (h0 h3)
    · exact Or.inr (Or.inl (h0 h3))
    · exact Or.inr (Or.inr (h0 h3))
  rcases hl with ⟨u, hu, hf, hh⟩ | ⟨u, hu, m1, m2, h1, h2⟩
  · rw [P.tri_R yR] at hu
    have huR := tR.tri_sub yR hu
    by_cases hlu : S.lk u ∈ S.A \ X
    · refine Or.inr (Or.inl ⟨u, by rwa [wtri], P.flp_W hWA hs hWg huR hlu hf, ?_⟩)
      rw [hs.lk _ huR]
      exact P.hit_W hs hlu h0 hh
    · rcases P.lk_E hf.1 huR hlu with rfl | rfl
      · refine Or.inl (sameT hu ?_)
        rwa [show (S.capReg X x o y α β γ).lk (S.lk x) = x from P.lk_lk_x] at hh
      · have hf2 : ¬ (S.capReg X x o y α β γ).Mk y := by
          have := hf.2.2
          rwa [show (S.capReg X x o y α β γ).lk (S.lk y) = y from lly] at this
        refine Or.inr (Or.inl ⟨_, by rwa [wtri], flpy (g2 hf.2.1) hf2, ?_⟩)
        rwa [hWl]
  · rw [P.tri_R yR] at hu
    have huR := tR.tri_sub yR hu
    have huA := tR.1 huR
    have hwR : S.pv u ∈ S.A \ X := tR.pv_mem huR
    have hw : S.pv u ∈ S.tri (S.lk y) := by
      rw [← h.tri_eq yA hu]
      exact Reg.pv_mem_tri
    have erot : (S.capReg X x o y α β γ).rot u = S.lk (S.pv u) := by
      change S.lk ((S.capReg X x o y α β γ).pv u) = _
      rw [hs'.pv tR.2 huR]
    have erotW : W.rot u = S.lk (S.pv u) := by
      change W.lk (W.pv u) = _
      rw [hs.pv tR.2 huR, hs.lk _ hwR]
    rw [erot] at m2 h2
    have hlw : (S.capReg X x o y α β γ).Link (S.pv u) := by
      have := m2.1.symm P.glued
      rwa [show (S.capReg X x o y α β γ).lk (S.lk (S.pv u)) = S.pv u from
        h.lk2 _ (tR.1 hwR)] at this
    by_cases c1 : u = S.lk x
    · refine Or.inl (sameT (c1 ▸ hu) ?_)
      rwa [c1, show (S.capReg X x o y α β γ).lk (S.lk x) = x from P.lk_lk_x] at h1
    by_cases c2 : S.pv u = S.lk x
    · refine Or.inl (sameT (c2 ▸ hw) ?_)
      rwa [c2, P.lk_lk_x] at h2
    by_cases c3 : S.pv u = S.lk y
    · -- both links are reflex at `y'`: their angles would be too large for the rest
      exfalso
      have c4 : u ≠ S.lk y := fun e => h.pv_ne huA (c3.trans e.symm)
      have hluR : S.lk u ∈ S.A \ X := by
        by_contra hc
        rcases P.lk_E m1.1 huR hc with e | e
        · exact c1 e
        · exact c4 e
      have hSl : S.Link u := (P.link_R huR).1 m1.1
      have h3 := m1.2
      have hnR := tR.2 _ hluR
      rw [show (S.capReg X x o y α β γ).lk u = S.lk u from rfl,
        hs'.nx _ hluR, hs'.ang _ huR, hs'.ang _ hnR] at h3
      have hne : u ≠ S.nx (S.lk u) := by
        intro e
        refine hP.lk_not_mem_tri hSl ?_
        have e2 : S.pv u = S.lk u := by rw [e, h.pv_nx (tR.1 hluR), ← e]
        rw [← e2]
        exact Reg.pv_mem_tri
      have o2 : S.org u = S.org y := by
        rw [← h.dst_pv huA, c3, h.dst_lk P.y_mem.2.1]
      have o1 : S.org (S.nx (S.lk u)) = S.org y := by
        rw [← o2]
        exact h.dst_lk hSl
      have h4 : S.ang u + S.ang (S.nx (S.lk u)) ≤ (S.res (S.A \ X)).tot (S.org y) := by
        rw [tot_outs, ← Finset.sum_pair (f := S.ang) hne]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
          fun w hw _ => (hP.pos w (tR.1 (mem_outs.1 hw).1)).le
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact mem_outs.2 ⟨huR, o2⟩
        · rw [Finset.mem_singleton.1 hw]
          exact mem_outs.2 ⟨hnR, o1⟩
      linarith
    have hlwR : S.lk (S.pv u) ∈ S.A \ X := by
      by_contra hc
      rcases P.lk_E hlw hwR hc with e | e
      · exact c2 e
      · exact c3 e
    have a1 : W.Mk (W.rot u) := by
      rw [erotW]
      refine P.mk_W hWA hs hlwR ?_ m2
      rwa [h.lk2 _ (tR.1 hwR)]
    have a2 : W.Hit G (W.rot u) := by
      rw [erotW]
      exact P.hit_W hs hlwR h0 h2
    by_cases c4 : u = S.lk y
    · -- both links are reflex at `p`
      subst c4
      by_cases hm : W.Mk (S.lk y)
      · exact Or.inr (Or.inr ⟨_, by rwa [wtri], hm, a1, by rwa [hWl], a2⟩)
      · refine Or.inr (Or.inl ⟨_, Reg.mem_tri_self, flpy hm fun hc => ?_, by rwa [hWl]⟩)
        have b1 := P.mk_y hc
        have b2 := P.mk_y' m1
        have b3 := hP.sum1 _ yA
        have b4 := hP.pos _ (h.pvA yA)
        linarith
    · have hluR : S.lk u ∈ S.A \ X := by
        by_contra hc
        rcases P.lk_E m1.1 huR hc with e | e
        · exact c1 e
        · exact c4 e
      refine Or.inr (Or.inr ⟨u, by rwa [wtri], P.mk_W hWA hs huR hluR m1, a1, ?_, a2⟩)
      rw [hs.lk _ huR]
      exact P.hit_W hs hluR h0 h1

end over
end CapG

section Back
variable (Q : CapOf r S d k X x y κ c₁ c₂ o α β γ) (hT : Reach r d S T) (hTs : Same X S T)
  (hW : Reach r d T W) (hWs : Same (S.A \ X) T W) (hWt : Same (S.tri x ∪ S.tri y) S W)
include Q hT hTs

omit hT hTs in
theorem CapOf.pos_ang : 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 := by
  refine ⟨?_, Q.ang.b0, Q.ang.g0, Q.ang.sum⟩
  rw [Q.ang.a0]
  obtain ⟨l1, i1, h1⟩ := Q.M.ok.part Q.H.ts (Q.H.connX Q.M)
  exact h1.tot_pos (x := x) Q.H.x_mem.1

/-- **Equation (10.3)**: flips outside `X` keep the angle of the rest at every vertex -/
theorem CapOf.rest_tot_eq (v : V) : (T.res (S.A \ X)).tot v = (S.res (S.A \ X)).tot v := by
  classical
  have h1 := hT.tot Q.M.ok v
  rw [tot_eq, tot_eq, Finset.sum_filter, Finset.sum_filter, hT.A, ← Finset.sum_sdiff Q.H.ts.1,
    ← Finset.sum_sdiff Q.H.ts.1] at h1
  have h2 : ∑ w ∈ X, (if T.org w = v then T.ang w else 0) =
      ∑ w ∈ X, if S.org w = v then S.ang w else 0 :=
    Finset.sum_congr rfl fun w hw => by rw [hTs.org w hw, hTs.ang w hw]
  rw [h2] at h1
  rw [tot_eq, tot_eq, Finset.sum_filter, Finset.sum_filter]
  exact add_right_cancel h1

include hW hWs hWt

/-- **Lemma 10.3(b) at `x'`**: if the triangle of the rest behind `x` is supported by `G₀` in the
complex with `E`, and `G` contains `G₀` and hits the triangle `E_x` in `W`, then the triangle
behind `x` is
hit or supported by `G` in `W` -/
theorem CapOf.lean_x (hl : (T.capReg X x o y α β γ).Leans G₀ (S.lk x)) (h0 : G₀ ⊆ G)
    (hE : W.Hit G x) : W.Hit G (S.lk x) ∨ W.Leans G (S.lk x) := by
  have P := Q.capG' hT hTs
  obtain ⟨g1, g2, -, -⟩ := Q.gate_mark hT hTs hW hWs hWt
  obtain ⟨ln, i₀, hP⟩ := hT.ok Q.M.ok
  obtain ⟨_, _, p3, p4⟩ := Q.pos_ang
  have rx := (Q.H.rest_lt Q.M Q.hj).1
  rw [← Q.rest_tot_eq hT hTs, ← hTs.dst Q.H.ts.2 Q.H.x_mem.1] at rx
  rw [← hT.lk] at g2 hl ⊢
  rw [← hT.A] at hWs rx
  exact P.lean_x hW.A hWs hP p3 p4 (hW.ok (hT.ok Q.M.ok)).glued rx g1 g2 hl h0 hE

/-- **Lemma 10.3(b) at `y'`** -/
theorem CapOf.lean_y (hl : (T.capReg X x o y α β γ).Leans G₀ (S.lk y)) (h0 : G₀ ⊆ G)
    (hE : W.Hit G y) : W.Hit G (S.lk y) ∨ W.Leans G (S.lk y) := by
  have P := Q.capG' hT hTs
  obtain ⟨-, -, g1, g2⟩ := Q.gate_mark hT hTs hW hWs hWt
  obtain ⟨ln, i₀, hP⟩ := hT.ok Q.M.ok
  obtain ⟨_, p2, _, p4⟩ := Q.pos_ang
  have ry := (Q.H.rest_lt Q.M Q.hj).2
  rw [← Q.rest_tot_eq hT hTs, ← hTs.org _ Q.H.y_mem.1] at ry
  rw [← hT.lk] at g2 hl ⊢
  rw [← hT.A] at hWs ry
  exact P.lean_y hW.A hWs hP p2 p4 (hW.ok (hT.ok Q.M.ok)).glued ry g1 g2 hl h0 hE

end Back

end Reg
end VertexGuards
