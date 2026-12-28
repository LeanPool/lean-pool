/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuJ
public import LeanPool.MandelbrotLocalConnectivity.PtZC

/-! # True arcs, IV: the arcs in the disks one level down, and both sides together

* `Dk`: what is used about the disk `D j` with its map `σ'` to the plane (`IsDsk.dk`);
* `syn_low`: near the hole, the strip of `X` and the germ `β` in the disk of the hole are over the
  same point of the plane;
* `exists_acs_at`: the lift of the outer cover of `Y j` that belongs to an access, along a given
  curve over the access. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Pt MLC.Rg
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (Chain)
open MLC.PBw (Lit)
open MLC.Delay (Om)

noncomputable section
namespace MLC.Bus

/-- the map of the universal covering of the disk `D` to the plane -/
structure Dk {K : ℝ} (D : Dsk K) (σ : ℂ → ℂ) (v : ℂ) : Prop where
  holo : DifferentiableOn ℂ σ (ball 0 1)
  imm : ∀ x ∈ ball (0 : ℂ) 1, deriv σ x ≠ 0
  zero : σ 0 = v
  near :
    ∃ O,
      IsOpen O ∧
        (0 : ℂ) ∈ O ∧ InjOn σ O ∧ ∃ ε > 0, ∀ z ∈ S D.hX, D.hX - ε < z.im → D.R z ∈ O

lemma dk_of {K : ℝ} {c : ℂ} {p m m' i q : ℕ} {y : ℂ} {t : ℝ} [NeZero q] {σ : ℂ → ℂ}
    {D : Dsk K} (H : IsDsk c p m m' i y t q σ D) :
    Dk D σ (cu c m y i) ∧
      ∀ l : ZMod q, ∃ l₀ : ZMod D.r, RayG c σ (ang t p m i l) (D.κ l₀) :=
  by
  obtain ⟨X', E, hX, PX, h, P, h₀, P₀, u, v, a, ι, e, B, κ, o, s, h1, rfl⟩ := H
  refine ⟨⟨B.fill.holo, B.fill.imm, B.cusp, ?_⟩, fun l => ⟨l, h1 l⟩⟩
  obtain ⟨O, o1, o2, o3, o4⟩ := B.fill.near
  obtain ⟨ε, e0, e1⟩ := B.fill.e_low O o1 o2
  refine ⟨O, o1, o2 B.wd.zero, o4, ε, e0, fun z hz hz' => ?_⟩
  exact
    e1 _ (flip_mem hz)
      (by have : hX - ε < z.im := hz'; simp; linarith)

section
variable {K : ℝ} {D : Dsk K} {σ : ℂ → ℂ} {v : ℂ} (H : Dk D σ v)
include H

omit H in
lemma pD_maps : MapsTo D.p (ball 0 1) (ball 0 1) := fun _ hx => (D.wd.bd.univ.maps hx).1

/-- the composition is locally injective -/
lemma Dk.comp :
    DifferentiableOn ℂ (fun w => σ (D.p w)) (ball 0 1) ∧
      deriv (fun w => σ (D.p w)) 0 ≠ 0 ∧ σ (D.p 0) = v :=
  by
  have b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp := D.wd.bd.univ
  refine ⟨H.holo.comp hp.diff pD_maps, ?_, by rw [D.wd.base, H.zero]⟩
  have h1 :=
    (H.holo.differentiableAt (isOpen_ball.mem_nhds (pD_maps (D := D) b))).hasDerivAt.comp 0
      (hp.diff.differentiableAt (isOpen_ball.mem_nhds b)).hasDerivAt
  rw [show deriv (fun w => σ (D.p w)) 0 = _ from h1.deriv]
  exact mul_ne_zero (H.imm _ (pD_maps b)) (hp.deriv_ne 0 b)

omit H in
/-- a curve in the disk that tends to `0` -/
lemma Dk.p_tends {β : ℝ → ℂ} (hβ : Tendsto β (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => D.p (β s)) (𝓝[>] 0) (𝓝 0) :=
  by
  have :=
    (D.wd.bd.univ.diff.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.comp
      hβ
  rwa [D.wd.base] at this

/-- **both sides are over the same point** -/
theorem Dk.syn {ρX P u A ξ : ℂ → ℂ} {h : ℝ} (hl : Link ρX P h D σ ξ)
    (low : ∀ ε > 0, ∃ δ > 0, ∀ w ∈ S h, w.im < δ → D.hX - ε < (ξ w).im)
    (hA : ∀ w ∈ S h, u (A w) = P w) {γ r β : ℝ → ℂ}
    (h1 : ∀ ε > 0, ∀ᶠ s : ℝ in 𝓝[>] 0, γ s ∈ A '' (S h ∩ {z | z.im < ε}))
    (h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ρX (u (γ s)) = r s) (h3 : Tendsto β (𝓝[>] 0) (𝓝 0))
    (h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), σ (β s) = r s) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ w ∈ S h, A w = γ s ∧ D.R (ξ w) = β s :=
  by
  obtain ⟨O, o1, o2, o3, ε, e0, he⟩ := H.near
  obtain ⟨δ, d0, hd⟩ := low ε e0
  filter_upwards [h1 δ d0, h2, h3.eventually (o1.mem_nhds o2), h4] with s a1 a2 a3 a4
  obtain ⟨w, ⟨w1, w2⟩, w3⟩ := a1
  refine ⟨w, w1, w3, o3 (he _ (hl.maps w1) (hd w w1 w2)) a3 ?_⟩
  rw [← hl.proj w w1, ← hA w w1, w3, a2, a4]

/-- **the lift that belongs to an access**, along a curve `V` over the access -/
theorem Dk.acs {θ : ℝ} {c : ℂ} {l₀ : ZMod D.r} (hκ : RayG c σ θ (D.κ l₀)) {V : ℝ → ℂ}
    {δ : ℝ} (hδ : 0 < δ) (v1 : ContinuousOn V (Ioo 0 δ)) (v2 : MapsTo V (Ioo 0 δ) (S D.hX))
    (v3 : ∀ s ∈ Ioo 0 δ, σ (D.R (V s)) = Rb c θ s)
    (v4 : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), D.hX - ε < (V s).im) :
    ∃ lam, Acs D.p D.R D.hX (D.κ l₀) lam ∧ Tendsto (fun s => lam (V s)) (𝓝[>] 0) (𝓝 0) :=
  by
  have hp := D.wd.bd.univ
  obtain ⟨O, o1, o2, o3, ε, e0, he⟩ := H.near
  obtain ⟨k0, ε₁, e1, k1, k2⟩ := hκ
  have kt : Tendsto (D.κ l₀) (𝓝[>] 0) (𝓝 0) := by have := tends_of e1 k1; rwa [k0] at this
  obtain ⟨b, δ₁, d1, d2, b1, b2, b3⟩ :=
    lift_germ' hp.diff (hp.deriv_ne 0 (mem_ball_self one_pos)) e1
      (k1.mono Ioo_subset_Ico_self) (by rw [D.wd.base]; exact kt)
  obtain ⟨δ₂, d3, d4, hd⟩ :=
    ev_Ioo ((v4 ε e0).and (kt.eventually (o1.mem_nhds o2))) (lt_min hδ d1)
  have s1 : Ioo 0 δ₂ ⊆ Ioo 0 δ := Ioo_subset_Ioo_right (d4.trans (min_le_left _ _))
  have s2 : Ioo 0 δ₂ ⊆ Ioo 0 δ₁ := Ioo_subset_Ioo_right (d4.trans (min_le_right _ _))
  have key : ∀ s ∈ Ioo 0 δ₂, D.R (V s) = D.κ l₀ s := fun s hs =>
    o3 (he _ (v2 (s1 hs)) (hd s hs).1) (hd s hs).2
      (by rw [v3 s (s1 hs), (k2 s ⟨hs.1, (s2 hs).2.trans_le d2⟩).2])
  have hh : δ₂ / 2 ∈ Ioo 0 δ₂ := ⟨by positivity, by linarith⟩
  obtain ⟨lam, l1, l2, l3, l4⟩ :=
    exists_rl D.wd (v2 (s1 hh)) (b3 _ (s2 hh)).1 (by rw [(b3 _ (s2 hh)).2, key _ hh])
  have eq :=
    lift_eq (q := D.p) (isPreconnected_Ioo (a := (0 : ℝ)) (b := δ₂)) (b1.mono s2)
      (l1.continuousOn.comp (v1.mono s1) fun s hs => v2 (s1 hs))
      (fun s hs => hp.inj_near (b3 s (s2 hs)).1)
      (fun s hs => by
        rw [(b3 s (s2 hs)).2]
        exact ((l3 _ (v2 (s1 hs))).trans (key s hs)).symm)
      hh l4.symm
  have lt : Tendsto (fun s => lam (V s)) (𝓝[>] 0) (𝓝 0) :=
    b2.congr' (by filter_upwards [Ioo_mem_nhdsGT d3] with s hs using eq s hs)
  exact
    ⟨lam, ⟨l1, l2, l3, δ₂, d3, V, v1.mono s1, fun s hs => ⟨v2 (s1 hs), key s hs⟩, lt⟩, lt⟩
end

end MLC.Bus
