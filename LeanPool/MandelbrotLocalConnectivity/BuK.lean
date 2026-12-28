/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuI

/-! # True arcs, III: the sheets of a chain in the disk of the bush

`B : Bush …` = the bush `X = Bsh c p m 1` with the filled cover `σ`; `g` = the lift of the disk
`ODk` around `X` to the disk of `X` (`exists_g`); `gs j` = the lift of the sheet `F ^ j (shp z)`,
`shp z` = the point of angle `t + re z` and potential `im z`.
`gs_facts`: the sheet `j` is in the lift of `WDk j`, so `Shl.ends` applies, and it ends in the
hole `j` on every ray that lands at the base point of the hole `0`. -/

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

section chain
variable {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- the width of the sheet that covers the sector after `m` steps -/
def w₁ (n : ℕ → ℕ) (N : ℕ) (t t' : ℕ → ℝ) : ℝ := (t' (N + 1) - t (N + 1)) / 2 ^ n (N + 1)
/-- The potential threshold reciprocal to two raised to the next period. -/
def H₁ (n : ℕ → ℕ) (N : ℕ) : ℝ := 1 / 2 ^ n (N + 1)

lemma H₁_pos : 0 < H₁ n N := by rw [H₁]; positivity

variable (C : Chain c (N + 2) n t t' ρ y) {q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q)
include C

omit [NeZero q] in
lemma w₁_pos : 0 < w₁ n N t t' := by
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 1) (by omega) (by omega)
  exact div_pos (sub_pos.2 L.A.C.lt) (by positivity)

omit [NeZero q] in
lemma iter_v (j : ℕ) : (f c)^[n (N + 1) * j] (y (N + 2)) = y (N + 2) := by
  obtain ⟨y', K, S⟩ := exists_nst C
  exact (S.eq_iff (by omega) (n (N + 1) * j) 0).2 (by simp)

include hq in
/-- the base point of the hole `j` -/
lemma hole_pt {j : ℕ} (hj : j ≤ q) :
    (f c)^[n N * j] (y (N + 2)) = cu c (n (N + 2)) (y (N + 2)) (kap (n N) 1 (j : ZMod q)) :=
  by
  have h1 := cu_iter (c := c) (n (N + 2)) (y (N + 2)) 1 (n N * j)
  rw [(cu_one C).2] at h1
  rcases hj.eq_or_lt with rfl | h
  · have := iter_v C 1
    rw [mul_one, hq] at this
    rw [this, kap, ZMod.natCast_self, ZMod.val_zero, mul_zero, add_zero, (cu_one C).2]
  · rw [h1, kap, ZMod.val_natCast, Nat.mod_eq_of_lt h]

variable {K : ℝ} {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ} {PX : ℂ → ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a : ℂ} {ι e : ℂ → ℂ}
  (B :
    Bush K c (n N) (n (N + 1)) (n (N + 2)) 1 (cu c (n (N + 1)) (y (N + 1)) 1) q X' σ E hX PX
      h P h₀ P₀ u v a ι e)

omit C in
/-- the lift of the disk around the bush -/
structure Gl (c : ℂ) (n : ℕ → ℕ) (N : ℕ) (t : ℕ → ℝ) (y : ℕ → ℂ) (X' : Set ℂ)
    (σ g : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ g (ODk c n N t y)
  opn : IsOpen (ODk c n N t y)
  maps : MapsTo g (ODk c n N t y) (ball 0 1)
  inj : InjOn g (ODk c n N t y)
  eq : ∀ x ∈ ODk c n N t y, σ (g x) = x
  bush : ∀ x ∈ Bsh c (n N) (n (N + 1)) 1, g x ∈ X'
  back : ∀ x ∈ X', g (σ x) = x
  zero : g (y (N + 1)) = 0

include B

theorem exists_g : ∃ g, Gl c n N t y X' σ g :=
  by
  have O := o_nd C
  obtain ⟨g, g1, g2, g3, g4, g5⟩ :=
    Fl.lift_disk B.fill O.opn O.conn O.bdd O.hull (x_sub_o C) o_sub_om (o_lit C)
  have hb : ∀ x ∈ X', g (σ x) = x := fun x hx =>
    by
    have h1 : σ x ∈ Bsh c (n N) (n (N + 1)) 1 := B.fill.img ▸ mem_image_of_mem σ hx
    exact B.inj (Or.inl (g5 h1)) (Or.inl hx) (g4 _ (x_sub_o C h1))
  refine ⟨g, g1, O.opn, g2, g3, g4, g5, hb, ?_⟩
  have := hb 0 B.wd.zero
  rwa [B.cusp, (cu_one C).1] at this

variable {g : ℂ → ℂ} (G : Gl c n N t y X' σ g)
include G

omit C B [NeZero q] in
lemma Gl.nd (hσ : DifferentiableOn ℂ σ (ball 0 1)) {W : Set ℂ} (hW : Nd W)
    (hs : W ⊆ ODk c n N t y) : Nd (g '' W) :=
  by
  have gm : g '' W ⊆ ball 0 1 := image_subset_iff.2 fun x hx => G.maps (hs hx)
  obtain ⟨-, h1, -⟩ := Fl.exists_inv hW.opn (G.holo.mono hs) (G.inj.mono hs)
  exact
    ⟨h1, hW.conn.image _ (G.holo.continuousOn.mono hs), isBounded_ball.subset gm,
      MLC.Lev.sc_img hW.sc (G.holo.continuousOn.mono hs) (hσ.continuousOn.mono gm)
        fun z hz => G.eq z (hs hz)⟩

include hq

end chain

end MLC.Bus
