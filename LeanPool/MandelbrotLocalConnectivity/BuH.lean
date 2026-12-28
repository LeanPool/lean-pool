/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuG

/-! # Rounds, IV: all hypotheses of `rounds_arc` in one structure

`Rnds K b m`: one bush `X` with its `q` bushes `Y j`, their disks, and the chain of arcs. The
critical petal is `-1`, the arc number `i` goes to the hole `-i`:
`i = 0` is the last arc `F^q δ` (to the hole `0`), `i = 1` is `F^(q-1) δ` (to the critical hole
`-1`), …, `i = q` is `δ` itself (to the hole `0` again).
Fields: 1. the bush and its lift `G`; 2. the disks one level down (`Dsk`, `Link`, `PStep`); 3. the
points `γ`, `β` of the arcs; 4. the turn. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt

noncomputable section
namespace MLC.Bus

/-- The disk coordinates and paired access data for one full turn around a bush. -/
structure Rnds (K : ℝ) (b : ℕ) (m : ℝ) where
  /- 1. the bush `X` in its disk -/
  /-- The number of branches traversed in one full turn. -/
  q : ℕ
  [nz : NeZero q]
  /-- The larger bush in its disk coordinates. -/
  X : Set ℂ
  /-- The branches in the disk of the larger bush. -/
  Y : ZMod q → Set ℂ
  /-- The petals of the branches in the disk of the larger bush. -/
  Q : ZMod q → Set ℂ
  /-- The heights of the strips around the branches. -/
  h : ZMod q → ℝ
  /-- The covering maps from those strips to the branch annuli. -/
  P : ZMod q → ℂ → ℂ
  /-- The height of the distinguished initial covering strip. -/
  h₀ : ℝ
  /-- The covering map of the initial strip. -/
  P₀ : ℂ → ℂ
  /-- The projection of the covering disk of the larger bush. -/
  p : ℂ → ℂ
  /-- The height of the strip for the whole bush annulus. -/
  hX : ℝ
  /-- The covering map of the strip for the whole bush annulus. -/
  R : ℂ → ℂ
  /-- The disk map parameter for the return on the larger bush. -/
  v : ℂ
  /-- The lift of the base point in the larger bush. -/
  a : ℂ
  /-- The disk lift of the return map on the larger bush. -/
  ι : ℂ → ℂ
  /-- The return map in the larger bush coordinates. -/
  e : ℂ → ℂ
  hq : q ≤ b
  wd : Wd K X Y h P h₀ P₀ p hX R v a (-1) ι e
  ptl : Ptl X Y v (-1) ι Q
  /-- The disk map advancing the access marks on the larger bush. -/
  G : ℂ → ℂ
  /-- The disk map used to pair the lifts of the return at the base point. -/
  pr : ℂ → ℂ
  G_self : Self G
  G_zero : G 0 = 0
  pr_self : Self pr
  pr_zero : pr 0 = a
  G_eq :
    ∀ u,
      ‖u‖ < 1 →
        gg v (pr u) = p u ∧
          p (G u) =
            ι
              (pr u)
                /- 2. the disks of the bushes `Y j`; `ρX`, `ρ j` = the maps of the disks to the
                    plane, `F` = the dynamics -/
  /-- The normal-form disk data for each branch in its own coordinates. -/
  D : ZMod q → Dsk K
  D_le : ∀ j, (D j).q ≤ b
  /-- The projection of the disk of the larger bush into the plane. -/
  ρX : ℂ → ℂ
  /-- The projections of the disks of the branches into the plane. -/
  ρ : ZMod q → ℂ → ℂ
  /-- The planar dynamical map linking the branch disks. -/
  F : ℂ → ℂ
  F_diff : Differentiable ℂ F
  ρ_diff :
    ∀ j, DifferentiableOn ℂ (ρ j) (ball 0 1) ∧ ∀ x ∈ ball (0 : ℂ) 1, deriv (ρ j) x ≠ 0
  semi : ∀ x, ‖x‖ < 1 → ρX (gg v x) = F (ρX (ι x))
  /-- The coordinate changes between the two strip descriptions of a branch annulus. -/
  ξ : ZMod q → ℂ → ℂ
  link : ∀ j, Link ρX (P j) (h j) (D j) (ρ j) (ξ j)
  /-- The disk maps advancing the access marks in the branch disks. -/
  G' : ZMod q → ℂ → ℂ
  pstep : ∀ j, PStep (D (j + 1)) (D j) (G' j)
  semi' :
    ∀ j u,
      ‖u‖ < 1 →
        F (ρ j ((D j).p (G' j u))) =
          ρ (j + 1)
            ((D (j + 1)).p u)
              /- 3. the arcs: `γ i`, `β i` = one point near the end of the arc number `i`,
                  from both sides -/
  /-- The access marks in the disk of the larger bush. -/
  γ : ℕ → ℂ
  /-- The paired access marks in the disks of the branches. -/
  β : ℕ → ℂ
  γ_step : ∀ i < q, γ (i + 1) = G (γ i)
  β_step : ∀ i < q, β (i + 1) = G' (-((i + 1 : ℕ) : ZMod q)) (β i)
  syn :
    ∀ i ≤ q,
      ∃ A,
        CL Y Q h P p (-(i : ZMod q)) A ∧
          ∃ w ∈ S (h (-(i : ZMod q))),
            A w = γ i ∧
              (D (-(i : ZMod q))).R (ξ (-(i : ZMod q)) w) =
                (D (-(i : ZMod q))).p
                  (β i)
                    /- 4. the first arc and the turn -/
  /-- The initial access lift in the disk of the larger bush. -/
  A₀ : ℂ → ℂ
  /-- The initial access lift in the first branch disk. -/
  B₀ : ℂ → ℂ
  A₀_cl : CL Y Q h P p 0 A₀
  B₀_side : Side (D 0) (h 0) (ξ 0) B₀
  start : ∃ w ∈ S (h 0), A₀ w = γ 0 ∧ B₀ w = β 0
  turn :
    ∃ w ∈ S (h 0),
      A₀ w = γ q ∧
        ∃ y₀ ∈ ⋃ j, (D 0).Y j,
          ∃ N : ℂ → ℂ,
            DifferentiableOn ℂ N (ball 0 1) ∧
              (∀ u ∈ ball (0 : ℂ) 1, exp (N u) = (D 0).p u - y₀) ∧
                ‖N (β q) - N (B₀ w)‖ ≤ 2 * π * m

attribute [instance] Rnds.nz

/--
**the common marks**: for every arc of the cycle one point `y` at mid height of the annulus around
the next bush, with a bounded path to it from `0` in the class of the arc and from the base point
of the next bush
-/
theorem Rnds.mark (K : ℝ) (b : ℕ) (m : ℝ) (hK : 0 < K) (hm : 0 ≤ m) :
    ∃ C : ℝ,
      ∀ T : Rnds K b m,
        ∀ i ≤ T.q,
          ∃ A B : ℂ → ℂ,
            CL T.Y T.Q T.h T.P T.p (-(i : ZMod T.q)) A ∧
              Side (T.D (-(i : ZMod T.q))) (T.h (-(i : ZMod T.q))) (T.ξ (-(i : ZMod T.q)))
                  B ∧
                (∃ w ∈ S (T.h (-(i : ZMod T.q))), A w = T.γ i ∧ B w = T.β i) ∧
                  ∃ y : ℂ,
                    y.im = T.h (-(i : ZMod T.q)) / 2 ∧ dd 0 (A y) ≤ C ∧ dd 0 (B y) ≤ C :=
  by
  obtain ⟨C, hC⟩ := rounds_arc b K m hK hm
  refine ⟨C, fun T => ?_⟩
  have e0 : -((0 : ℕ) : ZMod T.q) = 0 := by simp
  exact
    hC T.q T.X T.Y T.Q T.h T.P T.h₀ T.P₀ T.p T.hX T.R T.v T.a (-1) T.ι T.e T.hq T.wd T.ptl
      T.G T.pr T.G_self T.G_zero T.pr_self T.pr_zero T.G_eq T.D T.D_le T.ρX T.F T.ρ T.ξ T.G'
      T.link T.semi (fun j => ⟨T.pstep j, T.semi' j⟩) T.F_diff T.ρ_diff
      (fun i => -(i : ZMod T.q)) T.γ T.β (fun i => by push_cast; ring)
      (fun i hi => ⟨T.γ_step i hi, T.β_step i hi⟩) T.syn T.A₀ T.B₀
      (by rw [e0]; exact T.A₀_cl) (by rw [e0]; exact T.B₀_side)
      (by rw [e0]; exact T.start) (by rw [e0]; exact T.turn)

end MLC.Bus
