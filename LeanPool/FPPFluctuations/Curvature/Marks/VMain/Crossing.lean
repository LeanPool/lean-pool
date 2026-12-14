/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Choice
import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Fields
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Api
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A near-minimizing tube walk gives the prescribed crossing in part (a), pl:4619. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

variable {c : ℕ} (T : RunSetup c)

private theorem vmain_cost_eq_of_no_visit
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (hv : ¬ VisitsBox T.base.L (⋃ a ∈ T.choice, candidateBox T.base.t T.base.L T.base.i₀
       T.base.y₀ T.base.ℓ T.base.K a.1 a.2.1 T.base.w T.base.R) π) :
    T.base.cost T.field π = T.base.cost T.base.ω π := by
  apply tubes_cost_eq_of_darts T.base.μ T.base.t π
  intro d hd
  apply gluedField_apply_of_notMem
  intro a ha he
  let e := tubesDartEdge d
  let V := ⋃ a ∈ T.choice, candidateBox T.base.t T.base.L T.base.i₀
    T.base.y₀ T.base.ℓ T.base.K a.1 a.2.1 T.base.w T.base.R
  have he' : e ∈ edgesWithin T.base.L V :=
    ⟨he.1, fun z hz => mem_iUnion₂.mpr ⟨a, ha, he.2 z hz⟩⟩
  exact (hv ⟨d, hd, e, he', he.1, rfl, d.fst, Sym2.mem_mk_left _ _,
    Sym2.mem_mk_left _ _, he'.2 _ (Sym2.mem_mk_left _ _)⟩).elim

/-- Part (a) follows from the target cost bound and the all-vertex forcing estimate. -/
theorem vmain_crossing {H ε : ℝ} (hε : 0 < ε) (hεH : ε ≤ H - T.base.D)
    (hεδ : ε ≤ T.base.δ₀ / 10) (hδ : 0 < T.base.δ₀)
    (hfit : ∀ l, (T.tube l).Fits)
    (hsep : ∀ l l' : Fin c, l < l' → ∀ a ∈ Icc (0 : ℝ) T.base.α,
       T.base.δ₀ ≤ T.f l' a - T.f l a)
    (hQ : 0 < scaleR T.base.μ T.base.r T.base.t)
    (hPK : 0 ≤ T.base.PK) (hc₁ : 0 ≤ T.base.c₁)
    (hS : T.base.PK + T.base.D + ε < T.S)
    (hb : ∀ l, |T.b l| ≤ T.base.D)
    (hKQ : 0 < T.base.Qm T.base.K ∧ T.base.Qm T.base.K ≤ scaleR T.base.μ T.base.r T.base.t)
    (hcut : T.base.cut T.base.K = T.base.i₀ + T.base.ℓ)
    (hold : ChannelOldTests T.base.μ T.base.t T.base.L T.base.i₀ T.base.ℓ T.base.y₀ T.base.K
       T.base.D T.base.c₁ T.base.PK T.base.w T.base.R T.base.Qs T.base.Qm T.base.W T.base.ω)
    (hchoice : IsChannelChoice T.base.t T.base.L T.base.i₀ T.base.y₀ T.base.ℓ T.base.K
       T.base.w T.base.R T.base.W T.base.D T.choice)
    (l : Fin c)
    (hmin : (T.tube l).value (T.schedule l) T.base.K ≤
       ((T.target l + ε / 2 * scaleR T.base.μ T.base.r T.base.t : ℝ) : EReal))
    (hforce : ∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
       IsLayeredWalk T.base.L T.base.i₀ (T.base.i₀ + T.base.ℓ) p →
       VisitsBox T.base.L (⋃ a ∈ T.choice, candidateBox T.base.t T.base.L T.base.i₀
          T.base.y₀ T.base.ℓ T.base.K a.1 a.2.1 T.base.w T.base.R) p →
       T.base.cost T.field p / scaleR T.base.μ T.base.r T.base.t ≤ -T.S + H →
       ∃ l', ∀ z ∈ p.support,
         |channelHeight T.base.μ T.base.t T.base.r T.base.L T.base.i₀ T.base.y₀ z -
           T.f l' (channelTime T.base.L T.base.r T.base.i₀ z)| ≤ ε) :
    ∃ p : (latticeGraph 1).Walk
       (channelAnchor T.base.μ T.base.t T.base.r T.base.L T.base.i₀ T.base.y₀ 0 (T.f l 0))
       (channelAnchor T.base.μ T.base.t T.base.r T.base.L T.base.i₀ T.base.y₀ T.base.α (T.f l
         T.base.α)),
      IsLayeredWalk T.base.L T.base.i₀ (T.base.i₀ + T.base.ℓ) p ∧
      (∀ z ∈ p.support, |channelHeight T.base.μ T.base.t T.base.r T.base.L T.base.i₀ T.base.y₀ z -
        T.f l (channelTime T.base.L T.base.r T.base.i₀ z)| ≤ ε) ∧
      T.base.cost T.field p / scaleR T.base.μ T.base.r T.base.t ≤ -T.S + T.b l + ε := by
  let Q := scaleR T.base.μ T.base.r T.base.t
  have hlt : (T.tube l).value (T.schedule l) T.base.K <
      ((T.target l + ε * Q : ℝ) : EReal) := hmin.trans_lt
    (EReal.coe_lt_coe_iff.mpr (by nlinarith only [mul_pos hε hQ]))
  rw [TubeSetup.tubes_value_eq, iInf_lt_iff] at hlt
  obtain ⟨p, hp⟩ := hlt
  rw [iInf_lt_iff] at hp
  obtain ⟨⟨hpl, hpt⟩, hpc⟩ := hp
  change IsLayeredWalk T.base.L (T.base.cut 0) (T.base.cut T.base.K) p at hpl
  have hpl' : IsLayeredWalk T.base.L T.base.i₀ (T.base.i₀ + T.base.ℓ) p := by
    simpa only [TubeSetup.tubes_start_cut, hcut] using hpl
  rw [EReal.coe_lt_coe_iff] at hpc
  have hcost := T.runs_cost_tube hfit hsep hδ hchoice le_rfl p hpl hpt
  change T.base.cost T.field p = _ at hcost
  have hscaled : T.base.cost T.field p / Q ≤ -T.S + T.b l + ε := by
    apply (div_le_iff₀ hQ).mpr
    rw [hcost]
    unfold RunSetup.target at hpc
    linarith only [hpc]
  have hstart : channelTime T.base.L T.base.r T.base.i₀ ((T.tube l).anchor 0) = 0 := by
    unfold channelTime
    rw [(T.tube l).tubes_anchor_col (hfit l), TubeSetup.tubes_start_cut]
    change (((T.base.i₀ * T.base.L - T.base.i₀ * T.base.L : ℤ) : ℝ) / T.base.r) = 0
    simp only [sub_self, Int.cast_zero, zero_div]
  have hstart' : channelTime T.base.L T.base.r T.base.i₀ ((T.tube l).anchor 0) ∈ Icc 0 T.base.α :=
    by
    rw [hstart]
    exact ⟨le_rfl, (hfit l).α_pos.le⟩
  have hvis : VisitsBox T.base.L (⋃ a ∈ T.choice, candidateBox T.base.t T.base.L T.base.i₀
          T.base.y₀ T.base.ℓ T.base.K a.1 a.2.1 T.base.w T.base.R) p := by
    by_contra hv
    have hc := vmain_cost_eq_of_no_visit T p hv
    have hg := tubes_tube_offset_bound (hfit l).δ_le (hfit l).width_pos
      ((hfit l).curve_bound _ hstart') (hpt _ p.start_mem_support)
    have hK : 1 ≤ T.base.K := (hfit l).K_pos
    have hp' : IsLayeredWalk T.base.L (shortCut T.base.i₀ T.base.ℓ T.base.K 0)
        (shortCut T.base.i₀ T.base.ℓ T.base.K (0 + T.base.K)) p := by
      rw [Nat.zero_add]
      exact hpl
    have hbnd := hold.2 T.base.K 0 hK (Nat.zero_add _).le _ _ p hp' (Or.inl hg)
    have hpos : 0 ≤ T.base.c₁ *
        |lineOffset T.base.t 0 ((T.tube l).anchor T.base.K - (T.tube l).anchor 0)| /
          T.base.Qm T.base.K := div_nonneg (mul_nonneg hc₁ (abs_nonneg _)) hKQ.1.le
    have hlow : -T.base.PK ≤ T.base.cost T.field p / Q := by
      apply (le_div_iff₀ hQ).2
      rw [hc]
      change _ ≤ T.base.cost T.base.ω p at hbnd
      have hmul := mul_le_mul_of_nonneg_left hKQ.2 hPK
      linarith only [hbnd, hmul, hpos]
    linarith only [hlow, hscaled, hS, (abs_le.mp (hb l)).2]
  obtain ⟨l', hl'⟩ := hforce _ _ p hpl' hvis
    (hscaled.trans (by linarith only [hεH, (abs_le.mp (hb l)).2]))
  have hll : l = l' := by
    by_contra hne
    exact T.runs_tubes_disjoint hsep hδ hne hstart' (hpt _ p.start_mem_support)
      ((hl' _ p.start_mem_support).trans hεδ)
  subst l'
  have hendTime : (T.tube l).divTime T.base.K = T.base.α := by
    change (T.base.K : ℝ) * T.base.α / T.base.K = T.base.α
    rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast (hfit l).K_pos.ne')]
  have hzTime : (T.tube l).divTime 0 = 0 := by simp [TubeSetup.divTime]
  have hex : ∃ π : (latticeGraph 1).Walk ((T.tube l).anchor 0) ((T.tube l).anchor T.base.K),
      IsLayeredWalk T.base.L T.base.i₀ (T.base.i₀ + T.base.ℓ) π ∧
      (∀ z ∈ π.support, |channelHeight T.base.μ T.base.t T.base.r T.base.L T.base.i₀ T.base.y₀ z -
        T.f l (channelTime T.base.L T.base.r T.base.i₀ z)| ≤ ε) ∧
      T.base.cost T.field π / Q ≤ -T.S + T.b l + ε :=
    ⟨p, hpl', hl', hscaled⟩
  have hz : (T.tube l).anchor 0 =
      channelAnchor T.base.μ T.base.t T.base.r T.base.L T.base.i₀ T.base.y₀ 0 (T.f l 0) := by
    unfold TubeSetup.anchor
    rw [hzTime]
    rfl
  have he : (T.tube l).anchor T.base.K =
      channelAnchor T.base.μ T.base.t T.base.r T.base.L T.base.i₀ T.base.y₀ T.base.α (T.f l
        T.base.α) := by
    unfold TubeSetup.anchor
    rw [hendTime]
    rfl
  rwa [hz, he] at hex

end FPPCurvature
