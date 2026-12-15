/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Analysis.PositiveRectangleCrossing
public import LeanPool.Hilbert16.Proof.Analysis.ScalarExponentialComparison
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Forward passage in the already prescribed saddle rectangle

Source: corrected §2.4 Lemma 2.3, lines 253–267; PROOF_ROUTE Section 2 item 4.
Only positive passage and uniform smallness are needed here, not the C1 expansion.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- The specified chart rectangle has a genuine forward crossing whose output is
uniformly small when its positive input is small.

Source: corrected §2.4 Lemma 2.3, lines 253–267. DAG: G11B_SupportedRectanglePassage.
Proof: Choose a compact parameter ball about zero inside G.D.parameters. On its
product with [0,u] x [0,v], smoothness bounds B above by some L>0; the given common
positive speed c bounds A and B below. Use the coordinate field (-u*A,v*B), in
the prescribed G.H rather than the separately existential charts of forward_dulac.
For 0<a<v start at (u,a). Local ODE existence, uniqueness and the integrating-factor
formulas keep both coordinates positive; the first decreases strictly and the
second increases strictly. Before the second reaches v the solution stays in the
compact rectangle [0,u] x [0,v], lying strictly inside the buffered chart domain.
For local existence apply smoothODEDependence to a singleton reference interval;
this requires no as-yet-unconstructed trajectory. Finitely many such neighborhoods
cover the compact rectangle. The minimum of their smaller positive time radii
gives finite-step continuation up to any prescribed finite time unless the face
has already been reached. Uniqueness identifies overlapping pieces. Since
v(t)>=a*exp(c*t), the hit occurs by log(v/a)/c, which is finite for each a>0.
The initial inequality a<v makes its time positive. The first coordinate then
lies strictly between zero and u, including when the saddle ratio is below one.

The bound v(t)<=a*exp(L*t) implies the exit time is at least log(v/a)/L.
The bound u(t)<=u*exp(-c*t) gives b<=u*(a/v)^(c/L). This tends to zero with a,
uniformly on the chosen parameter ball. Choose eta in (0,v) so this bound is
strictly below delta whenever 0<a<eta, and use the ball's interior as W. Compose
the coordinate path with G.H. Its smoothness and the recorded fderiv conjugacy
give the physical ODE, including both endpoints by a short local time extension.
The coordinate inequalities put the entire closed path in the image of
(0,u] x (0,v]. No common upper bound on flight time as a tends to zero is used.
This is the elementary existence/decay part of the corrected source argument;
the stronger weighted derivative estimate remains in G09_ForwardDulac.
-/
theorem supportedRectanglePassage {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (k : Edge s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (W : Set (Parameters s)) (η : ℝ),
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ G.D.parameters ∧
      0 < η ∧ η < G.v k ∧
      ∀ p ∈ W, ∀ a ∈ Ioo (0 : ℝ) η, ∃ (b time : ℝ) (path : ℝ → Plane),
        b ∈ Ioo (0 : ℝ) (G.u k) ∧ b < δ ∧ 0 < time ∧
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 time) ∧
        path 0 = G.H k p (G.u k, a) ∧ path time = G.H k p (b, G.v k) ∧
        ∀ t ∈ Icc 0 time,
          path t ∈ G.H k p '' (Ioc (0 : ℝ) (G.u k) ×ˢ Ioc (0 : ℝ) (G.v k)) := by
  obtain ⟨hu, hv, hc, _, hH, _, hA, hB, hfield, _⟩ := G.charts k
  let U : Set (ℝ × ℝ) :=
    Ioo (-3 * G.u k) (3 * G.u k) ×ˢ Ioo (-3 * G.v k) (3 * G.v k)
  let C : Set (ℝ × ℝ) := Icc (0 : ℝ) (G.u k) ×ˢ Icc (0 : ℝ) (G.v k)
  have hCU : C ⊆ U := by
    rintro z ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hUC : Ioc (0 : ℝ) (G.u k) ×ˢ Ioc (0 : ℝ) (G.v k) ⊆ C := by
    rintro z ⟨hx, hy⟩
    exact ⟨⟨hx.1.le, hx.2⟩, ⟨hy.1.le, hy.2⟩⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp G.parameters_open 0 G.zero_mem
  have hrsub' : Metric.closedBall (0 : Parameters s) (r / 2) ⊆ G.D.parameters :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrsub
  have hcompact : IsCompact (Metric.closedBall (0 : Parameters s) (r / 2) ×ˢ C) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn
    (hB.continuousOn.mono (Set.prod_mono hrsub' hCU))
  let L : ℝ := max M 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hupper (p : Parameters s) (hp : p ∈ Metric.ball 0 (r / 2))
      (z : ℝ × ℝ) (hz : z ∈ C) : G.B k p z ≤ L := by
    have hbM : |G.B k p z| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM (p, z) ⟨Metric.ball_subset_closedBall hp, hz⟩
    exact (le_abs_self _).trans (hbM.trans (le_max_left _ _))
  -- A fixed positive time R makes contraction smaller than the requested output.
  let R : ℝ := (G.u k / δ + 1) / G.speed k
  have hR : 0 < R := div_pos (by positivity) hc
  have hcontract : G.u k * Real.exp (-G.speed k * R) < δ := by
    have hcr : G.speed k * R = G.u k / δ + 1 := by
      dsimp [R]
      field_simp
    have he : G.u k / δ < Real.exp (G.speed k * R) := by
      have := Real.add_one_le_exp (G.speed k * R)
      rw [hcr] at this ⊢
      linarith
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    exact (div_lt_iff₀ hδ).mp he |>.trans_eq (mul_comm _ _)
  let η : ℝ := min (G.v k / 2) (G.v k / Real.exp (L * R))
  have hη : 0 < η := lt_min (half_pos hv) (div_pos hv (Real.exp_pos _))
  have hηv : η < G.v k := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨Metric.ball 0 (r / 2), η, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hr),
    fun p hp ↦ hrsub' (Metric.ball_subset_closedBall hp), hη, hηv, ?_⟩
  intro p hp a ha
  have hpD := hrsub' (Metric.ball_subset_closedBall hp)
  have hsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ ↦ (p, z)) U :=
    contDiff_const.contDiffOn.prodMk contDiff_id.contDiffOn
  have hmaps : MapsTo (fun z : ℝ × ℝ ↦ (p, z)) U (G.D.parameters ×ˢ U) :=
    fun z hz ↦ ⟨hpD, hz⟩
  obtain ⟨b, time, γ, hb, ht, hγ, hγ0, hγend, hγC⟩ :=
    positiveRectangleCrossing (G.A k p) (G.B k p) (G.u k) (G.v k) (G.speed k) a
      hu hv hc ⟨ha.1, ha.2.trans hηv⟩ (hA.comp hsmooth hmaps) (hB.comp hsmooth hmaps)
      (fun z hz ↦ ⟨(hfield p hpD).2 z (hCU hz) |>.1,
        (hfield p hpD).2 z (hCU hz) |>.2.1⟩)
  have hx (t : ℝ) (ht' : t ∈ Icc 0 time) :
      HasDerivWithinAt (fun t ↦ (γ t).1)
        (-(γ t).1 * G.A k p (γ t)) (Icc 0 time) t :=
    (hasFDerivAt_fst (p := γ t)).comp_hasDerivWithinAt t (hγ t ht')
  have hy (t : ℝ) (ht' : t ∈ Icc 0 time) :
      HasDerivWithinAt (fun t ↦ (γ t).2)
        ((γ t).2 * G.B k p (γ t)) (Icc 0 time) t :=
    (hasFDerivAt_snd (p := γ t)).comp_hasDerivWithinAt t (hγ t ht')
  have hbexp : b ≤ G.u k * Real.exp (-G.speed k * time) := by
    have hh := scalarExponentialComparison ht.le hx (K := -G.speed k) (by
      intro t ht'
      have hpos := (hγC t ht').1.1
      have hcoeff := ((hfield p hpD).2 (γ t) (hCU (hUC (hγC t ht')))).1
      nlinarith)
    simpa only [hγ0, hγend] using hh
  have hvexp : G.v k ≤ a * Real.exp (L * time) := by
    have hh := scalarExponentialComparison ht.le hy (K := L) (by
      intro t ht'
      have hpos := (hγC t ht').2.1
      have hcoeff := hupper p hp (γ t) (hUC (hγC t ht'))
      nlinarith)
    simpa only [hγ0, hγend] using hh
  have hRt : R < time := by
    by_contra hn
    have htle : time ≤ R := le_of_not_gt hn
    have hsmall : a * Real.exp (L * R) < G.v k :=
      (lt_div_iff₀ (Real.exp_pos _)).mp (ha.2.trans_le (min_le_right _ _))
    have he := Real.exp_monotone (mul_le_mul_of_nonneg_left htle hL.le)
    have := mul_le_mul_of_nonneg_left he ha.1.le
    linarith
  have hbδ : b < δ := hbexp.trans_lt ((mul_le_mul_of_nonneg_left
    (Real.exp_monotone (by nlinarith)) hu.le).trans_lt hcontract)
  refine ⟨b, time, fun t ↦ G.H k p (γ t), hb, hbδ, ht, ?_,
    congrArg (G.H k p) hγ0, congrArg (G.H k p) hγend, ?_⟩
  · have hHp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G.H k p) U := hH.comp hsmooth hmaps
    intro t ht'
    have hz := hCU (hUC (hγC t ht'))
    have hd := (hHp.differentiableOn (by simp) (γ t) hz).differentiableAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)
    convert hd.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht') using 1 <;>
      first | rfl | exact ((hfield p hpD).2 (γ t) hz).2.2.symm
  · intro t ht'
    exact ⟨γ t, hγC t ht', rfl⟩

end Hilbert16.HostCyclicPassage
