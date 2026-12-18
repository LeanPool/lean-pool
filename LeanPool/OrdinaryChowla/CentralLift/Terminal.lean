/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.One
public import LeanPool.OrdinaryChowla.CentralLift.Transport
public import LeanPool.OrdinaryChowla.Lift.Density
public import LeanPool.OrdinaryChowla.Lift.PrimeScale
public import LeanPool.OrdinaryChowla.Lift.Process
public import LeanPool.OrdinaryChowla.Paths.CentralStage
public import LeanPool.OrdinaryChowla.Paths.PrimeIteration

/-! # A terminal graph with a large central modulus

All retained edges satisfy the corrected congruence, with rich
collision-free walks available at every retained vertex.
-/

@[expose] public section
noncomputable section

/-! ## Accumulating central corrections in the original variable -/

section

open Finset Chowla.Lift Chowla.Paths
namespace Chowla.CentralLift.Geometry

variable {α ι : Type*} {F : Geometry α ι} {E G : Edges α} {m r n : ℕ} {τ ψ : α → Coeff}
  {σ θ Y β C t d : ℝ}

/-- The comparison system at level one with zero correction. -/
abbrev start (F : Geometry α ι) : System α ι := F.system 1 0

lemma sized_system (h : Sized F.start σ θ) (m : ℕ) (τ : α → Coeff) :
    Sized (F.system m τ) σ θ := by
  obtain ⟨⟨a, b, c, d, e, f, g, h⟩, i, j⟩ := h
  exact ⟨⟨a, b, c, d, e, f, g, h⟩, i, j⟩

lemma Corrects.respects (h : F.Corrects E m τ) (he : F.Respects E) :
    (F.system m τ).Respects E := by
  refine ⟨he.1, ?_⟩
  intro x y p q hp
  obtain ⟨c, A, hA⟩ := he.2 hp
  obtain ⟨B, hB⟩ := (h.2 hp hA).normal
  exact ⟨c, B, A, hA, hB⟩

lemma Corrects.combine (h : F.Corrects E m τ) (hle : G ≤ E)
    (k : Lifted (F.system m τ) G r ψ) :
    F.Corrects G (m * r) (fun x => τ x + shift m (ψ x)) := by
  constructor
  · intro x i hi
    simp only [Pi.add_apply, h.1 x i hi, shift, k.1 x i hi, mul_zero, add_zero]
  intro x y p q hp c A hA
  obtain ⟨B, hB⟩ := (h.2 (hle x y hp) hA).normal
  have hl := k.2 hp (c := c) (A := B) ⟨A, hA, hB⟩
  intro i hi hd
  obtain ⟨z, hz⟩ := hl i hi hd
  refine ⟨z, ?_⟩
  have hb := hB.2 i hi hd
  simp only [Pi.add_apply, Pi.sub_apply, shift, Nat.cast_mul, mul_pow] at hb hz ⊢
  linear_combination hb + (m : ℤ) ^ i * hz

/-- The iteration invariant. The correction is always integral in the
original variable, whereas the graph gets sparser at each step. -/
def Progress (F : Geometry α ι) (n : ℕ) (E : Edges α) : Prop :=
  ∃ (m : ℕ) (τ : α → Coeff), F.pos.Q ^ n ≤ m ∧ F.Corrects E m τ

theorem Progress.initial (F : Geometry α ι) (E : Edges α) : F.Progress 0 E := by
  refine ⟨1, 0, by simp, fun _ _ _ => rfl, ?_⟩
  intro x y p q hp c A hA i hi hd
  simp

theorem Progress.sub (h : F.Progress n E) (hle : G ≤ E) : F.Progress n G := by
  obtain ⟨m, τ, hl, hτ, h⟩ := h
  exact ⟨m, τ, hl, hτ, fun {x y _ _} hp => h (hle x y hp)⟩

theorem Respects.sub (h : F.Respects E) (hle : G ≤ E) : F.Respects G :=
  ⟨fun {x y _ _} hp => h.1 (hle x y hp), fun {x y _ _} hp => h.2 (hle x y hp)⟩

variable [Fintype α] [DecidableEq α]

theorem Progress.advance (S : Separation F) {U W : Finset α} {V : ℕ → Finset α}
    (h : F.Progress n E) (he : F.Respects E)
    (hsize : Sized F.start σ (supply t β))
    (hfew : (S.marks 1 one_pos 0).Few) (hroom : (S.marks 1 one_pos 0).Room)
    (hsym : Balanced E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q)
    (hd : Design (1 / Y) (kernel Y F.pos.P E) U W V t d σ β) (hβ : 0 < β)
    (hmaj : Majorant (1 / Y) C (spectralError F.pos.N) (kernel Y F.pos.P E))
    (hσ : C * σ ≤ t / 2) (hsmall : 24 * (1 + F.J₀) * σ ≤ t ^ 3) (hr : Round F.pos.N t d σ β) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧
      countEdges E univ univ - countEdges G univ univ ≤ stageLoss F.pos.N * (Y * F.pos.N ^ 2) ∧
      F.Progress (n + 1) G := by
  obtain ⟨m, τ, hQ, hτ⟩ := h
  have hposQ := F.pos.Qpos
  have hm : 0 < m := Nat.cast_pos.mp ((pow_pos hposQ n).trans_le hQ)
  unfold Round at hr
  obtain ⟨G, hG, hs, hc, r, hpr, ψ, hψ⟩ := (S.marks m hm τ).single
    (sized_system hsize m τ) (hτ.respects he) hfew hroom hsym hpos hd hmaj hσ hsmall
    hr.large (strong_gap (hd.dpos.trans_le hd.small) hβ) hr.major
  refine ⟨G, hG, hs, hc.trans (mul_le_mul_of_nonneg_right hr.loss
    (mul_nonneg hpos.ypos.le (sq_nonneg _))), m * r, _, ?_, hτ.combine hG hψ⟩
  rw [pow_succ, Nat.cast_mul]
  exact mul_le_mul hQ (F.pos.band _ hpr).1 hposQ.le (Nat.cast_nonneg _)

end Chowla.CentralLift.Geometry

end

/-! ## Iteration with one fixed geometry and one fixed marking -/

section

open Filter Finset Chowla.Lift Chowla.Paths Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Geometry α ι} {S : Separation F} {N d J Y : ℝ}

/-- Initial density parameter for the arithmetic descent. -/
def seed (d J : ℝ) := testCut arithmeticConst cutFraction d J
/-- Half of the side density available in the arithmetic argument. -/
def sideSize (d : ℝ) := side arithmeticConst d / 2
/-- Reduced lower bound for the degree in a round of descent. -/
def floorSize (d J : ℝ) := floorDeg arithmeticConst d (seed d J) / 2
/-- Error budget reserved for a round of descent. -/
def budget (d J : ℝ) := beta arithmeticConst d (seed d J) / 2
/-- Numerical requirements on the prime count for running the terminal round. -/
def Params (N d J : ℝ) :=
  24 * (1 + J) * seed d J ≤ (sideSize d) ^ 3 ∧
    Round N (sideSize d) (floorSize d J) (seed d J) (budget d J) ∧
    N ^ (-(1 : ℝ) / 10) ≤ floorSize d J

theorem eventually_params :
    ∀ᶠ N : ℝ in atTop, ∀ d J : ℝ, 0 < d → d ≤ 1 → 0 ≤ J → (1 + J) * d ≤ 1 →
      N ^ (-densityGap) ≤ 8 * d → Params N d J := by
  have hg : densityGap * 1557 < 1 / 20000 := by unfold densityGap; norm_num
  obtain ⟨A, hA, h⟩ := testCut_range arithmeticConst_pos cut_pos
  have hp := (bound_floorDeg hA 29 arithmeticConst_pos).div (by norm_num : (0 : ℝ) < 2)
  have hl : densityGap * ((24 + 8 * 29 : ℕ) : ℝ) < 1 / 10 := by
    unfold densityGap; norm_num
  filter_upwards [eventually_central_stage arith_ge cut_pos cut_small.1 hg,
    hp.absorb hl] with N hstage hmin
  intro d J hd hd' hj hj' hlo
  obtain ⟨h₁, h₂⟩ := hstage d J hd hd' hj hj' hlo
  refine ⟨h₁, h₂, ?_⟩
  have hm := hmin d _ (h d J hd hd' hj hj') hlo
  simpa only [neg_div, floorSize, seed] using hm

/-- Fixed geometric margins. All reference the original data. -/
structure Fits (S : Separation F) : Prop where
  hN : 1 ≤ F.pos.N
  hbig : 2 ≤ F.pos.N ^ ((3 : ℝ) / 10000)
  hsmall : F.start.Small (F.grow (F.start.outer (F.start.radii F.start.initial 11)))
  hwidth : (Chowla.Clusters.width F.limit : ℝ) ≤ F.pos.N ^ ((4 : ℝ) / 100)
  hj : (F.J : ℝ) ≤ F.pos.N ^ ((9 : ℝ) / 10)
  hpacking : (F.start.packConst (F.start.radii F.start.initial 11) : ℝ) ≤ F.pos.N ^ ((9 : ℝ) / 10)
  hmovement : 2 * (F.start.moveConst (F.start.outer (F.start.radii F.start.initial 11)) : ℝ) ≤
    F.pos.N ^ ((9 : ℝ) / 10)
  hbad : ∀ x, ((S.bad x).card : ℝ) ≤ F.pos.N ^ ((9 : ℝ) / 10) / 2

variable [Fintype α] [DecidableEq α] {E : Edges α} {U W : Finset α} {V : ℕ → Finset α}

/-- The geometric costs enter only through a single size check. -/
theorem iterate (h : Fits S) (hd : 0 < d) (hd' : d ≤ 1)
    (he : F.Respects E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q) (hsym : Balanced E)
    (n : ℕ) (hn : (n : ℝ) * stageLoss F.pos.N ≤ totalLoss F.pos.N)
    (hp : Params F.pos.N d F.J₀)
    (hprep : Prepared Y F.pos.P E d (seed d F.J₀) U W V) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F.Progress n G ∧
      ∃ U' W' V', Paths.Ready Y F.pos.P G d (seed d F.J₀) U' W' V' := by
  have hP : 0 < F.pos.P.card := Nat.cast_pos.mp (zero_lt_one.trans_le h.hN)
  have hs := testCut_small arith_ge hd hd' cut_pos cut_small.2 (Nat.cast_nonneg F.J₀)
  have hb := beta_pos arithmeticConst_pos hd hs.1
  have hsize : Sized F.start (seed d F.J₀) (supply (sideSize d) (budget d F.J₀)) := by
    have hr := hp.2.1
    unfold Round at hr
    exact StageParams.central_sized (F := F.start) hr h.hN h.hbig h.hsmall
      h.hwidth h.hj h.hpacking h.hmovement
  have hroom := central_room (S.marks 1 one_pos 0) h.hN h.hbig h.hwidth h.hbad
  have hfew : (S.marks 1 one_pos 0).Few := by
    intro x
    change 2 * ((S.bad x).card : ℝ) ≤ F.pos.N ^ ((9 : ℝ) / 10)
    linarith [h.hbad x]
  apply hprep.iterate hpos hsym hP F.Progress (Geometry.Progress.initial F E)
    (fun _ _ _ hi hg => Geometry.Progress.sub hi hg) n hn
  intro j hj G hG hs' ht U' W' V' hr
  exact ht.advance S (he.sub hG) hsize hfew hroom hs' (hpos.sub hG) hr.design (half_pos hb)
    hr.majorant hs.2 hp.1 hp.2.1

end Chowla.CentralLift

end

open Filter Finset Chowla.Lift Chowla.Paths Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype α] [DecidableEq α] {F : Geometry α ι}
  {E G : Edges α} {U W Z : Finset α} {V : ℕ → Finset α} {Y d : ℝ}

/-- Consequences needed for rational splitting and the last graph comparison. -/
structure Terminal (F : Geometry α ι) (Y d : ℝ) (E G : Edges α) (Z : Finset α)
    (m : ℕ) (τ : α → Coeff) : Prop where
  sub : G ≤ E
  symm : Balanced G
  labels : Positions G F.pos.X F.pos.P Y F.pos.Q
  support : ∀ ⦃x y p q⦄, (p, q) ∈ G x y → x ∈ Z ∧ y ∈ Z
  graph : ∃ U W V, Paths.Ready Y F.pos.P G d (seed d F.J₀) U W V ∧ Z = V 4
  mass : (sideSize d) ^ 2 * (Y * F.pos.N ^ 2) ≤ countEdges G univ univ
  degree : ∀ x ∈ Z, floorSize d F.J₀ * F.pos.N ^ 2 ≤ (row G Z x).card
  walks : ∀ x ∈ Z, Lift.capacity (length Y F.pos.P.card) F.pos.P.card ≤ (row G Z x).card
  small : Z.card < F.pos.P.card ^ length Y F.pos.P.card
  large : F.pos.Q ^ (rounds Y) ≤ m
  correction : F.Corrects G m τ

theorem terminate {S : Separation F} (h : Fits S) (hd : 0 < d) (hd' : d ≤ 1)
    (he : F.Respects E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q) (hsym : Balanced E)
    (hs : Scale Y F.pos.Q F.pos.P.card)
    (hn : (rounds Y : ℝ) * stageLoss F.pos.N ≤ totalLoss F.pos.N)
    (hp : Params F.pos.N d F.J₀)
    (hprep : Prepared Y F.pos.P E d (seed d F.J₀) U W V) :
    ∃ G Z m τ, Terminal F Y d E G Z m τ := by
  obtain ⟨G, hG, hb, ⟨m, τ, hm, hτ⟩, U', W', V', hr⟩ :=
    iterate h hd hd' he hpos hsym _ hn hp hprep
  have hP : 0 < F.pos.P.card := Nat.cast_pos.mp hs.npos
  have hy := hpos.ypos
  have hdeg := design_minimum hy hP hr.design
  refine ⟨G, V' 4, m, τ, hG, hb, hpos.sub hG, ?_, ⟨U', W', V', hr, rfl⟩, ?_, hdeg,
    (fun x hx => hs.degree hp.2.2 (hdeg x hx)), hs.walk_size _ (hpos.card_bound _), hm, hτ⟩
  · intro x y p q hx
    exact hr.design.support x y ((kernel_pos hy hP).mpr ⟨_, hx⟩)
  have hm := hr.design.edge_mass
  rw [kernel_edges hy, le_div_iff₀ (by positivity)] at hm
  exact hm

open ErdosGRH
universe u v

/-- Uniformly in the initial palette, the whole lift uses only the fixed
analytic band, density and polynomial-size margins. -/
theorem eventually_terminal (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ (α : Type u) (ι : Type v) [Fintype α] [DecidableEq α] [Nonempty α]
      (F : Geometry α ι) (S : Separation F) (E : Edges α) (d : ℝ),
    F.pos.P = dyadicPrimes F.pos.Q → Real.log Y ^ 1000000 ≤ F.pos.Q → F.pos.Q ^ 3 ≤ Y →
    Fits S → 0 < d → d ≤ 1 → (1 + F.J₀) * d ≤ 1 → F.pos.N ^ (-densityGap) ≤ 8 * d →
    F.Respects E → Positions E F.pos.X F.pos.P Y F.pos.Q → Balanced E →
    8 * d * (Fintype.card α : ℝ) * F.pos.N ^ 2 ≤ countEdges E univ univ →
    ∃ G Z m τ, Terminal F Y d E G Z m τ := by
  have hg : densityGap * 512 < 1 / 40000 := by unfold densityGap; norm_num
  filter_upwards [Paths.eventually_ready.{u} hGRH cut_pos hg, eventually_scale hGRH,
    eventually_counts hGRH eventually_params] with Y hprep hscale hparams
  intro α ι inst dec ne F S E d hpr hlo hup hfit hd hd' hj hl he hpos hsym hdens
  have hs := hscale F.pos.Q hlo hup
  have hp := hparams F.pos.Q hlo hup
  have hr := hprep F.pos.Q hlo hup
  rw [← hpr] at hs hp
  dsimp only at hr
  rw [← hpr] at hr
  obtain ⟨hP, hn, h₀⟩ := hr
  obtain ⟨U, W, V, hV⟩ := h₀ hpos hsym hd hd' (Nat.cast_nonneg F.J₀) hj hl hdens
  exact terminate hfit hd hd' he hpos hsym hs hn
    (hp d F.J₀ hd hd' (Nat.cast_nonneg F.J₀) hj hl) hV

end Chowla.CentralLift
