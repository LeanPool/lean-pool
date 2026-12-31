/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnKA
public import LeanPool.MandelbrotLocalConnectivity.TnAA
public import LeanPool.MandelbrotLocalConnectivity.MilSI
public import LeanPool.MandelbrotLocalConnectivity.MilSTop
public import LeanPool.MandelbrotLocalConnectivity.QchA

/-! # The tuning data, package L, I: parabolic parameters are dense in the boundary of `M`

Paper proof: `notes-review/TunPackages-proof.md`, L1. `Par` is the set of the parameters `c` for
which some iterate of `f_c` has a fixed point of multiplier `1`.
* `par_of_neutral`: a parameter with a cycle whose multiplier has modulus `1` is in the closure of
  `Par`;
* **`dense_par : frontier M ⊆ closure Par`**, from `Tn.dense`. Small copies, the tuning theorem
  and local connectivity are not used. -/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

noncomputable section
namespace MLC.TnL
open MLC.FinOrb MLC.Fib MLC.ParamFacts MLC.SatRoot MLC.MilS MLC.Pseudo

/-- the parameters with a parabolic point -/
def Par : Set ℂ := {c | ∃ N, 0 < N ∧ c ∈ Rt N}

/-- a cycle with multiplier a root of unity -/
lemma par_of_cycle {c z l : ℂ} {p q : ℕ} (D : IsCycle c p z l) (hq : 0 < q)
    (hl : l ^ q = 1) : c ∈ Par :=
  ⟨p * q, Nat.mul_pos D.pos hq, z, by rw [iterate_mul]; exact iterate_fixed D.fix q, by
    rw [RootP.mult_pow D.fix, D.mult, hl]⟩

/-- **a parameter with a neutral cycle is a limit of parabolic parameters** -/
theorem par_of_neutral {c z l : ℂ} {p : ℕ} (D : IsCycle c p z l) (h1 : ‖l‖ = 1) :
    c ∈ closure Par := by
  by_cases h2 : l = 1
  · exact subset_closure (par_of_cycle D one_pos (by rw [h2, one_pow]))
  obtain ⟨Ψ, e, hΨ, -, w, -, hw⟩ :=
    exists_sheet Tn.cuspU (Near.schottky Uz.planeUnif) Qch.charts D h1 h2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, exp (2 * π * I * x) = l :=
    by
    obtain ⟨y, hy⟩ := (norm_eq_one_iff l).1 h1
    refine ⟨y / (2 * π), ?_⟩
    rw [← hy]; congr 1; push_cast; field_simp
  have hE : Continuous fun x : ℝ => exp (2 * π * I * x) := by fun_prop
  have h3 :
    ∀ᶠ y : ℝ in 𝓝 x,
      IsCycle (Ψ (exp (2 * π * I * y))) p (w (exp (2 * π * I * y))) (exp (2 * π * I * y)) :=
    (hE.tendsto' x l hx).eventually hw
  have h4 : Tendsto (fun y : ℝ => Ψ (exp (2 * π * I * y))) (𝓝 x) (𝓝 c) :=
    by
    have := (hΨ.continuousAt.tendsto).comp (hE.tendsto' x l hx)
    rwa [e] at this
  rw [mem_closure_iff_nhds]
  intro O hO
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 (h3.and (h4.eventually hO))
  obtain ⟨y, hyU, q, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty U hUo ⟨x, hxU⟩
  obtain ⟨h5, h6⟩ := hU _ hyU
  refine ⟨_, h6, par_of_cycle h5 q.pos ?_⟩
  rw [← exp_natCast_mul, exp_eq_one_iff]
  refine ⟨q.num, ?_⟩
  have h7 : ((q : ℝ) : ℂ) * (q.den : ℂ) = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  linear_combination (2 * π * I) * h7

/-- the period of an attracting cycle -/
lemma exists_attP {c : ℂ} (h : c ∈ Att) : ∃ p, c ∈ AttP p := by
  obtain ⟨n, hn, w, hw, hd⟩ := h
  have h1 : IsPeriodicPt (f c) n w := hw
  obtain ⟨e, he⟩ := h1.minimalPeriod_dvd
  refine ⟨_, w, _, ⟨h1.minimalPeriod_pos hn, rfl, rfl⟩, ?_⟩
  rw [he, RootP.mult_pow (isPeriodicPt_minimalPeriod (f c) w), norm_pow] at hd
  by_contra hcon
  exact absurd hd (not_lt.2 (one_le_pow₀ (not_lt.1 hcon)))

/-- **Parabolic parameters are dense in the boundary of `M`.** -/
theorem dense_par : frontier M ⊆ closure Par := by
  intro c₀ hc₀
  by_contra hcon
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl c₀ hcon
  obtain ⟨a, haB, ha⟩ := mem_closure_iff_nhds.1 (Tn.dense hc₀) _ (ball_mem_nhds c₀ hε)
  obtain ⟨p, hp⟩ := exists_attP ha
  have hop := attP_open Qch.charts
  have h1 : ball c₀ ε ⊆ AttP p := by
    refine (convex_ball c₀ ε).isPreconnected.subset_of_closure_inter_subset (hop p) ⟨a, haB, hp⟩ ?_
    rintro c ⟨hc, hcB⟩
    have h2 := closure_attP hc
    simp only [AllRep, not_forall, not_lt] at h2
    obtain ⟨n, hn, w, hw, hd⟩ := h2
    obtain ⟨q, m, C, hm⟩ := exists_cycle hn hw hd
    have hq : c ∈ AttP q := ⟨w, m, C, lt_of_le_of_ne hm fun h => hB hcB (par_of_neutral C h)⟩
    obtain ⟨b, hb, hb'⟩ := mem_closure_iff_nhds.1 hc _ ((hop q).mem_nhds hq)
    rwa [attP_unique hb' hb]
  have h2 : ball c₀ ε ⊆ M := h1.trans fun b ⟨_, _, C, hm⟩ => mem_M_of_attr itf.riem C hm
  exact hc₀.2 (interior_maximal h2 isOpen_ball (mem_ball_self hε))

end MLC.TnL
