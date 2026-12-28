/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import LeanPool.MandelbrotLocalConnectivity.MilSTop
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel

/-! # Yoccoz's theorem: interfaces and assembly

Plan: `notes-review/Yoccoz-plan.md`; proofs: `notes-review/Yoccoz-proof.md`. Every `def … : Prop`
here is a package, not an accepted hypothesis of the top theorem.

**What is used of `SchFacts.hyp` and `SchFacts.mis`** (`Sep Phi c y`: a rational parameter ray
pair separates `c` and `y`):
* `Exh` does not use `Sep`: it uses `RootOff W r`, which is proved in `MLC/SepB.lean` (`rootOff`).
* `core_final`, still in the first form (nonrenormalizable `d ∈ Mrep`): `Sep Phi d y` only
  (1) for `y = r`, the root of the wake of `d` at `α` (`hbase`; a part of `hyp`), and
  (2) for `y ∈ M` in this wake with `f_y^n(y) = α(y)` for some `n` (`hmis`; a part of `mis`, by
  `own_mis`).
* `trans_of` (finitely renormalizable `c ∈ Mrep`): `RFiber Phi c ⊆ Mrep` for this `c`: `hyp` with
  `c ∈ Mrep` and any `y`, `mis` with `y ∈ Mrep`.
* `yoccoz_of`, Misiurewicz parameters: `mis` in full.
* `Bdry` (closures of hyperbolic components): `hyp` with `y` on the boundary of a component and
  any `c`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb
open MLC.Thurston (z)
open MLC.Crossing (rayG)

/-- depth `0`: the equipotential of level `1` and the closed rays with angles in `Θ` -/
def G0 (Θ : Finset ℝ) (c : ℂ) : Set ℂ :=
  {w | Gr c w = 1} ∪
    {w |
      ∃ θ ∈ Θ,
        (∃ t ∈ Ioc (0 : ℝ) 1, w = DynR.dyr Yb c θ t) ∨ Pseudo.Lands (DynR.dyr Yb) c θ w}
/-- The preimage of the complement of the marked rays under the specified iterate. -/
def G (Θ : Finset ℝ) (n : ℕ) (c : ℂ) : Set ℂ := (f c)^[n] ⁻¹' G0 Θ c
/-- the piece of depth `n` that contains `x` -/
def P (Θ : Finset ℝ) (n : ℕ) (c x : ℂ) : Set ℂ := connectedComponentIn (G Θ n c)ᶜ x
/-- the parameter piece of depth `n` that contains `d`, in the base `W` -/
def Q (Θ : Finset ℝ) (W : Set ℂ) (n : ℕ) (d : ℂ) : Set ℂ :=
  connectedComponentIn {c | c ∈ W ∧ c ∉ G Θ n c} d

/-- the angles at `α`, its continuation over the wake `W`, and the wake -/
structure Base (Θ : Finset ℝ) (W : Set ℂ) (α : ℂ → ℂ) : Prop where
  opn : IsOpen W
  conn : IsSimplyConnected W
  low : ∀ c ∈ W, Gr c c < 1
  hol : DifferentiableOn ℂ α W
  fix : ∀ c ∈ W, f c (α c) = α c ∧ 1 < ‖deriv (f c) (α c)‖
  two : 2 ≤ Θ.card
  mem : ∀ θ ∈ Θ, 0 ≤ θ ∧ θ < 1
  dbl : ∀ θ ∈ Θ, ∃ θ' ∈ Θ, ∃ m : ℤ, 2 * θ = θ' + m
  land : ∀ c ∈ W, ∀ θ ∈ Θ, DynR.Def Yb c θ 0 ∧ Pseudo.Lands (DynR.dyr Yb) c θ (α c)

/-- star lemma: the pieces at an iterated preimage of `α` shrink to it -/
def Star : Prop :=
  ∀ {Θ W α d},
    Base Θ W α →
      d ∈ W →
        d ∈ Mrep →
          (∀ p, ¬Renorm d p) →
            ∀ (z : ℂ) (s : ℕ),
              (f d)^[s] z = α d →
                ∀ O ∈ 𝓝 z,
                  ∃ n, ∀ x ∉ G Θ n d, z ∈ closure (P Θ n d x) → closure (P Θ n d x) ⊆ O

lemma Star.off (h : Star) {Θ W α d} (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep)
    (hr : ∀ p, ¬Renorm d p) {x : ℂ} (hx : ∀ n, x ∉ G Θ n d) {z : ℂ} {s : ℕ}
    (hz : (f d)^[s] z = α d) (hne : x ≠ z) : ∃ n, z ∉ closure (P Θ n d x) :=
  by
  obtain ⟨n, hn⟩ := h B hd hm hr z s hz { x }ᶜ (isOpen_compl_singleton.mem_nhds hne.symm)
  exact ⟨n, fun h1 => hn x (hx n) h1 (subset_closure (mem_connectedComponentIn (hx n))) rfl⟩

/-- periodic tableau implies renormalizable -/
def PerRen : Prop :=
  ∀ {Θ W α d},
    Base Θ W α →
      d ∈ W → d ∈ Mrep → ∀ p, 0 < p → (∀ n, (f d)^[p] 0 ∈ P Θ n d 0) → ∃ p', Renorm d p'

/-- the critical value nest shrinks -/
def Shrink : Prop :=
  ∀ {Θ W α d}, Base Θ W α → d ∈ W → d ∈ Mrep → (∀ p, ¬Renorm d p) → ⋂ n, P Θ n d d ⊆ { d }

/--
a family of times: `f^k` maps `P (n+k) d` onto `P n w`, over the ring as an unbranched covering of
degree `N k`
-/
structure Times (Θ : Finset ℝ) (d : ℂ) (n r : ℕ) (w w' : ℂ) (S : Set ℕ) (N : ℕ → ℕ) :
    Prop where
  ring : closure (P Θ (n + r) d w') ⊆ P Θ n d w
  hit : ∀ k ∈ S, (f d)^[k] d ∈ P Θ (n + r) d w'
  unb : ∀ k ∈ S, ∀ i < k, (0 : ℂ) ∉ (f d)^[i] '' (P Θ (n + k) d d \ P Θ (n + r + k) d d)
  deg : ∀ k ∈ S, ∀ y ∈ P Θ n d w, {x ∈ P Θ (n + k) d d | (f d)^[k] x = y}.encard ≤ N k
  sep : ∀ k ∈ S, ∀ k' ∈ S, k < k' → k + r ≤ k'
  div : ¬Summable fun k : S => (1 : ℝ) / N k
  /-- for the lift of the motion over `Q (n+k)` (`Transfer`); empty for `r = 1` -/
  tame : ∀ k ∈ S, ∀ i, i + 1 < r → (0 : ℂ) ∉ (f d)^[i] '' P Θ (n + k) d d

/-- The exit-time conclusion in the Yoccoz puzzle argument. -/
def ExTimes : Prop :=
  ∀ {Θ W α d},
    Base Θ W α →
      d ∈ W → d ∈ Mrep → (∀ p, ¬Renorm d p) → ∃ n r w w' S N, Times Θ d n r w w' S N

/--
the root `r` of the wake is not on a continuum in `M` that is otherwise in `W ∩ Mrep` (for `r`
from `Root`, `MLC/YzM.lean`: Yoccoz's inequality on the cycle that is born at `r`)
-/
def RootOff (W : Set ℂ) (r : ℂ) : Prop :=
  ∀ K ⊆ M,
    IsCompact K → IsPreconnected K → K ⊆ W ∪ { r } → K ∩ W ⊆ Mrep → (K ∩ W).Nonempty → r ∉ K

/-- exhaustion: the parameter pieces close up inside the base -/
def Exh : Prop :=
  ∀ {Θ W α d},
    Base Θ W α →
      d ∈ W →
        d ∈ Mrep →
          (∀ p, ¬Renorm d p) →
            (∃ r, (∀ x ∈ M, x ∈ closure W → x ∈ W ∨ x = r) ∧ RootOff W r) →
              (∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) ∧ ⋂ n, Q Θ W n d ⊆ Mrep

/-- transfer -/
def Transfer : Prop :=
  ∀ {Θ W α d n r w w' S N},
    Base Θ W α →
      d ∈ W →
        d ∈ Mrep →
          (∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) →
            Times Θ d n r w w' S N → (⋂ n, Q Θ W n d).Subsingleton

/--
a continuum has positive capacity; `u` is absolutely continuous on almost all vertical lines
-/
def Cap : Prop :=
  ∀ {F : Set ℂ} {a b : ℂ} {R : ℝ},
    IsPreconnected F →
      a ∈ F →
        b ∈ F →
          a.re < b.re →
            0 < R →
              ∀ u : ℂ → ℝ,
                Continuous u →
                  (∀ z ∈ F, 1 ≤ u z) →
                    (∀ z, R ≤ ‖z‖ → u z = 0) →
                      (∀ᵐ x : ℝ,
                          AbsolutelyContinuousOnInterval (fun y : ℝ => u (x + y * I)) (-R)
                            R) →
                        ∀ v : ℂ → ℝ,
                          Measurable v →
                            (∀ᵐ x : ℝ,
                                ∀ᵐ y : ℝ,
                                  |deriv (fun y : ℝ => u (x + y * I)) y| ≤ v (x + y * I)) →
                              ENNReal.ofReal ((b.re - a.re) / (2 * R)) ≤
                                ∫⁻ z, ENNReal.ofReal (v z ^ 2)

theorem core_of (h1 : Exh) (h2 : ExTimes) (h3 : Transfer) {Θ W α d} (B : Base Θ W α)
    (hd : d ∈ W) (hm : d ∈ Mrep) (hr : ∀ p, ¬Renorm d p)
    (hs : ∃ r, (∀ x ∈ M, x ∈ closure W → x ∈ W ∨ x = r) ∧ RootOff W r) :
    (⋂ n, Q Θ W n d).Subsingleton :=
  by
  obtain ⟨n, r, w, w', S, N, T⟩ := h2 B hd hm hr
  exact h3 B hd hm (h1 B hd hm hr hs).1 T

/-- a parameter of `Mrep` in the base is not on its own graph -/
lemma off {Θ W α} (B : Base Θ W α) {y : ℂ} (hy : y ∈ Mrep) (hW : y ∈ W) (n : ℕ) :
    y ∉ G Θ n y := fun h =>
  by
  have hz : (f y)^[n] y = z y (n + 1) :=
    by
    change _ = (f y)^[n + 1] 0
    rw [Function.iterate_succ_apply]; simp [f]
  have h0 : Gr y ((f y)^[n] y) = 0 := by
    rw [hz]; change Gr y ((f y)^[n + 1] 0) = 0
    rw [Gr_iter, Gr_eq_zero hy.1, mul_zero]
  rcases (h : _ ∈ G0 Θ y) with h1 | ⟨θ, hθ, ⟨t, ht, h1⟩ | h1⟩
  · rw [mem_ofPred_eq, h0] at h1; exact zero_ne_one h1
  · rw [h1, DynR.dyr_gr MilS.itf.boe (B.land y hW θ hθ).1 le_rfl ht.1] at h0;
    exact ht.1.ne' h0
  · have h2 := h1.unique (B.land y hW θ hθ).2
    refine hy.2.2 (finite_of_per (j := n + 1) (k := 1) one_pos ?_)
    rw [← hz, h2]; exact (B.fix y hW).1

/--
a parameter of `M` in the base that is on its own graph is a Misiurewicz parameter whose critical
orbit ends at `α`
-/
lemma own_mis {Θ W α} (B : Base Θ W α) {y : ℂ} (hy : y ∈ M) (hW : y ∈ W) {n : ℕ}
    (h : y ∈ G Θ n y) : (f y)^[n] y = α y ∧ Mis y :=
  by
  have hz : (f y)^[n] y = z y (n + 1) :=
    by
    change _ = (f y)^[n + 1] 0
    rw [Function.iterate_succ_apply]; simp [f]
  have h0 : Gr y ((f y)^[n] y) = 0 := by
    rw [hz]; change Gr y ((f y)^[n + 1] 0) = 0
    rw [Gr_iter, Gr_eq_zero hy, mul_zero]
  have h3 : (f y)^[n] y = α y :=
    by
    rcases (h : _ ∈ G0 Θ y) with h1 | ⟨θ, hθ, ⟨t, ht, h1⟩ | h1⟩
    · rw [mem_ofPred_eq, h0] at h1; exact (zero_ne_one h1).elim
    · rw [h1, DynR.dyr_gr MilS.itf.boe (B.land y hW θ hθ).1 le_rfl ht.1] at h0;
      exact (ht.1.ne' h0).elim
    · exact h1.unique (B.land y hW θ hθ).2
  obtain ⟨a1, a2⟩ := B.fix y hW
  have hs : ∀ i, z y (n + 1 + i) = α y := fun i =>
    by
    have e : z y (n + 1 + i) = (f y)^[i] (z y (n + 1)) := by
      change (f y)^[n + 1 + i] 0 = _; rw [add_comm, Function.iterate_add_apply]; rfl
    rw [e, ← hz, h3]; exact Function.iterate_fixed a1 i
  refine
    ⟨h3, ⟨n + 1, 1, one_pos, (hs 1).trans (hs 0).symm⟩, fun i hi h4 => ?_⟩
      -- `0` periodic is on the cycle, so `α = 0`
  have h5 : α y = 0 :=
    by
    have h6 : ∀ k, z y (i * k) = 0 := fun k =>
      by
      change (f y)^[i * k] 0 = 0
      rw [Function.iterate_mul]; exact Function.iterate_fixed h4 k
    have h7 := hs (i * (n + 1) - (n + 1))
    rw [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ hi), h6] at h7; exact h7.symm
  rw [(DynR.f_deriv y (α y)).deriv, h5] at a2
  norm_num at a2

/-- the rays `Rb` and `dyr Yb` are the same for `c ∈ M` -/
lemma dyr_eq {c : ℂ} (hc : c ∈ M) (θ : ℝ) {t : ℝ} (ht : 0 < t) : DynR.dyr Yb c θ t = Rb c θ t := by
  rw [DynR.dyr_conn MilS.itf.boe (Gr_eq_zero hc) ht, MilS.itf.eq c hc θ t ht]

lemma lands_dyr {c : ℂ} (hc : c ∈ M) {θ : ℝ} {w : ℂ} :
    Pseudo.Lands (DynR.dyr Yb) c θ w ↔ Pseudo.Lands Rb c θ w :=
  tendsto_congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using dyr_eq hc θ ht)

/--
**a rational parameter ray does not land in `Mrep`**: the dynamic ray `θ` lands at some `w`
stably; along the parameter ray the parameter is a point of its dynamic ray `θ`, so in the limit
`v = w`, and `v` is preperiodic
-/
theorem hland (θ : ℝ) (v : ℂ) (hθ : IsRat θ) (h : PLands Phi θ v) : v ∉ Mrep := fun hv =>
  by
  obtain ⟨l, k, hk, hm⟩ := hθ
  have hY := MilS.itf.boe
  obtain ⟨w, h1, h2, h3, h4⟩ := landing MilS.itf.rays hv hk hm
  obtain ⟨-, h5⟩ := h4 l le_rfl 1 one_pos
  rw [mul_one] at h5
  obtain ⟨u, hu, hu0, hu1, hu2⟩ :=
    DynR.stab hY hk hm (DynR.def_conn hY (Gr_eq_zero hv.1) θ) ((lands_dyr hv.1).2 h1) h5
      fun i _ => h2 i
  have hne : v ≠ w := fun e => h3 1 (by change (f v)^[1] 0 = w; rw [← e]; simp [f])
  have hpos : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨τ, hτ, h6⟩ :=
    hu2 (‖v - w‖ / 2)
      (half_pos hpos)
        -- along the parameter ray
  have h7 : ∀ᶠ g in 𝓝[>] (0 : ℝ), ‖rayG Phi θ g - u (rayG Phi θ g)‖ ≤ ‖v - w‖ / 2 :=
    by
    filter_upwards [h.eventually h6, Ioc_mem_nhdsGT hτ, self_mem_nhdsWithin] with g a1 a2 a3
    have a3 : 0 < g := a3
    have a4 := a1 g a2
    rw [DynR.dyr_top hY (by rw [DynR.param_gr MilS.itf.ext θ a3]; linarith),
      DynR.param_top MilS.itf.dh θ a3] at a4
    exact a4.le
  have h8 : Tendsto (fun g => ‖rayG Phi θ g - u (rayG Phi θ g)‖) (𝓝[>] 0) (𝓝 ‖v - w‖) :=
    by
    have := (h.sub (hu.continuousAt.tendsto.comp h)).norm
    rwa [hu0] at this
  linarith [le_of_tendsto h8 h7]

lemma comp_continuous (T : TuningData) : ∀ w, Continuous (T.comp w)
  | [] => continuous_id
  | i :: w => (T.cont i).comp (comp_continuous T w)

end MLC.Yoc
