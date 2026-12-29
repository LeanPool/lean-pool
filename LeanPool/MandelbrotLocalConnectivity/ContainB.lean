/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Contain
public import LeanPool.MandelbrotLocalConnectivity.Transport33
public import LeanPool.MandelbrotLocalConnectivity.LoopWire
public import LeanPool.MandelbrotLocalConnectivity.AnnulusReturns
public import LeanPool.MandelbrotLocalConnectivity.ArmWire

/-! # The loop bound for arbitrary points `x_i ∈ Δ_i`, and the assembly of [Jas26b, Section 12]

* Proposition 11.6 uses points `x_i ∈ Δ_i` in place of `w_i` (`loop_quant_sub`, `prop_11_6_sub`).
  The loop avoids the given connected sets `w_i ∈ Δ'_i ⊆ Δ_i` and winds zero times around them.
* Lemma 11.5 parametrizes the labeled boundary `Γ_l = ∂P_l` (`CenterCurve`, `exists_curve`).
* The closed side of this curve is `closure P_l` (`side_domain`).
* At the center, the points `h⁻¹(z_i)` lie in closed disks with half the radius of `Δ_i`
  (`center_points`).
* Sections 12.1 to 12.3 use the hypotheses `Out` and `Motion123`.
* Section 12.4 gives the bound at one parameter (`bound_at`).
* Sections 12.2 to 12.4 transport hypothesis `hl` of `mlc₁₂` to `mlc₁₄` with constants independent
  of `T` (`transported_sat`, `transported`).
* At the center, `Out` holds with `h = id` (`out_center`).

**Hypotheses.** NEW: `Motion123`, [Jas26b, Sections 12.1 to 12.3]; `Prop107`, [Jas26b, Proposition
10.7] (`ArmTen.prop_107'` proves it from `Centers.RootFacts`, Theorem A.1 and textbook facts);
`RootExt`, [Jas26b, Theorem A.1].
ACCEPTED: `CenterFacts`, `Schoenflies`, `ExtRiemann`, `RingQc`, `LeauFatou`, `Quad.Charts`,
`PortraitFacts`, `SatLink`, `DiskChoice`, `SmallJuliaSets` (only its field `zero_mem` is used);
their docstrings have the citations.

**Order of the constants**: `C₀, C₂, C` (geometry at the center, with the radius `σ_i/C` of `Δ_i`)
and `C'` (Proposition 11.6), then `C₂₁, c₈, ε', C₃` (Section 12.3), then `p₀`, then `T`, `p`, the
word, `δ`, `ζ`, `N`, `μ`.

**Differences from the paper.** (1) The points `h⁻¹(z_i)` are asked to be in the closed disks of
radius `σ_i/(2C)`; the constant `C` is fixed before Section 12.3, so this changes only `ε'` there.
(2) `hl` is for every `κ` and every family of
charts on `D(0, 1+κ)`, Section 12 for the charts of Theorem 2.1; `chart_unique` shows that they
agree on the smaller disk, and `ε'` is replaced by `min ε' κ κ'`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.ContainB
open MLC.FinOrb MLC.ArcOrder MLC.ArmLoop MLC.Cusp MLC.SatAll MLC.SatConf MLC.Vertex MLC.AMap
  MLC.SatFam MLC.SatRoot MLC.ArmWire
open MLC.LoopLength (Bp)

/-! ## 1. The loop at the center, off closed disks about the points `w_i`

`ArmWire.loop_quant_pts` removes the points `w_i`, `i ≢ 1`; Section 12 needs the points `h⁻¹(z_i)
∈ Δ_i`. The loop of `ArmLoop.loop_of_net` avoids any connected sets `Δ'_i ⊆ Δ_i` that contain
`w_i`; with closed disks the
complement is open, and the length can be compared with that in larger domains. -/

/-- `ArmLoop.loop_quant`, with connected sets `w_i ∈ Δ'_i ⊆ Δ_i` in place of the disks `Δ_i`; the
same proof -/
theorem loop_quant_sub (hU : Uniformization) (hJI : JordanIndex) (hO : OuterBoundary)
    {C : ℝ} (hC : 1 ≤ C) {C₁₉ : ℝ} (hC₁₉ : 1 ≤ C₁₉) :
    ∃ C₁₈ C' : ℝ, 1 ≤ C₁₈ ∧ 1 ≤ C' ∧ ∀ (p : ℝ) (G : ArmLoop.Dyn C), 1 ≤ p → (G.D.k : ℝ)
        ≤ p → ∀ (P : ℂ → ℂ),
      Univ (G.Wm (⌈C₁₈ * √(LoopLength.Lp p)⌉₊ * G.n))ᶜ P → ∀ Pl : Set ℂ, IsOpen Pl →
          Bornology.IsBounded Pl → IsConnected Pl →
        (∀ z ∈ frontier Pl, ∃ b ∈ Sh (2 ^ ⌈C₁₈ * √(LoopLength.Lp p)⌉₊), Near P (C₁₉ *
            √(LoopLength.Lp p)) z (G.β 1 b)) →
      ∀ Δ : ℤ → Set ℂ, (∀ i, IsPreconnected (Δ i)) → (∀ i, G.w i ∈ Δ i) → (∀ i, Δ i ⊆ G.Δ i) →
      ∃ J : ℝ → ℂ, PwSmooth J ∧ J 0 = J 1 ∧ InjOn J (Ico 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, J t ∈ (closure Pl ∪ ⋃ i : {i : ℤ // ¬ (G.n : ℤ) ∣ i - 1}, Δ i)ᶜ) ∧
        (∀ z ∈ closure Pl, wind J z = 1 ∨ wind J z = -1) ∧ (∀ i : {i : ℤ // ¬ (G.n : ℤ)
            ∣ i - 1}, ∀ z ∈ Δ i, wind J z = 0) ∧
        len (closure Pl ∪ ⋃ i : {i : ℤ // ¬ (G.n : ℤ) ∣ i - 1}, Δ i)ᶜ J ≤ ENNReal.ofReal
            (Bp p ^ C') := by
  obtain ⟨A₀, hA₀, hvar⟩ := ArmLoop.Dyn.var_S₀ hC
  obtain ⟨K₁, hK₁, hnet⟩ := ArmLoop.Dyn.net hC
  have hC0 : 0 < C := by linarith
  have hπ := Real.pi_pos
  set Λ : ℝ := 128 * C * Real.exp 7 + 2 * A₀ + 8 * π * C * Real.exp 5 with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ 128 * C * Real.exp 7 + 8 * π * C * Real.exp 5 := by positivity
    linarith
  set c₀ := Real.log Λ with hc₀
  have hc₀0 : 0 ≤ c₀ := Real.log_nonneg hΛ1
  set C₁₈ := 2 * (2 * C₁₉ + 1 + c₀) with hC₁₈
  set c₂ := Real.log (32 * π * Real.exp 3 * K₁) with hc₂
  have hc₂0 : 0 ≤ c₂ := by
    refine Real.log_nonneg ?_
    have h1 : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    have h2 : 1 ≤ 32 * π := by linarith [Real.pi_gt_three]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h1) hK₁
  refine ⟨C₁₈, C₁₈ + 1 + C₁₉ + c₂, by linarith, by linarith, fun p G hp hkp P hP Pl hPo
      hPb hPc hΓ Δ hΔ1 hΔ2 hΔ3 => ?_⟩
  set x := √(LoopLength.Lp p) with hx
  have hk2 : (2 : ℝ) ≤ G.D.k := by exact_mod_cast G.D.two_le
  have hL1 : 1 ≤ LoopLength.Lp p := by
    change 1 ≤ Real.log (10 * p)
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_sqrt.2 hL1
  have hx0 : 0 ≤ x := by linarith
  have hxL : x ^ 2 = LoopLength.Lp p := Real.sq_sqrt (by linarith)
  have hlogk : Real.log (10 * G.D.k) ≤ 2 * Real.exp x := by
    refine le_trans ?_ (sq_le_exp hx0)
    rw [hxL]; exact Real.log_le_log (by positivity) (by gcongr)
  have hlogk0 : 0 ≤ Real.log (10 * G.D.k) := Real.log_nonneg (by linarith)
  set h := ⌈C₁₈ * x⌉₊ with hh
  obtain ⟨hM1, hM2⟩ := pow_two_bounds (show 0 ≤ C₁₈ by linarith) hx0
  rw [← hh] at hM1 hM2
  -- the main lower bound for `2^h`
  have hΛM : Λ * Real.exp ((2 * C₁₉ + 1) * x) ≤ 2 ^ h := by
    refine le_trans ?_ hM1
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hΛ1), ← Real.exp_add, Real.exp_le_exp, hC₁₈, ← hc₀]
    nlinarith
  obtain ⟨hcond, hsepc⟩ := numeric₁ hC hA₀ hC₁₉ hx1 hlogk hΛM
  obtain ⟨N, hN, hNc, hNn⟩ := hnet G h
  obtain ⟨J, j1, j2, j3, j4, j5, j6, j7⟩ := loop_of_net hO (G.Wm_finite _)
      (G.Wm_nontrivial _) hP (g := G.β 1) (M := 2 ^ h) (by positivity)
    (G.β_cont 1) (fun b hb => G.Sh_mem hb) (ρ := C₁₉ * x) (by positivity) hN (hNn P hP)
        hPo hPb hPc hΓ
    (ι := {i : ℤ // ¬ (G.n : ℤ) ∣ i - 1}) (w := fun i => G.w i) (Δ := fun i => Δ i)
        (fun i => G.W_sub _ ⟨i, rfl⟩)
    (fun i => (G.windData h i.property).gw) (fun i => hΔ1 i)
    (fun i => hΔ2 i)
    (fun i z hz b hb hnear => hsepc (G.sep hU hC hP (hΔ3 i hz) hb hnear))
    (fun i Φ ℓ hΦ hΦe hℓ hℓe u v b b' hu hv hb hb' e1 e2 hd =>
      no_winding hJI (G.windData h i.property) (r := 1 / (4 * C)) (by positivity)
          (by rw [div_le_one (by positivity)]; linarith)
        (fun b hb P hP h0 => G.inj_at_arm hC hb hP h0) hP hΦ hΦe hℓ hℓe (hvar G i i.property ℓ hℓ
            hℓe) (by push_cast; exact hcond) hu hv hb hb' e1 e2 hd)
  refine ⟨J, j1, j2, j3, j4, j5, j6, j7.trans ?_⟩
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact numeric₂ hC₁₉ hK₁ hx1 hlogk0 hlogk (by positivity) hM2 hNc hc₂0

/--
`ArmLoop.Rays.prop_11_6`, **[Jas26b, Proposition 11.6]**, with arbitrary connected sets `w_i ∈
Δ'_i ⊆ Δ_i` in place of the disks `Δ_i`. The constants do not depend on the sets.
-/
theorem prop_11_6_sub (hU : Uniformization) (hJI : JordanIndex) {C : ℝ} (hC : 1 ≤ C) :
    ∃ C' ps : ℝ,
      1 ≤ C' ∧
        1 ≤ ps ∧
          ∀ p : ℝ,
            ps ≤ p →
              ∀ G : ArmLoop.Rays C p,
                G.Input →
                  G.Portrait →
                    ∀ a b : ℝ,
                      G.Cons 1 a b →
                        G.w 1 ∈ G.Sec a b →
                          ∀ g,
                            G.IsCap a b g →
                              ∀ Δ : ℤ → Set ℂ,
                                (∀ i, IsPreconnected (Δ i)) →
                                  (∀ i, G.w i ∈ Δ i) →
                                    (∀ i, Δ i ⊆ G.Δ i) →
                                      ∃ J : ℝ → ℂ,
                                        PwSmooth J ∧
                                          J 0 = J 1 ∧
                                            InjOn J (Ico 0 1) ∧
                                              (∀ t ∈ Icc (0 : ℝ) 1,
                                                  J t ∈
                                                    (closure
                                                          (G.Pl a b
                                                            ⌈4 * LoopLength.Lp p ^ 2⌉₊) ∪
                                                        ⋃ i :
                                                          { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                                          Δ i)ᶜ) ∧
                                                (∀
                                                    z ∈
                                                      closure
                                                        (G.Pl a b
                                                          ⌈4 * LoopLength.Lp p ^ 2⌉₊),
                                                    wind J z = 1 ∨ wind J z = -1) ∧
                                                  (∀ i : { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                                      ∀ z ∈ Δ i, wind J z = 0) ∧
                                                    len
                                                        (closure
                                                              (G.Pl a b
                                                                ⌈4 *
                                                                    LoopLength.Lp p ^ 2⌉₊) ∪
                                                            ⋃ i :
                                                              { i : ℤ //
                                                                ¬(G.n : ℤ) ∣ i - 1 },
                                                              Δ i)ᶜ
                                                        J ≤
                                                      ENNReal.ofReal (Bp p ^ C') :=
  by
  obtain ⟨C₁₉, ps, hC₁₉, hps, hnear⟩ := ArmLoop.Rays.gamma_near hU hC
  obtain ⟨C₁₈, C', hC₁₈, hC', hloop⟩ := loop_quant_sub hU hJI OuterB.outerBoundary hC hC₁₉
  obtain ⟨ps', hps', hpL⟩ := exists_pstar (C₁₈ + 1)
  refine
    ⟨C', max ps ps', hC', hps.trans (le_max_left _ _),
      fun p hp G hI hP a b hc hw g hg Δ hΔ1 hΔ2 hΔ3 => ?_⟩
  have hp1 : 1 ≤ p := (hps.trans (le_max_left _ _)).trans hp
  have hx := hpL p ((le_max_right _ _).trans hp)
  obtain ⟨gl, H, hPl⟩ := ArmLoop.Rays.exists_Pl hU hP hc hw hg ⌈4 * LoopLength.Lp p ^ 2⌉₊
  obtain ⟨P, hPu⟩ := G.exists_Y hU (⌈C₁₈ * √(LoopLength.Lp p)⌉₊ * G.n)
  have hL0 : 0 ≤ LoopLength.Lp p := Real.log_nonneg (by linarith)
  have hxL : √(LoopLength.Lp p) ^ 2 = LoopLength.Lp p := Real.sq_sqrt hL0
  have hhl :
    (⌈C₁₈ * √(LoopLength.Lp p)⌉₊ : ℝ) + 2 * LoopLength.Lp p ^ 2 ≤
      ⌈4 * LoopLength.Lp p ^ 2⌉₊ :=
    by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ C₁₈ * √(LoopLength.Lp p) by positivity)).le
    have h2 := Nat.le_ceil (4 * LoopLength.Lp p ^ 2)
    set x := √(LoopLength.Lp p)
    have h0 : 2 ≤ x := by linarith
    have h4 : (C₁₈ + 1) * x ≤ x * x := by gcongr
    have h5 : 1 ≤ x ^ 2 := by nlinarith
    have h3 : x ^ 2 ≤ LoopLength.Lp p ^ 2 := by rw [← hxL]; nlinarith
    linarith
  exact
    hloop p G.toDyn hp1 G.k_le P hPu _ hPl.opn hPl.bdd hPl.conn
      (hnear p ((le_max_left _ _).trans hp) G hI hP a b hc hw g hg _ _ hhl gl H hPl P hPu) Δ
      hΔ1 hΔ2 hΔ3

/-! ## 2. The curve `Γ_l` at the center, and the output of Section 12.3 -/

/--
the point of depth `d` (height `2^{-d}`) of the ray `σ` at the vertex, at the center; `false ↔ a =
ϑ₋`, `true ↔ b = ϑ₊`
-/
noncomputable def rayPt {C p : ℝ} (G : ArmLoop.Rays C p) (a b : ℝ) (σ : Bool) (d : ℝ) : ℂ :=
  G.ψ (exp (((2 : ℝ) ^ (-d) : ℝ) + 2 * π * ((if σ then b else a : ℝ)) * I))

/--
a parametrization `J₀` of the curve `Γ_l = ∂P_l` at the center [Jas26b, Lemma 11.5], with the
finite set `T` of the parameters of its landing points. `F₀^l`, `F₀ = f_{c_H}^n`, maps the other
points to the cap or to the open rays
of `Γ_0`, and the landing points to the vertex `α`; near a landing point the curve runs, on each
side, over one ray.
-/
structure CenterCurve {C p : ℝ} (G : ArmLoop.Rays C p) (a b : ℝ) (l : ℕ) (J₀ : ℝ → ℂ)
    (T : Set ℝ) : Prop where
  cont : ContinuousOn J₀ (Icc 0 1)
  closed : J₀ 0 = J₀ 1
  inj : InjOn J₀ (Ico 0 1)
  fin : T.Finite
  base : T ⊆ Ioo 0 1
  off :
    ∀ t ∈ Icc (0 : ℝ) 1,
      t ∉ T →
        (∃ θ ∈ Icc a b, (MLC.f G.c)^[l * G.n] (J₀ t) = G.ψ (exp (1 + 2 * π * θ * I))) ∨
          ∃ σ, ∃ d > 0, (MLC.f G.c)^[l * G.n] (J₀ t) = rayPt G a b σ d
  on : ∀ t ∈ T, (MLC.f G.c)^[l * G.n] (J₀ t) = G.β 1 1
  left :
    ∀ t ∈ T, ∃ σ, ∀ᶠ s in 𝓝[<] t, ∃ d > 0, (MLC.f G.c)^[l * G.n] (J₀ s) = rayPt G a b σ d
  right :
    ∀ t ∈ T, ∃ σ, ∀ᶠ s in 𝓝[>] t, ∃ d > 0, (MLC.f G.c)^[l * G.n] (J₀ s) = rayPt G a b σ d

/--
**The output of Section 12.3 at one parameter** `c = ψ_H(μ)`: the marked quasiconformal map `h`
from the center to `c`, with dilatation `Q`, and the points `q_i = h⁻¹(z_i)`. The disks are half
the disks `Δ_i = D(w_i, σ_i/C)` of
Section 11.4 ("`h⁻¹(z_i) ∈ Δ_i` at the center"). `marked`: `h` carries `F₀^{-l}(Γ_0)` with its
labels, which gives `Contain.Marked` for every set `K` of points of height `0` with `F(K) ⊆ K`
that meets the curve.
-/
structure Out {C p : ℝ} (G : ArmLoop.Rays C p) (a b : ℝ) (l : ℕ) (c : ℂ) (Q : ℝ)
    (h : ℂ ≃ₜ ℂ) (q : ℕ → ℂ) : Prop where
  one_le : 1 ≤ Q
  qc : Centers.Qc Q h
  marks : ∀ i, 1 ≤ i → i ≤ G.n → h (q i) = (MLC.f c)^[i] 0
  near : ∀ i : ℕ, 1 ≤ i → i ≤ G.n → q i ∈ closedBall (G.w i) (spacing G.W (G.w i) / (2 * C))
  marked :
    ∀ J₀ T,
      CenterCurve G a b l J₀ T →
        ∀ K : Set ℂ,
          (∀ z ∈ K, Gr c z = 0) →
            MapsTo (MLC.f c)^[G.n] K K →
              (∃ t ∈ Icc (0 : ℝ) 1, h (J₀ t) ∈ K) →
                ∃ α R, Contain.Marked (MLC.f c)^[G.n] K α R l (fun t => h (J₀ t)) T

/--
**[Jas26b, Sections 12.1 to 12.3]**, NEW, PROVED where used (`Transport.motion123`), as the
hypothesis of the assembly: for the actual components, with `l = ⌈4L²⌉`, the marked map exists for
`|μ - ζ| < εₛ/16`, `εₛ = ε'/(16 N²)`, with dilatation at most `3^{C'(1 + log N)}`. The
constants come in the order of the paper: after `C`, the constant of the disks `Δ_i`, and before
`p`, the component, `δ`, `ζ` and `N`.
-/
def Motion123 (κ εF : ℝ) : Prop :=
  ∀ C₀ C₂ C : ℝ,
    1 ≤ C →
      ∃ (C₂₁ : ℕ) (c₈ ε' C' : ℝ) (p₀ : ℕ),
        0 < c₈ ∧
          0 < ε' ∧
            0 ≤ C' ∧
              ∀ p : ℕ,
                p₀ ≤ p →
                  ∀ S : SatComp κ εF,
                    SatChain κ εF p S.ψp S.nm →
                      S.k ≤ p →
                        ∀ (K : Config C₀) (th : ℤ → ℤ → ℝ) (D : Center.Data C₂)
                          (Z : Short.Dyn D) (R : ArmLoop.Rays C p),
                          Center113 S K th Z R →
                            ∀ a b : ℝ,
                              R.Cons 1 a b →
                                R.w 1 ∈ R.Sec a b →
                                  ∀ (δ : ℝ) (ζ : ℂ),
                                    1 / p ≤ δ →
                                      δ ≤ 1 →
                                        ‖ζ‖ = 1 →
                                          δ ≤ ‖1 - ζ‖ →
                                            ∀ N : ℕ,
                                              (LoopLength.Bd p δ + 1 + Real.log N) ^ C₂₁ ≤
                                                  N →
                                                ⌈4 * LoopLength.Lp p ^ 2⌉₊ + 10 ≤ N →
                                                  1 / (c₈ * δ) ≤ N →
                                                    ∀ μ,
                                                      ‖μ - ζ‖ <
                                                          ε' / (16 * (N : ℝ) ^ 2) / 16 →
                                                        Gr (S.ψ μ) 0 = 0 →
                                                          ∃
                                                            Q ≤
                                                              (3 : ℝ) ^
                                                                (C' * (1 + Real.log N)),
                                                            ∃ h q,
                                                              Out R a b
                                                                ⌈4 * LoopLength.Lp p ^ 2⌉₊
                                                                (S.ψ μ) Q h q

/-! ## 3. The closed side of a curve that bounds a domain -/

/-- a simple closed curve in the unit circle winds about `0` -/
lemma wind_circle_ne {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) (hi : InjOn u (Ico 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1) : wind u 0 ≠ 0 :=
  by
  intro h
  obtain ⟨L, h1, h2⟩ :=
    exists_log_path hu (q := 0) fun t ht h0 => by
      have := hn t ht
      rw [h0, norm_zero] at this
      exact zero_ne_one this
  have h3 := wind_eq h1 h2
  rw [h, mul_zero, sub_eq_zero] at h3
  simp only [sub_zero] at h2
  have hre : ∀ t ∈ Icc (0 : ℝ) 1, (L t).re = 0 := fun t ht => by
    have := hn t ht
    rwa [← h2 t ht, Complex.norm_exp, Real.exp_eq_one_iff] at this
  set g : ℝ → ℝ := fun t => (L t).im with hg
  have hgc : ContinuousOn g (Icc 0 1) := continuous_im.comp_continuousOn h1
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g s = g t → u s = u t :=
    fun s hs t ht he => by
      rw [← h2 s hs, ← h2 t ht]
      congr 1
      exact Complex.ext (by rw [hre s hs, hre t ht]) he
  have hg01 : g 0 = g 1 := by simp only [hg]; rw [h3]
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hne : g 0 ≠ g (1 / 2) := fun he => by
    have := hi (by norm_num) (by norm_num) (key 0 (by norm_num) _ hm he); norm_num at this
  set m := (g 0 + g (1 / 2)) / 2 with hmd
  have hs1 : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hs2 : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
  have hu1 : m ∈ uIcc (g 0) (g (1 / 2)) :=
    by
    rw [mem_uIcc]; rcases le_total (g 0) (g (1 / 2)) with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hu2 : m ∈ uIcc (g (1 / 2)) (g 1) := by rw [← hg01, uIcc_comm]; exact hu1
  obtain ⟨s, hs, e1⟩ :=
    intermediate_value_uIcc (hgc.mono (by rw [uIcc_of_le (by norm_num)]; exact hs1)) hu1
  obtain ⟨t, ht, e2⟩ :=
    intermediate_value_uIcc (hgc.mono (by rw [uIcc_of_le (by norm_num)]; exact hs2)) hu2
  rw [uIcc_of_le (by norm_num)] at hs ht
  have hsm : s ≠ 1 / 2 := fun h => hne (by rw [h] at e1; linarith)
  have htm : t ≠ 1 := fun h => hne (by rw [h, ← hg01] at e2; linarith)
  have hs' : s < 1 / 2 := lt_of_le_of_ne hs.2 hsm
  have h5 :=
    hi ⟨hs.1, by linarith⟩ ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 htm⟩
      (key s (hs1 hs) t (hs2 ht) (by rw [e1, e2]))
  linarith [ht.1]

/-- **the closed side of a simple closed curve that is the boundary of a bounded domain is the
closure of the domain**; the curve winds about the points of the domain -/
theorem side_domain (hS : Annul.Schoenflies) {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J
    0 = J 1) (hi : InjOn J (Ico 0 1)) {V : Set ℂ} (hVo : IsOpen V) (hVc : IsConnected V)
    (hVb : Bornology.IsBounded V) (hfr : frontier V = J '' Icc 0 1) :
    Contain.side J = closure V ∧ ∀ z ∈ V, (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z) ∧ wind J z ≠ 0 := by
  obtain ⟨g, hg⟩ := hS J hJ h01 hi
  set u : ℝ → ℂ := fun t => g.symm (J t) with hu
  have hun : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1 := fun t ht => by
    obtain ⟨y, hy, hy'⟩ : J t ∈ g '' sphere 0 1 := hg ▸ mem_image_of_mem J ht
    rw [hu]; simp only [← hy', g.symm_apply_apply]; exact mem_sphere_zero_iff_norm.1 hy
  have hw0 : wind u 0 ≠ 0 := wind_circle_ne (g.symm.continuous.comp_continuousOn hJ) (fun s hs t
      ht h => hi hs ht (g.symm.injective h)) hun
  have hw := Contain.wind_homeo g (J := u) (g.symm.continuous.comp_continuousOn hJ) (z := 0) (fun
      t ht h => by have := hun t ht; rw [h, norm_zero] at this; exact zero_ne_one this) hw0
  have he : (fun t => g (u t)) = J := funext fun t => g.apply_symm_apply _
  rw [he] at hw
  have hoff0 : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ g 0 := fun t ht h => by
    have := hun t ht; simp only [hu, h, g.symm_apply_apply, norm_zero] at this; exact zero_ne_one
        this
  have hside := Contain.side_eq hJ h01 g hg hoff0 hw
  -- the domain in the coordinate of `g`
  set W : Set ℂ := g ⁻¹' V with hW
  have hWo : IsOpen W := hVo.preimage g.continuous
  have hWe : W = g.symm '' V := (g.symm.image_eq_preimage_symm V).symm
  have hWc : IsConnected W := by rw [hWe]; exact hVc.image _ g.symm.continuous.continuousOn
  have hWcl : closure W = g ⁻¹' closure V := (g.preimage_closure V).symm
  have hWfr : frontier W = sphere 0 1 := by
    rw [hW, ← g.preimage_frontier, hfr, ← hg, g.injective.preimage_image]
  have hWs : ∀ z ∈ W, ‖z‖ ≠ 1 := fun z hz h => by
    have : z ∈ frontier W := hWfr ▸ mem_sphere_zero_iff_norm.2 h
    rw [hWo.frontier_eq] at this; exact this.2 hz
  have hcl : ∀ z ∈ closure W, ‖z‖ ≠ 1 → z ∈ W := fun z hz h => by
    by_contra hc
    have : z ∈ frontier W := by rw [hWo.frontier_eq]; exact ⟨hz, hc⟩
    exact h (mem_sphere_zero_iff_norm.1 (hWfr ▸ this))
  have hWb : W ⊆ ball 0 1 := by
    by_contra hc
    obtain ⟨z, hz, hz1⟩ := not_subset.1 hc
    have hz2 : 1 < ‖z‖ := lt_of_le_of_ne (by simpa using hz1) (hWs z hz).symm
    have h1 : {w : ℂ | 1 < ‖w‖} ⊆ W := Contain.isPreconnected_out.subset_of_closure_inter_subset
        hWo ⟨z, hz2, hz⟩ fun w hw => hcl w hw.1 (ne_of_gt hw.2)
    obtain ⟨B, hB⟩ := (hVb.isCompact_closure.image g.symm.continuous).isBounded.exists_norm_le
    have h2 : (((|B| + 2 : ℝ)) : ℂ) ∈ W := h1 (by
      rw [mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
          [abs_nonneg B])
    have h3 := hB _ (mem_image_of_mem g.symm (subset_closure h2))
    rw [g.symm_apply_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
    linarith [le_abs_self B]
  have hWeq : W = ball 0 1 := by
    refine hWb.antisymm ?_
    obtain ⟨z, hz⟩ := hWc.nonempty
    exact (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hWo ⟨z, hWb hz,
        hz⟩ fun w hw => hcl w hw.1 (ne_of_lt (mem_ball_zero_iff.1 hw.2))
  have hscl : Contain.side J = closure V := by
    have h1 : closure V = g '' closure W := by rw [hWcl, image_preimage_eq _ g.surjective]
    rw [hside, h1, hWeq, closure_ball _ one_ne_zero]
  refine ⟨hscl, fun z hz => ?_⟩
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z := fun t ht h => by
    have h2 : z ∈ frontier V := hfr ▸ ⟨t, ht, h⟩
    rw [hVo.frontier_eq] at h2; exact h2.2 hz
  refine ⟨h1, ?_⟩
  have h2 : z ∈ Contain.side J := hscl ▸ subset_closure hz
  rcases h2 with ⟨t, ht, h⟩ | h
  · exact absurd h (h1 t ht)
  · exact h

/-! ## 4. The parametrization of `Γ_l` -/

/-- the angle of the ray `σ` -/
noncomputable def an (a b : ℝ) (σ : Bool) : ℝ := if σ then b else a

section curve
variable {C p : ℝ} {G : ArmLoop.Rays C p} {a b : ℝ}

/-- the ray `σ` with its landing point, up to height `1` -/
noncomputable def seg (G : ArmLoop.Rays C p) (a b : ℝ) (σ : Bool) : Set ℂ :=
  (fun s : ℝ => G.ψ (exp (s + 2 * π * an a b σ * I))) '' Icc 0 1

lemma ray_mem (s θ : ℝ) (hs : 0 ≤ s) : 1 ≤ ‖exp (s + 2 * π * θ * I : ℂ)‖ := by
  rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_le_exp hs

lemma seg_compact (σ : Bool) : IsCompact (seg G a b σ) :=
  isCompact_Icc.image_of_continuousOn (G.ψ_cont.comp (by fun_prop) fun s hs => ray_mem s _ hs.1)

lemma an_land (hc : G.Cons 1 a b) (σ : Bool) : G.ψ (ex (an a b σ)) = G.β 1 1 := by
  cases σ <;> simp [an, hc.land_a, hc.land_b]

lemma ray_zero (hc : G.Cons 1 a b) (σ : Bool) :
    G.ψ (exp ((0 : ℝ) + 2 * π * an a b σ * I)) = G.β 1 1 := by
  rw [ArmLoop.Rays.exp_ray_zero, an_land hc]

lemma ray_pos_ne (hc : G.Cons 1 a b) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    G.ψ (exp (s + 2 * π * θ * I)) ≠ G.β 1 1 :=
  by
  rw [← hc.land_a]
  exact
    G.ψ_ne_of_lt (by rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 hs)
      (norm_ex a)

lemma seg_inter (hc : G.Cons 1 a b) : seg G a b false ∩ seg G a b true ⊆ {G.β 1 1} := by
  rintro _ ⟨⟨s, hs, rfl⟩, ⟨s', hs', h⟩⟩
  have hne : ex (an a b false) ≠ ex (an a b true) := (ArmLoop.Rays.ex_ne_of_mem hc.lt hc.lt').symm
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0]; exact ray_zero hc false
  · exact absurd h.symm (ArmLoop.Rays.ray_ne h0 hs'.1 hne)

/-- a point of a ray below height `1`, off the vertex -/
lemma seg_ray (hc : G.Cons 1 a b) {σ : Bool} {z : ℂ} (hz : z ∈ seg G a b σ) (h0 : z ≠ G.β 1 1) :
    (∃ d > 0, z = rayPt G a b σ d) ∨ z = G.ψ (exp (1 + 2 * π * an a b σ * I)) := by
  obtain ⟨s, hs, rfl⟩ := hz
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h => h0 (by simp only; rw [← h]; exact ray_zero hc σ)
  rcases hs.2.lt_or_eq with h1 | h1
  · left
    refine ⟨-Real.logb 2 s, neg_pos.2 (Real.logb_neg one_lt_two hs0 h1), ?_⟩
    simp only [rayPt, neg_neg, Real.rpow_logb two_pos (by norm_num) hs0, an]
  · right; simp only [h1, ofReal_one]

/-- the cap at height `1` -/
noncomputable def cap (G : ArmLoop.Rays C p) (a b : ℝ) : Set ℂ :=
  (fun θ : ℝ => G.ψ (exp (1 + 2 * π * θ * I))) '' Icc a b

lemma cap_compact : IsCompact (cap G a b) := by
  refine isCompact_Icc.image_of_continuousOn (G.ψ_cont.comp (by fun_prop) fun θ _ => ?_)
  have := ray_mem 1 θ zero_le_one; rwa [ofReal_one] at this

lemma cap_ne (hc : G.Cons 1 a b) : G.β 1 1 ∉ cap G a b := by
  rintro ⟨θ, -, h⟩
  have := ray_pos_ne hc one_pos θ
  rw [ofReal_one] at this; exact this h

lemma sphere_cover {g : ℂ → ℂ} (hg : G.IsCap a b g) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    g ζ ∈ cap G a b ∨ ∃ σ, g ζ ∈ seg G a b σ :=
  by
  have h : g ζ ∈ g '' sphere 0 1 := ⟨ζ, mem_sphere_zero_iff_norm.2 hζ, rfl⟩
  rw [hg.sphere] at h
  obtain ⟨s, hs, θ, hθ, h1 | h1 | h1, h2⟩ := h
  · exact Or.inr ⟨false, s, hs, by rw [h2, h1]; rfl⟩
  · exact Or.inr ⟨true, s, hs, by rw [h2, h1]; rfl⟩
  · exact Or.inl ⟨θ, hθ, by rw [h2, h1, ofReal_one]⟩

/--
**one-sided labels**: a continuous curve in `∂P₀` that tends to the vertex, but avoids it, runs in
the end in one ray
-/
lemma one_ray (hc : G.Cons 1 a b) {c : ℝ → ℂ} {I' : Set ℝ} (hI : IsPreconnected I')
    (hcI : ContinuousOn c I') (h0 : ∀ s ∈ I', c s ≠ G.β 1 1)
    (h1 : ∀ s ∈ I', c s ∉ cap G a b ∧ ∃ σ, c s ∈ seg G a b σ) :
    ∃ σ, ∀ s ∈ I', ∃ d > 0, c s = rayPt G a b σ d :=
  by
  have hp :=
    isPreconnected_closed_iff.1 (hI.image c hcI) _ _
      (seg_compact (G := G) (a := a) (b := b) false).isClosed
      (seg_compact (G := G) (a := a) (b := b) true).isClosed
      (by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨σ, h⟩ := (h1 s hs).2
        cases σ
        · exact Or.inl h
        · exact Or.inr h)
  have key : ∃ σ, ∀ s ∈ I', c s ∈ seg G a b σ :=
    by
    by_contra! hcon
    obtain ⟨s, hs, k1⟩ := hcon false
    obtain ⟨t, ht, k2⟩ := hcon true
    obtain ⟨σ, h3⟩ := (h1 s hs).2
    obtain ⟨τ, h4⟩ := (h1 t ht).2
    cases σ
    · exact k1 h3
    cases τ
    · obtain ⟨_, ⟨r, hr, rfl⟩, h5⟩ := hp ⟨c t, ⟨t, ht, rfl⟩, h4⟩ ⟨c s, ⟨s, hs, rfl⟩, h3⟩
      exact h0 r hr (seg_inter hc h5)
    · exact k2 h4
  obtain ⟨σ, hσ⟩ := key
  refine
    ⟨σ, fun s hs =>
      (seg_ray hc (hσ s hs) (h0 s hs)).resolve_right fun h =>
        (h1 s hs).1 ⟨an a b σ, ?_, h.symm⟩⟩
  cases σ
  · exact ⟨le_rfl, hc.lt.le⟩
  · exact ⟨hc.lt.le, le_rfl⟩

/-- **The curve `Γ_l`** [Jas26b, Lemma 11.5] as a parametrized simple closed curve with labels -/
theorem exists_curve (hc : G.Cons 1 a b) {g : ℂ → ℂ} (hg : G.IsCap a b g) {l : ℕ} {gl H : ℂ → ℂ}
    (h : G.IsPl a b g l gl H) :
    ∃ J₀ T, CenterCurve G a b l J₀ T ∧ J₀ '' Icc 0 1 = frontier (G.Pl a b l) := by
  have hπ := Real.pi_pos
  -- the parameter of the vertex
  obtain ⟨ζ, hζ, hζα⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ g ζ = G.β 1 1 := by
    have h1 : G.β 1 1 ∈ g '' sphere 0 1 := by
      rw [hg.sphere]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, a, ⟨le_rfl, hc.lt.le⟩, Or.inl rfl,
          by rw [ArmLoop.Rays.exp_ray_zero, hc.land_a]⟩
    obtain ⟨ζ, h2, h3⟩ := h1
    exact ⟨ζ, mem_sphere_zero_iff_norm.1 h2, h3⟩
  have hM0 : 2 ^ l ≠ 0 := by positivity
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq (-ζ) (Nat.pos_of_ne_zero hM0)
  have hu₀n : ‖u₀‖ = 1 := by
    have := congrArg norm hu₀; rw [norm_pow, norm_neg, hζ] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM0).1 this
  have hu00 : u₀ ≠ 0 := norm_pos_iff.1 (by rw [hu₀n]; exact one_pos)
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by rw [hζ]; exact one_pos)
  set e : ℝ → ℂ := fun t => u₀ * ex t with he
  have hec : Continuous e := by simp only [he, ex]; fun_prop
  have hen : ∀ t, ‖e t‖ = 1 := fun t => by simp only [he]; rw [norm_mul, hu₀n, norm_ex, one_mul]
  have hem : ∀ t, e t ∈ closedBall (0 : ℂ) 1 := fun t => mem_closedBall_zero_iff.2 (hen t).le
  set J₀ : ℝ → ℂ := fun t => gl (e t) with hJ
  set F : ℝ → ℂ := fun t => (MLC.f G.c)^[l * G.n] (J₀ t) with hF
  have hFe : ∀ t, F t = g (e t ^ 2 ^ l) := fun t => h.model _ (hen t).le
  have hpn : ∀ t, ‖e t ^ 2 ^ l‖ = 1 := fun t => by rw [norm_pow, hen, one_pow]
  have hFc : Continuous F := by
    have h1 : F = fun t => g (e t ^ 2 ^ l) := funext hFe
    rw [h1]; exact hg.cont.comp_continuous (by fun_prop) fun t => mem_closedBall_zero_iff.2 (hpn
        t).le
  have hexp : ∀ t : ℝ, e t ^ 2 ^ l = -ζ * ex (2 ^ l * t) := fun t => by
    simp only [he]; rw [mul_pow, hu₀, ex, ex,
        ← Complex.exp_natCast_mul]; push_cast; congr 2; ring_nf
  have hFα : ∀ t, F t = G.β 1 1 ↔ ex (2 ^ l * t) = -1 := fun t => by
    rw [hFe, ← hζα]
    constructor
    · intro h1
      have h2 := hg.inj (mem_closedBall_zero_iff.2 (hpn t).le) (mem_closedBall_zero_iff.2 hζ.le) h1
      rw [hexp] at h2
      exact mul_left_cancel₀ (neg_ne_zero.2 hζ0) (by rw [h2]; ring)
    · intro h1; rw [hexp, h1]; congr 1; ring
  have hhalf : ∀ t : ℝ, ex (2 ^ l * t) = -1 ↔ ∃ m : ℤ, 2 ^ l * t = 1 / 2 + m := fun t => by
    have h1 : ex (1 / 2) = -1 := by rw [ex, show (2 * π * ((1 / 2 : ℝ) : ℂ) * I) =
        π * I by push_cast; ring, exp_pi_mul_I]
    rw [← h1, ex_eq]
  have hMr : (0 : ℝ) < 2 ^ l := by positivity
  set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ F t = G.β 1 1} with hT
  have hTb : T ⊆ Ioo 0 1 := fun t ht => by
    obtain ⟨m, hm⟩ := (hhalf t).1 ((hFα t).1 ht.2)
    refine ⟨lt_of_le_of_ne ht.1.1 fun h0 => ?_, lt_of_le_of_ne ht.1.2 fun h0 => ?_⟩
    · rw [← h0, mul_zero] at hm
      have : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * m + 1 : ℝ) = 0)
      omega
    · rw [h0, mul_one] at hm
      have : (2 * 2 ^ l : ℤ) = 1 + 2 * m := by exact_mod_cast (by linarith : (2 * 2 ^ l : ℝ) =
          1 + 2 * m)
      omega
  have hTf : T.Finite := by
    refine ((finite_Icc (-1 : ℤ) (2 ^ l)).image fun m : ℤ => (1 / 2 + (m : ℝ)) / 2 ^ l).subset fun
        t ht => ?_
    obtain ⟨m, hm⟩ := (hhalf t).1 ((hFα t).1 ht.2)
    refine ⟨m, ⟨?_, ?_⟩, by simp only; rw [← hm, mul_div_cancel_left₀ _ hMr.ne']⟩
    · have : 0 ≤ 2 ^ l * t := mul_nonneg hMr.le ht.1.1
      have h1 : (-1 : ℝ) ≤ m := by linarith
      exact_mod_cast h1
    · have : 2 ^ l * t ≤ 2 ^ l := mul_le_of_le_one_right hMr.le ht.1.2
      have h1 : (m : ℝ) ≤ 2 ^ l := by linarith
      exact_mod_cast h1
  -- near a landing point
  have hnear : ∀ t ∈ T, ∃ η > 0, ∀ s, |s - t| < η → s ≠ t → F s ≠ G.β 1 1 ∧ F s ∉ cap G a b ∧ ∃ σ,
      F s ∈ seg G a b σ := fun t ht => by
    have h1 : ∀ᶠ s in 𝓝 t, F s ∉ cap G a b := hFc.continuousAt.eventually
        (cap_compact.isClosed.isOpen_compl.mem_nhds (by rw [ht.2]; exact cap_ne hc))
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min η (1 / 2 ^ l), by positivity, fun s hs hst => ?_⟩
    have h3 := h2 (show dist s t < η by rw [Real.dist_eq]; exact hs.trans_le (min_le_left _ _))
    refine ⟨fun h4 => hst ?_, h3, ?_⟩
    rotate_left
    · have := sphere_cover hg (hpn s)
      rw [← hFe] at this
      exact this.resolve_left h3
    obtain ⟨m, hm⟩ := (hhalf t).1 ((hFα t).1 ht.2)
    obtain ⟨m', hm'⟩ := (hhalf s).1 ((hFα s).1 h4)
    have h5 : |((m' - m : ℤ) : ℝ)| < 1 := by
      have e1 : ((m' - m : ℤ) : ℝ) = 2 ^ l * (s - t) := by push_cast; linarith
      rw [e1, abs_mul, abs_of_pos hMr]
      have := hs.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hMr, mul_comm] at this
    have h6 : m' - m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    have h7 : 2 ^ l * s = 2 ^ l * t := by rw [hm, hm', show m' = m by omega]
    exact mul_left_cancel₀ hMr.ne' h7
  refine ⟨J₀, T, ⟨?_, ?_, ?_, hTf, hTb, fun t ht htT => ?_, fun t ht => ht.2, fun t ht => ?_,
      fun t ht => ?_⟩, ?_⟩
  · exact (h.cont.comp_continuous hec hem).continuousOn
  · simp only [hJ, he]; congr 2
    rw [ex_eq]; exact ⟨-1, by push_cast; ring⟩
  · intro s hs t ht hst
    have h1 := mul_left_cancel₀ hu00 (h.inj (hem s) (hem t) hst)
    obtain ⟨m, hm⟩ := ex_eq.1 h1
    have h2 : |(m : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have h3 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    rw [h3] at hm; simpa using hm
  · have hα : F t ≠ G.β 1 1 := fun h1 => htT ⟨ht, h1⟩
    have h1 := sphere_cover hg (hpn t)
    rw [← hFe] at h1
    rcases h1 with ⟨θ, hθ, h2⟩ | ⟨σ, h2⟩
    · exact Or.inl ⟨θ, hθ, h2.symm⟩
    · rcases seg_ray hc h2 hα with ⟨d, hd, h3⟩ | h3
      · exact Or.inr ⟨σ, d, hd, h3⟩
      · refine Or.inl ⟨an a b σ, ?_, h3⟩
        cases σ
        · exact ⟨le_rfl, hc.lt.le⟩
        · exact ⟨hc.lt.le, le_rfl⟩
  · obtain ⟨η, hη, h1⟩ := hnear t ht
    have h2 : ∀ s ∈ Ioo (t - η) t, |s - t| < η ∧ s ≠ t :=
      fun s hs => ⟨by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.1], hs.2.ne⟩
    obtain ⟨σ, hσ⟩ := one_ray hc isPreconnected_Ioo hFc.continuousOn (fun s hs => (h1 s (h2 s
        hs).1 (h2 s hs).2).1) (fun s hs => (h1 s (h2 s hs).1 (h2 s hs).2).2)
    exact ⟨σ, by filter_upwards [Ioo_mem_nhdsLT (show t - η < t by
      linarith)] with s hs using hσ s hs⟩
  · obtain ⟨η, hη, h1⟩ := hnear t ht
    have h2 : ∀ s ∈ Ioo t (t + η), |s - t| < η ∧ s ≠ t :=
      fun s hs => ⟨by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2], hs.1.ne'⟩
    obtain ⟨σ, hσ⟩ := one_ray hc isPreconnected_Ioo hFc.continuousOn (fun s hs => (h1 s (h2 s
        hs).1 (h2 s hs).2).1) (fun s hs => (h1 s (h2 s hs).1 (h2 s hs).2).2)
    exact ⟨σ, by filter_upwards [Ioo_mem_nhdsGT (show t < t + η by
      linarith)] with s hs using hσ s hs⟩
  · rw [← h.bd]
    ext z; constructor
    · rintro ⟨t, -, rfl⟩; exact ⟨e t, mem_sphere_zero_iff_norm.2 (hen t), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hw1 := mem_sphere_zero_iff_norm.1 hw
      have h1 : ‖w / u₀‖ = 1 := by rw [norm_div, hw1, hu₀n, div_one]
      set θ := arg (w / u₀) / (2 * π) with hθ
      refine ⟨Int.fract θ, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      have h2 : ex (Int.fract θ) = w / u₀ := by
        have h3 : ex (Int.fract θ) = ex θ := ex_eq.2 ⟨-⌊θ⌋, by rw [Int.fract]; push_cast; ring⟩
        rw [h3, ex, hθ]
        have h4 := Complex.norm_mul_exp_arg_mul_I (w / u₀)
        rw [h1, ofReal_one, one_mul] at h4
        rw [← h4, h4]; nth_rw 2 [← h4]; congr 1
        have : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
        push_cast; field_simp
      simp only [hJ, he]; rw [h2, mul_div_cancel₀ _ hu00]

end curve

/-! ## 5. The bound at the center for the points `h⁻¹(z_i)` -/

/--
**The loop at the center for arbitrary points** `q_i` of the closed half disks of `Δ_i` [Jas26b,
Section 12.4, first sentence of the second paragraph, with Proposition 11.6], at the center of
every satellite component in a chain with
denominators at most `p`: with the curve `Γ_l`, `l = ⌈4L²⌉`, the loop length of its closed side
and the points `q_2, …, q_n` is at most `B^{C'}`. `C'` and `p₀` are chosen before `p`, the
component and the points. NEW: `h107`,
Proposition 10.7. ACCEPTED: `F`, `hS`. -/
theorem center_points (F : CenterFacts) (hS : Annul.Schoenflies) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ)
    (h107 : ∀ C₁ : ℝ, 1 ≤ C₁ → Prop107 κ C₁) :
    ∃ (C₀ C₂ C C' : ℝ) (p₀ : ℕ),
      1 ≤ C ∧
        1 ≤ C' ∧
          ∀ p : ℕ,
            p₀ ≤ p →
              ∀ S : SatComp κ εF,
                SatChain κ εF p S.ψp S.nm →
                  S.k ≤ p →
                    ∃ (K : Config C₀) (th : ℤ → ℤ → ℝ) (D : Center.Data C₂) (Z :
                      Short.Dyn D) (R : ArmLoop.Rays C p) (a b : ℝ) (J₀ : ℝ → ℂ) (T :
                      Set ℝ),
                      Center113 S K th Z R ∧
                        R.Cons 1 a b ∧
                          R.w 1 ∈ R.Sec a b ∧
                            CenterCurve R a b ⌈4 * LoopLength.Lp p ^ 2⌉₊ J₀ T ∧
                              Contain.side J₀ =
                                  closure (R.Pl a b ⌈4 * LoopLength.Lp p ^ 2⌉₊) ∧
                                ∀ q : ℕ → ℂ,
                                  (∀ i : ℕ,
                                      1 ≤ i →
                                        i ≤ R.n →
                                          q i ∈
                                            closedBall (R.w i)
                                              (spacing R.W (R.w i) / (2 * C))) →
                                    (∀ t ∈ Icc (0 : ℝ) 1, J₀ t ≠ q 1) ∧
                                      wind J₀ (q 1) ≠ 0 ∧
                                        Disjoint (Contain.side J₀) (q '' Icc 2 R.n) ∧
                                          Annul.loopLen (Contain.side J₀) (q '' Icc 2 R.n) ≤
                                            Bp p ^ C' :=
  by
  obtain ⟨C₁, hC₁, hch⟩ := exists_chain F.schottky F.basin F.parabolic hκ hεF hFκ
  obtain ⟨C₀, C₂, C, p₀, hC, H⟩ :=
    exists_center113 F.schottky F.basin F.parabolic F.jordan F.cusp F.unif F.gauss
      F.blaschke F.centers F.omega F.motion F.julia F.rays hκ hεF hFκ (by linarith)
      (h107 C₁ hC₁)
  obtain ⟨C', ps, hC', -, H'⟩ := prop_11_6_sub F.unif F.index hC
  refine ⟨C₀, C₂, C, C', max p₀ ⌈ps⌉₊, hC, hC', fun p hp S hSc hk => ?_⟩
  obtain ⟨E, th, D, Z, R, X⟩ :=
    H p ((le_max_left _ _).trans hp) S (hch p _ _ (.sat S hSc hk)) hk
  obtain ⟨i₀, hc, hw⟩ := exists_sector X.at_ X.all
  have hPo := portrait X.at_ X.all (topo F.riemann F.index R)
  obtain ⟨g, hg⟩ := OuterB.exists_isCap F.riemann hPo hc hw
  obtain ⟨gl, Hl, hPl⟩ :=
    ArmLoop.Rays.exists_Pl F.unif hPo hc hw hg ⌈4 * LoopLength.Lp p ^ 2⌉₊
  obtain ⟨J₀, T, hJ, hJf⟩ := exists_curve hc hg hPl
  obtain ⟨hside, hin⟩ :=
    side_domain hS hJ.cont hJ.closed hJ.inj hPl.opn hPl.conn hPl.bdd hJf.symm
  have hC0 : 0 < C := by linarith
  have hsp : ∀ i, 0 < spacing R.W (R.w i) := fun i =>
    spacing_pos R.W_finite R.W_nontrivial _
  set Δ : ℤ → Set ℂ := fun i => closedBall (R.w i) (spacing R.W (R.w i) / (2 * C)) with hΔ
  have hΔs : ∀ i, Δ i ⊆ R.Δ i := fun i =>
    closedBall_subset_ball
      (by
        have := hsp i
        exact div_lt_div_of_pos_left this hC0 (by linarith))
  obtain ⟨J, j1, j2, j3, j4, j5, j6, j7⟩ :=
    H' p ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp)) R X.input
      hPo _ _ hc hw g hg Δ (fun i => (convex_closedBall _ _).isPreconnected)
      (fun i => mem_closedBall_self (by have := hsp i; positivity)) hΔs
  refine ⟨E, th, D, Z, R, _, _, J₀, T, X, hc, hw, hJ, hside, fun q hq => ?_⟩
  have hn2 : 2 ≤ R.n := R.two_le_n
  have hq1 : q 1 ∈ R.Pl (th 1 i₀) (th 1 (i₀ + 1)) ⌈4 * LoopLength.Lp p ^ 2⌉₊ :=
    by
    obtain ⟨y, hy, hy'⟩ :=
      R.disk 1 (hΔs 1 (by have := hq 1 le_rfl (by omega); rwa [Nat.cast_one] at this))
    exact hPl.basin ⟨y, ball_subset_ball (by norm_num) hy, hy'⟩
  obtain ⟨h1, h2⟩ := hin _ hq1
  have hE : q '' Icc 2 R.n ⊆ ⋃ i : { i : ℤ // ¬(R.n : ℤ) ∣ i - 1 }, Δ i :=
    by
    rintro _ ⟨j, hj, rfl⟩
    refine mem_iUnion.2 ⟨⟨j, fun h => ?_⟩, hq j (by have := hj.1; omega) hj.2⟩
    have h1 := Int.le_of_dvd (by have := hj.1; omega) h
    have := hj.2; omega
  have hdisj : Disjoint (Contain.side J₀) (q '' Icc 2 R.n) :=
    by
    rw [hside, disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hE hx')
    have h3 := j6 i x hi
    rcases j5 x hx with h | h <;> rw [h] at h3 <;> simp at h3
  refine ⟨h1, h2, hdisj, ?_⟩
  rw [hside]
  have hopen :
    IsOpen
      (closure (R.Pl (th 1 i₀) (th 1 (i₀ + 1)) ⌈4 * LoopLength.Lp p ^ 2⌉₊) ∪
          ⋃ i : { i : ℤ // ¬(R.n : ℤ) ∣ i - 1 }, Δ i)ᶜ :=
    by
    refine (isClosed_closure.union ?_).isOpen_compl
    have hfin : (R.w '' {i : ℤ | ¬(R.n : ℤ) ∣ i - 1}).Finite :=
      R.W_finite.subset (image_subset_range _ _)
    have e :
      (⋃ i : { i : ℤ // ¬(R.n : ℤ) ∣ i - 1 }, Δ i) =
        ⋃ w ∈ R.w '' {i : ℤ | ¬(R.n : ℤ) ∣ i - 1}, closedBall w (spacing R.W w / (2 * C)) :=
      by
        ext x
        simp only [mem_iUnion, hΔ, Subtype.exists, biUnion_image, mem_ofPred_eq, exists_prop]
    rw [e]; exact hfin.isClosed_biUnion fun _ _ => isClosed_closedBall
  have hss :=
    union_subset_union_right
      (closure (R.Pl (th 1 i₀) (th 1 (i₀ + 1)) ⌈4 * LoopLength.Lp p ^ 2⌉₊)) hE
  refine
    Annul.loopLen_le (γ := J)
      ⟨j1.1, j2, j3, fun t ht => compl_subset_compl.2 hss (j4 t ht), j5, fun x hx => ?_⟩ j1
      (Real.rpow_nonneg (Real.exp_pos _).le _) (le_trans ?_ j7)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hE hx); exact j6 i x hi
  · exact
      setLIntegral_mono' measurableSet_Icc fun t ht =>
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (lam_anti hopen (compl_subset_compl.2 hss) (j4 t ht))
            (norm_nonneg _))

/-! ## 6. The bound at `c` -/

/--
**Containment and the bound at `c`** [Jas26b, Section 12.4] from the output of Section 12.3 at one
parameter. `K` is the small filled Julia set of `f_c^n` that contains `c`. That the vertex lies in
`K` is not assumed: it does if `K` meets
the curve ("then `F^l(x) = α ∈ K`"), and if `K` does not meet the curve, connectedness gives the
containment.
-/
theorem bound_at (hU : CuspUniformization) (hQ : Annul.RingQc)
    (hS : Annul.Schoenflies) (hJI : JordanIndex) (hR : Annul.ExtRiemann) {C p : ℝ}
    {G : ArmLoop.Rays C p} {a b : ℝ} {l : ℕ} {c : ℂ} {Q : ℝ} {h : ℂ ≃ₜ ℂ} {q : ℕ → ℂ}
    (O : Out G a b l c Q h q) {J₀ : ℝ → ℂ} {T : Set ℝ} (hJ : CenterCurve G a b l J₀ T)
    {K D D' : Set ℂ} (Y : Annul.Dyn (MLC.f c)^[G.n] K D D')
    (hK0 : ∀ z ∈ K, Gr c z = 0) (hcK : c ∈ K) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, J₀ t ≠ q 1)
    (h2 : wind J₀ (q 1) ≠ 0) (hd : Disjoint (Contain.side J₀) (q '' Icc 2 G.n))
    {B : ℝ} (hB : Annul.loopLen (Contain.side J₀) (q '' Icc 2 G.n) ≤ B) :
    Annul.loopLen K ((fun j => (MLC.f c)^[j] 0) '' Icc 2 G.n) ≤ Q * B :=
  by
  have hn2 : 2 ≤ G.n := G.two_le_n
  have hq1 : h (q 1) = c := by rw [O.marks 1 le_rfl (by omega)]; simp [MLC.f]
  have hE : ((fun j => (MLC.f c)^[j] 0) '' Icc 2 G.n) = h '' (q '' Icc 2 G.n) :=
    by
    rw [← image_comp]
    exact image_congr fun j hj => (O.marks j (by have := hj.1; omega) hj.2).symm
  obtain ⟨φ, Θ, X⟩ := hR K Y.isCompact_K Y.conn Y.full Y.nontriv
  have hJc : ContinuousOn (fun t => h (J₀ t)) (Icc 0 1) :=
    h.continuous.comp_continuousOn hJ.cont
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, h (J₀ t) ≠ c := fun t ht he =>
    h1 t ht (h.injective (by rw [he, hq1]))
  have hw : wind (fun t => h (J₀ t)) c ≠ 0 := by
    have := Contain.wind_homeo h hJ.cont h1 h2; rwa [hq1] at this
  have hsub : K ⊆ h '' Contain.side J₀ :=
    by
    rw [← Contain.side_homeo hS h hJ.cont hJ.closed hJ.inj h1 h2]
    by_cases hm : ∃ t ∈ Icc (0 : ℝ) 1, h (J₀ t) ∈ K
    · obtain ⟨α, R, M⟩ := O.marked J₀ T hJ K hK0 Y.K_inv hm
      exact Contain.containment M Y X hcK hoff hw
    · push Not at hm
      intro x hx
      refine Or.inr ?_
      rw [wind_const hJc (by simp only [hJ.closed]) Y.conn.isPreconnected
          (fun y hy t ht he => hm t ht (he ▸ hy)) hx hcK]
      exact hw
  obtain ⟨p1, p2, p3, p4⟩ := Contain.side_facts hS hJ.cont hJ.closed hJ.inj h1 h2
  have hEf : (q '' Icc 2 G.n).Finite := (finite_Icc 2 G.n).image q
  have hT := Annul.loopLen_qc hU hQ hS hJI hR p1 p2 p3 p4 hEf hd h O.one_le O.qc
  rw [hE]
  refine
    (Contain.loopLen_mono hU hR hsub (p1.image h.continuous)
          (p2.image h h.continuous.continuousOn) ?_ (p4.image h.injective)
          (hEf.image h) ((disjoint_image_iff h.injective).2 hd)).trans
      (hT.trans (mul_le_mul_of_nonneg_left hB (zero_le_one.trans O.one_le)))
  rw [← image_compl_eq h.bijective]; exact p3.image h h.continuous.continuousOn

/-! ## 7. The assembly -/

/--
**[Jas26b, Sections 12.2 to 12.4] for the charts of `SatFam.exists_satComps`.** The constants come
in the order of the paper: the constants of Section 11 with `C'`, then those of Section 12.3, then
`p₀`, all before `T`, `p` and the word.
-/
theorem transported_sat (F : CenterFacts) (hQ : Annul.RingQc) (hS : Annul.Schoenflies)
    (hR : Annul.ExtRiemann) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF)
    (hFκ : εF ≤ κ) (h107 : ∀ C₁ : ℝ, 1 ≤ C₁ → Prop107 κ C₁) (hM : Motion123 κ εF) :
    ∃ (C₂₁ : ℕ) (c₈ ε' C C₁₁ : ℝ),
      0 < c₈ ∧
        0 < ε' ∧
          0 ≤ C ∧
            0 ≤ C₁₁ ∧
              ∀ {T : TuningData} {rot : T.P → ℝ} {𝒦 : List T.P → M → Set ℂ},
                Prim.SmallJuliaSets T 𝒦 →
                  Annul.DiskChoice T 𝒦 →
                    ∀ ψ : List T.P → ℂ → ℂ,
                      ψ [] = Chart.cardioid →
                        (∀ w i,
                            (∀ j ∈ w, T.satellite j) →
                              T.satellite i → ∃ X : SatComp κ εF, IsSatComp T rot ψ w i X) →
                          Transported T ψ (MLC.ell T 𝒦) C₂₁ c₈ ε' C C₁₁ :=
  by
  obtain ⟨C₀, C₂, C, C', p₀, hC, hC', H⟩ := center_points F hS hκ hεF hFκ h107
  obtain ⟨C₂₁, c₈, ε', C₃, p₁, a1, a2, a3, H'⟩ := hM C₀ C₂ C hC
  refine
    ⟨C₂₁, c₈, ε', C₃, C', a1, a2, a3, by linarith, fun {T rot 𝒦} S hD ψ h3 h5 =>
      ⟨max p₀ p₁, fun p hp w hw hsat hper δ ζ b1 b2 b3 b4 N c1 c2 c3 μ hμ hc hroot => ?_⟩⟩
  obtain ⟨w', i, rfl⟩ := List.eq_nil_or_concat' w |>.resolve_left hw
  have hw' : ∀ j ∈ w', T.satellite j := fun j hj => hsat j (List.mem_append_left _ hj)
  have hi : i ∈ w' ++ [i] := by simp
  obtain ⟨X, hX⟩ := h5 w' i hw' (hsat i hi)
  have hch := satChain_word h3 h5 w' hw' fun j hj => hper j (List.mem_append_left _ hj)
  rw [← hX.ψp, ← hX.nm] at hch
  have hk : X.k ≤ p := by rw [hX.k]; exact hper i hi
  have hwp : T.wordPeriod (w' ++ [i]) = X.k * X.nm := by
    rw [Prim.wordPeriod_snoc, hX.k, hX.nm, mul_comm]
  rw [← hX.ψ] at hc hroot ⊢
  -- the parameter
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hc
  have ho : Prim.OffRoot T (w' ++ [i]) y :=
    by
    refine Or.inr (Or.inl fun h => hroot ?_)
    rw [← hy]; unfold TuningData.root; congr 2; exact Subtype.ext h
  obtain ⟨U', U, h7, -, -⟩ := hD _ hsat _ ho
  have hq := h7.self_of_nhds
  rw [hy, hwp] at hq
  have hn : 0 < X.k * X.nm := by rw [← hwp]; exact T.one_le_wordPeriod _
  have Y := Annul.dyn_of_quadLike hq hn (S.zero_mem _ _ ho)
  have hG0 : Gr (X.ψ μ) 0 = 0 := by rw [← hy]; exact Gr_eq_zero (T.comp (w' ++ [i]) y).property
  obtain ⟨K, th, D, Z, R, a, b, J₀, T', hR1, hR2, hR3, hJ, -, hpt⟩ :=
    H p ((le_max_left _ _).trans hp) X hch hk
  obtain ⟨Q, hQ1, h, q, O⟩ :=
    H' p ((le_max_right _ _).trans hp) X hch hk K th D Z R hR1 a b hR2 hR3 δ ζ b1 b2 b3 b4 N
      c1 c2 c3 μ hμ hG0
  have hRn : R.n = X.k * X.nm := by rw [hR1.at_.n, hR1.k, hR1.nm]
  obtain ⟨d1, d2, d3, d4⟩ := hpt q O.near
  have key :=
    bound_at F.cusp hQ hS F.index hR O hJ (K := MLC.f (X.ψ μ) '' 𝒦 (w' ++ [i]) y)
      (by rw [hRn]; exact Y) (Gr_zero_of_inv hn Y.isCompact_K Y.K_inv)
      ⟨0, S.zero_mem _ _ ho, by simp [MLC.f]⟩ d1 d2 d3 d4
  have e := MLC.ell_eq T 𝒦 (w' ++ [i]) y
  rw [hy, hwp, ← hRn] at e
  rw [e]
  exact key.trans (mul_le_mul_of_nonneg_right hQ1 (Real.rpow_nonneg (Real.exp_pos _).le _))

/--
**The charts are unique**: two charts of the component `T.main w` that are inverse to the
multiplier agree where both are defined. (`f_c` has at most one attracting cycle.)
-/
theorem chart_unique {T : TuningData} {w : List T.P} {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ')
    {ψ ψ' : ℂ → ℂ} (h : WordChart T κ w ψ) (h' : WordChart T κ' w ψ') :
    EqOn ψ ψ' (ball 0 (1 + min κ κ')) :=
  by
  have h0 : EqOn ψ ψ' (ball 0 1) := fun μ hμ =>
    by
    obtain ⟨ν, hν, he⟩ : ψ μ ∈ ψ' '' ball 0 1 := by rw [h'.image, ← h.image]; exact ⟨μ, hμ, rfl⟩
    have hμ1 := mem_ball_zero_iff.1 hμ
    have hν1 := mem_ball_zero_iff.1 hν
    obtain ⟨z, hz⟩ := h.comp.att μ hμ1
    obtain ⟨z', hz'⟩ := h'.comp.att ν hν1
    rw [he] at hz'
    rw [← he, (attracting_cyc hz hz' hμ1 hν1).2]
  have hm : 0 < min κ κ' := lt_min hκ hκ'
  refine
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 0)
      (fun μ hμ => h.comp.analytic ?_) (fun μ hμ => h'.comp.analytic ?_)
      (convex_ball _ _).isPreconnected (mem_ball_self (by linarith))
      (by filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with μ hμ using h0 hμ)
  · have := mem_ball_zero_iff.1 hμ; linarith [min_le_left κ κ']
  · have := mem_ball_zero_iff.1 hμ; linarith [min_le_right κ κ']

/-- `Transported` for charts that agree near the closed disk -/
lemma transported_congr {T : TuningData} {ψ ψ' : List T.P → ℂ → ℂ} {ℓ : List T.P → ℂ → ℝ}
    {C₂₁ : ℕ} {c₈ ε' ε'' C C₁₁ m : ℝ} (hε0 : 0 ≤ ε'') (h1 : ε'' ≤ ε') (h2 : ε'' ≤ m)
    (he : ∀ w, (∀ i ∈ w, T.satellite i) → EqOn (ψ w) (ψ' w) (ball 0 (1 + m)))
    (h : Transported T ψ' ℓ C₂₁ c₈ ε' C C₁₁) : Transported T ψ ℓ C₂₁ c₈ ε'' C C₁₁ :=
  by
  obtain ⟨p₀, H⟩ := h
  refine ⟨p₀, fun p hp w hw hsat hper δ ζ b1 b2 b3 b4 N c1 c2 c3 μ hμ => ?_⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hμ' : ‖μ - ζ‖ < ε' / (16 * (N : ℝ) ^ 2) / 16 := hμ.trans_le (by gcongr)
  have h3 : ε'' / (16 * (N : ℝ) ^ 2) / 16 ≤ ε'' := by
    rw [div_div]; exact div_le_self hε0 (by nlinarith [one_le_pow₀ hN (n := 2)])
  have hμb : μ ∈ ball (0 : ℂ) (1 + m) :=
    by
    rw [mem_ball_zero_iff]
    have := norm_add_le (μ - ζ) ζ
    rw [sub_add_cancel, b3] at this; linarith
  rw [he w hsat hμb]
  exact H p hp w hw hsat hper δ ζ b1 b2 b3 b4 N c1 c2 c3 μ hμ'

/--
**[Jas26b, Sections 12.2 to 12.4]: the hypothesis `hl` of `mlc₁₂`**, from Section 12.3. NEW
hypotheses: `hM`, Sections 12.1 to 12.3 (`Motion123`); `h107`, Proposition 10.7; `hA`, Theorem A.1
(proved elsewhere, `exists_rootExt`). The others are
ACCEPTED. The constants do not depend on `T`. -/
theorem transported (F : CenterFacts) (hP : LeauFatou) (hDH : Quad.Charts)
    (hF : PortraitFacts) {r₁ : ℝ} (hr₁ : 0 < r₁) (hA : RootExt r₁) (hQ : Annul.RingQc)
    (hS : Annul.Schoenflies) (hR : Annul.ExtRiemann)
    (h107 : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ C₁ : ℝ, 1 ≤ C₁ → Prop107 κ C₁)
    (hM : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ εF : ℝ, 0 < εF → εF ≤ κ → Motion123 κ εF) :
    ∀ κ ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ (C₂₁ : ℕ) (c₈ εF C C₁₁ : ℝ),
        0 < c₈ ∧
          0 < εF ∧
            0 ≤ C ∧
              0 ≤ C₁₁ ∧
                ∀ {T : TuningData} {rot : T.P → ℝ} {𝒦 : List T.P → M → Set ℂ},
                  SatLink T rot →
                    Prim.SmallJuliaSets T 𝒦 →
                      Annul.DiskChoice T 𝒦 →
                        ∀ ψ : List T.P → ℂ → ℂ,
                          (∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w)) →
                            Transported T ψ (MLC.ell T 𝒦) C₂₁ c₈ εF C C₁₁ :=
  by
  intro κ hκ
  obtain ⟨κ', hκ', εF, h1, h2, H⟩ :=
    exists_satComps F.unif F.cusp F.gauss F.schottky hP hDH hF hr₁ hA
  obtain ⟨C₂₁, c₈, ε', C, C₁₁, a1, a2, a3, a4, H'⟩ :=
    transported_sat F hQ hS hR hκ' h1 h2 (h107 κ' hκ') (hM κ' hκ' εF h1 h2)
  have hm : 0 < min κ κ' := lt_min hκ.1 hκ'.1
  refine
    ⟨C₂₁, c₈, min ε' (min κ κ'), C, C₁₁, a1, lt_min a2 hm, a3, a4,
      fun {T rot 𝒦} L S hD ψ hψ => ?_⟩
  obtain ⟨ψ', h3, h4, h5⟩ := H L
  exact
    transported_congr (lt_min a2 hm).le (min_le_left _ _) (min_le_right _ _)
      (fun w hw => chart_unique hκ.1 hκ'.1 (hψ w hw) (h4 w hw))
      (H' S hD ψ' h3 fun w i hw hi => (h5 w i hw hi).2)

/--
`transported` for one `T`, in the exact form of the hypothesis `hl` of `mlc₁₂`, `mlc₁₃`, `mlc₁₄`
-/
theorem transported_hl (F : CenterFacts) (hP : LeauFatou) (hDH : Quad.Charts)
    (hF : PortraitFacts) {r₁ : ℝ} (hr₁ : 0 < r₁) (hA : RootExt r₁) (hQ : Annul.RingQc)
    (hS : Annul.Schoenflies) (hR : Annul.ExtRiemann)
    (h107 : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ C₁ : ℝ, 1 ≤ C₁ → Prop107 κ C₁)
    (hM : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ εF : ℝ, 0 < εF → εF ≤ κ → Motion123 κ εF)
    {T : TuningData} {rot : T.P → ℝ} {𝒦 : List T.P → M → Set ℂ} (L : SatLink T rot)
    (S : Prim.SmallJuliaSets T 𝒦) (hD : Annul.DiskChoice T 𝒦) :
    ∀ κ ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ (C₂₁ : ℕ) (c₈ εF C C₁₁ : ℝ),
        0 < c₈ ∧
          0 < εF ∧
            0 ≤ C ∧
              0 ≤ C₁₁ ∧
                ∀ ψ : List T.P → ℂ → ℂ,
                  (∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w)) →
                    Transported T ψ (MLC.ell T 𝒦) C₂₁ c₈ εF C C₁₁ :=
  fun κ hκ =>
  by
  obtain ⟨C₂₁, c₈, εF, C, C₁₁, a1, a2, a3, a4, H⟩ :=
    transported F hP hDH hF hr₁ hA hQ hS hR h107 hM κ hκ
  exact ⟨C₂₁, c₈, εF, C, C₁₁, a1, a2, a3, a4, H L S hD⟩

/-! ## 8. The structure `Out` is satisfiable -/

end MLC.ContainB
