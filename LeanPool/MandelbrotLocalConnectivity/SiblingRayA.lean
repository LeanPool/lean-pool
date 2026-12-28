/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Chains
public import LeanPool.MandelbrotLocalConnectivity.RecordWire
public import LeanPool.MandelbrotLocalConnectivity.Sibling19

/-!
# The parameter side of `Chains.Ray` for the actual sibling

`H = ψ(𝔻)` is the component of a word `w`, `S = ψS(𝔻)` the component attached to `H` at the
internal angle `1/q` (the sibling), `n` the period of `H`. The fields of `Chains.Ray` that do not
follow the critical orbit, with `chart = coord ψ`, `c d = rayPt Φ n γ d`, `land = coord ψ q`, `RT
= Chart.RT κ C₁`, `C₀ = Chart.C₀ C₁`. All constants are chosen before `p` and before the
component.

* `chart_inj`, `chart_diff`, `im_tau`, `c_cont`: from Lemma 2.3 (`Chart.lemma_2_3`).
* `sib_chart`: `lem24`, the center of `S` (for `hcen` of `MLC/Sibling20.lean`) and the root of
  `S`, from Lemma 2.4 (`Chart.lemma_2_4`).
* `start_gam`: the field `start`; `tail_gam`: the field `tail`, for both rays that land at the
  root of `S`, so it is not needed which of the two angles `γ` is.
* word level: `sib_period`, `att_word`, `hcen_word`, `gam_eq`.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SibRay
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.ParamRays MLC.SatFam MLC.RecordWire
open MLC.Crossing (rayG rayPt coord ExtMap)
open MLC.Near (Schottky)
open MLC.Near.Cyc (Entry)

/-! ## 1. The chart near the root of `H` -/

section
variable {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC₁ : 2 ≤ C₁) {ψp ψ : ℂ → ℂ} {k : ℕ}
  {ξ : ℂ} {Z m : ℂ → ℂ} {W : Set ℂ} (At : Chart.Attached κ C₁ ψp ψ k ξ Z m W)
include hκ hC₁ At

/-- the field `chart_inj` -/
theorem chart_inj : InjOn (coord ψ) {T | Chart.RT κ C₁ < ‖T‖} := (Chart.lemma_2_3 hκ hC₁ At).2.1

/-- the field `chart_diff` -/
theorem chart_diff : DifferentiableOn ℂ (coord ψ) {T | Chart.RT κ C₁ < ‖T‖} := fun T hT =>
  by
  have h1 := (Chart.lemma_2_3 hκ hC₁ At).1 T hT
  have h2 := (Chart.r₁_le κ C₁).1
  have hT0 : T ≠ 0 :=
    norm_pos_iff.1 ((Chart.RT_pos (κ := κ) (by linarith : 0 < C₁)).trans hT)
  have h3 : exp (2 * π * I / T) ∈ ball (0 : ℂ) (1 + κ) :=
    by
    rw [mem_ball_iff_norm] at h1
    rw [mem_ball_zero_iff]
    have := norm_add_le (exp (2 * π * I / T) - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith [hκ.1]
  exact
    ((At.chart.diff.differentiableAt (isOpen_ball.mem_nhds h3)).comp (f := fun T =>
        exp (2 * π * I / T)) T
        ((differentiableAt_const _).div differentiableAt_id
            hT0).cexp).differentiableWithinAt

/-- the field `im_tau`: a point of a parameter ray lies outside `M` -/
theorem im_tau {Φ : ℂ → ℂ} (hΦ : ExtMap Φ) (hM : ψ '' ball 0 1 ⊆ M)
    (hpM : ψp '' ball 0 1 ⊆ M) (n q : ℕ) (x d : ℝ) (τ : ℂ)
    (h : Chains.At (Chart.RT κ C₁) q (coord ψ) (rayPt Φ n x) d τ) :
    0 ≤ τ.im ∧ τ.im ≤ Chart.C₀ C₁ :=
  by
  have h1 : rayPt Φ n x d ∉ M := Crossing.rayG_notMem hΦ x (Real.rpow_pos_of_pos two_pos _)
  have h2 :=
    ((Chart.lemma_2_3 hκ hC₁ At).2.2.1 _ _ _ h.1 rfl h.2).2.2.2
      (by
        rintro (h3 | h3)
        exacts [h1 (hM h3), h1 (hpM h3)])
  simpa using And.intro h2.1 h2.2.1

end

/-- the field `c_cont` -/
theorem c_cont {Φ : ℂ → ℂ} (hΦ : ExtMap Φ) (n : ℕ) (x : ℝ) : Continuous (rayPt Φ n x) :=
  (Crossing.continuousOn_rayG hΦ x).comp_continuous (f := fun d : ℝ =>
    (2 : ℝ) ^ (1 - n * d)) (Real.continuous_const_rpow two_ne_zero |>.comp (by fun_prop))
    fun _ => Real.rpow_pos_of_pos two_pos _

/-! ## 2. The sibling in the coordinate `T` -/

/--
**Lemma 2.4 for the sibling**: the field `lem24`, the center and the root of `S`. `Nmin` and `B`
depend on `κ` and `C₁` only.
-/
theorem sib_chart {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC₁ : 2 ≤ C₁)
    (hCκ : 1 / C₁ ≤ κ) :
    ∃ (Nmin : ℕ) (B : ℝ),
      ∀ (ψ ψS : ℂ → ℂ) (q : ℕ) (ZS mS : ℂ → ℂ) (WS : Set ℂ),
        Nmin ≤ q →
          Chart.Attached κ C₁ ψ ψS q (exp (2 * π * I / q)) ZS mS WS →
            (∀ ν : ℂ,
                ‖ν‖ < 1 + 1 / C₁ →
                  ∃ T, Chart.RT κ C₁ < ‖T‖ ∧ ψS ν = coord ψ T ∧ ‖T - q‖ ≤ B) ∧
              (∃ v τ : ℂ, SibP.Tq q v τ ∧ ‖τ‖ ≤ B ∧ ψS 0 = ψ (exp v)) ∧
                ψS 1 = coord ψ q ∧ Chart.RT κ C₁ < q :=
  by
  obtain ⟨Nmin, B, H⟩ := Chart.lemma_2_4 hκ hC₁ hCκ
  have h0 : 0 < C₁ := by linarith
  have hC : 0 < 1 / C₁ := by positivity
  refine ⟨Nmin, B, fun ψ ψS q ZS mS WS hq A => ?_⟩
  obtain ⟨T, -, h1, h2, -⟩ := H ψ ψS q ZS mS WS hq A
  refine ⟨fun ν hν => ⟨T ν, h2 ν hν⟩, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h2 0 (by rw [norm_zero]; linarith)
    have hT0 : T 0 ≠ 0 := norm_pos_iff.1 ((Chart.RT_pos (κ := κ) h0).trans a1)
    refine ⟨2 * π * I / T 0, T 0 - q, ?_, a3, a2⟩
    rw [SibP.Tq, div_div_cancel₀ Complex.two_pi_I_ne_zero]; ring
  · have := (h2 1 (by rw [norm_one]; linarith)).2.1
    rwa [h1] at this
  · have := (h2 1 (by rw [norm_one]; linarith)).1
    rwa [h1, norm_natCast] at this

/-! ## 3. The start and the tail of the ray -/

/-- **The field `start`** (Lemma 17.14) for the angle `γ = 0.(A^{q-1} B)`. -/
theorem start_gam {C Λ : ℝ} (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)}
    (hE : Entry 𝓒) {C₂ C₀ RT : ℝ} (hC₂ : 1 ≤ C₂) (hC₀ : 0 < C₀) (hRT : 0 < RT) :
    ∃ (k₀ : ℕ) (K₀ : ℝ),
      1 ≤ K₀ ∧
        ∀ X : Full C Λ,
          X.sat ∈ 𝓒 →
            k₀ ≤ X.k →
              ∀ (Φ : ℂ → ℂ) (A B : ℕ) (a : ℂ),
                A < B →
                  B < 2 ^ X.n - 1 →
                    Par X Φ (A / ((2 : ℝ) ^ X.n - 1)) (B / ((2 : ℝ) ^ X.n - 1)) →
                      Wk X Φ (A / ((2 : ℝ) ^ X.n - 1)) (B / ((2 : ℝ) ^ X.n - 1)) a →
                        ∀ s : ℝ,
                          Lem2 X s C₂ C₀ RT →
                            ∀ q : ℕ,
                              2 ≤ q →
                                K₀ * X.U ≤ q →
                                  ∃ τ : ℂ,
                                    Chains.At RT q (coord X.Y.ψ)
                                        (rayPt Φ X.n (Sib.gam X.n A B q q)) (q - 4) τ ∧
                                      ‖τ‖ ≤ K₀ * X.U :=
  by
  obtain ⟨k₀, K₀, hK₀, H⟩ := Full.ray_start hC hS hE hC₂ hC₀ hRT
  refine ⟨k₀, K₀, hK₀, fun X hX hk Φ A B a hAB hB P Wa s L q hq hKq => ?_⟩
  obtain ⟨g1, g2, -⟩ := Sib.gam_bounds X.Y.n_pos hAB hB hq (by omega) (le_refl q)
  refine H X hX hk Φ _ _ a P Wa s L q hKq _ (sub_pos.1 g1) (g2.trans_le (le_of_eq ?_))
  rw [Real.rpow_neg two_pos.le, one_div, ← Real.rpow_natCast]
  congr 2
  push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring

/--
**The field `tail`** (Proposition 17.11(b), (c)) for the sibling `S`, given by `X` of period `n
q`, and for each of the two rays that land at its root. (`Full.ray_tail` is the case of the
smaller angle.)
-/
theorem tail_gam {C Λ : ℝ} (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Near.Cyc.Sat C Λ)}
    (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ),
      1 ≤ K₀ ∧
        ∀ X : Full C Λ,
          X.sat ∈ 𝓒 →
            k₀ ≤ X.k →
              ∀ (Φ : ℂ → ℂ) (γ₀ γ₁ γ : ℝ) (a : ℂ),
                Par X Φ γ₀ γ₁ →
                  Wk X Φ γ₀ γ₁ a →
                    γ = γ₀ ∨ γ = γ₁ →
                      ∀ n q : ℕ,
                        X.n = n * q →
                          0 < q →
                            ∀ d : ℝ,
                              K₀ * X.U * q ≤ d →
                                ∃ w : ℂ,
                                  ‖w‖ ≤ (π + 1 / 4) / ⌊d / q / 2⌋₊ ∧
                                    rayPt Φ n γ d = X.Y.ψ (exp w) :=
  by
  obtain ⟨k₁, K₁, hK₁, h1⟩ := Full.prop_17_12 hC hS hE
  obtain ⟨k₂, K₂, hK₂, h2⟩ := Full.prop_17_11_ab hC hS hE (δ := 1 / 4) (by norm_num)
  refine
    ⟨max k₁ k₂, max K₁ K₂, hK₁.trans (le_max_left _ _),
      fun X hX hk Φ γ₀ γ₁ γ a P Wa hγ n q hn hq d hd => ?_⟩
  have hU : 0 ≤ X.U := by linarith [X.one_le]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : max K₁ K₂ * X.U ≤ d / q := by rwa [le_div_iff₀ hq0]
  have m1 := (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hU).trans hd'
  have m2 := (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hU).trans hd'
  have h3 := (h1 X hX ((le_max_left _ _).trans hk) Φ γ₀ γ₁ a P Wa).1 _ m1
  have e : ∀ x, rayPt Φ X.n x (d / q) = rayPt Φ n x d := fun x => by
    rw [rayPt, rayPt, hn]
    congr 2
    push_cast
    field_simp
  rw [e, e] at h3
  have hnorm (b : Bool) := (h2 X hX ((le_max_right _ _).trans hk) _ m2 b _ rfl).2.2.2.1
  rcases hγ with rfl | rfl
  · exact ⟨X.vp true (d / q), hnorm true, h3.1.symm⟩
  · exact ⟨X.vp false (d / q), hnorm false, h3.2.symm⟩

/-! ## 4. Words -/

section words
variable {T : TuningData} {rot : T.P → ℝ} {Φ : ℂ → ℂ} {A B : List T.P → ℕ} {κ εF : ℝ}
  {ψ : List T.P → ℂ → ℂ}

lemma e_div (q : ℕ) : Chart.e (1 / q) = exp (2 * π * I / q) :=
  by rw [Chart.e]; congr 1; push_cast; ring

/-- the satellite at the internal angle `1/q` has the denominator `q` -/
lemma sib_period {w : List T.P} {i : T.P} {S : SatComp κ εF} (hS : IsSatComp T rot ψ w i S)
    {q : ℕ} (hq : q ≠ 0) (hi : Chart.e (rot i) = Chart.e (1 / q)) : S.k = q :=
  by
  have h1 := S.core.prim
  rw [hS.ξ, hi, e_div] at h1
  exact h1.unique (Complex.isPrimitiveRoot_exp q hq)

/-- `Chart.Attached` for a satellite word, with the wake of `Param` -/
lemma att_word (P : Param T rot Φ A B) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hW : ∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w)) {C₁ : ℝ}
    (hAt :
      ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ),
        SatCore κ εF ψp ψ nm k ξ V →
          Comp κ ψp nm → ∀ mm W, Wake ψp ψ mm W → ∃ Z, Chart.Attached κ C₁ ψp ψ k ξ Z mm W)
    {w : List T.P} {i : T.P} (hw : ∀ j ∈ w, T.satellite j) (hi : T.satellite i)
    {S : SatComp κ εF} (hS : IsSatComp T rot ψ w i S) :
    ∃ Z mm,
      Chart.Attached κ C₁ (ψ w) (ψ (w ++ [i])) S.k S.ξ Z mm (Wak T Φ A B (w ++ [i])) :=
  by
  have D := S.core
  have Dp := S.par
  rw [hS.ψp, hS.ψ, hS.nm] at D
  rw [hS.ψp, hS.nm] at Dp
  have D' := D
  rw [hS.k] at D'
  obtain ⟨mm, h1, -⟩ := P.wake w i hw hi hκ D' (hW w hw).image (hW _ (sat_snoc hw hi)).image
  obtain ⟨Z, h2⟩ := hAt _ _ _ _ _ _ D Dp mm _ h1
  exact ⟨Z, mm, h2⟩

/--
**The hypothesis `hcen` of `MLC/Sibling20.lean`**: the center of the sibling, near the root of
`H`. `Nmin`, `B` as in `sib_chart`.
-/
theorem hcen_word {C₁ : ℝ} {Nmin : ℕ} {B₀ : ℝ}
    (H :
      ∀ (ψ ψS : ℂ → ℂ) (q : ℕ) (ZS mS : ℂ → ℂ) (WS : Set ℂ),
        Nmin ≤ q →
          Chart.Attached κ C₁ ψ ψS q (exp (2 * π * I / q)) ZS mS WS →
            (∀ ν : ℂ,
                ‖ν‖ < 1 + 1 / C₁ →
                  ∃ T, Chart.RT κ C₁ < ‖T‖ ∧ ψS ν = coord ψ T ∧ ‖T - q‖ ≤ B₀) ∧
              (∃ v τ : ℂ, SibP.Tq q v τ ∧ ‖τ‖ ≤ B₀ ∧ ψS 0 = ψ (exp v)) ∧
                ψS 1 = coord ψ q ∧ Chart.RT κ C₁ < q)
    {S : SatComp κ εF} {q : ℕ} (hk : S.k = q) (hξ : S.ξ = exp (2 * π * I / q))
    {Z mm : ℂ → ℂ} {W : Set ℂ} (At : Chart.Attached κ C₁ S.ψp S.ψ S.k S.ξ Z mm W)
    (hq : Nmin ≤ q) {C Λ Cc : ℝ} {X : Full C Λ} {D : Near.Cyc.Disks X.sat}
    (V : Sib19.Sb X D Cc) (hψ : X.Y.ψ = S.ψp) (hn : X.n = S.nm) (hqV : V.q = q) :
    ∃ v τ : ℂ, SibP.Tq V.toRec.q v τ ∧ ‖τ‖ ≤ B₀ ∧ V.toRec.comp.u V.toRec.q v = 0 :=
  by
  rw [hk, hξ] at At
  obtain ⟨-, ⟨v, τ, h1, h2, h3⟩, -⟩ := H _ _ q Z mm W hq At
  refine ⟨v, τ, by change SibP.Tq V.q v τ; rwa [hqV], h2, ?_⟩
  have h4 := (Delay.center_cycle S.comp).fix
  rw [SibP.Rec.comp_u]
  change (f (X.Y.ψ (exp v)))^[X.n * V.q] 0 = 0
  rw [hψ, ← h3, hn, hqV, mul_comm, ← hk]; exact h4

/--
**Proposition 14.1(b)**: `γ = 0.(A^{q-1} B)` is one of the two angles at the root of the sibling.
-/
theorem gam_eq (P : Param T rot Φ A B) (h0 : ψ [] = Chart.cardioid)
    (hR :
      ∀ w i,
        (∀ j ∈ w, T.satellite j) →
          T.satellite i → T.root (w ++ [i]) = ψ w (Chart.e (rot i)))
    {w : List T.P} (hw0 : w ≠ []) (hw : ∀ j ∈ w, T.satellite j) (hn : 1 ≤ T.wordPeriod w)
    {i : T.P} (hi : T.satellite i) {q : ℕ} (hq : 2 ≤ q)
    (he : Chart.e (rot i) = Chart.e (1 / q)) :
    Sib.gam (T.wordPeriod w) (A w) (B w) q q = tA T A (w ++ [i]) ∨
      Sib.gam (T.wordPeriod w) (A w) (B w) q q = tA T B (w ++ [i]) :=
  by
  have hne : w ++ [i] ≠ [] := by simp
  have hs := sat_snoc hw hi
  have h1 := land_gam P h0 hR hw0 hw hn hq
  rw [← he, ← hR w i hw hi] at h1
  have b :
    ∀ u,
      u ≠ [] →
        (∀ j ∈ u, T.satellite j) →
          0 ≤ tA T A u ∧ tA T A u < 1 ∧ 0 ≤ tA T B u ∧ tA T B u < 1 :=
    fun u hu hu' => by
    have a1 := P.lt u hu hu'
    have a2 := P.lt_max u hu hu'
    have a3 : (B u : ℝ) < 2 ^ T.wordPeriod u - 1 :=
      by
      have : (B u : ℝ) + 1 < 2 ^ T.wordPeriod u := by
        exact_mod_cast (by omega : B u + 1 < 2 ^ T.wordPeriod u)
      linarith
    have a4 : (0 : ℝ) < 2 ^ T.wordPeriod u - 1 := (Nat.cast_nonneg _).trans_lt a3
    have a5 : (A u : ℝ) < B u := by exact_mod_cast a1
    exact
      ⟨div_nonneg (Nat.cast_nonneg _) a4.le, (div_lt_one a4).2 (a5.trans a3),
        div_nonneg (Nat.cast_nonneg _) a4.le, (div_lt_one a4).2 a3⟩
  obtain ⟨g1, -, g3⟩ :=
    Sib.gam_bounds hn (P.lt w hw0 hw) (P.lt_max w hw0 hw) hq (by omega) (le_refl q)
  obtain ⟨c1, -, -, c4⟩ := b w hw0 hw
  obtain ⟨d1, d2, d3, d4⟩ := b _ hne hs
  have g0 : 0 < Sib.gam (T.wordPeriod w) (A w) (B w) q q := lt_of_le_of_lt c1 (sub_pos.1 g1)
  have g4 : Sib.gam (T.wordPeriod w) (A w) (B w) q q < 1 := g3.trans c4
  have key :
    ∀ x : ℝ,
      0 ≤ x →
        x < 1 →
          ∀ m : ℤ,
            Sib.gam (T.wordPeriod w) (A w) (B w) q q = x + m →
              Sib.gam (T.wordPeriod w) (A w) (B w) q q = x :=
    fun x x0 x1 m hm => by
    have e1 : (-1 : ℝ) < m := by linarith
    have e2 : (m : ℝ) < 1 := by linarith
    have : m = 0 := by
      have e1' : (-1 : ℤ) < m := by exact_mod_cast e1
      have e2' : m < (1 : ℤ) := by exact_mod_cast e2
      omega
    rw [hm, this]; simp
  have hr :
    ∃ m : ℤ,
      (2 : ℝ) ^ (0 + T.wordPeriod w * q) * Sib.gam (T.wordPeriod w) (A w) (B w) q q =
        2 ^ 0 * Sib.gam (T.wordPeriod w) (A w) (B w) q q + m :=
    by
    have e1 : (0 : ℝ) < 2 ^ T.wordPeriod w - 1 := by
      have := one_lt_pow₀ (one_lt_two (α := ℝ)) (by omega : T.wordPeriod w ≠ 0); linarith
    have e2 : (0 : ℝ) < 2 ^ (T.wordPeriod w * q) - 1 := by
      have :=
        one_lt_pow₀ (one_lt_two (α := ℝ))
          (Nat.mul_pos (by omega : 0 < T.wordPeriod w) (by omega : 0 < q)).ne';
      linarith
    obtain ⟨k, hk⟩ : ((2 : ℤ) ^ T.wordPeriod w - 1) ∣ 2 ^ (T.wordPeriod w * q) - 1 := by
      rw [pow_mul]; simpa using sub_dvd_pow_sub_pow ((2 : ℤ) ^ T.wordPeriod w) 1 q
    have hk' : (2 : ℝ) ^ (T.wordPeriod w * q) - 1 = (2 ^ T.wordPeriod w - 1) * k := by
      exact_mod_cast hk
    refine ⟨k * A w + (B w - A w), ?_⟩
    have e3 :
      ((2 : ℝ) ^ (T.wordPeriod w * q) - 1) * Sib.gam (T.wordPeriod w) (A w) (B w) q q =
        k * A w + (B w - A w) :=
      by
      rw [Sib.gam, Nat.sub_self, mul_zero, pow_zero, one_mul, mul_add,
        mul_div_cancel₀ _ e2.ne', hk']
      field_simp
    push_cast; rw [zero_add, pow_zero, one_mul]; linarith
  obtain ⟨m, h | h⟩ :=
    P.only _ hne hs _
      ⟨0, _, Nat.mul_pos (by omega : 0 < T.wordPeriod w) (by omega : 0 < q), hr⟩ h1
  · exact Or.inl (key _ d1 d2 m h)
  · exact Or.inr (key _ d3 d4 m h)

end words

end MLC.SibRay
