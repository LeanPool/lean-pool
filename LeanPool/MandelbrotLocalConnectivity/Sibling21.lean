/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Sibling21A
public import LeanPool.MandelbrotLocalConnectivity.RootActual
public import LeanPool.MandelbrotLocalConnectivity.SiblingRayG
public import LeanPool.MandelbrotLocalConnectivity.SiblingRayH
public import LeanPool.MandelbrotLocalConnectivity.ArmTen
public import LeanPool.MandelbrotLocalConnectivity.Sibling20
public import LeanPool.MandelbrotLocalConnectivity.SiblingRayA
public import LeanPool.MandelbrotLocalConnectivity.TopRecord

/-!
# `Chains.Ray` for the actual sibling, and Proposition 21.5 in the form of `h215` of `mlc₁₅`

[Jas26b, Sections 16, 17, 19, 20, 21.5]. `H = S.ψ(𝔻)` is the component of a word `w`, `W` its
record (`Sib19.Sb`), the sibling is the
component attached to `H` at the internal angle `1/q`, `q = ⌊p^{θ/2}⌋`.

* parts 1-3 (`section_unique`, `marks`, `carry`, `at_root`): continuation of the points of the
  critical orbit and of the
  root along a path of parameters (two-parameter sheets, Słodkowski).
* parts 4-6: `lem202_one`, Lemma 20.2 for one block (`C₁₂ = 1`); the objects `tauF`, `vF`, `posF`,
  `AJF`, `bF` of `Chains.Ray`; `onRay_of`.
* parts 7-9: the orbit-side fields `passage`, `pos_cont`, `AJ_cont`, `AJ_lower`, `lem205`,
  `lem206`, `lem202`; the function `ε` (`exists_eps`),
  `Lg` along `q → ∞` (`lg_comap`).
* parts 10-13: `Item` (a record with its sibling), `ray_items` (`Chains.Ray` with all constants
  before the record),
  `prop215_actual`, `h215_actual` (the hypothesis `h215` of `mlc₁₅`).

The parameter-side fields (`chart_inj`, `chart_diff`, `im_tau`, `c_cont`, `start`, `tail`,
`lem24`, the center) and the hypotheses
`hw`, `hsh`, `hland` of `exists_sb` are from `MLC/SiblingRayA.lean` to `MLC/SiblingRayH.lean`.
-/

@[expose] public section

/-! ---- part 1 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.Sib20 (Q Q_root Q_card Q_eval Q_deg Q_monic near_root)

section sheets
variable {Pm : Type*} [TopologicalSpace Pm]

/--
Two continuous selections of a finite set that depends continuously on the parameter agree along a
path, if they agree
at one point of it. -/
lemma section_unique {D : Set Pm} {n : ℕ} {V : Pm → Set ℂ}
    (hloc :
      ∀ x ∈ D,
        ∃ (U : Set Pm) (u : Fin n → Pm → ℂ),
          IsOpen U ∧
            x ∈ U ∧
              U ⊆ D ∧
                (∀ i, ContinuousOn (u i) U) ∧
                  (∀ s ∈ U, V s = range fun i => u i s) ∧
                    ∀ s ∈ U, ∀ i j, u i s = u j s → i = j)
    {γ : ℝ → Pm} (hγ : Continuous γ) (hγD : ∀ d, γ d ∈ D) {a b : ℝ → ℂ} (ha : Continuous a)
    (hb : Continuous b) (haV : ∀ d, a d ∈ V (γ d)) (hbV : ∀ d, b d ∈ V (γ d)) {d₀ : ℝ}
    (h0 : a d₀ = b d₀) : ∀ d, a d = b d :=
  by
  have hcl : IsClosed {d | a d = b d} := isClosed_eq ha hb
  have near :
    ∀ (U : Set Pm) (u : Fin n → Pm → ℂ),
      IsOpen U →
        (∀ i, ContinuousOn (u i) U) →
          (∀ s ∈ U, V s = range fun i => u i s) →
            (∀ s ∈ U, ∀ i j, u i s = u j s → i = j) →
              ∀ (a : ℝ → ℂ),
                Continuous a →
                  (∀ d, a d ∈ V (γ d)) →
                    ∀ d, γ d ∈ U → ∀ i, a d = u i (γ d) → ∀ᶠ d' in 𝓝 d, a d' = u i (γ d') :=
    by
    intro U u hU hc hV hinj a ha haV d hd i hi
    have h3 : ∀ᶠ s in 𝓝 d, ∀ j, j ≠ i → a s ≠ u j (γ s) :=
      eventually_all.2 fun j => by
        by_cases hj : j = i
        · exact Eventually.of_forall fun _ h => absurd hj h
        · have hcj : ContinuousAt (fun s => u j (γ s)) d :=
            ContinuousAt.comp (g := u j) (f := γ) ((hc j).continuousAt (hU.mem_nhds hd))
              hγ.continuousAt
          exact
            ((ha.continuousAt.sub hcj).eventually_ne
                  (sub_ne_zero.2 fun h =>
                    hj (hinj _ hd _ _ (by beta_reduce  at h; rw [← h, hi])))).mono
              fun _ h _ => sub_ne_zero.1 h
    filter_upwards [h3, hγ.continuousAt.eventually (hU.mem_nhds hd)] with s h4 h5
    have h6 := haV s
    rw [hV _ h5] at h6
    obtain ⟨j, hj⟩ := h6
    by_cases hji : j = i
    · rw [← hji]; exact hj.symm
    · exact absurd hj.symm (h4 j hji)
  have hop : IsOpen {d | a d = b d} :=
    by
    rw [isOpen_iff_mem_nhds]
    intro d hd
    obtain ⟨U, u, hU, hxU, -, hc, hV, hinj⟩ := hloc _ (hγD d)
    have h1 := haV d
    rw [hV _ hxU] at h1
    obtain ⟨i, hi⟩ := h1
    filter_upwards [near U u hU hc hV hinj a ha haV d hxU i hi.symm,
      near U u hU hc hV hinj b hb hbV d hxU i ((show a d = b d from hd) ▸ hi.symm)] with s
      h2 h3
    show a s = b s
    rw [h2, h3]
  have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨d₀, h0⟩
  intro d
  have h2 : d ∈ {d | a d = b d} := by rw [this]; trivial
  exact h2

end sheets

end MLC.Sib21

/-! ---- part 2 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec pos)
open MLC.Passage (Comp)
open MLC.Sib20 (iter_diffOn)

/--
Displacement of a holomorphic function that omits `0` and `1` (Lemma 20.1(c), with Schottky's
theorem).
-/
lemma disp {ρ Sc : ℝ} (hρ : 0 < ρ)
    (hSc :
      ∀ g : ℂ → ℂ,
        DifferentiableOn ℂ g (ball 0 1) →
          (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) →
            ‖g 0‖ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ Sc)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (h01 : ∀ w ∈ ball (0 : ℂ) ρ, g w ≠ 0 ∧ g w ≠ 1) {v : ℂ} (hv : ‖v‖ < ρ / 4)
    (h1 : ‖g v‖ ≤ 1) : ‖g 0 - g v‖ ≤ 8 * Sc / ρ * ‖v‖ :=
  by
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, v + (ρ / 2 : ℝ) * z ∈ ball (0 : ℂ) ρ := fun z hz =>
    by
    rw [mem_ball_zero_iff] at hz ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hbd : ∀ z ∈ ball (0 : ℂ) (1 / 2), ‖g (v + (ρ / 2 : ℝ) * z)‖ ≤ Sc := fun z hz =>
    by
    refine
      hSc (fun z => g (v + (ρ / 2 : ℝ) * z)) (hg.comp (by fun_prop) hmap)
        (fun z hz => h01 _ (hmap z hz)) (by simpa using h1) z ?_
    rw [mem_ball_zero_iff] at hz; exact hz.le
  have hρ' : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (ρ / 2 : ℝ) ≠ 0)
  have hn : ‖-v / (ρ / 2 : ℝ)‖ = ‖v‖ / (ρ / 2) := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hz : -v / (ρ / 2 : ℝ) ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, hn, div_lt_iff₀ (by positivity)]; linarith
  have h2 :=
    Near.osc (g := fun z => g (v + (ρ / 2 : ℝ) * z))
      ((hg.comp (by fun_prop) hmap).mono (ball_subset_ball (by norm_num))) hbd hz
  have e : v + (ρ / 2 : ℝ) * (-v / (ρ / 2 : ℝ)) = 0 := by rw [mul_div_cancel₀ _ hρ']; ring
  simp only [e, mul_zero, add_zero, sub_zero] at h2
  rw [hn] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp; ring

section
variable (R : Rec) {D : Set ℂ} {J : ℕ}

lemma u_diffOn (hc : DifferentiableOn ℂ R.c D) : DifferentiableOn ℂ (fun w => R.comp.u J w) D := by
  refine (iter_diffOn hc (differentiableOn_const 0) (R.n * J)).congr fun w _ => ?_
  rw [Rec.comp_u]; rfl

lemma e_diffOn (hc : DifferentiableOn ℂ R.c D) : DifferentiableOn ℂ (fun w => R.comp.e J w) D := by
  refine ((iter_diffOn hc (differentiableOn_const 0) (R.n * J + R.h)).sub
    (iter_diffOn hc (differentiableOn_const 0) (R.n * J))).congr fun w _ => ?_
  simp only [Comp.e, Rec.comp_u, Rec.comp_uh]; rfl

lemma pos_diffOn (hc : DifferentiableOn ℂ R.c D) (he : ∀ w ∈ D, R.comp.e J w ≠ 0)
    {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y D) :
    DifferentiableOn ℂ (fun w => pos R.comp J w (y w)) D :=
  (hy.sub (u_diffOn R hc)).div (e_diffOn R hc) he

lemma pos_inj {w : ℂ} (he : R.comp.e J w ≠ 0) {x y : ℂ}
    (h : pos R.comp J w x = pos R.comp J w y) : x = y := by
  rw [← SibP.ch_pos he x, h, SibP.ch_pos he]

/--
**The marked points** (proof of Lemma 20.1(a)): the points `z_0, ..., z_N`, written in the chart
at `J`, move over the
disk `D(0, ρ)` on which they are distinct, and by Słodkowski's theorem this motion extends to the
sphere.
-/
lemma marks (Sl : Moving.Slodkowski) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : DifferentiableOn ℂ R.c (ball 0 ρ)) (he : ∀ w ∈ ball (0 : ℂ) ρ, R.comp.e J w ≠ 0)
    {N : ℕ} (hinj : ∀ w ∈ ball (0 : ℂ) ρ, ∀ a ≤ N, ∀ b ≤ N, R.z w a = R.z w b → a = b) :
    ∃ M : Moving.Motion,
      ∀ w ∈ ball (0 : ℂ) ρ,
        ∀ a ≤ N, M.H (w / ρ) (pos R.comp J 0 (R.z 0 a)) = pos R.comp J w (R.z w a) :=
  by
  classical
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hmap : ∀ s ∈ ball (0 : ℂ) 1, ρ * s ∈ ball (0 : ℂ) ρ := fun s hs =>
    by
    rw [mem_ball_zero_iff] at hs ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]; nlinarith
  set S : Set ℂ := {x | ∃ a ≤ N, pos R.comp J 0 (R.z 0 a) = x}
  set m : ℂ → ℂ → ℂ := fun s p =>
    if h : ∃ a ≤ N, pos R.comp J 0 (R.z 0 a) = p then
      pos R.comp J (ρ * s) (R.z (ρ * s) h.choose)
    else p with
    hm
  have hm1 :
    ∀ s, ∀ a ≤ N, m s (pos R.comp J 0 (R.z 0 a)) = pos R.comp J (ρ * s) (R.z (ρ * s) a) :=
    fun s a ha =>
    by
    have h : ∃ b ≤ N, pos R.comp J 0 (R.z 0 b) = pos R.comp J 0 (R.z 0 a) := ⟨a, ha, rfl⟩
    have h2 := h.choose_spec
    have h3 := hinj 0 h0 _ h2.1 _ ha (pos_inj R (he 0 h0) h2.2)
    simp only [hm, h, dite_true]
    rw [h3]
  obtain ⟨M, hM⟩ :=
    Sl S m (by rintro _ ⟨a, ha, rfl⟩; rw [hm1 _ a ha, mul_zero])
      (by
        rintro _ ⟨a, ha, rfl⟩
        have h2 : DifferentiableOn ℂ (fun w => pos R.comp J w (R.z w a)) (ball 0 ρ) :=
          pos_diffOn R hc he (iter_diffOn hc (differentiableOn_const 0) a)
        exact
          (h2.comp (f := fun s : ℂ => (ρ : ℂ) * s) (by fun_prop) hmap).congr fun s _ =>
            hm1 s a ha)
      (by
        rintro s hs _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        rw [hm1 s a ha, hm1 s b hb] at hab
        rw [hinj _ (hmap s hs) a ha b hb (pos_inj R (he _ (hmap s hs)) hab)])
  refine ⟨M, fun w hw a ha => ?_⟩
  have h1 : w / ρ ∈ ball (0 : ℂ) 1 :=
    by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]; exact hw
  rw [hM _ h1 _ ⟨a, ha, rfl⟩, hm1 _ a ha, mul_div_cancel₀ _ hρc]

end

end MLC.Sib21

/-! ---- part 3 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec pos)
open MLC.Passage (Comp)

lemma ch_diffOn (R : Rec) {D : Set ℂ} {J : ℕ} (hc : DifferentiableOn ℂ R.c D) {y : ℂ → ℂ}
    (hy : DifferentiableOn ℂ y D) : DifferentiableOn ℂ (fun w => R.comp.ch J w (y w)) D :=
  (u_diffOn R hc).add ((e_diffOn R hc).mul hy)

lemma pos_ch {c : Comp} {j : ℕ} {v : ℂ} (he : c.e j v ≠ 0) (x : ℂ) :
    pos c j v (c.ch j v x) = x := by
  rw [pos, Comp.ch, add_sub_cancel_left, mul_div_cancel_left₀ _ he]

/-- a point is `0` or `1` in the chart at `J` iff it is `z_{Jn}` or `z_{Jn+h}` -/
lemma pos_z (R : Rec) {J : ℕ} {w : ℂ} (he : R.comp.e J w ≠ 0) :
    pos R.comp J w (R.z w (R.n * J)) = 0 ∧ pos R.comp J w (R.z w (R.n * J + R.h)) = 1 := by
  constructor
  · rw [pos, Rec.comp_u, sub_self, zero_div]
  · rw [pos, ← Rec.comp_uh, div_eq_one_iff_eq he]; rfl
/-- **Carrying two points of the orbit to the root** (Lemma 20.1 for `K = J`, and its use in the
proof of Lemma 20.2).
`Q d` and `P d = F^{2J}(Q d)` depend continuously on `d` at the parameter `v d`; `P d` is not one
of the points
`z_0, ..., z_{4Jn}`. Then there are points `Q0 d`, `P0 d` at `v = 0`, continuous in `d`, with
`F_*^{2J}(Q0 d) = P0 d` whose positions
in the chart at `J` differ from those of `Q d`, `P d` by `O(|v d|/ρ)`. The paper takes `Q0 =
H_v⁻¹(Q)`, `P0 = h_v⁻¹(P)`; here
`P0` is the same and `Q0` is the continuation of `Q` as a preimage of `h_w(P0)`. -/
theorem carry (Sl : Moving.Slodkowski) (R : Rec) {J : ℕ} (hJ : 1 ≤ J) {ρ Sc : ℝ} (hρ : 0 < ρ)
    (hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠
        1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ Sc)
    (hc : DifferentiableOn ℂ R.c (ball 0 ρ)) (hh : 0 < R.h ∧ R.h < R.n)
    (hinj : ∀ w ∈ ball (0 : ℂ) ρ, ∀ a ≤ 4 * J * R.n, ∀ b ≤ 4 * J * R.n, R.z w a = R.z w b → a = b)
    {v P Q : ℝ → ℂ} (hv : Continuous v) (hvρ : ∀ d, ‖v d‖ < ρ / 4) (hQc : Continuous Q)
    (hPQ : ∀ d, (f (R.c (v d)))^[R.n * (2 * J)] (Q d) = P d) (hPz : ∀ d, ∀ a ≤ 4 * J * R.n,
        P d ≠ R.z (v d) a)
    (hQ1 : ∀ d, ‖pos R.comp J (v d) (Q d)‖ ≤ 1) (hP1 : ∀ d, ‖pos R.comp J (v d) (P d)‖ ≤ 1) :
    ∃ Q0 P0 : ℝ → ℂ, Continuous Q0 ∧ R.comp.e J 0 ≠ 0 ∧ ∀ d, (f (R.c 0))^[R.n * (2 * J)] (Q0 d) =
        P0 d ∧ R.comp.e J (v d) ≠ 0 ∧
      ‖pos R.comp J 0 (Q0 d) - pos R.comp J (v d) (Q d)‖ ≤ 8 * Sc / ρ * ‖v d‖ ∧
      ‖pos R.comp J 0 (P0 d) - pos R.comp J (v d) (P d)‖ ≤ 8 * Sc / ρ * ‖v d‖ := by
  have hn : 1 ≤ R.n := by omega
  have hJn : R.n * J = J * R.n := mul_comm _ _
  have hJn1 : R.n ≤ J * R.n := Nat.le_mul_of_pos_left _ hJ
  have h4 : 4 * J * R.n = 4 * (J * R.n) := by ring
  have h2 : R.n * (2 * J) = 2 * (J * R.n) := by ring
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hvD : ∀ d, v d ∈ ball (0 : ℂ) ρ := fun d => by rw [mem_ball_zero_iff]; linarith [hvρ d]
  have he : ∀ w ∈ ball (0 : ℂ) ρ, R.comp.e J w ≠ 0 := fun w hw hw0 => by
    have h1 : R.z w (R.n * J + R.h) = R.z w (R.n * J) := by
      rw [Comp.e, Rec.comp_u, Rec.comp_uh, sub_eq_zero] at hw0; exact hw0
    have := hinj w hw _ (by omega) _ (by omega) h1
    omega
  obtain ⟨M, hM⟩ := marks R (J := J) Sl hρ hc he hinj
  have hs1 : ∀ w ∈ ball (0 : ℂ) ρ, w / ρ ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]; exact hw
  have hu := u_diffOn R (J := J) hc
  have hee := e_diffOn R (J := J) hc
  have hPc : Continuous P := by
    have h1 : Continuous fun d => (f (R.c (v d)))^[R.n * (2 * J)] (Q d) :=
      (FinOrb.contDiff_iter (R.n * (2 * J))).continuous.comp (f := fun d => (R.c (v d), Q d))
        ((hc.continuousOn.comp_continuous hv hvD).prodMk hQc)
    exact h1.congr hPQ
  have hposP : Continuous fun d => pos R.comp J (v d) (P d) :=
    (hPc.sub (hu.continuousOn.comp_continuous hv hvD)).div (hee.continuousOn.comp_continuous hv
        hvD) fun d => he _ (hvD d)
  -- the point `x₀`
  set x₀ : ℝ → ℂ := fun d => (M.H (v d / ρ)).symm (pos R.comp J (v d) (P d)) with hx₀
  have hx₀c : Continuous x₀ :=
    M.cont_symm.comp_continuous (f := fun d => ((v d / ρ, pos R.comp J (v d) (P d)) : ℂ × ℂ))
        ((hv.div_const _).prodMk hposP)
      fun d => ⟨hs1 _ (hvD d), trivial⟩
  have hx₀v : ∀ d, M.H (v d / ρ) (x₀ d) = pos R.comp J (v d) (P d) := fun d =>
      Homeomorph.apply_symm_apply _ _
  have hx₀z : ∀ d, ∀ a ≤ 4 * J * R.n, x₀ d ≠ pos R.comp J 0 (R.z 0 a) := fun d a ha h => by
    have h3 := hx₀v d
    rw [h, hM _ (hvD d) a ha] at h3
    exact hPz d a ha (pos_inj R (he _ (hvD d)) h3).symm
  -- the target
  set T : ℂ × ℝ → ℂ := fun p => R.comp.ch J p.1 (M.H (p.1 / ρ) (x₀ p.2)) with hT
  set D : Set (ℂ × ℝ) := ball 0 ρ ×ˢ univ with hD
  have hDo : IsOpen D := isOpen_ball.prod isOpen_univ
  have hDc : Convex ℝ D := (convex_ball _ _).prod convex_univ
  have hcD : ContinuousOn (fun p : ℂ × ℝ => R.c p.1) D := hc.continuousOn.comp continuousOn_fst
      fun p hp => hp.1
  have hHc : ContinuousOn (fun p : ℂ × ℝ => M.H (p.1 / ρ) (x₀ p.2)) D :=
    M.cont.comp (f := fun p : ℂ × ℝ => ((p.1 / ρ, x₀ p.2) : ℂ × ℂ))
      ((continuous_fst.div_const _).prodMk (hx₀c.comp continuous_snd)).continuousOn fun p hp =>
          ⟨hs1 _ hp.1, trivial⟩
  have hfst : MapsTo (fun p : ℂ × ℝ => p.1) D (ball 0 ρ) := fun p hp => hp.1
  have hTc : ContinuousOn T D := by
    have a1 : ContinuousOn (fun p : ℂ × ℝ => R.comp.u J p.1) D := hu.continuousOn.comp
        continuousOn_fst hfst
    have a2 : ContinuousOn (fun p : ℂ × ℝ => R.comp.e J p.1) D := hee.continuousOn.comp
        continuousOn_fst hfst
    exact a1.add (a2.mul hHc)
  have hTv : ∀ d, T (v d, d) = P d := fun d => by
    change R.comp.ch J (v d) (M.H (v d / ρ) (x₀ d)) = P d
    rw [hx₀v d, SibP.ch_pos (he _ (hvD d))]
  have hTz : ∀ p ∈ D, ∀ a ≤ 4 * J * R.n, T p ≠ R.z p.1 a := fun p hp a ha h => by
    have h3 : M.H (p.1 / ρ) (x₀ p.2) = pos R.comp J p.1 (R.z p.1 a) := by rw [← h]; exact (pos_ch
        (he _ hp.1) _).symm
    rw [← hM _ hp.1 a ha] at h3
    exact hx₀z p.2 a ha ((M.H (p.1 / ρ)).injective h3)
  have hs : ∀ p ∈ D, ∀ y, (f (R.c p.1))^[R.n * (2 * J)] y = T p → deriv (f (R.c p.1))^[R.n * (2 *
      J)] y ≠ 0 := fun p hp y hy hd => by
    obtain ⟨a, ha, h1⟩ := SibP.crit_pt hd
    refine hTz p hp (R.n * (2 * J) - a) (by omega) ?_
    calc T p = (f (R.c p.1))^[R.n * (2 * J)] y := hy.symm
      _ = (f (R.c p.1))^[R.n * (2 * J) - a] ((f (R.c p.1))^[a] y) := by rw [←
          Function.iterate_add_apply, Nat.sub_add_cancel ha.le]
      _ = R.z p.1 (R.n * (2 * J) - a) := by rw [h1]; rfl
  have hloc := Sib20.sheets hDo hcD hTc (R.n * (2 * J)) hs
  obtain ⟨y, hyc, hy0, hyV⟩ := RootCont.exists_section hDo hDc hloc (x₀ := (v 0, 0)) (z₀ := Q 0)
      ⟨hvD 0, trivial⟩
    (by change (f (R.c (v 0)))^[R.n * (2 * J)] (Q 0) = T (v 0, 0); rw [hTv, hPQ])
  have hyQ : ∀ d, y (v d, d) = Q d := section_unique hloc (γ := fun d => (v d, d)) (by fun_prop)
      (fun d => ⟨hvD d, trivial⟩)
    (hyc.comp_continuous (by fun_prop) fun d => ⟨hvD d, trivial⟩) hQc (fun d => hyV _ ⟨hvD d,
        trivial⟩)
    (fun d => by change (f (R.c (v d)))^[R.n * (2 * J)] (Q d) = T (v d, d); rw [hTv, hPQ]) hy0
  refine ⟨fun d => y (0, d), fun d => T (0, d), hyc.comp_continuous (by fun_prop) fun d => ⟨h0,
      trivial⟩, he 0 h0,
    fun d => ⟨hyV (0, d) ⟨h0, trivial⟩, he _ (hvD d), ?_, ?_⟩⟩
  · -- the displacement of `Q`
    have hin : ∀ w ∈ ball (0 : ℂ) ρ, (w, d) ∈ D := fun w hw => ⟨hw, trivial⟩
    have hTd : DifferentiableOn ℂ (fun w => T (w, d)) (ball 0 ρ) :=
      ch_diffOn R hc ((M.hol (x₀ d)).comp (f := fun w : ℂ => w / ρ) (by fun_prop) hs1)
    have hyd : DifferentiableOn ℂ (fun w => y (w, d)) (ball 0 ρ) :=
      Sib20.sol_diff isOpen_ball hc hTd (hyc.comp (by fun_prop) hin) (fun w hw => hyV _ (hin w hw))
        fun w hw => hs _ (hin w hw) _ (hyV _ (hin w hw))
    have h3 := disp hρ hSc (g := fun w => pos R.comp J w (y (w, d))) (pos_diffOn R hc he hyd)
        (fun w hw => ?_) (hvρ d)
      (by simp only [hyQ d]; exact hQ1 d)
    · simpa only [hyQ d] using h3
    · have hw' := hin w hw
      have hV : (f (R.c w))^[R.n * (2 * J)] (y (w, d)) = T (w, d) := hyV _ hw'
      have hpz := pos_z R (he w hw)
      have key : ∀ a, R.n * (2 * J) + a ≤ 4 * J * R.n → y (w, d) ≠ R.z w a := fun a ha h => by
        refine hTz _ hw' _ ha ?_
        rw [← hV, h, Rec.z, Rec.z, ← Function.iterate_add_apply]
      refine ⟨fun h => key (R.n * J) (by omega) ?_, fun h => key (R.n * J + R.h) (by omega) ?_⟩
      · exact pos_inj R (he w hw) (by rw [hpz.1]; exact h)
      · exact pos_inj R (he w hw) (by rw [hpz.2]; exact h)
  · have h3 := disp hρ hSc (g := fun w => M.H (w / ρ) (x₀ d)) ((M.hol (x₀ d)).comp (f :=
      fun w : ℂ => w / ρ) (by fun_prop) hs1)
      (fun w hw => ?_) (hvρ d) (by simp only [hx₀v d]; exact hP1 d)
    · simp only [hx₀v d] at h3
      have e : pos R.comp J 0 (T (0, d)) = M.H (0 / ρ) (x₀ d) := pos_ch (he 0 h0) _
      rw [e]; exact h3
    · have hpz := pos_z R (he w hw)
      constructor
      · intro h
        rw [← hpz.1, ← hM w hw _ (by omega)] at h
        exact hx₀z d _ (by omega) ((M.H (w / ρ)).injective h)
      · intro h
        rw [← hpz.2, ← hM w hw _ (by omega)] at h
        exact hx₀z d _ (by omega) ((M.H (w / ρ)).injective h)

end MLC.Sib21

/-! ---- part 4 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec pos)
open MLC.Passage (Comp C0 cw)
open MLC.Two (Loc Big Om cOm Root)

/--
The value `b` of `y ↦ b_J(Ψ(J + y)) = y + O(1/J)` (proof of Lemma 20.2; the paper uses Rouché's
theorem).
-/
lemma root_solve {Rt : Root} {c : Comp} {C : ℝ} {j₀ J : ℕ} (L : Loc Rt c C j₀)
    (hJ : Big C j₀ J) {b : ℂ} (hb : ‖b‖ ≤ J / 4000) :
    ∃ x, ‖x‖ < J / 2000 ∧ c.Bi J x = b ∧ ‖x - b‖ ≤ 8 * C / J :=
  by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num hJ
  obtain ⟨-, d2, d3⟩ := L.Bi_est hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have e8 : 8 * C / J = 8 * (C / J) := by ring
  have e4 : 4 * C / J = 4 * (C / J) := by ring
  have hCJ : 0 < C / J := by positivity
  have hsub : ∀ x ∈ closedBall b (8 * C / J), ‖x‖ < J / 2000 := fun x hx =>
    by
    rw [mem_closedBall, dist_eq_norm] at hx
    have := norm_le_norm_add_norm_sub' x b
    linarith
  obtain ⟨x, hx, hxb⟩ :=
    Passage.solve (f := c.Bi J) (c := b) (m := 1) (β := b) (r := 8 * C / J) (by positivity)
      one_ne_zero
      (fun x hx y hy => by
        have h1 := d3 x y (hsub x hx) (hsub y hy)
        rw [show c.Bi J x - c.Bi J y - 1 * (x - y) = (c.Bi J x - x) - (c.Bi J y - y) by
            ring]
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [norm_one]
        have : 16000 * C / (J : ℝ) ^ 2 = 16000 * (C / J ^ 2) := by ring
        linarith)
      (by
        have := d2 b (by linarith)
        rw [norm_one]; linarith)
  refine ⟨x, hsub x hx, hxb, ?_⟩
  rwa [mem_closedBall, dist_eq_norm] at hx

/-- the coordinates at `v = 0` depend only on the return map and on the two starting points
-/
lemma comp_congr {c c' : Comp} (hF : c.F 0 = c'.F 0) (h0 : c.z0 0 = c'.z0 0)
    (hh : c.zh 0 = c'.zh 0) (j : ℕ) :
    c.u j 0 = c'.u j 0 ∧
      c.e j 0 = c'.e j 0 ∧ c.ch j 0 = c'.ch j 0 ∧ c.A j 0 = c'.A j 0 ∧ c.b j 0 = c'.b j 0 :=
  by
  have h1 : c.u j 0 = c'.u j 0 := by rw [Comp.u, Comp.u, hF, h0]
  have h2 : c.e j 0 = c'.e j 0 := by rw [Comp.e, Comp.e, h1, Comp.uh, Comp.uh, hF, hh]
  have h3 : c.A j 0 = c'.A j 0 := by funext P; rw [Comp.A, Comp.A, h1, hF]
  refine ⟨h1, h2, ?_, h3, ?_⟩
  · funext x
    rw [Comp.ch, Comp.ch, h1, h2]
  · funext P
    rw [Comp.b, Comp.b, h3]

/-- **The end of the proof of Lemma 20.2**, at the root: `x_i` with `Ψ(J + x_i) = Q0`. -/
theorem at_root {Rt : Root} {c : Comp} {C : ℝ} {j₀ J : ℕ} (L : Loc Rt c C j₀)
    (hJ : Big C j₀ J) {Q0 P0 : ℝ → ℂ} (hQc : Continuous Q0)
    (hPQ : ∀ d, Rt.F^[2 * J] (Q0 d) = P0 d)
    (hq : ∀ d, pos c J 0 (Q0 d) ∈ ball (-1 / 2 : ℂ) (1 / 50))
    (hb : ∀ d, ‖c.b J 0 (Q0 d)‖ ≤ J / 4000) (hp : ∀ d, ‖pos c J 0 (P0 d)‖ < 1 / 400)
    (hA : ∀ d, ‖c.A J 0 (P0 d)‖ ≤ cOm * J / 2) (hbig : 2 * C / J < cOm * J / 2) :
    ∃ x : ℝ → ℂ,
      Continuous x ∧
        ∀ d,
          Rt.F^[J] (c.psi (x d)) = P0 d ∧
            P0 d ∈ Om (Rt.D 0) c J (cOm * J) ∧
              ‖x d - c.b J 0 (Q0 d)‖ ≤ 8 * C / J ∧
                ‖c.phi (P0 d) - J - c.A J 0 (P0 d)‖ ≤ 2 * C / J :=
  by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have E := L.est n1
  have hv0 : ‖(J : ℂ) * 0‖ ≤ 2 * cw := by
    rw [mul_zero, norm_zero]
    exact mul_nonneg (by norm_num) Passage.cw_pos.le
  choose x h1 h2 h3 using fun d => root_solve L hJ (hb d)
  obtain ⟨-, -, d3⟩ := L.Bi_est hJ
  have hchq : ∀ d, c.ch J 0 (pos c J 0 (Q0 d)) = Q0 d := fun d => SibP.ch_pos E.he _
  have hchp : ∀ d, c.ch J 0 (pos c J 0 (P0 d)) = P0 d := fun d => SibP.ch_pos E.he _
  have hψ : ∀ d, c.psi (J + x d) = Q0 d := fun d =>
    by
    obtain ⟨-, ⟨x', e1, e2, e3⟩, -⟩ := L.prop_18_4a hJ (y := x d) (by linarith [h1 d])
    rw [e1, ← hchq d]
    congr 1
    refine E.bx_inj hJ0 hv0 ?_ (hq d) ?_
    · rw [mem_ball, dist_eq_norm, neg_div]; rw [neg_div] at e2; linarith
    · rw [e3, h2 d, Comp.bx, hchq]
  have hposc : Continuous fun d => pos c J 0 (Q0 d) :=
    (hQc.sub continuous_const).div_const _
  have hbc : Continuous fun d => c.b J 0 (Q0 d) :=
    by
    have h4 : ContinuousOn (c.bx J 0) (ball (-1 / 2) (1 / 50)) :=
      by
      refine
        (LipschitzOnWith.of_dist_le_mul (K := ⟨3 * π * J, by positivity⟩) fun x hx y hy =>
            ?_).continuousOn
      rw [dist_eq_norm, dist_eq_norm]
      exact (E.bx_lips hJ0 hv0 hx hy).2
    refine (h4.comp_continuous hposc hq).congr fun d => ?_
    change c.b J 0 (c.ch J 0 (pos c J 0 (Q0 d))) = _
    rw [hchq]
  have hsm : 16000 * C / (J : ℝ) ^ 2 ≤ 1 / 2 :=
    by
    have : 16000 * C / (J : ℝ) ^ 2 = 16000 * (C / J ^ 2) := by ring
    linarith
  refine ⟨x, ?_, fun d => ?_⟩
  · -- continuity
    rw [continuous_iff_continuousAt]
    intro d₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun d => 2 * ‖c.b J 0 (Q0 d) - c.b J 0 (Q0 d₀)‖) (𝓝 d₀) (𝓝 0) :=
      by
      have h5 :=
        (tendsto_iff_norm_sub_tendsto_zero.1 (hbc.continuousAt (x := d₀))).const_mul 2
      rwa [mul_zero] at h5
    refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) h4
    have h5 := d3 (x d) (x d₀) (h1 d) (h1 d₀)
    rw [h2, h2] at h5
    have h6 : 16000 * C / (J : ℝ) ^ 2 * ‖x d - x d₀‖ ≤ 1 / 2 * ‖x d - x d₀‖ :=
      mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
    have h7 :=
      norm_sub_le (c.b J 0 (Q0 d) - c.b J 0 (Q0 d₀))
        ((c.b J 0 (Q0 d) - x d) - (c.b J 0 (Q0 d₀) - x d₀))
    rw [show
        c.b J 0 (Q0 d) - c.b J 0 (Q0 d₀) -
            ((c.b J 0 (Q0 d) - x d) - (c.b J 0 (Q0 d₀) - x d₀)) =
          x d - x d₀
        by ring] at h7
    linarith
  · have h4 : Rt.F^[J] (c.psi (x d)) = P0 d := by
      rw [← hPQ d, ← hψ d, two_mul, Function.iterate_add_apply, add_comm (J : ℂ),
        L.psi_iter]
    have h5 := L.prop_18_2b n1 (x := pos c J 0 (P0 d)) (by linarith [hp d])
    rw [hchp] at h5
    refine ⟨h4, ?_, h3 d, h5⟩
    have hc0 := Two.cOm_pos
    rw [(L.lemma_18_3a hJ.ge hJ.C_le (r := cOm * J) (by positivity)
                  (by nlinarith)).2.2.2.2.2]
    refine ⟨pos c J 0 (P0 d), ⟨by rw [mem_ball_zero_iff]; exact hp d, ?_⟩, hchp d⟩
    rw [hchp, mem_ball, dist_eq_norm]
    have h6 := norm_add_le (c.phi (P0 d) - J - c.A J 0 (P0 d)) (c.A J 0 (P0 d))
    rw [sub_add_cancel] at h6
    linarith [hA d]

end MLC.Sib21

/-! ---- part 5 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec Fam Lg Tq pos)
open MLC.Passage (Comp Est C0 cw)
open MLC.Chains (JJ)

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- `J²/q → 0` -/
lemma JJ_sq (hL : Lg S L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in L, (JJ (S i).q : ℝ) ^ 2 ≤ δ * (S i).q :=
  by
  filter_upwards [hL.rpow_small (show (4 / 5 : ℝ) < 1 by norm_num) hδ,
    hL.qr.eventually_gt_atTop 0] with i a1 a2
  rw [Real.rpow_one] at a1
  refine le_trans ?_ a1
  have h1 := SibP.J_le (S i).q
  calc
    (JJ (S i).q : ℝ) ^ 2 ≤ (((S i).q : ℝ) ^ (2 / 5 : ℝ)) ^ 2 := by gcongr
    _ = ((S i).q : ℝ) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul a2.le]; norm_num

/-- `q^{1/3}/J → 0` -/
lemma q3_J (hL : Lg S L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in L, ((S i).q : ℝ) ^ (1 / 3 : ℝ) ≤ δ * JJ (S i).q :=
  by
  filter_upwards [hL.rpow_small (show (1 / 3 : ℝ) < 2 / 5 by norm_num) (half_pos hδ),
    hL.J_ge] with i a1 a2
  nlinarith

lemma JJ_le_sq (q : ℕ) : (JJ q : ℝ) ≤ (JJ q : ℝ) ^ 2 := by
  exact_mod_cast Nat.le_self_pow two_ne_zero _

/-- the parameters of Section 20: `|τ| ≤ q^{1/3}` gives `q |v| ≤ 4π` -/
lemma qv_le (hL : Lg S L) :
    ∀ᶠ i in L,
      ∀ v τ : ℂ,
        Tq (S i).q v τ →
          ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) → v ≠ 0 ∧ ((S i).q : ℝ) * ‖v‖ ≤ 4 * π :=
  by
  filter_upwards [hL.rpow_small (show (1 / 3 : ℝ) < 1 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num),
    hL.q_top.eventually_gt_atTop 0] with i a1 a2 v τ hT hτ
  rw [Real.rpow_one] at a1
  have h := hT.bound (by linarith) a2
  exact ⟨h.1, h.2.2.1⟩

/-- `K J² |v| ≤ δ` for large `q` -/
lemma Jv_small (hL : Lg S L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in L, ∀ v : ℂ, ((S i).q : ℝ) * ‖v‖ ≤ 4 * π → (JJ (S i).q : ℝ) ^ 2 * ‖v‖ ≤ δ :=
  by
  have hπ := Real.pi_pos
  filter_upwards [JJ_sq hL (show 0 < δ / (4 * π) by positivity)] with i a1 v hv
  calc
    (JJ (S i).q : ℝ) ^ 2 * ‖v‖ ≤ δ / (4 * π) * (S i).q * ‖v‖ := by gcongr
    _ = δ / (4 * π) * ((S i).q * ‖v‖) := by ring
    _ ≤ δ / (4 * π) * (4 * π) := by gcongr
    _ = δ := by field_simp

/--
**The exit point** (first step of the proof of Lemma 20.2): for `P = z_{(aq+J)n}` with `β =
A_J(P)`, `|β|, |τ| ≤ q^{1/3}`,
Proposition 16.9(a) with `j = l = J` gives `b_J(Q) = τ - β + O(1/J)` for `Q = F^{q-2J}(P) =
z_{(aq+q-J)n}`.
-/
lemma exit_pt (H : Fam S r) (hL : Lg S L) :
    ∃ C > 0,
      ∀ᶠ i in L,
        ∀ v τ : ℂ,
          Tq (S i).q v τ →
            ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) →
              ∀ a : ℕ,
                ‖pos (S i).comp (JJ (S i).q) v
                        ((S i).z v ((S i).n * (a * (S i).q + JJ (S i).q)))‖ <
                    1 / 50 →
                  ‖(S i).comp.A (JJ (S i).q) v
                          ((S i).z v ((S i).n * (a * (S i).q + JJ (S i).q)))‖ ≤
                      ((S i).q : ℝ) ^ (1 / 3 : ℝ) →
                    pos (S i).comp (JJ (S i).q) v
                          ((S i).z v ((S i).n * (a * (S i).q + (S i).q - JJ (S i).q))) ∈
                        ball (-1 / 2 : ℂ) (1 / 200) ∧
                      ‖(S i).comp.b (JJ (S i).q) v
                              ((S i).z v ((S i).n * (a * (S i).q + (S i).q - JJ (S i).q))) -
                            (τ -
                              (S i).comp.A (JJ (S i).q) v
                                ((S i).z v ((S i).n * (a * (S i).q + JJ (S i).q))))‖ ≤
                        C / JJ (S i).q :=
  by
  obtain ⟨c₂, C, l₀, k₀, hc0, hc1, hC, h169⟩ := Passage.prop_16_9 H.pass
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hcw := Passage.cw_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [(hL.k_top H).eventually_ge_atTop (max k₀ k₁),
    hL.J_top.eventually_ge_atTop (max l₀ (max J₁ 1)),
    q3_J hL (show 0 < c₂ / 2 by positivity), JJ_sq hL hc0, qv_le hL, Jv_small hL hcw,
    hL.qr.eventually_gt_atTop 0] with i a1 a2 a3 a4 a5 a6 a7 v τ hT hτ a hp hA
  simp only [max_le_iff] at a1 a2
  set q := (S i).q
  set J := JJ q with hJdef
  have hqv := (a5 v τ hT hτ).2
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast a2.2.2
  have hJJ := JJ_le_sq q
  have hJv : ‖(J : ℂ) * v‖ ≤ 2 * cw :=
    by
    rw [norm_mul, Complex.norm_natCast]
    have := mul_le_mul_of_nonneg_right hJJ (norm_nonneg v)
    linarith [a6 v hqv]
  obtain ⟨-, E⟩ := hest i a1.2 J a2.2.1 v hJv
  set β := (S i).comp.A J v ((S i).z v ((S i).n * (a * q + J)))
  have hτJ : ‖τ‖ ≤ c₂ * J := by nlinarith
  have hβJ : ‖β‖ ≤ c₂ * J := by nlinarith
  have hτβ : ‖τ - β‖ ≤ c₂ * J := by have := norm_sub_le τ β; linarith
  obtain ⟨x, ⟨⟨hx1, hx2⟩, ⟨y, hy, hxy⟩, hb⟩, -⟩ :=
    (h169 i a1.1 q J J a2.1 le_rfl (by linarith) v τ hT hτJ).1 β hβJ hτβ
  have hx : (S i).comp.ch J v x = (S i).z v ((S i).n * (a * q + J)) :=
    by
    have : x = pos (S i).comp J v ((S i).z v ((S i).n * (a * q + J))) :=
      by
      refine
        E.Ax_inj (by linarith) hJv (ball_subset_ball (by norm_num) hx1)
          (by rw [mem_ball_zero_iff]; exact hp) ?_
      change _ = (S i).comp.A J v _
      rw [SibP.ch_pos E.he]; exact hx2
    rw [this, SibP.ch_pos E.he]
  have h2J : J + J ≤ q := by
    have h1 : c₂ * q ≤ q / 2 := by nlinarith
    have : (J : ℝ) + J ≤ q := by linarith
    exact_mod_cast this
  have hF :
    ((S i).comp.F v)^[q - J - J] ((S i).comp.ch J v x) =
      (S i).z v ((S i).n * (a * q + q - J)) :=
    by rw [hx, Rec.comp_F, ← Rec.F, Rec.F_iter_z, ← Nat.mul_add]; congr 2; omega
  rw [hF] at hxy
  have hb' :
    ‖(S i).comp.b J v (((S i).comp.F v)^[q - J - J] ((S i).comp.ch J v x)) - (τ - β)‖ ≤
      C / J :=
    hb
  rw [hF] at hb'
  exact ⟨by rw [hxy, pos_ch E.he]; exact hy, hb'⟩

/--
**The change of the coordinates from the parameter `v` to the root** (Lemma 16.7(b),(d)). -/
lemma shift_root (H : Fam S r) (hL : Lg S L) :
    ∃ C > 0,
      ∀ᶠ i in L,
        ∀ v : ℂ,
          ((S i).q : ℝ) * ‖v‖ ≤ 4 * π →
            ∀ x x₀ : ℂ,
              (x ∈ ball (0 : ℂ) (1 / 50) →
                  x₀ ∈ ball (0 : ℂ) (1 / 50) →
                    ‖(S i).comp.Ax (JJ (S i).q) 0 x₀ - (S i).comp.Ax (JJ (S i).q) v x‖ ≤
                      3 * π * JJ (S i).q * ‖x₀ - x‖ + C * JJ (S i).q ^ 2 * ‖v‖) ∧
                (x ∈ ball (-1 / 2 : ℂ) (1 / 50) →
                  x₀ ∈ ball (-1 / 2 : ℂ) (1 / 50) →
                    ‖(S i).comp.bx (JJ (S i).q) 0 x₀ - (S i).comp.bx (JJ (S i).q) v x‖ ≤
                      3 * π * JJ (S i).q * ‖x₀ - x‖ + C * JJ (S i).q ^ 2 * ‖v‖) :=
  by
  obtain ⟨k₁, j₁, h7⟩ := Passage.lemma_16_7bc H.pass
  obtain ⟨C, hC, k₂, j₂, h8⟩ := Passage.lemma_16_7d H.pass
  have hcw := Passage.cw_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [(hL.k_top H).eventually_ge_atTop (max k₁ k₂),
    hL.J_top.eventually_ge_atTop (max j₁ (max j₂ 1)), Jv_small hL hcw] with i a1 a2 a3 v hqv
    x x₀
  simp only [max_le_iff] at a1 a2
  set J := JJ (S i).q with hJdef
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast a2.2.2
  have hJv : (J : ℝ) * ‖v‖ ≤ cw :=
    by
    have := mul_le_mul_of_nonneg_right (JJ_le_sq (S i).q) (norm_nonneg v)
    linarith [a3 v hqv]
  have hmem : ∀ w ∈ closedBall (0 : ℂ) (cw / J), ‖(J : ℂ) * w‖ ≤ cw := fun w hw =>
    by
    rw [mem_closedBall_zero_iff, le_div_iff₀ hJ0] at hw
    rw [norm_mul, Complex.norm_natCast]; linarith
  have hv : v ∈ closedBall (0 : ℂ) (cw / J) := by
    rw [mem_closedBall_zero_iff, le_div_iff₀ hJ0]; linarith
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (cw / J) := mem_closedBall_self (by positivity)
  obtain ⟨⟨-, -, l1, l2⟩, -⟩ := h7 i a1.1 J a2.1 v (by linarith [hmem v hv])
  have hd := fun w hw => (h8 i a1.2 J a2.2.1 w (hmem w hw)).1
  constructor
  · intro hx hx₀
    have hN : x₀ ∈ Passage.Nn := Passage.ball_zero_sub (ball_subset_ball (by norm_num) hx₀)
    have h1 := (l1 x₀ hx₀ x hx).2
    have h2 :=
      (convex_closedBall (0 : ℂ) (cw / J)).norm_image_sub_le_of_norm_deriv_le (f := fun w =>
        (S i).comp.Ax J w x₀) (C := C * J ^ 2) (fun w hw => (hd w hw x₀ hN).1)
        (fun w hw => (hd w hw x₀ hN).2.1) hv h0
    rw [zero_sub, norm_neg] at h2
    have :=
      norm_add_le ((S i).comp.Ax J 0 x₀ - (S i).comp.Ax J v x₀)
        ((S i).comp.Ax J v x₀ - (S i).comp.Ax J v x)
    rw [sub_add_sub_cancel] at this
    linarith
  · intro hx hx₀
    have hN : x₀ ∈ Passage.Nn := Passage.ball_half_sub (ball_subset_ball (by norm_num) hx₀)
    have h1 := (l2 x₀ hx₀ x hx).2
    have h2 :=
      (convex_closedBall (0 : ℂ) (cw / J)).norm_image_sub_le_of_norm_deriv_le (f := fun w =>
        (S i).comp.bx J w x₀) (C := C * J ^ 2) (fun w hw => (hd w hw x₀ hN).2.2.1)
        (fun w hw => (hd w hw x₀ hN).2.2.2) hv h0
    rw [zero_sub, norm_neg] at h2
    have :=
      norm_add_le ((S i).comp.bx J 0 x₀ - (S i).comp.bx J v x₀)
        ((S i).comp.bx J v x₀ - (S i).comp.bx J v x)
    rw [sub_add_sub_cancel] at this
    linarith

end

end MLC.Sib21

/-! ---- part 6 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec Fam Lg Tq pos)
open MLC.Passage (Comp Est C0 cw)
open MLC.Chains (JJ)
open MLC.Two (Loc Big Om cOm Root)

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/--
the points of the critical orbit up to `z_{4Jn}` are distinct for `|w| < 1/J` (Lemma 16.4)
-/
lemma inj_J (H : Fam S r) (hL : Lg S L) :
    ∀ᶠ i in L,
      ∀ w ∈ ball (0 : ℂ) (1 / JJ (S i).q),
        ∀ a ≤ 4 * JJ (S i).q * (S i).n,
          ∀ b ≤ 4 * JJ (S i).q * (S i).n, (S i).z w a = (S i).z w b → a = b :=
  by
  obtain ⟨k₀, J₀, C, h⟩ := H.h164 1 one_pos (by linarith [Real.pi_gt_three])
  filter_upwards [(hL.k_top H).eventually_ge_atTop k₀,
    hL.J_top.eventually_ge_atTop (max J₀ 1)] with i a1 a2 w hw
  simp only [max_le_iff] at a2
  have hJ0 : (0 : ℝ) < JJ (S i).q := by exact_mod_cast a2.2
  refine (h i a1 (4 * JJ (S i).q) (by omega) w ?_).1
  rw [mem_ball_zero_iff, lt_div_iff₀ hJ0] at hw
  rw [norm_mul, Complex.norm_natCast]
  push_cast
  nlinarith [Real.pi_gt_three]

/-- outside of the filled Julia set the critical orbit is injective -/
lemma z_inj {R : Rec} {v : ℂ} (T : SibP.Bot (R.c v) (R.Bo v) (R.G v)) (h0 : 0 < R.G v 0)
    {a b : ℕ} (h : R.z v a = R.z v b) : a = b :=
  by
  have h1 := T.G_iter 0 a
  have h2 := T.G_iter 0 b
  rw [show (f (R.c v))^[a] 0 = (f (R.c v))^[b] 0 from h, h2] at h1
  have h3 : (2 : ℝ) ^ b = 2 ^ a := mul_right_cancel₀ h0.ne' h1
  exact (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)).symm
private lemma block_size_estimates {CL Ce r : ℝ} {j₀ J : ℕ}
    (hCe : 0 < Ce) (hr : 0 < r) (hj₀ : 2 * j₀ ≤ J)
    (hJ : 32000 * |CL| + 4 * Ce + 1 / r + 8 * |CL| / cOm + 40000 / cOm ≤ J) :
    (0 : ℝ) < J ∧ Big CL j₀ J ∧
      40000 ≤ cOm * J ∧ 8 * |CL| ≤ cOm * J ∧ (1 : ℝ) / J ≤ r ∧ Ce / J ≤ 1 / 4 := by
  have hcO := Two.cOm_pos
  have hr' : 0 < 1 / r := by positivity
  have hCL' : 0 ≤ 8 * |CL| / cOm := by positivity
  have hC' : 0 < 40000 / cOm := by positivity
  have habs := abs_nonneg CL
  have hle := le_abs_self CL
  have hJ0 : (0 : ℝ) < J := by linarith only [hJ, hCe, hr', hCL', hC', habs]
  refine ⟨hJ0, ⟨hj₀, ?_⟩, ?_, ?_, ?_, ?_⟩
  · linarith only [hJ, hCe, hr', hCL', hC', hle, habs]
  · have hh : 40000 / cOm ≤ J := by linarith only [hJ, hCe, hr', hCL', habs]
    linarith only [(div_le_iff₀ hcO).1 hh]
  · have hh : 8 * |CL| / cOm ≤ J := by linarith only [hJ, hCe, hr', hC', habs]
    linarith only [(div_le_iff₀ hcO).1 hh]
  · rw [div_le_iff₀ hJ0]
    have hh : 1 / r ≤ J := by linarith only [hJ, hCe, hCL', hC', habs]
    linarith only [(div_le_iff₀ hr).1 hh]
  · rw [div_le_iff₀ hJ0]
    linarith only [hJ, hr', hCL', hC', habs]

private lemma block_parameter_errors {Sm Cs J ν : ℝ}
    (hSm : 1 ≤ Sm) (hCs : 0 < Cs) (hJ : 1 ≤ J) (hν : 0 ≤ ν)
    (hE : J ^ 2 * ν ≤ 1 / (1000 * (24 * π * Sm + Cs + 8 * Sm + 1))) :
    J ^ 2 * ν ≤ 1 / 1000 ∧ 8 * Sm * (J * ν) ≤ 1 / 1000 ∧
      ∀ y : ℝ, y ≤ 8 * Sm * (J * ν) → 3 * π * J * y + Cs * J ^ 2 * ν ≤ 1 / 1000 := by
  let K := 24 * π * Sm + Cs + 8 * Sm + 1
  have hSm0 : 0 ≤ Sm := by linarith only [hSm]
  have hJ0 : 0 ≤ J := by linarith only [hJ]
  have hpi : 0 ≤ 24 * π * Sm := by positivity
  have hK1 : 1 ≤ K := by dsimp [K]; linarith only [hpi, hSm, hCs]
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hEn : 0 ≤ J ^ 2 * ν := by positivity
  have hJV : J * ν ≤ J ^ 2 * ν := by
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hJ, sq_nonneg (J - 1)]) hν
  have hKE : K * (J ^ 2 * ν) ≤ 1 / 1000 := by
    calc
      K * (J ^ 2 * ν) ≤ K * (1 / (1000 * K)) := mul_le_mul_of_nonneg_left hE hK0.le
      _ = 1 / 1000 := by field_simp
  refine ⟨(le_mul_of_one_le_left hEn hK1).trans hKE, ?_, ?_⟩
  · have h8 : 8 * Sm ≤ K := by dsimp [K]; linarith only [hpi, hCs]
    exact ((mul_le_mul_of_nonneg_left hJV (by positivity)).trans
      (mul_le_mul_of_nonneg_right h8 hEn)).trans hKE
  · intro y hy
    have h3 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 3 * π * J by positivity)
    have h4 : 3 * π * J * (8 * Sm * (J * ν)) = 24 * π * Sm * (J ^ 2 * ν) := by ring
    have h5 : K * (J ^ 2 * ν) =
        24 * π * Sm * (J ^ 2 * ν) + Cs * J ^ 2 * ν + (8 * Sm + 1) * (J ^ 2 * ν) := by
      dsimp [K]
      ring
    have h6 : 0 ≤ (8 * Sm + 1) * (J ^ 2 * ν) := by positivity
    linarith only [h3, h4, h5, h6, hKE]

private lemma coordinate_error_bound {u v w : ℂ} {a b : ℝ}
    (huv : ‖u - v‖ ≤ a) (hvw : ‖v - w‖ ≤ b) :
    ‖u - w‖ ≤ a + b := by
  calc
    ‖u - w‖ = ‖(u - v) + (v - w)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖u - v‖ + ‖v - w‖ := norm_add_le _ _
    _ ≤ a + b := add_le_add huv hvw

/-- **Lemma 20.2, one block**, on an interval of parameters, for the family of records with the
root coordinates `Loc` of
Section 18. The errors are `≤ 1`, so `C₁₂ = 1` for large `q` (the paper only claims an absolute
constant). -/
theorem lem202_one (H : Fam S r) (hL : Lg S L) (Sl : Moving.Slodkowski) (hS : Near.Schottky)
    (hc : ∀ i, DifferentiableOn ℂ (S i).c (ball 0 r)) (hh : ∀ i, 0 < (S i).h ∧ (S i).h < (S i).n)
    {Rt : ι → Root} {c : ι → Comp} (hloc : ∃ (C : ℝ) (j₀ k₀ : ℕ), ∀ i, k₀ ≤ (S i).k → Loc (Rt i)
        (c i) C j₀)
    (hcF : ∀ i, (c i).F 0 = (S i).comp.F 0) (hc0 : ∀ i, (c i).z0 0 = (S i).comp.z0 0) (hch : ∀ i,
        (c i).zh 0 = (S i).comp.zh 0) :
    ∀ᶠ i in L, ∀ s t : ℝ, s ≤ t → ∀ v τ : ℝ → ℂ, ContinuousOn v (Icc s t) →
      (∀ d ∈ Icc s t, Tq (S i).q (v d) (τ d) ∧ ‖τ d‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ)
          ∧ 0 < (S i).G (v d) 0) → ∀ a : ℕ,
      (∀ d ∈ Icc s t, ∀ b, b = a ∨ b = a + 1 →
        ‖pos (S i).comp (JJ (S i).q) (v d) ((S i).z (v d) ((S i).n * (b * (S i).q + JJ (S i).q)))‖
            < 1 / 50 ∧
        ‖(S i).comp.A (JJ (S i).q) (v d) ((S i).z (v d) ((S i).n * (b * (S i).q + JJ (S i).q)))‖ ≤
            ((S i).q : ℝ) ^ (1 / 3 : ℝ)) →
      ∃ x : ℝ → ℂ, ContinuousOn x (Icc s t) ∧ ∀ d ∈ Icc s t,
        (Rt i).F^[JJ (S i).q] ((c i).psi (x d)) ∈ Om ((Rt i).D 0) (c i) (JJ (S i).q)
            (cOm * JJ (S i).q) ∧
        ‖x d - τ d + (S i).comp.A (JJ (S i).q) (v d) ((S i).z (v d) ((S i).n * (a * (S i).q + JJ
            (S i).q)))‖ ≤ 1 ∧
        ‖(c i).phi ((Rt i).F^[JJ (S i).q] ((c i).psi (x d))) - JJ (S i).q -
          (S i).comp.A (JJ (S i).q) (v d) ((S i).z (v d) ((S i).n * ((a + 1) * (S i).q + JJ (S
              i).q)))‖ ≤ 1 := by
  obtain ⟨CL, j₀, k₀, hloc⟩ := hloc
  obtain ⟨Sc, hSc⟩ := hS 1
  have hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1,
      g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ max Sc 1 := fun g h1 h2 h3 z hz => (hSc g h1 h2 h3 z
          hz).trans (le_max_left _ _)
  set Sm := max Sc 1 with hSm
  have hSm1 : 1 ≤ Sm := le_max_right _ _
  obtain ⟨Ce, hCe, h1⟩ := exit_pt H hL
  obtain ⟨Cs, hCs, h2⟩ := shift_root H hL
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hπ := Real.pi_gt_three
  have hcO := Two.cOm_pos
  have hcO1 := Two.cOm_le
  have hcw := Passage.cw_pos
  have hr := H.pass.r_pos
  set K := 24 * π * Sm + Cs + 8 * Sm + 1 with hK
  have hK0 : 0 < K := by positivity
  have hJr : Tendsto (fun i => ((JJ (S i).q : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp
      hL.J_top
  filter_upwards [h1, h2, inj_J H hL, (hL.k_top H).eventually_ge_atTop (max k₀ k₁),
      hL.J_top.eventually_ge_atTop (max J₁ (2 * j₀)),
    hJr.eventually_ge_atTop (32000 * |CL| + 4 * Ce + 1 / r + 8 * |CL| / cOm + 40000 / cOm),
        q3_J hL (show 0 < cOm / 4000 by positivity),
    qv_le hL, Jv_small hL (show 0 < 1 / (1000 * K) by positivity), JJ_sq hL (show (0 : ℝ)
        < 1 / 4 by norm_num),
    hL.qr.eventually_gt_atTop 0, Jv_small hL hcw]
    with i b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 s t hst v τ hv hvτ a hab
  simp only [max_le_iff] at b4 b5
  set q := (S i).q with hq
  set J := JJ q with hJ
  set n := (S i).n with hn
  have L0 := hloc i b4.1
  obtain ⟨hJ0, hBig, hJc, hJCL, hρr, hCeJ⟩ :=
    block_size_estimates hCe hr b5.2 b6
  have hJ1 : 1 ≤ J := by exact_mod_cast hJ0
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJJ : (J : ℝ) ≤ J ^ 2 := JJ_le_sq q
  have h2J : J ≤ q := by
    have : (J : ℝ) ≤ q := by linarith
    exact_mod_cast this
  -- extension of the parameter to the real line
  set pr : ℝ → ℝ := fun d => (projIcc s t hst d : ℝ) with hpr
  have hprc : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprm : ∀ d, pr d ∈ Icc s t := fun d => (projIcc s t hst d).2
  have hpre : ∀ d ∈ Icc s t, pr d = d := fun d hd => by simp [hpr, projIcc_of_mem hst hd]
  set V : ℝ → ℂ := fun d => v (pr d) with hV
  have hVc : Continuous V := hv.comp_continuous hprc hprm
  have hqV : ∀ d, (q : ℝ) * ‖V d‖ ≤ 4 * π := fun d => (b8 _ _ (hvτ _ (hprm d)).1 (hvτ _ (hprm
      d)).2.1).2
  have hE : ∀ d, (J : ℝ) ^ 2 * ‖V d‖ ≤ 1 / (1000 * K) := fun d => b9 _ (hqV d)
  have hErrors d := block_parameter_errors hSm1 hCs hJ1' (norm_nonneg (V d)) (hE d)
  have hJV d : (J : ℝ) * ‖V d‖ ≤ (J : ℝ) ^ 2 * ‖V d‖ := mul_le_mul_of_nonneg_right hJJ
    (norm_nonneg (V d))
  have hE1 d := (hErrors d).1
  have hVρ : ∀ d, ‖V d‖ < 1 / J / 4 := fun d => by
    rw [div_div, lt_div_iff₀ (by positivity)]
    linarith [hJV d, hE1 d]
  have hcJ : DifferentiableOn ℂ (S i).c (ball 0 (1 / J)) := (hc i).mono (ball_subset_ball hρr)
  have hVD : ∀ d, V d ∈ ball (0 : ℂ) (1 / J) := fun d => by
    rw [mem_ball_zero_iff]; have := hVρ d; have : 0 < 1 / (J : ℝ) := by positivity
    linarith [norm_nonneg (V d)]
  -- the two points
  set Q : ℝ → ℂ := fun d => (S i).z (V d) (n * (a * q + q - J)) with hQ
  set P : ℝ → ℂ := fun d => (S i).z (V d) (n * ((a + 1) * q + J)) with hP
  set β : ℝ → ℂ := fun d => (S i).comp.A J (V d) ((S i).z (V d) (n * (a * q + J))) with hβ
  have hPQ : ∀ d, (f ((S i).c (V d)))^[n * (2 * J)] (Q d) = P d := fun d => by
    simp only [hQ, hP, Rec.z]
    rw [← Function.iterate_add_apply, ← Nat.mul_add]
    congr 2
    have : a * q + q = (a + 1) * q := by ring
    omega
  have hQc : Continuous Q :=
    (Sib20.iter_diffOn hcJ (differentiableOn_const 0) (n * (a * q + q -
        J))).continuousOn.comp_continuous hVc hVD
  have hPz : ∀ d, ∀ m ≤ 4 * J * n, P d ≠ (S i).z (V d) m := fun d m hm he => by
    have hVr : ‖V d‖ < r := by have := mem_ball_zero_iff.1 (hVD d); linarith
    have h3 := z_inj (H.bot i _ hVr) (hvτ _ (hprm d)).2.2 he
    have h5 : 4 * J < (a + 1) * q + J := by
      have h6 : (3 : ℝ) * J < q := by nlinarith
      have h7 : 3 * J < q := by exact_mod_cast h6
      nlinarith [Nat.zero_le (a * q)]
    have h8 : 0 < n := by have := hh i; omega
    have h9 : 4 * J * n < ((a + 1) * q + J) * n := Nat.mul_lt_mul_of_pos_right h5 h8
    rw [← h3, mul_comm n] at hm
    omega
  obtain ⟨hpa, hpb⟩ : (∀ d, _) ∧ (∀ d, _) := ⟨fun d => hab _ (hprm d) a (Or.inl rfl),
      fun d => hab _ (hprm d) (a + 1) (Or.inr rfl)⟩
  have hex := fun d => b1 (V d) (τ (pr d)) (hvτ _ (hprm d)).1 (hvτ _ (hprm d)).2.1 a (hpa d).1
      (hpa d).2
  have hest' : ∀ w : ℂ, (J : ℝ) * ‖w‖ ≤ 2 * cw → Est (S i).comp J w (1 / 400) := fun w hw =>
    (hest i b4.2 J b5.1 w (by rw [norm_mul, Complex.norm_natCast]; exact hw)).2
  have EV : ∀ d, Est (S i).comp J (V d) (1 / 400) := fun d => hest' _ (by
      linarith [hJV d, b12 _ (hqV d)])
  have hJVn : ∀ d, ‖(J : ℂ) * V d‖ ≤ 2 * cw := fun d => by
    rw [norm_mul, Complex.norm_natCast]; linarith [hJV d, b12 _ (hqV d)]
  have hQpos : ∀ d, pos (S i).comp J (V d) (Q d) ∈ ball (-1 / 2 : ℂ) (1 / 200) := fun d => (hex d).1
  have hQb : ∀ d, ‖(S i).comp.b J (V d) (Q d) - (τ (pr d) - β d)‖ ≤ Ce / J := fun d => (hex d).2
  have hPp : ∀ d, ‖pos (S i).comp J (V d) (P d)‖ < 1 / 50 := fun d => (hpb d).1
  have hPA : ∀ d, ‖(S i).comp.A J (V d) (P d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := fun d => (hpb d).2
  have hPpos : ∀ d, ‖pos (S i).comp J (V d) (P d)‖ ≤ 1 / 1000 := fun d => by
    refine (SibP.pos_of_A (EV d) hJ0 (hJVn d) (by rw [mem_ball_zero_iff]; exact hPp d)
        (hPA d)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : cOm / 4000 * (J : ℝ) ≤ 1 / 1000 * J := mul_le_mul_of_nonneg_right (by linarith) hJ0.le
    nlinarith
  have hQ1 : ∀ d, ‖pos (S i).comp J (V d) (Q d)‖ ≤ 1 := fun d => by
    have h3 := mem_ball_iff_norm.1 (hQpos d)
    have h4 := norm_le_norm_add_norm_sub' (pos (S i).comp J (V d) (Q d)) (-1 / 2)
    have h5 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  obtain ⟨Q0, P0, hQ0c, he0, hcar⟩ := carry Sl (S i) hJ1 (show (0 : ℝ) < 1 / J by positivity)
      hSc hcJ (hh i) b3 hVc hVρ hQc hPQ hPz hQ1
    (fun d => (hPpos d).trans (by norm_num))
  have hdE : ∀ d, 8 * Sm / (1 / (J : ℝ)) * ‖V d‖ = 8 * Sm * (J * ‖V d‖) := fun d => by field_simp
  have hq0 : ∀ d, ‖pos (S i).comp J 0 (Q0 d) - pos (S i).comp J (V d) (Q d)‖ ≤ 8 * Sm * (J * ‖V
      d‖) := fun d => by
    rw [← hdE]; exact (hcar d).2.2.1
  have hp0 : ∀ d, ‖pos (S i).comp J 0 (P0 d) - pos (S i).comp J (V d) (P d)‖ ≤ 8 * Sm * (J * ‖V
      d‖) := fun d => by
    rw [← hdE]; exact (hcar d).2.2.2
  have hsm d := (hErrors d).2.1
  have hshift d := (hErrors d).2.2
  have hQ0pos : ∀ d, pos (S i).comp J 0 (Q0 d) ∈ ball (-1 / 2 : ℂ) (1 / 50) := fun d => by
    rw [mem_ball_iff_norm]
    have h3 := mem_ball_iff_norm.1 (hQpos d)
    have h4 := norm_add_le (pos (S i).comp J 0 (Q0 d) - pos (S i).comp J (V d) (Q d))
        (pos (S i).comp J (V d) (Q d) - -1 / 2)
    rw [sub_add_sub_cancel] at h4
    linarith [hq0 d, hsm d]
  have hP0pos : ∀ d, ‖pos (S i).comp J 0 (P0 d)‖ < 1 / 400 := fun d => by
    have h4 := norm_le_norm_add_norm_sub' (pos (S i).comp J 0 (P0 d)) (pos (S i).comp J (V d) (P d))
    linarith [hp0 d, hsm d, hPpos d]
  have hbQ : ∀ d, ‖(S i).comp.b J 0 (Q0 d) - (S i).comp.b J (V d) (Q d)‖ ≤ 1 / 1000 := fun d => by
    have h3 := (b2 (V d) (hqV d) (pos (S i).comp J (V d) (Q d)) (pos (S i).comp J 0 (Q0 d))).2
      (ball_subset_ball (by norm_num) (hQpos d)) (hQ0pos d)
    rw [Comp.bx, Comp.bx, SibP.ch_pos he0, SibP.ch_pos (EV d).he] at h3
    exact h3.trans (hshift d _ (hq0 d))
  have hAP : ∀ d, ‖(S i).comp.A J 0 (P0 d) - (S i).comp.A J (V d) (P d)‖ ≤ 1 / 1000 := fun d => by
    have h3 := (b2 (V d) (hqV d) (pos (S i).comp J (V d) (P d)) (pos (S i).comp J 0 (P0 d))).1
      (by rw [mem_ball_zero_iff]; exact hPp d) (by rw [mem_ball_zero_iff]; linarith [hP0pos d])
    rw [Comp.Ax, Comp.Ax, SibP.ch_pos he0, SibP.ch_pos (EV d).he] at h3
    exact h3.trans (hshift d _ (hp0 d))
  have hbτ d := coordinate_error_bound (hbQ d) ((hQb d).trans hCeJ)
  obtain ⟨-, -, -, eA, eb⟩ := comp_congr (hcF i) (hc0 i) (hch i) J
  have epos : ∀ z, pos (c i) J 0 z = pos (S i).comp J 0 z := fun z => by
    obtain ⟨e1, e2, -⟩ := comp_congr (hcF i) (hc0 i) (hch i) J
    rw [pos, pos, e1, e2]
  have hRF : (Rt i).F = (f ((S i).c 0))^[n] := by rw [← L0.F_eq, hcF i]; rfl
  have hc4 : cOm / 4000 * (J : ℝ) ≤ J / 16000 := by
    have : cOm / 4000 * (J : ℝ) ≤ 1 / 16000 * J := mul_le_mul_of_nonneg_right (by linarith) hJ0.le
    linarith
  have hJbig : (40000 : ℝ) ≤ J := by
    have hupper : cOm * (J : ℝ) ≤ 1 * J := by gcongr; linarith
    linarith only [hupper, hJc]
  obtain ⟨x, hxc, hx⟩ := at_root L0 hBig hQ0c (P0 := P0)
    (fun d => by rw [hRF, ← Function.iterate_mul]; exact (hcar d).1)
    (fun d => by rw [epos]; exact hQ0pos d) (fun d => by
      rw [eb]
      have h3 := norm_le_norm_add_norm_sub' ((S i).comp.b J 0 (Q0 d)) (τ (pr d) - β d)
      have h4 := norm_sub_le (τ (pr d)) (β d)
      have h5 := (hvτ _ (hprm d)).2.1
      have h6 : ‖β d‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := (hpa d).2
      linarith only [h3, h4, h5, h6, hbτ d, b7, hc4, hJbig])
    (fun d => by rw [epos]; exact hP0pos d) (fun d => by
      rw [eA]
      have h3 := norm_le_norm_add_norm_sub' ((S i).comp.A J 0 (P0 d)) ((S i).comp.A J (V d) (P d))
      linarith only [h3, hAP d, hPA d, b7, hJc]) (by
      have h3 : 2 * CL / J ≤ 2 * |CL| := by
        rw [div_le_iff₀ hJ0]
        exact (mul_le_mul_of_nonneg_left (le_abs_self CL) (by norm_num)).trans
          (le_mul_of_one_le_right (by positivity) hJ1')
      linarith only [h3, hJCL, hJc])
  have hCL : 8 * CL / J ≤ 1 / 4 := by
    rw [div_le_iff₀ hJ0]
    linarith only [hJCL, le_abs_self CL, hc4,
      mul_le_mul_of_nonneg_right hcO1 hJ0.le]
  have hCL2 : 2 * CL / J ≤ 1 / 4 := by
    rw [div_le_iff₀ hJ0] at hCL ⊢
    linarith only [hCL, hJ0]
  refine ⟨x, hxc.continuousOn, fun d hd => ?_⟩
  obtain ⟨x1, x2, x3, x4⟩ := hx d
  have ed := hpre d hd
  have eV : V d = v d := by rw [hV]; simp only [ed]
  rw [eb] at x3
  rw [eA] at x4
  have y1 := hbτ d
  have y2 := hAP d
  simp only [hβ, hP, eV, ed] at y1 y2
  rw [x1]
  refine ⟨x2, ?_, ?_⟩
  · have h4 := norm_add_le (x d - (S i).comp.b J 0 (Q0 d)) ((S i).comp.b J 0 (Q0 d) -
      (τ d - (S i).comp.A J (v d) ((S i).z (v d) (n * (a * q + J)))))
    rw [sub_add_sub_cancel, ← sub_add] at h4
    linarith
  · have h4 := norm_add_le ((c i).phi (P0 d) - J - (S i).comp.A J 0 (P0 d)) ((S i).comp.A J 0 (P0
      d) -
      (S i).comp.A J (v d) ((S i).z (v d) (n * ((a + 1) * q + J))))
    rw [sub_add_sub_cancel] at h4
    linarith

end

end MLC.Sib21

/-! ---- part 7 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec Fam Lg Tq pos)
open MLC.Passage (Comp Est C0 cw Nn)
open MLC.Chains (JJ ll At Near)
open MLC.Crossing (rayG rayPt coord ExtMap)

/-! ## The objects of `Chains.Ray` for a record -/

open Classical in
/-- `τ = T - q` at the depth `d`, where `|τ| ≤ q^{1/3}` -/
noncomputable def tauF (RT : ℝ) (q : ℕ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (d : ℝ) : ℂ :=
  if h : ∃ τ, At RT q chart c d τ ∧ ‖τ‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) then h.choose else 0

/-- the parameter `v = 2πi/T` at the depth `d` -/
noncomputable def vF (RT : ℝ) (q : ℕ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (d : ℝ) : ℂ :=
  2 * π * I / (q + tauF RT q chart c d)

/-- `pos i d`: the position of `z_{(iq+J)n}` in the chart at `J`, at the parameter of depth `d` -/
noncomputable def posF (R : Rec) (RT : ℝ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (i : ℕ) (d : ℝ) : ℂ :=
  pos R.comp (JJ R.q) (vF RT R.q chart c d) (R.z (vF RT R.q chart c d) (R.n * (i * R.q + JJ R.q)))

/-- `AJ d`: the incoming coordinate `A_J` in the chart at `J` -/
noncomputable def AJF (R : Rec) (RT : ℝ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (d : ℝ) (x : ℂ) : ℂ :=
  R.comp.Ax (JJ R.q) (vF RT R.q chart c d) x

/-- `b d = b_l(z_{(q-l)n})` -/
noncomputable def bF (R : Rec) (RT : ℝ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (d : ℝ) : ℂ :=
  R.comp.b (ll R.q) (vF RT R.q chart c d) (R.z (vF RT R.q chart c d) (R.n * (R.q - ll R.q)))

section basic
variable {RT : ℝ} {q : ℕ} {chart : ℂ → ℂ} {c : ℝ → ℂ}

lemma tauF_spec {d : ℝ} (hd : d ∈ Near RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ))) :
    At RT q chart c d (tauF RT q chart c d) ∧ ‖tauF RT q chart c d‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by
  have h : ∃ τ, At RT q chart c d τ ∧ ‖τ‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := hd.2
  classical
  rw [tauF, dite_eq_left h]; exact h.choose_spec

lemma tauF_eq (hi : InjOn chart {T | RT < ‖T‖}) {d : ℝ} {τ : ℂ} (h : At RT q chart c d τ)
    (hτ : ‖τ‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)) : tauF RT q chart c d = τ :=
  by
  have h' : ∃ τ, At RT q chart c d τ ∧ ‖τ‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := ⟨τ, h, hτ⟩
  classical
  rw [tauF, dite_eq_left h']
  exact h'.choose_spec.1.uniq hi h

lemma tauF_cont (hi : InjOn chart {T | RT < ‖T‖}) (hd : DifferentiableOn ℂ chart {T | RT < ‖T‖})
    (hc : ContinuousOn c (Ici ((q : ℝ) - 4))) :
    ContinuousOn (tauF RT q chart c) (Near RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ))) := by
  obtain ⟨τ, h1, h2⟩ := Chains.exists_tau hi hd hc ((q : ℝ) ^ (1 / 3 : ℝ))
  exact h2.congr fun d hd => tauF_eq hi (h1 d hd).1 (h1 d hd).2

lemma ne_zero_of_At (hRT : 0 ≤ RT) {d : ℝ} {τ : ℂ} (h : At RT q chart c d τ) :
    (q : ℂ) + τ ≠ 0 := fun h0 => by have := h.1; rw [h0, norm_zero] at this; linarith

lemma vF_Tq (d : ℝ) :
    Tq q (vF RT q chart c d) (tauF RT q chart c d) := by
  set τ := tauF RT q chart c d
  change (2 * π * I : ℂ) / (2 * π * I / ((q : ℂ) + τ)) = (q : ℂ) + τ
  rw [div_div_cancel₀ Complex.two_pi_I_ne_zero]

lemma vF_cont (hRT : 0 ≤ RT) (hi : InjOn chart {T | RT < ‖T‖})
    (hd : DifferentiableOn ℂ chart {T | RT < ‖T‖})
    (hc : ContinuousOn c (Ici ((q : ℝ) - 4))) :
    ContinuousOn (vF RT q chart c) (Near RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ))) :=
  by
  intro d hdN
  have h0 := tauF_cont hi hd hc d hdN
  have hne : (q : ℂ) + tauF RT q chart c d ≠ 0 := ne_zero_of_At hRT (tauF_spec hdN).1
  have h1 :
    ContinuousWithinAt (fun d => (2 * π * I : ℂ) / ((q : ℂ) + tauF RT q chart c d))
      (Near RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ))) d :=
    by
    apply
      ContinuousWithinAt.div continuousWithinAt_const (continuousWithinAt_const.add h0) hne
  unfold vF
  exact h1

lemma posF_zero (R : Rec) (d : ℝ) : posF R RT chart c 0 d = 0 := by
  rw [posF, pos, zero_mul, zero_add, ← Rec.comp_u, sub_self, zero_div]

lemma AJF_zero (R : Rec) (d : ℝ) : AJF R RT chart c d 0 = 0 := by
  rw [AJF, Comp.Ax]; exact Sib20.A_self

end basic

/--
**A point of the parameter ray, seen from the record** (the parameter `c = ψ_H(e^v)` is the point
of depth `nd` of the ray of
angle `γ`; Douady-Hubbard: its coordinate in the parameter plane is the coordinate of the critical
value).
-/
lemma onRay_of {Φ : ℂ → ℂ} (hΦ : ExtMap Φ) {Y : ℂ → ℂ → ℂ}
    (hYΦ : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) {R : Rec} {ψ : ℂ → ℂ}
    (hc : ∀ v, R.c v = ψ (exp v))
    (hBo : ∀ v ζ, R.Bo v ζ = Y (exp ζ) (ψ (exp v)))
    (hG : ∀ v z, R.G v z = FinOrb.Gr (ψ (exp v)) z) {v : ℂ} {d : ℝ}
    (h : ψ (exp v) = rayPt Φ R.n (R.ga R.q) d) : R.OnRay v d :=
  by
  set G : ℝ := (2 : ℝ) ^ (1 - R.n * d) with hGd
  have hG0 : 0 < G := by positivity
  have hz : 1 < ‖exp (G + 2 * π * I * R.ga R.q)‖ := by
    rw [Crossing.norm_exp_ray]; exact Real.one_lt_exp_iff.2 hG0
  have e1 : (2 : ℝ) ^ (-(R.n * d - 1)) = G := by rw [hGd]; congr 1; ring
  have e2 :
    exp (SibP.dp (R.ga R.q) (R.n * d - 1)) = exp (G + 2 * π * I * R.ga R.q) :=
    by rw [SibP.dp, e1]
  refine ⟨?_, ?_⟩
  · rw [hG, h]
    have h1 := Crossing.isGreen_rayG hΦ (R.ga R.q) hG0
    rw [rayPt, ← (FinOrb.isGreen_iff _ _).1 h1, hGd,
      div_eq_iff (by norm_num : (2 : ℝ) ≠ 0),
      show (1 : ℝ) - R.n * d = 1 + -(R.n * d) by ring, Real.rpow_add two_pos,
      Real.rpow_one]
    ring
  · rw [hc, hBo, e2, h, rayPt, rayG, hYΦ _ hz]

end MLC.Sib21

/-! ---- part 8 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec Fam Lg Tq pos)
open MLC.Passage (Comp Est C0 cw Nn)
open MLC.Chains (JJ ll At Near)

section fields
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι} (H : Fam S r) (hL : Lg S L)
  {RT : ℝ} {chart : ι → ℂ → ℂ} {c : ι → ℝ → ℂ}
include H hL

/-- the chart at `J` at the parameters with `|τ| ≤ q^{1/3}` -/
lemma near_est :
    ∀ᶠ i in L,
      ∀ v τ : ℂ,
        Tq (S i).q v τ →
          ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) →
            ‖v‖ < r ∧
              Est (S i).comp (JJ (S i).q) v (1 / 400) ∧
                ‖(JJ (S i).q : ℂ) * v‖ ≤ 2 * cw ∧ (0 : ℝ) < JJ (S i).q :=
  by
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hcw := Passage.cw_pos
  filter_upwards [(hL.k_top H).eventually_ge_atTop k₁, hL.J_top.eventually_ge_atTop J₁,
    qv_le hL, Jv_small hL hcw] with i a1 a2 a3 a4 v τ hT hτ
  have hqv := (a3 v τ hT hτ).2
  have hJ0 : (0 : ℝ) < JJ (S i).q := by exact_mod_cast hJ₁.trans a2
  have hJv : ‖(JJ (S i).q : ℂ) * v‖ ≤ 2 * cw :=
    by
    rw [norm_mul, Complex.norm_natCast]
    have := mul_le_mul_of_nonneg_right (JJ_le_sq (S i).q) (norm_nonneg v)
    linarith [a4 v hqv]
  obtain ⟨h1, h2⟩ := hest i a1 _ a2 v hJv
  exact ⟨h1, h2, hJv, hJ0⟩

variable (hRT : 0 ≤ RT) (hi : ∀ i, InjOn (chart i) {T | RT < ‖T‖})
  (hd : ∀ i, DifferentiableOn ℂ (chart i) {T | RT < ‖T‖})
  (hc : ∀ i, ContinuousOn (c i) (Ici (((S i).q : ℝ) - 4)))
include hRT hi hd hc

omit hRT hi hd hc in
lemma near_est' :
    ∀ᶠ i in L,
      ∀ d ∈ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)),
        ‖vF RT (S i).q (chart i) (c i) d‖ < r ∧
          Est (S i).comp (JJ (S i).q) (vF RT (S i).q (chart i) (c i) d) (1 / 400) ∧
            ‖(JJ (S i).q : ℂ) * vF RT (S i).q (chart i) (c i) d‖ ≤ 2 * cw ∧
              (0 : ℝ) < JJ (S i).q :=
  by filter_upwards [near_est H hL] with i h d hdN using h _ _ (vF_Tq d) (tauF_spec hdN).2

/-- the field `pos_cont` -/
theorem f_pos_cont :
    ∀ᶠ i in L,
      ∀ j : ℕ,
        ContinuousOn (posF (S i) RT (chart i) (c i) j)
          (Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ))) :=
  by
  filter_upwards [near_est' H hL (RT := RT) (chart := chart) (c := c)] with i h j d hdN
  obtain ⟨hr, E, -, -⟩ := h d hdN
  have hv := vF_cont hRT (hi i) (hd i) (hc i) d hdN
  set J := JJ (S i).q
  set N := j * (S i).q + J
  have hmem : vF RT (S i).q (chart i) (c i) d ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hr
  have hg :
    ContinuousAt (fun v => ((S i).comp.u N v - (S i).comp.u J v) / (S i).comp.e J v)
      (vF RT (S i).q (chart i) (c i) d) :=
    (((Passage.u_an H.pass i N _ hmem).continuousAt.sub
          (Passage.u_an H.pass i J _ hmem).continuousAt).div
      (Passage.e_an H.pass i J _ hmem).continuousAt E.he)
  have e :
    posF (S i) RT (chart i) (c i) j = fun d =>
      ((S i).comp.u N (vF RT (S i).q (chart i) (c i) d) -
          (S i).comp.u J (vF RT (S i).q (chart i) (c i) d)) /
        (S i).comp.e J (vF RT (S i).q (chart i) (c i) d) :=
    by funext d; rw [posF, pos, Rec.comp_u, Rec.comp_u]
  rw [e]
  exact hg.comp_continuousWithinAt hv

/-- the field `AJ_cont` -/
theorem f_AJ_cont :
    ∀ᶠ i in L,
      ContinuousOn (Function.uncurry (AJF (S i) RT (chart i) (c i)))
        (Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)) ×ˢ
          ball 0 (1 / 50)) :=
  by
  filter_upwards [near_est' H hL (RT := RT) (chart := chart) (c := c)] with i h
  rintro ⟨d, x⟩ ⟨hdN, hx⟩
  obtain ⟨hr, E, -, -⟩ := h d hdN
  set J := JJ (S i).q
  set N := Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ))
  set V := vF RT (S i).q (chart i) (c i)
  have hv := vF_cont hRT (hi i) (hd i) (hc i) d hdN
  have hmem : V d ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hr
  have hz : (S i).comp.ch J (V d) x ∈ (S i).comp.ch J (V d) '' Nn :=
    ⟨x, Passage.ball_zero_sub (ball_subset_ball (by norm_num) hx), rfl⟩
  have hA := (Passage.A_joint H.pass i hr E hz).continuousAt
  have hV : ContinuousWithinAt (fun p : ℝ × ℂ => V p.1) (N ×ˢ ball 0 (1 / 50)) (d, x) :=
    ContinuousWithinAt.comp (g := V) (f := fun p : ℝ × ℂ => p.1) hv continuousWithinAt_fst
      fun p hp => hp.1
  have hu :
    ContinuousWithinAt (fun p : ℝ × ℂ => (S i).comp.u J (V p.1)) (N ×ˢ ball 0 (1 / 50))
      (d, x) :=
    ContinuousAt.comp_continuousWithinAt (g := (S i).comp.u J) (f := fun p : ℝ × ℂ => V p.1)
      (Passage.u_an H.pass i J _ hmem).continuousAt hV
  have he :
    ContinuousWithinAt (fun p : ℝ × ℂ => (S i).comp.e J (V p.1)) (N ×ˢ ball 0 (1 / 50))
      (d, x) :=
    ContinuousAt.comp_continuousWithinAt (g := (S i).comp.e J) (f := fun p : ℝ × ℂ => V p.1)
      (Passage.e_an H.pass i J _ hmem).continuousAt hV
  have hin :
    ContinuousWithinAt (fun p : ℝ × ℂ => ((V p.1, (S i).comp.ch J (V p.1) p.2) : ℂ × ℂ))
      (N ×ˢ ball 0 (1 / 50)) (d, x) :=
    hV.prodMk (hu.add (he.mul continuousWithinAt_snd))
  exact
    ContinuousAt.comp_continuousWithinAt (g := fun p : ℂ × ℂ => (S i).comp.A J p.1 p.2)
      (f := fun p : ℝ × ℂ => ((V p.1, (S i).comp.ch J (V p.1) p.2) : ℂ × ℂ)) hA hin

omit hRT hi hd hc in
/-- the field `AJ_lower` (Lemma 16.7(b)) -/
theorem f_AJ_lower :
    ∀ᶠ i in L,
      ∀ d ∈ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)),
        ∀ x ∈ ball (0 : ℂ) (1 / 50),
          π * JJ (S i).q * ‖x‖ ≤ ‖AJF (S i) RT (chart i) (c i) d x‖ :=
  by
  filter_upwards [near_est' H hL (RT := RT) (chart := chart) (c := c)] with i h d hdN x hx
  obtain ⟨-, E, hJv, hJ0⟩ := h d hdN
  have h1 := (E.Ax_lips hJ0 hJv hx (mem_ball_self (by norm_num))).1
  rw [Passage.Est.Ax_zero, sub_zero, sub_zero] at h1
  exact h1

omit hRT hd hc in
/-- the field `passage` (Proposition 16.9(a) with `j = l`, `β = 0`) -/
theorem f_passage :
    ∃ c₂ C : ℝ,
      0 < c₂ ∧
        0 < C ∧
          ∀ᶠ i in L,
            ∀ d : ℝ,
              ((S i).q : ℝ) - 4 ≤ d →
                d ≤ 2 * (S i).q →
                  ∀ τ,
                    At RT (S i).q (chart i) (c i) d τ →
                      ‖τ‖ ≤ c₂ * ll (S i).q →
                        ‖bF (S i) RT (chart i) (c i) d - τ‖ ≤ C / ll (S i).q :=
  by
  obtain ⟨c₂, C, hc2, hC, h⟩ := SibP.ray_passage H hL
  refine ⟨min c₂ 1, C, by positivity, hC, ?_⟩
  filter_upwards [h, hL.qr.eventually_ge_atTop 1] with i a1 a2 d _ _ τ hA hτ
  have hl : (ll (S i).q : ℝ) ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) :=
    (SibP.ll_le _).trans (Real.rpow_le_rpow_of_exponent_le a2 (by norm_num))
  have hl0 : (0 : ℝ) ≤ ll (S i).q := Nat.cast_nonneg _
  have hτ1 : ‖τ‖ ≤ ll (S i).q := hτ.trans (by have := min_le_right c₂ 1; nlinarith)
  have e := tauF_eq (hi i) hA (hτ1.trans hl)
  have hT := vF_Tq (RT := RT) (chart := chart i) (c := c i) (q := (S i).q) d
  rw [e] at hT
  have := a1 _ τ hT (hτ.trans (by gcongr; exact min_le_left _ _))
  rw [bF]; exact this

end fields

end MLC.Sib21

/-! ---- part 9 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec Fam Lg Tq pos)
open MLC.Passage (Comp Est C0 cw Nn)
open MLC.Chains (JJ ll At Near)
open MLC.Two (Loc Om cOm Root)

section fields
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι} (H : Fam S r) (hL : Lg S L)
  {RT : ℝ} {chart : ι → ℂ → ℂ} {c : ι → ℝ → ℂ} (hRT : 0 ≤ RT)
  (hi : ∀ i, InjOn (chart i) {T | RT < ‖T‖})
  (hd : ∀ i, DifferentiableOn ℂ (chart i) {T | RT < ‖T‖})
  (hc : ∀ i, ContinuousOn (c i) (Ici (((S i).q : ℝ) - 4)))
  (hchart : ∀ i T, chart i T = (S i).c (2 * π * I / T))
  (honray : ∀ i (d : ℝ) (v : ℂ), c i d = (S i).c v → (S i).OnRay v d)
include H hL hRT hi hd hc hchart honray

omit H hL hRT hi hd hc in
lemma onRay_vF {i : ι} {d : ℝ}
    (hdN : d ∈ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ))) :
    (S i).OnRay (vF RT (S i).q (chart i) (c i) d) d :=
  honray i d _ (by rw [(tauF_spec hdN).1.2, hchart]; rfl)

omit hRT hi hd hc hchart honray in
lemma AJF_posF' :
    ∀ᶠ i in L,
      ∀ d ∈ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)),
        ∀ j : ℕ,
          AJF (S i) RT (chart i) (c i) d (posF (S i) RT (chart i) (c i) j d) =
            (S i).comp.A (JJ (S i).q) (vF RT (S i).q (chart i) (c i) d)
              ((S i).z (vF RT (S i).q (chart i) (c i) d)
                ((S i).n * (j * (S i).q + JJ (S i).q))) :=
  by
  filter_upwards [near_est' H hL (RT := RT) (chart := chart) (c := c)] with i h d hdN j
  rw [AJF, posF, Comp.Ax, SibP.ch_pos (h d hdN).2.1.he]

omit H hRT hd hc in
/-- the field `lem205` (Lemma 20.5), from `Sib20.lemma_20_5_act` -/
theorem f_lem205 {η : ℝ} (hη1 : η ≤ 1)
    (h :
      ∀ κ > 0,
        ∀ᶠ i in L,
          ∀ ρ : ℝ,
            ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ →
              ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
                ∀ d : ℝ,
                  ((S i).q : ℝ) - 4 ≤ d →
                    d ≤ 2 * (S i).q - ρ →
                      ∀ v τ : ℂ,
                        (S i).OnRay v d →
                          Tq (S i).q v τ →
                            ‖τ‖ ≤ η * ρ →
                              ‖(S i).comp.b (ll (S i).q) v
                                    ((S i).z v ((S i).n * ((S i).q - ll (S i).q)))‖ ≤
                                κ * ll (S i).q)
    {η' : ℝ} (hη' : η' ≤ η) :
    ∀ κ > 0,
      ∀ᶠ i in L,
        ∀ ρ : ℝ,
          ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ →
            ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
              ∀ d : ℝ,
                ((S i).q : ℝ) - 4 ≤ d →
                  d ≤ 2 * (S i).q - ρ →
                    ∀ τ,
                      At RT (S i).q (chart i) (c i) d τ →
                        ‖τ‖ ≤ η' * ρ → ‖bF (S i) RT (chart i) (c i) d‖ ≤ κ * ll (S i).q :=
  by
  intro κ hκ
  filter_upwards [h κ hκ, hL.qr.eventually_ge_atTop 1] with i a1 a2 ρ hρ1 hρ2 d hd1 hd2 τ hA
    hτ
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ1
  have h3 : ((S i).q : ℝ) ^ (1 / 4 : ℝ) ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le a2 (by norm_num)
  have hτ3 : ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) := by nlinarith
  have hN : d ∈ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)) :=
    ⟨hd1, τ, hA, hτ3⟩
  have e := tauF_eq (hi i) hA hτ3
  have hT := vF_Tq (RT := RT) (chart := chart i) (c := c i) (q := (S i).q) d
  rw [e] at hT
  exact a1 ρ hρ1 hρ2 d hd1 hd2 _ τ (onRay_vF hchart honray hN) hT (hτ.trans (by nlinarith))

/-- the field `lem206` (Lemma 20.6), from `Sib20.lemma_20_6_act`, with `C₇ = 2` -/
theorem f_lem206 {η : ℝ} (hη1 : η ≤ 1)
    (h :
      ∀ᶠ i in L,
        ∀ (m : ℕ) (ρ' ρ s₁ : ℝ) (v τ : ℝ → ℂ),
          1 ≤ m →
            ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ' →
              ρ' ≤ ρ →
                ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
                  s₁ ≤ (S i).q - ρ →
                    ContinuousOn v (Icc (-ρ') s₁) →
                      (∀ t ∈ Icc (-ρ') s₁,
                          (S i).OnRay (v t) ((m + 1) * (S i).q + t) ∧
                            Tq (S i).q (v t) (τ t) ∧ ‖τ t‖ ≤ η * ρ) →
                        ∀ t ∈ Icc (-ρ') s₁,
                          ‖pos (S i).comp (JJ (S i).q) (v t)
                                  ((S i).z (v t) ((S i).n * (m * (S i).q + JJ (S i).q)))‖ <
                              1 / 50 ∧
                            ‖(S i).comp.A (JJ (S i).q) (v t)
                                      ((S i).z (v t)
                                        ((S i).n * (m * (S i).q + JJ (S i).q))) -
                                    τ t‖ ≤
                                2 * ρ' ∧
                              |((S i).comp.A (JJ (S i).q) (v t)
                                        ((S i).z (v t)
                                          ((S i).n * (m * (S i).q + JJ (S i).q))) -
                                      τ t).im| ≤
                                ll (S i).q)
    {η' : ℝ} (hη' : η' ≤ η) :
    ∀ᶠ i in L,
      ∀ m : ℕ,
        1 ≤ m →
          ∀ ρ' ρ,
            ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ' →
              ρ' ≤ ρ →
                ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
                  ∀ d₁,
                    (m + 1) * (S i).q - ρ' ≤ d₁ →
                      d₁ ≤ (m + 2) * (S i).q - ρ →
                        (∀ d ∈ Icc ((m + 1) * (S i).q - ρ') d₁,
                            ∃ τ, At RT (S i).q (chart i) (c i) d τ ∧ ‖τ‖ ≤ η' * ρ) →
                          ∀ d ∈ Icc ((m + 1) * (S i).q - ρ') d₁,
                            ∀ τ,
                              At RT (S i).q (chart i) (c i) d τ →
                                ‖posF (S i) RT (chart i) (c i) m d‖ < 1 / 50 ∧
                                  ‖AJF (S i) RT (chart i) (c i) d
                                            (posF (S i) RT (chart i) (c i) m d) -
                                          τ‖ ≤
                                      2 * ρ' ∧
                                    |(AJF (S i) RT (chart i) (c i) d
                                              (posF (S i) RT (chart i) (c i) m d) -
                                            τ).im| ≤
                                      ll (S i).q :=
  by
  filter_upwards [h, AJF_posF' H hL (RT := RT) (chart := chart) (c := c),
    hL.qr.eventually_ge_atTop 1] with i a1 a3 a2 m hm ρ' ρ hρ'1 hρ' hρ2 d₁ hd₁ hd₁' hall d
    hdI τ hA
  set q := (S i).q
  have hq1 : (1 : ℝ) ≤ q := a2
  have h3 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le a2 (by norm_num)
  have h4 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ q := by
    have := Real.rpow_le_rpow_of_exponent_le a2 (show (1 / 4 : ℝ) ≤ 1 by norm_num);
    rwa [Real.rpow_one] at this
  have hρ0 : 0 ≤ ρ := le_trans (le_trans (by positivity) hρ'1) hρ'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsmall : ∀ τ : ℂ, ‖τ‖ ≤ η' * ρ → ‖τ‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := fun τ hτ => by
    nlinarith
  have hIN :
    ∀ d ∈ Icc ((m + 1) * (q : ℝ) - ρ') d₁,
      d ∈ Near RT q (chart i) (c i) ((q : ℝ) ^ (1 / 3 : ℝ)) :=
    fun d hd => by
    obtain ⟨τ, h5, h6⟩ := hall d hd
    refine ⟨?_, τ, h5, hsmall τ h6⟩
    have : (2 : ℝ) * q ≤ (m + 1) * q := by nlinarith
    linarith [hd.1]
  set v : ℝ → ℂ := fun t => vF RT q (chart i) (c i) ((m + 1) * q + t) with hv
  set τt : ℝ → ℂ := fun t => tauF RT q (chart i) (c i) ((m + 1) * q + t) with hτt
  set s₁ := d₁ - (m + 1) * q
  have hmap : ∀ t ∈ Icc (-ρ') s₁, (m + 1) * (q : ℝ) + t ∈ Icc ((m + 1) * (q : ℝ) - ρ') d₁ :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvc : ContinuousOn v (Icc (-ρ') s₁) :=
    (vF_cont hRT (hi i) (hd i) (hc i)).comp (by fun_prop) fun t ht => hIN _ (hmap t ht)
  have key :=
    a1 m ρ' ρ s₁ v τt hm hρ'1 hρ' hρ2 (by simp only [s₁]; linarith) hvc
      (fun t ht => by
        have hN := hIN _ (hmap t ht)
        obtain ⟨τ', h5, h6⟩ := hall _ (hmap t ht)
        refine ⟨onRay_vF hchart honray hN, vF_Tq _, ?_⟩
        rw [hτt]; dsimp only; rw [tauF_eq (hi i) h5 (hsmall τ' h6)]
        exact h6.trans (by nlinarith))
      (d - (m + 1) * q) ⟨by linarith [hdI.1], by linarith [hdI.2]⟩
  have ed : (m + 1) * (q : ℝ) + (d - (m + 1) * q) = d := by ring
  simp only [hv, hτt, ed] at key
  have hN := hIN d hdI
  rw [(tauF_spec hN).1.uniq (hi i) hA] at key
  rw [a3 d hN m]
  exact ⟨key.1, key.2.1, key.2.2⟩

/-- **the field `lem202` (Lemma 20.2)**, with `C₁₂ = 1`, from `lem202_one` -/
theorem f_lem202 (Sl : Moving.Slodkowski) (hS : Near.Schottky)
    (hcd : ∀ i, DifferentiableOn ℂ (S i).c (ball 0 r))
    (hh : ∀ i, 0 < (S i).h ∧ (S i).h < (S i).n) {Rt : ι → Root} {cc : ι → Comp}
    (hloc : ∃ (C : ℝ) (j₀ k₀ : ℕ), ∀ i, k₀ ≤ (S i).k → Loc (Rt i) (cc i) C j₀)
    (hcF : ∀ i, (cc i).F 0 = (S i).comp.F 0) (hc0 : ∀ i, (cc i).z0 0 = (S i).comp.z0 0)
    (hch : ∀ i, (cc i).zh 0 = (S i).comp.zh 0) {F : ι → ℂ → ℂ} (hF : ∀ i, (Rt i).F = F i) :
    ∀ᶠ i in L,
      ∀ m : ℕ,
        1 ≤ m →
          ∀ s t,
            s ≤ t →
              Icc s t ⊆ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)) →
                (∀ d ∈ Icc s t,
                    ∀ j ≤ m,
                      ‖posF (S i) RT (chart i) (c i) j d‖ < 1 / 50 ∧
                        ‖AJF (S i) RT (chart i) (c i) d
                              (posF (S i) RT (chart i) (c i) j d)‖ ≤
                          ((S i).q : ℝ) ^ (1 / 3 : ℝ)) →
                  ∃ x : ℕ → ℝ → ℂ,
                    ∀ j,
                      1 ≤ j →
                        j ≤ m →
                          ContinuousOn (x j) (Icc s t) ∧
                            ∀ d ∈ Icc s t,
                              (F i)^[JJ (S i).q] ((cc i).psi (x j d)) ∈
                                  (fun (a : ℤ) (r : ℝ) => Om ((Rt i).D 0) (cc i) a.toNat r)
                                    (JJ (S i).q) (cOm * JJ (S i).q) ∧
                                ∀ τ,
                                  At RT (S i).q (chart i) (c i) d τ →
                                    ‖x j d - τ +
                                            AJF (S i) RT (chart i) (c i) d
                                              (posF (S i) RT (chart i) (c i) (j - 1) d)‖ ≤
                                        1 ∧
                                      ‖Chains.Phi (F i) (cc i).psi (cc i).phi (JJ (S i).q)
                                              (x j d) -
                                            AJF (S i) RT (chart i) (c i) d
                                              (posF (S i) RT (chart i) (c i) j d)‖ ≤
                                        1 :=
  by
  filter_upwards [lem202_one H hL Sl hS hcd hh hloc hcF hc0 hch,
    AJF_posF' H hL (RT := RT) (chart := chart) (c := c)] with i a1 a2 m hm s t hst hsub hβ
  set q := (S i).q
  have hv := (vF_cont hRT (hi i) (hd i) (hc i)).mono hsub
  have hvτ :
    ∀ d ∈ Icc s t,
      Tq q (vF RT q (chart i) (c i) d) (tauF RT q (chart i) (c i) d) ∧
        ‖tauF RT q (chart i) (c i) d‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) ∧
          0 < (S i).G (vF RT q (chart i) (c i) d) 0 :=
    fun d hd => by
    refine ⟨vF_Tq d, (tauF_spec (hsub hd)).2, ?_⟩
    rw [(onRay_vF hchart honray (hsub hd)).1]; positivity
  have ex :
    ∀ j : ℕ,
      ∃ x : ℝ → ℂ,
        1 ≤ j →
          j ≤ m →
            ContinuousOn x (Icc s t) ∧
              ∀ d ∈ Icc s t,
                (Rt i).F^[JJ q] ((cc i).psi (x d)) ∈
                    Om ((Rt i).D 0) (cc i) (JJ q) (cOm * JJ q) ∧
                  ‖x d - tauF RT q (chart i) (c i) d +
                          (S i).comp.A (JJ q) (vF RT q (chart i) (c i) d)
                            ((S i).z (vF RT q (chart i) (c i) d)
                              ((S i).n * ((j - 1 : ℕ) * q + JJ q)))‖ ≤
                      1 ∧
                    ‖(cc i).phi ((Rt i).F^[JJ q] ((cc i).psi (x d))) - JJ q -
                          (S i).comp.A (JJ q) (vF RT q (chart i) (c i) d)
                            ((S i).z (vF RT q (chart i) (c i) d)
                              ((S i).n * (((j - 1 : ℕ) + 1) * q + JJ q)))‖ ≤
                      1 :=
    fun j => by
    by_cases hj : 1 ≤ j ∧ j ≤ m
    · obtain ⟨x, hx1, hx2⟩ :=
        a1 s t hst _ _ hv hvτ (j - 1)
          (fun d hd b hb =>
            by
            have hbm : b ≤ m := by rcases hb with rfl | rfl <;> omega
            obtain ⟨b1, b2⟩ := hβ d hd b hbm
            rw [a2 d (hsub hd) b] at b2
            exact ⟨b1, b2⟩)
      exact ⟨x, fun _ _ => ⟨hx1, hx2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose x hx using ex
  refine ⟨x, fun j hj1 hj2 => ⟨(hx j hj1 hj2).1, fun d hd => ?_⟩⟩
  obtain ⟨b1, b2, b3⟩ := (hx j hj1 hj2).2 d hd
  have ej : (j - 1 : ℕ) + 1 = j := by omega
  rw [ej] at b3
  rw [hF] at b1 b3
  refine ⟨by simpa using b1, fun τ hA => ?_⟩
  have e : tauF RT q (chart i) (c i) d = τ := (tauF_spec (hsub hd)).1.uniq (hi i) hA
  rw [e] at b2
  rw [a2 d (hsub hd), a2 d (hsub hd)]
  exact ⟨b2, b3⟩

end fields

end MLC.Sib21

/-! ---- part 10 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec Fam Lg Tq pos)

lemma ev_comap_iff {ι : Type*} {g : ι → ℕ} {P : ι → Prop} :
    (∀ᶠ i in comap g atTop, P i) ↔ ∃ N : ℕ, ∀ i, N ≤ g i → P i :=
  by
  rw [eventually_comap, eventually_atTop]
  exact
    ⟨fun ⟨N, h⟩ => ⟨N, fun i hi => h _ hi i rfl⟩, fun ⟨N, h⟩ =>
      ⟨N, fun b hb i hi => h i (hi ▸ hb)⟩⟩

/--
**The function `ε` of `Chains.Consts`** from bounds `≤ κ` that hold for large `q`, for every `κ >
0` (a diagonal choice).
-/
lemma exists_eps {ι : Type*} {g : ι → ℕ} {P : ι → ℝ → Prop}
    (h : ∀ κ > 0, ∃ N : ℕ, ∀ i, N ≤ g i → P i κ) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ N : ℕ, ∀ i, N ≤ g i → P i (ε (g i)) := by
  classical
  choose N hN using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  set M : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup N with hM
  have hNM : ∀ k, N k ≤ M k := fun k => Finset.le_sup (Finset.self_mem_range_succ k)
  set K : ℝ → ℕ := fun x => Nat.findGreatest (fun k => (M k : ℝ) ≤ x) ⌊x⌋₊ with hK
  refine ⟨fun x => 1 / ((K x : ℝ) + 1), ?_, M 0, fun i hi => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    refine ⟨max (M k) k, fun x hx => ?_⟩
    have h1 : (M k : ℝ) ≤ x := le_trans (by exact_mod_cast le_max_left _ _) hx
    have h2 : k ≤ ⌊x⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast le_max_right _ _) hx)
    have h3 : k ≤ K x := Nat.le_findGreatest h2 h1
    have h4 : (k : ℝ) ≤ K x := by exact_mod_cast h3
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hk
    nlinarith
  · have hx : (M 0 : ℝ) ≤ (g i : ℝ) := by exact_mod_cast hi
    have hspec : (M (K (g i)) : ℝ) ≤ (g i : ℝ) :=
      Nat.findGreatest_spec (P := fun k => (M k : ℝ) ≤ (g i : ℝ)) (Nat.zero_le _) hx
    have : N (K (g i)) ≤ g i := by
      have := hNM (K (g i)); exact_mod_cast
        (show ((N (K (g i)) : ℕ) : ℝ) ≤ g i by
          exact le_trans (by exact_mod_cast this) hspec)
    exact hN _ i this

/-- `Lg` along `q → ∞`, for `q = ⌊p^{θ/2}⌋` -/
lemma lg_comap {ι : Type*} {S : ι → Rec} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hq : ∀ i, (S i).q = ⌊((S i).p : ℝ) ^ (θ / 2)⌋₊) :
    Lg S (comap (fun i => (S i).q) atTop) :=
  by
  refine Lg.of_theta hθ hq (tendsto_atTop_mono (fun i => ?_) tendsto_comap)
  rw [hq i]
  rcases Nat.eq_zero_or_pos (S i).p with h | h
  · rw [h]; simp [Real.zero_rpow (by positivity : θ / 2 ≠ 0)]
  · refine Nat.floor_le_of_le ?_
    have h1 : (1 : ℝ) ≤ (S i).p := by exact_mod_cast h
    calc
      ((S i).p : ℝ) ^ (θ / 2) ≤ ((S i).p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = (S i).p := Real.rpow_one _

end MLC.Sib21

/-! ---- part 11 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec Fam Lg Tq pos)
open MLC.Chains (JJ ll At Near UU Consts)
open MLC.Crossing (rayG rayPt coord ExtMap)
open MLC.ParamRays (Full)
open MLC.Near.Cyc (Disks InjDisks Entry)
open MLC.Sib19 (Sb)

/-- **A record together with its sibling**: the data of `Chains.Ray` for one component `H =
S.ψ(𝔻)`, its record `W` of Section 19 and the sibling
of `H` at the internal angle `1/q`. The fields after `e_G` are the parameter-side fields of
`Chains.Ray` (`MLC/SiblingRayA.lean` proves them for the
actual sibling), with the constants `RT`, `C₀`, `C₁₇`, `C₈`, `C₁'`, `C₂₄`, `B₀` fixed before the
record. -/
structure Item {Cδ Λ : ℝ} (𝓒 : Set (Near.Cyc.Sat Cδ Λ)) (D : ∀ X ∈ 𝓒, Disks X) (Cc θ : ℝ)
    (Φ : ℂ → ℂ) (Y : ℂ → ℂ → ℂ) (κ εF C₁ : ℝ)
    (RT C₀ C₁₇ C₈ C₁' C₂₄ B₀ : ℝ) where
  /-- The component with its near-root ray parametrizations. -/
  X : Full Cδ Λ
  hX : X.sat ∈ 𝓒
  /-- The sibling ray data for the selected component. -/
  W : Sb X (D _ hX) Cc
  /-- The satellite component with its normalized charts and portrait. -/
  S : SatAll.SatComp κ εF
  /-- The parameter chart of the sibling component. -/
  ψS : ℂ → ℂ
  e_ψ : X.Y.ψ = S.ψ
  e_n : X.n = S.k * S.nm
  e_k : X.k = S.k
  chain : ∃ p, Delay.Chain κ C₁ p S.ψ (S.k * S.nm)
  e_B : X.B = fun v ζ => Y (exp ζ) (S.ψ (exp v))
  e_G : X.G = fun v => FinOrb.Gr (S.ψ (exp v))
  q_def : W.q = ⌊(W.p : ℝ) ^ (θ / 2)⌋₊
  cen : ∃ v τ : ℂ, Tq W.toRec.q v τ ∧ ‖τ‖ ≤ B₀ ∧ W.toRec.comp.u W.toRec.q v = 0
  inj : InjOn (coord S.ψ) {T | RT < ‖T‖}
  diff : DifferentiableOn ℂ (coord S.ψ) {T | RT < ‖T‖}
  im_tau : ∀ d, (W.q : ℝ) - 4 ≤ d → ∀ τ, At RT W.q (coord S.ψ) (rayPt Φ X.n (Sib.gam X.n W.A W.B
      W.q W.q)) d τ → 0 ≤ τ.im ∧ τ.im ≤ C₀
  start : ∃ τ, At RT W.q (coord S.ψ) (rayPt Φ X.n (Sib.gam X.n W.A W.B W.q W.q)) ((W.q : ℝ) - 4)
      τ ∧ ‖τ‖ ≤ C₁₇ * UU W.p
  tail : ∀ d, C₈ * UU W.p * W.q ≤ d → ∃ w : ℂ, ‖w‖ ≤ (π + 1 / 4) / ⌊d / W.q / 2⌋₊ ∧
    rayPt Φ X.n (Sib.gam X.n W.A W.B W.q W.q) d = ψS (exp w)
  lem24 : ∀ ν : ℂ, ‖ν‖ < 1 + 1 / C₁' → ∃ T, RT < ‖T‖ ∧ ψS ν = coord S.ψ T ∧ ‖T - W.q‖ ≤ C₂₄

end MLC.Sib21

/-! ---- part 12 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec Fam Lg Tq pos)
open MLC.Chains (JJ ll At Near UU Consts)
open MLC.Crossing (rayG rayPt coord ExtMap)
open MLC.ParamRays (Full)
open MLC.Near.Cyc (Disks InjDisks Entry)
open MLC.Sib19 (Sb)
open MLC.RootActual (rt cm)

section
variable {Cδ Λ : ℝ} {𝓒 : Set (Near.Cyc.Sat Cδ Λ)} {D : ∀ X ∈ 𝓒, Disks X} {Cc θ : ℝ}
  {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {κ εF C₁ : ℝ} {RT C₀ C₁₇ C₈ C₁' C₂₄ B₀ : ℝ}

/-- the ray of the sibling, `c d` -/
noncomputable def Item.c (i : Item 𝓒 D Cc θ Φ Y κ εF C₁ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀) : ℝ → ℂ :=
  rayPt Φ i.X.n (Sib.gam i.X.n i.W.A i.W.B i.W.q i.W.q)

lemma Item.hchart (i : Item 𝓒 D Cc θ Φ Y κ εF C₁ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀) (T : ℂ) :
    coord i.S.ψ T = i.W.toRec.c (2 * π * I / T) := by
  change i.S.ψ _ = i.X.Y.ψ _; rw [i.e_ψ]

lemma Item.honray (hΦ : ExtMap Φ) (hYΦ : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z)
    (i : Item 𝓒 D Cc θ Φ Y κ εF C₁ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀) (d : ℝ) (v : ℂ)
    (h : i.c d = i.W.toRec.c v) : i.W.toRec.OnRay v d :=
  by
  refine onRay_of hΦ hYΦ (ψ := i.S.ψ) (fun v => ?_) (fun v ζ => ?_) (fun v z => ?_) ?_
  · change i.X.Y.ψ _ = _; rw [i.e_ψ]
  · change i.X.B v ζ = _; rw [i.e_B]
  · change i.X.G v z = _; rw [i.e_G]
  · have : i.W.toRec.c v = i.S.ψ (exp v) := by change i.X.Y.ψ _ = _; rw [i.e_ψ]
    rw [← this, ← h]; rfl

end

end MLC.Sib21

/-! ---- part 13 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.SibP (Rec Fam Lg Tq pos)
open MLC.Chains (JJ ll At Near UU Consts)
open MLC.Crossing (rayG rayPt coord ExtMap)
open MLC.ParamRays (Full)
open MLC.Near.Cyc (Disks InjDisks Entry)
open MLC.Sib19 (Sb)
open MLC.RootActual (rt cm)

variable {Cδ Λ : ℝ} {𝓒 : Set (Near.Cyc.Sat Cδ Λ)} {D : ∀ X ∈ 𝓒, Disks X} {Cc θ : ℝ}
  {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {κ εF C₁ : ℝ} {RT C₀ C₁₇ C₈ C₁' C₂₄ B₀ : ℝ}

/-- **The orbit-side fields of `Chains.Ray` for a class of records**, with all constants before
the record. -/
theorem ray_items (hC : 0 < Cδ) (hS : Near.Schottky) (hSl : Moving.Slodkowski) (hU :
    Cusp.Uniformization) (hCc : 1 ≤ Cc)
    (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) (hB : Vertex.BasinFact) (hP : AMap.ParabolicFact)
        (hF : RootMap.Flower)
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) (hRF : Centers.RootFacts κ C₁)
        (hY : Centers.Ext Y)
    (hΦ : ExtMap Φ) (hYΦ : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) (hθ : 0 < θ) (hθ1 : θ < 1)
        (hRT : 0 ≤ RT) (hC₀ : 0 ≤ C₀)
    (hC₁₇ : 0 ≤ C₁₇) (hC₈ : 1 ≤ C₈) (hC₁' : 0 < C₁') :
    ∃ K : Consts, K.θ = θ ∧ K.RT = RT ∧ K.C₀ = C₀ ∧ K.C₁₇ = C₁₇ ∧ K.C₈ = C₈ ∧ K.C₁ = C₁' ∧ K.C₂₄ =
        C₂₄ ∧
      ∃ N : ℕ, ∀ i : Item 𝓒 D Cc θ Φ Y κ εF C₁ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀, N ≤ i.W.q →
        Chains.Ray K i.W.p i.W.q (f (i.S.ψ 1)) (i.S.k * i.S.nm) (cm i.X.Y 0).psi (cm i.X.Y 0).phi
          (fun a r => Two.Om ((rt i.X.Y).D 0) (cm i.X.Y 0) a.toNat r) Two.cOm (coord i.S.ψ)
              i.ψS i.c (coord i.S.ψ i.W.q)
          (posF i.W.toRec RT (coord i.S.ψ) i.c) (AJF i.W.toRec RT (coord i.S.ψ) i.c)
              (bF i.W.toRec RT (coord i.S.ψ) i.c) := by
  set ι := Item 𝓒 D Cc θ Φ Y κ εF C₁ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀
  have hX : ∀ i : ι, i.X.sat ∈ 𝓒 := fun i => i.hX
  set W : ∀ i : ι, Sb i.X (D _ (hX i)) Cc := fun i => i.W
  set R : ι → Rec := fun i => (W i).toRec
  set L : Filter ι := comap (fun i => (R i).q) atTop
  have hL : Lg R L := lg_comap hθ hθ1 fun i => i.q_def
  have H : Fam R (Visits.rad Λ) := Sib19.fam hC hS hE hX W
  have hcen : ∃ B : ℝ, ∀ i, ∃ v τ : ℂ, Tq (W i).toRec.q v τ ∧ ‖τ‖ ≤ B ∧ (W i).toRec.comp.u (W
      i).toRec.q v = 0 := ⟨B₀, fun i => i.cen⟩
  obtain ⟨η₅, hη₅, -, hη₅1, h205⟩ := Sib20.lemma_20_5_act hX W hC hS hSl hU hCc hI hE hL hcen
  obtain ⟨η₆, hη₆, hη₆1, C₆, -, h206⟩ := Sib20.lemma_20_6_act hX W hC hS hSl hU hCc hI hE hL hcen
  set chart : ι → ℂ → ℂ := fun i => coord i.S.ψ
  set c : ι → ℝ → ℂ := fun i => i.c
  have hi : ∀ i, InjOn (chart i) {T | RT < ‖T‖} := fun i => i.inj
  have hd : ∀ i, DifferentiableOn ℂ (chart i) {T | RT < ‖T‖} := fun i => i.diff
  have hc : ∀ i, ContinuousOn (c i) (Ici (((R i).q : ℝ) - 4)) := fun i => (SibRay.c_cont hΦ _
      _).continuousOn
  have hchart : ∀ i T, chart i T = (R i).c (2 * π * I / T) := fun i T => i.hchart T
  have honray : ∀ i (d : ℝ) (v : ℂ), c i d = (R i).c v → (R i).OnRay v d := fun i => i.honray hΦ hYΦ
  have hη : min η₅ η₆ ≤ 1 := (min_le_left _ _).trans (hη₅1.trans (by norm_num))
  -- passage
  obtain ⟨c₂, C₁₆, hc₂, hC₁₆, hpass⟩ := f_passage H hL (RT := RT) (chart := chart) (c := c) hi
  -- Lemma 20.5 and the function `ε`
  have h205' := f_lem205 hL hi hchart honray (η := η₅) (hη₅1.trans (by norm_num)) h205 (η' :=
      min η₅ η₆) (min_le_left _ _)
  obtain ⟨ε, hε, N₅, hN₅⟩ := exists_eps (g := fun i => (R i).q) fun κ hκ => ev_comap_iff.1 (h205'
      κ hκ)
  -- Lemma 20.6
  have h206' := f_lem206 H hL hRT hi hd hc hchart honray (η := η₆) (hη₆1.trans (by norm_num)) (by
    filter_upwards [h206 1 one_pos] with i a m ρ' ρ s₁ v τ hm h1 h2 h3 h4 h5 h6 t ht
    obtain ⟨b1, -, -, b4, b5⟩ := a m ρ' ρ s₁ v τ hm h1 h2 h3 h4 h5 h6 t ht
    exact ⟨b1, b4, b5⟩) (η' := min η₅ η₆) (min_le_right _ _)
  -- Lemma 20.2
  have hloc := (RootActual.rootHyp hS hB hP hF hκ hεF hFκ hRF hY hC (fun i : ι => i.X.Y)
      (fun i => i.S)
    (fun i => ⟨i.e_ψ, i.e_n, i.e_k⟩) fun i => i.chain).loc
  have h202 := f_lem202 H hL hRT hi hd hc hchart honray hSl hS (fun i => Sib20.toRec_c_diff (W i))
      (fun i => Sib20.toRec_hh (W i))
    (Rt := fun i => rt i.X.Y) (cc := fun i => cm i.X.Y 0) hloc (fun i => rfl) (fun i => rfl)
        (fun i => rfl)
    (F := fun i => (f (i.S.ψ 1))^[i.S.k * i.S.nm]) (fun i => by
      change (f (i.X.Y.ψ 1))^[i.X.Y.n] = _; rw [i.e_ψ]; rw [show i.X.Y.n = i.X.n from rfl, i.e_n])
  have hpc := f_pos_cont H hL hRT hi hd hc
  have hAc := f_AJ_cont H hL hRT hi hd hc
  have hAl := f_AJ_lower H hL (RT := RT) (chart := chart) (c := c)
  obtain ⟨N, hN⟩ := ev_comap_iff.1 (hpass.and (h206'.and (h202.and (hpc.and (hAc.and hAl)))))
  let K : Consts := ⟨θ, min η₅ η₆, C₀, 2, 1, C₈, C₁', c₂, C₁₆, C₁₇, C₂₄, RT, ε, hθ, hθ1,
      lt_min hη₅ hη₆, hη, hC₀,
    by norm_num, le_rfl, hC₈, hC₁', hc₂, hC₁₆.le, hC₁₇, hε⟩
  refine ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, max N N₅, fun i hiq => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hN i (le_of_max_le_left hiq)
  have a7 := hN₅ i (le_of_max_le_right hiq)
  exact
  { q_def := i.q_def
    chart_inj := i.inj
    chart_diff := i.diff
    c_cont := hc i
    im_tau := i.im_tau
    start := i.start
    passage := a1
    lem205 := a7
    lem206 := a2
    lem202 := a3
    pos_cont := a4
    pos_zero := fun d => posF_zero _ d
    AJ_zero := fun d => AJF_zero _ d
    AJ_cont := a5
    AJ_lower := a6
    tail := i.tail
    lem24 := i.lem24
    land_eq := rfl }

end MLC.Sib21

/-! ---- part 14 ---- -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sib21
open MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.SatFam MLC.RecordWire MLC.ParamFacts
open MLC.Crossing (rayG rayPt coord ExtMap qp Up)
open MLC.Chains (UU At)
open MLC.Near.Cyc (Disks InjDisks Entry)

/-- a larger constant `CΩ` can be used in `Chains.Root` -/
lemma root_mono {g : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ}
    {cΩ aΩ CΩ CΩ' Y : ℝ} (h : CΩ ≤ CΩ') (R : Chains.Root g n Ψ φ D₀ Ω cΩ aΩ CΩ Y) :
    Chains.Root g n Ψ φ D₀ Ω cΩ aΩ CΩ' Y :=
  { R with
    pull := fun a m' L ha hm hm' p hp =>
      by
      obtain ⟨h1, h2⟩ := R.pull a m' L ha hm hm' p hp
      refine ⟨h1, fun z hz w hw => ?_⟩
      obtain ⟨k, L', h3, h4⟩ := h2 z hz w hw
      exact ⟨k, L', h3, h4.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩ }

variable {T : TuningData} {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ} {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ}

theorem prop215_actualW [T.Quarter] (F : ArmWire.CenterFacts) (B'' : RayTextbook Y Φ)
    (hΦ : ExtMap Φ) (hL : LeauFatou) (hDH : Quad.Charts) (hF : PortraitFacts)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hA : RootExt r₁) (hRM : Ident.RiemannMapping) (hDou :
        SibRay.DouadyFact) (N : Mil00b Φ R) (N' : Mil00bOrbit Φ R)
    (hR : Pseudo.Rays R) (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w
        c) θ t) (H : HybHol) (St : SatTuning T rot R)
    (Sz : SizeFacts T) (Lk : SatLink T rot) (hFl : RootMap.Flower) (hRM₂ : Two.RiemannMapping)
    (hRF : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ C₁ : ℝ, 1 ≤ C₁ → Centers.RootFacts κ C₁) (hYe :
        Centers.Ext Y)
    (h107 : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ C₁ : ℝ, 1 ≤ C₁ → ArmWire.Prop107 κ C₁)
    {a b : List T.P → ℕ} (Wd : Words T R a b) (P : Param T rot Φ a b) {θ : ℝ} (hθ : 0 < θ)
        (hθ1 : θ < 1) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) :
    Prop215W T rot θ Φ a b κ := by
  have hS := F.schottky
  obtain ⟨κ₀, hκ₀, εF, hεF, hFκ, HS⟩ := exists_satComps F.unif F.cusp F.gauss hS hL hDH hF hr₁ hA
  obtain ⟨ψw, hψ0, hW, hRX⟩ := HS Lk
  obtain ⟨Cch, hCch, hDs⟩ := exists_delaySat hS F.basin F.parabolic hκ₀ hεF hFκ
  obtain ⟨CA₀, hCA₀, hAt₀⟩ := exists_att hS F.basin F.parabolic hκ₀ hεF hFκ
  set CA := max CA₀ (1 / κ₀) with hCAdef
  have hCA : 2 ≤ CA := hCA₀.trans (le_max_left _ _)
  have hCA0 : 0 < CA := by linarith
  have hCAκ : 1 / CA ≤ κ₀ := by
    rw [div_le_iff₀ hCA0]
    have := le_max_right CA₀ (1 / κ₀)
    rw [div_le_iff₀ hκ₀.1] at this; linarith
  have hAt : ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ), SatCore κ₀ εF ψp ψ nm k ξ V → Comp
      κ₀ ψp nm → ∀ mm W, Wake ψp ψ mm W →
      ∃ Z, Chart.Attached κ₀ CA ψp ψ k ξ Z mm W := fun ψp ψ nm k ξ V D hc mm W hW' => by
    obtain ⟨Z, hZ⟩ := hAt₀ ψp ψ nm k ξ V D hc mm W hW'
    exact ⟨Z, att_mono (by linarith) (le_max_left _ _) hZ⟩
  obtain ⟨C₂, hC₂, h22, -⟩ := Chart.lemma_2_2 ParamFacts.koebe hκ₀
  obtain ⟨Ccl, Cc, p₁, hCcl, hCc, ε₁, hε₁, HC⟩ := exists_cl F B''.slodkowski hL hκ₀ hεF hFκ
      B''.boe (h107 κ₀ hκ₀) hCch
  set ε := min (min ε₁ (κ₀ / 2)) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₁ (by linarith [hκ₀.1])) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεκ2 : ε ≤ κ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεκ : ε ≤ κ₀ := hεκ2.trans (by linarith [hκ₀.1])
  obtain ⟨Cδ, a₀, k₁, hCδ, ha₀, hE, HX⟩ := HC ε hε ((min_le_left _ _).trans (min_le_left _ _))
  set 𝓒 := {X : Near.Cyc.Sat Cδ (Real.log ε) | ∃ D : Disks X, Cl Y κ₀ εF Cch Ccl Cc a₀ k₁ X D}
      with h𝓒
  set D : ∀ X ∈ 𝓒, Disks X := fun X hX => Classical.choose hX with hDdef
  have hDcl : ∀ X (hX : X ∈ 𝓒), Cl Y κ₀ εF Cch Ccl Cc a₀ k₁ X (D X hX) := fun X hX =>
      Classical.choose_spec hX
  have hI : InjDisks 𝓒 D := ⟨a₀, ha₀, k₁, fun X hX hk j => (hDcl X hX).2.1 hk j⟩
  obtain ⟨εA, CAA, hA6⟩ := lemma_A_6 F.cusp F.gauss
  obtain ⟨p₂, hp₂1, HW⟩ := SibRay.exists_sb_word F hRM hDou B''.boe hΦ B''.dh N N' hR hRY H St Sz
      Wd P hA6 hκ₀ hεF hFκ (h107 κ₀ hκ₀) hCch
  obtain ⟨Nmin, B₀, HB⟩ := SibRay.sib_chart hκ₀ hCA hCAκ
  obtain ⟨k₂, K₁₇, hK₁₇, Hst⟩ := SibRay.start_gam hCδ hS hE hC₂ (Chart.C₀_pos hCA0)
      (Chart.RT_pos (κ := κ₀) hCA0)
  obtain ⟨k₃, K₈, hK₈, Htl⟩ := SibRay.tail_gam hCδ hS hE
  have hRT0 := Chart.RT_pos (κ := κ₀) hCA0
  obtain ⟨K, eθ, eRT, eC₀, eC₁₇, eC₈, eC₁, eC₂₄, N₁, HR⟩ := ray_items (𝓒 := 𝓒) (D := D) (Cc := Cc)
      (θ := θ) (Φ := Φ) (Y := Y) (εF := εF)
    (C₁ := Cch) (RT := Chart.RT κ₀ CA) (C₀ := Chart.C₀ CA) (C₁₇ := K₁₇) (C₈ := K₈) (C₁' := CA)
        (C₂₄ := B₀) (B₀ := B₀)
    hCδ hS B''.slodkowski F.unif hCc hI hE F.basin F.parabolic hFl hκ₀ hεF hFκ (hRF κ₀ hκ₀ Cch
        hCch) hYe hΦ B''.dh hθ hθ1 hRT0.le
    (Chart.C₀_pos hCA0).le (by linarith) hK₈ hCA0
  obtain ⟨aΩ, CΩ, Y₀, k₄, Hroot⟩ := RootActual.root_actual hS F.basin F.parabolic hFl hRM₂ hκ₀ hεF
      hFκ (hRF κ₀ hκ₀ Cch hCch) hYe hCδ (Real.log ε)
  obtain ⟨p₃, Hp⟩ := Chains.Ray.prop_21_5 K Two.cOm aΩ (max CΩ 0) Y₀ Two.cOm_pos (Two.cOm_le.trans
      (by norm_num)) (le_max_right _ _)
  obtain ⟨q₀, Htr⟩ := SibRay.coord_transfer (T := T) hκ hκ₀
  obtain ⟨p₄, Hq⟩ := SibRay.qp_large hθ K₁₇ (max (max N₁ Nmin) (max q₀ (max (max k₂ k₃)
      (max k₄ 2))))
  have hR' : ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i → T.root (w ++ [i]) =
      ψw w (Chart.e (rot i)) := fun w i hw hi => (hRX w i hw hi).1
  have hXs : ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i → ∃ X : SatComp κ₀ εF,
      IsSatComp T rot ψw w i X := fun w i hw hi => (hRX w i hw hi).2
  have h22' : ∀ ψ : ℂ → ℂ, Chart.IsChart κ₀ ψ → 0 < ‖deriv ψ 0‖ ∧ ∀ μ : ℂ, ‖μ‖ < 1 + κ₀ / 2 →
      ‖deriv ψ 0‖ / C₂ ≤ ‖deriv ψ μ‖ ∧ ‖deriv ψ μ‖ ≤ C₂ * ‖deriv ψ 0‖ :=
    fun ψ h => ⟨(h22 ψ h).1, fun μ hμ => ⟨((h22 ψ h).2.1 μ hμ).1, ((h22 ψ h).2.1 μ hμ).2.1⟩⟩
  refine ⟨max (max p₁ p₂) (max p₃ p₄), fun l hl n hn hp hlt hpow ht0 ht ψ hψ d hd => ?_⟩
  simp only [max_le_iff] at hp
  obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hpow
  have hpre : ∀ m, T.pre l (m + 1) = T.pre l m ++ [l m] := fun m => by simp [TuningData.pre,
      List.range_succ]
  have hmem : ∀ m, ∀ j ∈ T.pre l m, ∃ k < m, l k = j := fun m j hj => by simpa [TuningData.pre]
      using hj
  have hsat : ∀ m, ∀ j ∈ T.pre l m, T.satellite j := fun m j hj => by
    obtain ⟨k, -, rfl⟩ := hmem m j hj; exact hl k
  set p := T.period (l (m + 1)) with hpdef
  set q := qp θ p with hqdef
  obtain ⟨hqN, hqU, hqk⟩ := Hq p hp4
  simp only [max_le_iff] at hqN
  obtain ⟨⟨hqN1, hqNm⟩, hq0, ⟨hk2, hk3⟩, hk4, hq2⟩ := hqN
  set w := T.pre l (m + 1) with hwdef
  have hw : ∀ j ∈ w, T.satellite j := hsat _
  have hw0 : w ≠ [] := by rw [hwdef, hpre]; simp
  have hwm : ∀ j ∈ T.pre l m ++ [l m], T.satellite j := by rw [← hpre]; exact hw
  -- the component `H`
  obtain ⟨S, hSc⟩ := hXs (T.pre l m) (l m) (hsat m) (hl m)
  have eψ : S.ψ = ψw w := by rw [hSc.ψ, hwdef, hpre]
  have hpk : S.k ≤ p := by rw [hSc.k]; exact (hlt m (by omega))
  have hper : S.k * S.nm = T.wordPeriod w := by rw [hSc.k, hSc.nm, hwdef, hpre m,
      Prim.wordPeriod_snoc, mul_comm]
  have hch : Delay.Chain κ₀ Cch p S.ψ (S.k * S.nm) := by
    rw [hper, eψ]
    refine chain_word hψ0 hXs hDs _ hw fun j hj => ?_
    obtain ⟨k, hk, rfl⟩ := hmem _ j hj
    exact (hlt k hk)
  obtain ⟨φH, hφH⟩ := B''.portrait S.core hκ₀
  obtain ⟨X, ⟨D', hD'⟩, x1, x2, x3, x4, x5, x6⟩ := HX p hp1 S φH hch hpk hφH
  have hX : X.sat ∈ 𝓒 := ⟨D', hD'⟩
  have hqk2 : q ^ 2 ≤ X.k := hqk X.k (by rw [x3, hSc.k]; exact_mod_cast hpow)
  have hqq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have hS1 : S.ψ 1 = T.root (T.pre l m ++ [l m]) := by rw [S.core.root, hSc.ψp, hSc.ξ,
      hR' _ _ (hsat m) (hl m)]
  have hSi : S.ψ '' ball 0 1 = T.main (T.pre l m ++ [l m]) := by rw [hSc.ψ]; exact (hW _ hwm).image
  obtain ⟨V, v1, v2, v3, v4⟩ := HW hε hε1 hεκ p hp2 X (D X.sat hX) (hDcl _ hX) S (T.pre l m) (l m)
      hwm hch hpk hSc.nm hSc.k hS1 hSi x1 x2 x3 x4 x5
    q hq2 hqk2
  -- the sibling `S'`, attached to `H` at the internal angle `1/q`
  obtain ⟨i', hi's, hi'e⟩ := P.all q hq2
  obtain ⟨S', hS'c⟩ := hXs w i' hw hi's
  have hS'k : S'.k = q := SibRay.sib_period hS'c (by omega) hi'e
  have hS'ξ : S'.ξ = exp (2 * π * I / q) := by rw [hS'c.ξ, hi'e, SibRay.e_div]
  have hS'p : S'.k ≤ p := by rw [hS'k]; exact hqq.trans (hqk2.trans (x3 ▸ hpk))
  have hw' : ∀ j ∈ w ++ [i'], T.satellite j := sat_snoc hw hi's
  have hper' : S'.k * S'.nm = T.wordPeriod (w ++ [i']) := by rw [hS'c.k, hS'c.nm,
      Prim.wordPeriod_snoc, mul_comm]
  have hch' : Delay.Chain κ₀ Cch p S'.ψ (S'.k * S'.nm) := by
    rw [hper', hS'c.ψ]
    refine chain_word hψ0 hXs hDs _ hw' fun j hj => ?_
    rcases List.mem_append.1 hj with h | h
    · obtain ⟨k, hk, rfl⟩ := hmem _ j h; exact (hlt k hk)
    · rw [List.mem_singleton.1 h, ← hS'c.k]; exact hS'p
  obtain ⟨φS, hφS⟩ := B''.portrait S'.core hκ₀
  obtain ⟨X', ⟨D'', hD''⟩, y1, y2, y3, y4, y5, y6⟩ := HX p hp1 S' φS hch' hS'p hφS
  have hX' : X'.sat ∈ 𝓒 := ⟨D'', hD''⟩
  -- the charts
  obtain ⟨ZH, mmH, AtH⟩ := SibRay.att_word P hκ₀ hW hAt (hsat m) (hl m) hSc
  rw [← hSc.ψ, ← hSc.ψp] at AtH
  obtain ⟨ZS, mmS, AtS⟩ := SibRay.att_word P hκ₀ hW hAt hw hi's hS'c
  have AtS' := AtS
  rw [hS'k, hS'ξ] at AtS'
  obtain ⟨h24, -, -, -⟩ := HB _ _ q ZS mmS _ hqNm AtS'
  rw [← hS'c.ψp, ← hS'c.ψ] at AtS
  have hpM : S.ψp '' ball 0 1 ⊆ M := by rw [hSc.ψp, (hW _ (hsat m)).image]; exact T.main_subset_M _
  have hM : S.ψ '' ball 0 1 ⊆ M := by rw [hSi]; exact T.main_subset_M _
  have hXn : X.n = T.wordPeriod w := x2.trans hper
  have hSw1 : S.ψ 1 = T.root w := by rw [hS1, hwdef, hpre]
  have hSwi : S.ψ '' ball 0 1 = T.main w := by rw [hSi, hwdef, hpre]
  have eA : V.A = a w := by rw [v3, hwdef, hpre]
  have eB : V.B = b w := by rw [v4, hwdef, hpre]
  -- `start`
  have hPar := par_of P hΦ B''.dh hε hεκ hw0 hw S.core.chart hSw1 X x1 hXn x5
  have hWk := wk_of P hκ₀.1 hw0 hw S.core.chart hSw1 hSwi X x1
  have hL2 := lem2_of hκ₀ hCA hε hεκ2 (h22' _ S.core.chart) AtH hpM X x1
  rw [tA, tA, ← hXn] at hPar hWk
  obtain ⟨τ₀, hτ₀, hτ₀'⟩ := Hst X hX (by rw [x3]; omega) Φ (a w) (b w) (T.center w)
      (P.lt w hw0 hw) (by rw [hXn]; exact P.lt_max w hw0 hw)
    hPar hWk _ hL2 q hq2 (by rw [x4]; exact hqU)
  -- `tail`
  have hS'1 : S'.ψ 1 = T.root (w ++ [i']) := by rw [S'.core.root, hS'c.ψp, hS'c.ξ, hR' _ _ hw hi's]
  have hS'i : S'.ψ '' ball 0 1 = T.main (w ++ [i']) := by rw [hS'c.ψ]; exact (hW _ hw').image
  have hX'n : X'.n = T.wordPeriod (w ++ [i']) := y2.trans hper'
  have hw0' : w ++ [i'] ≠ [] := by simp
  have hPar' := par_of P hΦ B''.dh hε hεκ hw0' hw' S'.core.chart hS'1 X' y1 hX'n y5
  have hWk' := wk_of P hκ₀.1 hw0' hw' S'.core.chart hS'1 hS'i X' y1
  have hγ := SibRay.gam_eq P hψ0 hR' hw0 hw (by have := T.one_le_wordPeriod w; omega) hi's hq2 hi'e
  have htail : ∀ d : ℝ, K₈ * UU V.p * V.q ≤ d → ∃ u : ℂ, ‖u‖ ≤ (π + 1 / 4) / ⌊d / V.q / 2⌋₊ ∧
      rayPt Φ X.n (Sib.gam X.n V.A V.B V.q V.q) d = S'.ψ (exp u) := fun d hd => by
    rw [v1, v2] at hd
    obtain ⟨u, hu1, hu2⟩ := Htl X' hX' (by rw [y3, hS'k]; omega) Φ _ _ _ _ hPar' hWk' hγ
        (T.wordPeriod w) q
      (by rw [y2, hS'k, hS'c.nm, mul_comm]) (by omega) d (by rw [y4]; exact hd)
    refine ⟨u, by rw [v2]; exact hu1, ?_⟩
    rw [hXn, eA, eB, v2, hu2, y1]
  -- the item
  let it : Item 𝓒 D Cc θ Φ Y κ₀ εF Cch (Chart.RT κ₀ CA) (Chart.C₀ CA) K₁₇ K₈ CA B₀ B₀ :=
    { X := X, hX := hX, W := V, S := S, ψS := S'.ψ, e_ψ := x1, e_n := x2, e_k := x3, chain := ⟨p,
        hch⟩, e_B := x5, e_G := x6
      q_def := by rw [v1, v2]; rfl
      cen := SibRay.hcen_word HB hS'k hS'ξ AtS hqNm V (by rw [x1, eψ, hS'c.ψp]) (by rw [hXn,
          hS'c.nm]) v2
      inj := SibRay.chart_inj hκ₀ hCA AtH
      diff := SibRay.chart_diff hκ₀ hCA AtH
      im_tau := fun d _ τ h => SibRay.im_tau hκ₀ hCA AtH hΦ hM hpM _ _ _ d τ h
      start := ⟨τ₀, by rw [v2, eA, eB, ← x1]; exact hτ₀, by rw [v1]; rw [x4] at hτ₀'; exact hτ₀'⟩
      tail := htail
      lem24 := fun ν hν => by
        obtain ⟨T', h1, h2, h3⟩ := h24 ν hν
        exact ⟨T', h1, by rw [hS'c.ψ, h2, eψ], by rw [v2]; exact h3⟩ }
  have hray := HR it (by change N₁ ≤ V.q; rw [v2]; exact hqN1)
  obtain ⟨hRo, hJu⟩ := Hroot X.Y S p x1 x2 x3 hch (by rw [← x3]; omega)
  obtain ⟨h1, -⟩ := Hp V.p (by rw [v1]; exact hp3) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (root_mono
      (le_max_left _ _) hRo) hJu hray
  obtain ⟨T', hT1, hT2, hT3⟩ := h1 d (by rw [v2]; exact hd)
  rw [v2] at hT3
  refine ⟨T', ?_, hT3⟩
  rw [Htr w hw ψ (ψw w) hψ (hW w hw) q hq0 T' hT3, ← eψ, ← hT2]
  change rayPt Φ X.n (Sib.gam X.n V.A V.B V.q V.q) d = _
  rw [hXn, eA, eB, v2, Prim.wordPeriod_pre']

lemma Prop215W.strict {T : TuningData} {rot : T.P → ℝ} {θ : ℝ} {Φ : ℂ → ℂ}
    {a b : List T.P → ℕ} {κ : ℝ} (h : Prop215W T rot θ Φ a b κ) : Prop215 T rot θ Φ a b κ :=
  h.imp fun _ h l hl n h1 h2 h3 => h l hl n h1 h2 fun k hk => (h3 k hk).le

/--
**[Jas26b, Proposition 21.5] in the form of the hypothesis `h215` of `mlc₁₅`**
(MLC/TopMotion.lean), from the objects in the scope of `mlc₁₅`.
-/
theorem h215_actual [T.Quarter] (B' : SatTextbook) (F : ArmWire.CenterFacts)
    (B'' : RayTextbook Y Φ) (hΦ : ExtMap Φ) (hF : PortraitFacts) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hA : RootExt r₁) (hYe : Centers.Ext Y) (hQ : Centers.QSmall) (hM : Centers.MotionExt)
    (hQD : Centers.QcDisk) (hH : _root_.MLC.Cusp.HempelBound) (hcc : Centers.HasCharts)
    (hco : Centers.CenterCoord) (hRL : Centers.RaysLand)
    (hRF : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ C₁ : ℝ, 1 ≤ C₁ → Centers.RootFacts κ C₁)
    (hRM : Ident.RiemannMapping) (hDou : SibRay.DouadyFact) (N : Mil00b Φ R)
    (N' : Mil00bOrbit Φ R) (hR : Pseudo.Rays R)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (H : HybHol) (St : SatTuning T rot R) (Dg : AngleTuning T rot Φ R) (Sz : SizeFacts T)
    (hFl : RootMap.Flower) (hRM₂ : Two.RiemannMapping) :
    ∀ a b,
      Words T R a b →
        ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), Prop215 T rot θ Φ a b κ :=
  fun _ _ Wd _ hθ hθ1 _ hκ =>
  Prop215W.strict
    (prop215_actualW F B'' hΦ B'.leauFatou B'.charts hF hr₁ hA hRM hDou N N' hR hRY H St Sz
      (satLink B' H hR St Sz) hFl hRM₂ hRF hYe
      (fun κ hκ =>
        ArmTen.prop_107' F hYe hQ hM hQD hH hcc hco hRL B'.leauFatou B'.charts hF hr₁ hA hκ
          (hRF κ hκ))
      Wd (param N hΦ H hR St Dg Sz Wd) hθ hθ1 hκ)

end MLC.Sib21
