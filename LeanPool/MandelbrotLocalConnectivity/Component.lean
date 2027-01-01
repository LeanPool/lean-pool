/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RootCont
public import LeanPool.MandelbrotLocalConnectivity.Section15
public import LeanPool.MandelbrotLocalConnectivity.CenterData

/-! # `Near.Component` for a satellite component

[Jas26b, Sections 4, 15.1 to 15.3]. The structure `Component` of `MLC/Section15.lean` is
constructed from the chart `ψ` of a satellite component
(Theorem 2.1), the chart `Ψ` of its parent near the root, and the configuration at the center
(`Config`, Sections 5 and 6). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Near

/-- another starting point for the labels of `W` -/
def RootData.shiftW {Λ : ℝ} (D : RootData Λ) (m : ℤ) : RootData Λ :=
  { D with
    w := fun i => D.w (i + m)
    w_per := fun i => by
      rw [show i + (D.k * D.nm : ℕ) + m = i + m + (D.k * D.nm : ℕ) by ring]; exact D.w_per _
    w_diff := fun i => D.w_diff _
    dyn := fun i s hs => by rw [show i + 1 + m = i + m + 1 by ring]; exact D.dyn _ s hs
    mult := fun i => D.mult _
    ne := fun i j s hs hij => D.ne _ _ s hs (by rwa [add_sub_add_right_eq_sub])
    set := fun i s hs => by
      obtain ⟨j, hj⟩ := D.set (i + m) s hs
      exact ⟨j - m, by rw [sub_add_cancel]; exact hj⟩ }

end MLC.Near

namespace MLC.RootCont
open MLC.FinOrb MLC.SatRoot MLC.Near
variable {κ : ℝ} {ψ : ℂ → ℂ} {n : ℕ}

/-- the points of `W` over the disk -/
lemma sheets_disk (h : Comp κ ψ n) (hκ : 0 < κ) :
    ∀ x ∈ ball (0 : ℂ) 1,
      ∃ (U : Set ℂ) (u : Fin n → ℂ → ℂ),
        IsOpen U ∧
          x ∈ U ∧
            U ⊆ ball 0 1 ∧
              (∀ i, ∀ s ∈ U, AnalyticAt ℂ (u i) s) ∧
                (∀ s ∈ U, W ψ n s = range fun i => u i s) ∧
                  ∀ s ∈ U, ∀ i j, u i s = u j s → i = j :=
  fun x hx => by
  have hx1 := mem_ball_zero_iff.1 hx
  have hne : x ≠ 1 := by rintro rfl; simp at hx1
  obtain ⟨v, hv, hvc⟩ := (lemma_4_1_c h hκ).1 x (by linarith) hne
  obtain ⟨U, hU, hUo, hxU⟩ :=
    _root_.mem_nhds_iff.1 ((hvc.and hv.eventually_analyticAt).and (isOpen_ball.mem_nhds hx))
  refine
    ⟨U, fun i s => (f (ψ s))^[i] (v s), hUo, hxU, fun s hs => (hU hs).2, fun i s hs => ?_,
      fun s hs => ?_, fun s hs i j hij => ?_⟩
  · obtain ⟨⟨-, a2⟩, a3⟩ := hU hs
    exact an_iter (h.analytic (by have : ‖s‖ < 1 := mem_ball_zero_iff.1 a3; linarith)) a2 i
  · obtain ⟨⟨a1, -⟩, -⟩ := hU hs
    rw [a1.2]; ext z;
    simp only [cyc, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio, mem_range]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩, fun ⟨i, he⟩ => ⟨i, i.isLt, he⟩⟩
  · obtain ⟨⟨a1, -⟩, -⟩ := hU hs
    have := iter_inj a1.1 hij
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at this
    exact Fin.ext this

/-- the cycle of multiplier `μ` over the disk, labelled, through a given point -/
theorem disk_labels (h : Comp κ ψ n) (hκ : 0 < κ) {μ₀ z₀ : ℂ} (hμ₀ : ‖μ₀‖ < 1)
    (hz₀ : z₀ ∈ W ψ n μ₀) :
    ∃ ω₀ : ℂ → ℂ,
      ω₀ μ₀ = z₀ ∧
        (∀ μ : ℂ, ‖μ‖ < 1 → IsCycle (ψ μ) n (ω₀ μ) μ) ∧
          ∀ i : ℤ, DifferentiableOn ℂ (fun μ => lab (ψ μ) n (ω₀ μ) i) (ball 0 1) :=
  by
  have hSh : Sheets (ball 0 1) n (W ψ n) := fun x hx =>
    by
    obtain ⟨U, u, h1, h2, h3, h4, h5, h6⟩ := sheets_disk h hκ x hx
    exact
      ⟨U, u, h1, h2, h3, fun i s hs => (h4 i s hs).continuousAt.continuousWithinAt, h5, h6⟩
  obtain ⟨ω₀, h1, h2, h3⟩ :=
    exists_section isOpen_ball (convex_ball _ _) hSh (mem_ball_zero_iff.2 hμ₀) hz₀
  have hcy : ∀ μ : ℂ, ‖μ‖ < 1 → IsCycle (ψ μ) n (ω₀ μ) μ := fun μ hμ =>
    by
    have hne : μ ≠ 1 := by rintro rfl; simp at hμ
    obtain ⟨v, -, hvc⟩ := (lemma_4_1_c h hκ).1 μ (by linarith) hne
    obtain ⟨a1, a2⟩ := hvc.self_of_nhds
    have hz := h3 μ (mem_ball_zero_iff.2 hμ)
    rw [a2] at hz
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (show ω₀ μ ∈ cyc (ψ μ) n (v μ) from hz)
    rw [← hi]; exact isCycle_shift a1 i
  refine ⟨ω₀, h2, hcy, fun i μ hμ => ?_⟩
  obtain ⟨U, u, a1, a2, a3, a4, a5, a6⟩ := sheets_disk h hκ μ hμ
  have a7 := h3 μ hμ
  rw [a5 μ a2] at a7
  obtain ⟨j, hj⟩ := a7
  have a8 : AnalyticAt ℂ ω₀ μ := by
    refine (a4 j μ a2).congr ?_
    filter_upwards [sheet_near a1
        (fun i s hs => (a4 i s hs).continuousAt.continuousWithinAt) a5 a6 a2
        (h1.continuousAt (isOpen_ball.mem_nhds hμ))
        (by filter_upwards [isOpen_ball.mem_nhds hμ] with s hs using h3 s hs) hj.symm] with
      s hs using hs.symm
  exact
    (an_iter (h.analytic (by have := mem_ball_zero_iff.1 hμ; linarith)) a8
        _).differentiableAt.differentiableWithinAt

/-- a labelled cycle is `lab` of its point with label `0` -/
lemma eq_lab {c : ℂ} {w : ℤ → ℂ} (hn : 0 < n) (hper : ∀ i, w (i + n) = w i)
    (hstep : ∀ i, f c (w i) = w (i + 1)) (i : ℤ) : w i = lab c n (w 0) i :=
  by
  have hiter : ∀ m : ℕ, (f c)^[m] (w 0) = w m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, hstep]; push_cast; rfl
  have hz : (0 : ℤ) < n := by exact_mod_cast hn
  rw [lab, hiter, Int.toNat_of_nonneg (Int.emod_nonneg i hz.ne')]
  have h1 :=
    per_mul (F := fun i _ => w i) (n := n) (fun i => funext fun _ => hper i) (i % n) (i / n)
  rw [show i % (n : ℤ) + i / (n : ℤ) * (n : ℤ) =
    i by rw [mul_comm (i / _)]; exact Int.emod_add_mul_ediv _ _] at h1
  exact congrFun h1 0

/-- **`Component` exists** for a satellite component with a chart as in Theorem 2.1 and a
configuration at its center. The constant depends on `C` only. -/
theorem exists_component (hP : LeauFatou) (hU : FinOrb.CuspUniformization) (hU' :
    _root_.MLC.Cusp.Uniformization) (hGB : GaussBonnet) {C : ℝ} (hC : 1 ≤ C) :
    ∃ C' : ℝ, C ≤ C' ∧ ∀ {κ ε : ℝ} {Ψ ψ : ℂ → ℂ} {p q ν' : ℕ} {ξ : ℂ} [NeZero (p * q)],
        2 ≤ q → IsPrimitiveRoot ξ q → AnalyticAt ℂ Ψ ξ → deriv Ψ ξ ≠ 0 →
      Good Ψ p ξ → Comp κ ψ (p * q) → 0 < κ → κ < 1 → InjOn ψ (ball 0 1) → ψ 1 = Ψ ξ → ξ ^ ν' =
          exp (2 * π * I / q) → 0 < ε → 2 * ε ≤ κ →
      ∀ K : Config C, K.c = ψ 0 → K.k = q → K.nm = p → K.ν' = ν' →
      ∃ X : Component κ C' ε, X.D.k = q ∧ X.D.nm = p ∧ X.D.c = ψ ∧ X.D.ν' = ν' ∧ X.D.ξ = ξ ∧ (∀ i,
          X.ω i 0 = K.w i) ∧
        ∃ (ω₀ : ℂ → ℂ) (m : ℕ), (∀ μ : ℂ, ‖μ‖ < 1 → IsCycle (ψ μ) (p * q) (ω₀ μ) μ) ∧ ∀ i μ,
            X.ω i μ = lab (ψ μ) (p * q) (ω₀ μ) (i + m) := by
  obtain ⟨C', hC', hd⟩ := Config.exists_data hU hU' hGB hC
  refine ⟨C', hC', fun {κ ε Ψ ψ p q ν' ξ} _ hq hξ hΨ hdΨ hG h hκ hκ1 hi h1 hν hε hεκ K hKc hKk
      hKnm hKν => ?_⟩
  have hn := h.n_pos
  obtain ⟨E, P, e1, e2, -, e4, -, e6, -⟩ := hd K
  obtain ⟨α₀, Λ, w, L, -⟩ := lemma_4_1_c_labelled hP hq hξ hΨ hdΨ hG h hκ hi h1
  obtain ⟨w', L', -⟩ := labelled_extend L h hκ hκ1
  obtain ⟨D, d1, d2, d3, d4, d5, d6⟩ := rootData_of hP hq hξ hΨ hdΨ hG (attached_of_comp h hκ hi
      h1) (h.analytic (by simp; linarith))
    (Eventually.of_forall fun _ => rfl) L' hν
  have hΛ : Real.log (2 * ε) ≤ Real.log κ := Real.log_le_log (by linarith) hεκ
  set s₁ : ℂ := Real.log ε + π * I with hs₁
  have hs₁' : s₁.re < Real.log κ := by
    have : s₁.re = Real.log ε := by simp [s₁]
    rw [this]; exact Real.log_lt_log hε (by linarith)
  have he₁ : 1 + exp s₁ = 1 - ε := by rw [hs₁, exp_add, exp_pi_mul_I,
      ← ofReal_exp, Real.exp_log hε]; ring
  have hμ₁ : ‖(1 - ε : ℂ)‖ < 1 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  -- the labels on the disk
  obtain ⟨ω₀, o1, o2, o3⟩ := disk_labels h hκ hμ₁ (z₀ := w' 0 s₁) (by
    rw [← he₁, labelled_eq_W L' h hκ hs₁' (norm_lt hκ hs₁').1]; exact ⟨0, rfl⟩)
  have hglue : ∀ i, w' i s₁ = lab (ψ (1 - ε)) (p * q) (ω₀ (1 - ε)) i := fun i => by
    rw [o1, ← he₁]
    exact eq_lab (w := fun i => w' i s₁) hn (fun i => L'.per i s₁) (fun i => L'.dyn i s₁ hs₁') i
  -- the label of the critical point at the center
  have hc0 := o2 0 (by simp)
  obtain ⟨m, hm⟩ := IsCycle.exists_of_mem ((hc0.mult_eq_zero).1 rfl)
  have hw : ∀ i, K.w i = lab (ψ 0) (p * q) (ω₀ 0) (i + m) := fun i => by
    have a1 := eq_lab (c := ψ 0) (w := K.w) hn (fun i => by have := K.w_per i; rwa [hKk, hKnm,
        mul_comm q p] at this)
      (fun i => by rw [← hKc]; exact K.w_step i) i
    have a2 := lab_shift hn hc0.fix i m
    rw [hm] at a2
    rw [a1, K.w_zero, a2]
  have hDn : D.k * D.nm = p * q := by rw [d1, d2, mul_comm]
  refine ⟨{
    D := (D.adapt hΛ 0).shiftW m
    comp := by change Comp κ D.c (D.k * D.nm); rw [d3, hDn]; exact h
    ω := fun i μ => lab (ψ μ) (p * q) (ω₀ μ) (i + m)
    ω_diff := fun i => o3 _
    ω_ne := fun i j μ hμ hij he => hij ?_
    glue := fun i => ?_
    E := E
    P := P
    hk := by change E.k = D.k; rw [e1, d1, hKk]
    hnm := by change E.nm = D.nm; rw [e2, d2, hKnm]
    hν' := by change E.ν' = D.ν'; rw [e4, d6, hKν]
    center := fun i => by rw [e6]; exact hw i }, d1, d2, d3, d6, d4, fun i => (hw i).symm, ω₀, m,
        o2, fun _ _ => rfl⟩
  · change ((D.k * D.nm : ℕ) : ℤ) ∣ j - i
    rw [hDn]
    have := lab_inj (o2 μ (mem_ball_zero_iff.1 hμ)) he
    rwa [add_sub_add_right_eq_sub] at this
  · change D.w (i + m) s₁ = _
    rw [d5]; exact hglue _

end MLC.RootCont
