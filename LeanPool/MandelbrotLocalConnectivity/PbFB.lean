/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbFA
public import LeanPool.MandelbrotLocalConnectivity.TnMD
public import LeanPool.MandelbrotLocalConnectivity.PbEF
public import LeanPool.MandelbrotLocalConnectivity.PbG

/-! # The pull-back argument: `Tun.PullBack` is proved

Proof: `notes-review/PullBack-proof.md`, 6.2 and 6.4. The lifts `G k` of `H₀` have one dilatation
bound. They are eventually constant at the points outside the filled Julia set and at the
preimages of the little sets, and these points are dense (`dense_co`). So a limit is a conjugacy.
* `pullBack`: **the theorem**. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)
open NoWanderingDomains

/--
**a homeomorphism that matches the rays is holomorphic outside the filled Julia set, and tangent
to the identity**
-/
lemma ext_props {c₁ c₂ : ℂ} (h₁ : c₁ ∈ M) (h₂ : c₂ ∈ M) {H : ℂ ≃ₜ ℂ}
    (h : ∀ θ u, 0 < u → H (Rb c₁ θ u) = Rb c₂ θ u) :
    DifferentiableOn ℂ H (fill c₁)ᶜ ∧ Tendsto (fun z => H z / z) (cocompact ℂ) (𝓝 1) :=
  by
  have B₁ := Btt.boett h₁; have B₂ := Btt.boett h₂
  have ho : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hX :
    ∀ {c : ℂ},
      c ∈ M →
        ∀ w : ℂ,
          1 < ‖w‖ →
            ∃ θ u,
              0 < u ∧ Rb c θ u = Yb w c ∧ u = Real.log ‖w‖ ∧ θ = (log w).im / (2 * π) :=
    fun {c} hc w hw => by
    have hu : 0 < Real.log ‖w‖ := Real.log_pos hw
    refine ⟨(log w).im / (2 * π), Real.log ‖w‖, hu, ?_, rfl, rfl⟩
    rw [rb_X hc _ hu, Str.X]
    congr 1
    have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
    conv_rhs => rw [← exp_log hw0]
    congr 1
    have e : 2 * π * I * ((log w).im / (2 * π) : ℝ) = (log w).im * I := by
      push_cast
      field_simp
    rw [e, ← log_re, re_add_im]
  have hH : ∀ w : ℂ, 1 < ‖w‖ → H (Yb w c₁) = Yb w c₂ := fun w hw =>
    by
    obtain ⟨θ, u, hu, e, e1, e2⟩ := hX h₁ w hw
    obtain ⟨θ', u', hu', e', e1', e2'⟩ := hX h₂ w hw
    rw [← e, h θ u hu, ← e', e1, e2, e1', e2']
  have hs : ∀ z, z ∉ fill c₁ → ∃ w : ℂ, 1 < ‖w‖ ∧ Yb w c₁ = z := fun z hz =>
    by
    obtain ⟨s, h3, h4⟩ := Str.X_surj h₁ (Gr_pos hz)
    refine ⟨exp s, by rw [norm_exp, Real.one_lt_exp_iff, h3]; exact Gr_pos hz, h4⟩
  obtain ⟨g1, g2⟩ := Two.inv_holo ho B₁.diff B₁.inj
  have him : (fill c₁)ᶜ ⊆ (fun w => Yb w c₁) '' {w : ℂ | 1 < ‖w‖} := fun z hz => by
    obtain ⟨w, hw, e⟩ := hs z hz; exact ⟨w, hw, e⟩
  constructor
  · refine ((B₂.diff.comp g2 fun z hz => (g1 z hz).1).mono him).congr fun z hz => ?_
    obtain ⟨g3, g4⟩ := g1 z (him hz)
    simp only [Function.comp] at g4 ⊢
    conv_lhs => rw [← g4]
    exact hH _ g3
  · -- infinity
    set σ := Function.invFunOn (fun w => Yb w c₁) {w : ℂ | 1 < ‖w‖} with hσ
    have hfar : ∀ᶠ z in cocompact ℂ, z ∉ fill c₁ := (MFacts.fill_cpt c₁).compl_mem_cocompact
    have h5 : Tendsto σ (cocompact ℂ) (Bornology.cobounded ℂ) :=
      by
      rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
      intro R
      have h6 := (McL.le_cpt c₁ (Real.log (max R 2))).compl_mem_cocompact
      filter_upwards [h6, hfar] with z h7 h8
      obtain ⟨g3, g4⟩ := g1 z (him h8)
      have h9 : Real.log (max R 2) < Gr c₁ z := not_le.1 h7
      have h10 : Gr c₁ z = Real.log ‖σ z‖ :=
        by
        conv_lhs => rw [← g4]
        exact Str.Yb_gr' h₁ g3
      rw [h10] at h9
      have h2 : (0 : ℝ) < max R 2 := by positivity
      exact (le_max_left _ _).trans ((Real.log_lt_log_iff h2 (one_pos.trans g3)).1 h9).le
    have h6 := (B₂.norm.comp h5).div (B₁.norm.comp h5) one_ne_zero
    rw [div_one] at h6
    refine h6.congr' ?_
    filter_upwards [hfar] with z h8
    obtain ⟨g3, g4⟩ := g1 z (him h8)
    have g4 : Yb (σ z) c₁ = z := g4
    have h0 : σ z ≠ 0 := norm_pos_iff.1 (one_pos.trans g3)
    simp only [Pi.div_apply, Function.comp]
    rw [← hH _ g3, g4, div_div_div_cancel_right₀ h0]

/--
a real linear map is complex linear if its composition with a complex linear isomorphism is
-/
lemma lin_of_comp {a : ℂ} (ha : a ≠ 0) {A L : ℂ →L[ℝ] ℂ} (hA : ∀ v, A v = a * v) {b : ℂ}
    (h : ∀ v, A (L v) = b * v) : L I = I * L 1 :=
  by
  have h1 := h I; have h2 := h 1
  rw [hA] at h1 h2
  exact mul_left_cancel₀ ha (by linear_combination h1 - I * h2)

lemma fd_apply {Q : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt Q d z) (v : ℂ) : fderiv ℝ Q z v = d * v := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; simp [mul_comm]

/-- **The pull-back argument.** Two parameters `c₁, c₂` of one copy, both with a quadratic-like
restriction of `f^n` of the class `y`: there is a quasiconformal conjugacy of `f_{c₁}` to
`f_{c₂}`, holomorphic outside the filled Julia set and complex differentiable almost everywhere on
the little set. -/
theorem pullBack : Tun.PullBack := by
  intro n t t' r P c₁ h₁ c₂ h₂ hr₁ hr₂ y hy₁ hy₂
  obtain ⟨y₁, y₁', K₁, Φ₁, b₁, ε₁, N₁, α₁, U₁', U₁, e₁, ψ₁, N₁₀, H₁, A₁⟩ := exists_act P h₁ hr₁ hy₁
  obtain ⟨y₂, y₂', K₂, Φ₂, b₂, ε₂, N₂, α₂, U₂', U₂, e₂, ψ₂, N₂₀, H₂, A₂⟩ := exists_act P h₂ hr₂ hy₂
  have X₁ := A₁.X; have X₂ := A₂.X
  have hn := X₁.A.C.hn
  obtain ⟨δ₀, hδ₀, Mm, ⟨κ₀, hM⟩, far, ray⟩ := exists_M P h₁ hr₁ h₂ hr₂
  have hTh : ∀ θ ∈ A4 n t t', ∀ i : ℕ, ∀ u, 0 < u → Mm (Rb c₁ (2 ^ i * θ) u) = Rb c₂ (2 ^ i * θ)
      u := fun θ hθ i u hu => ray _ ⟨i, by
    rcases hθ with rfl | rfl | rfl | rfl <;> simp⟩ u hu
  obtain ⟨H₀, ⟨κ, hκ⟩, a1, a2, ⟨δ, hδ, a3⟩, a4⟩ := exists_H0 A₁ A₂ y.property hM hδ₀ far hTh
  -- the orbit of the little set
  have horb : ∀ z ∈ K₁, ∀ j, (f c₁)^[j] z ∈ Zc c₁ n y₁ y₁' t t' := fun z hz j => by
    have h1 : ∀ q, ((f c₁)^[n])^[q] z ∈ K₁ := fun q => by
      induction q with
      | zero => exact hz
      | succ q ih => rw [Function.iterate_succ_apply']; exact (A₁.K_step (X₁.cl ih)).2 ih
    refine ⟨j % n, Nat.mod_lt _ hn, _, X₁.cl (h1 (j / n)), ?_⟩
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]
  obtain ⟨G, G0, hG⟩ := exists_seq X₁ X₂ (horb c₁ A₁.val)
    hκ (by rintro _ ⟨i, hi, z, hz, rfl⟩; exact a1 i hi z hz) a2 hδ a3
  -- the points where the sequence is eventually constant
  have hout : ∀ θ u, 0 < u → ∀ᶠ k in atTop, G k (Rb c₁ θ u) = Rb c₂ θ u := fun θ u hu => by
    have h1 : Tendsto (fun k : ℕ => δ / 2 ^ k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ)
          ≤ 2⁻¹) (by norm_num)).const_mul δ
    filter_upwards [h1.eventually_lt_const hu] with k hk using (hG k).2.2.1 θ u hk
  have hcst : ∀ {m : ℕ} {x : ℂ}, (∀ k, m ≤ k → (f c₁)^[k] x ∈ Zc c₁ n y₁ y₁' t t') → ∀ k,
      m ≤ k → G k x = G m x := fun {m x} h k hk => by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [(hG k).2.2.2.2 x (h k hk), ih]
  have hKn : ∀ w ∈ Tun.Kn c₁ n, ∀ k, (f c₁)^[k] w ∈ Zc c₁ n y₁ y₁' t t' := fun w hw k => by
    rw [A₁.kn] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [← Function.iterate_add_apply]; exact horb z hz _
  set S : Set ℂ := {x | ∃ a, ∀ᶠ k in atTop, G k x = a} with hS
  have hSo : ∀ x, x ∉ fill c₁ → x ∈ S := fun x hx => by
    obtain ⟨θ, u, hu, rfl⟩ := X₁.A.sur x hx
    exact ⟨_, hout θ u hu⟩
  have hSf : ∀ x ∈ S, f c₁ x ∈ S := fun x ⟨a, ha⟩ => ⟨f c₂ a, by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually ha] with k hk
    rw [(hG k).2.2.2.1, hk]⟩
  have hSd : Dense S := by
    rw [dense_iff_inter_open]
    intro O hO hOn
    by_cases hOf : O ⊆ fill c₁
    · obtain ⟨w, hw, m, i, hi, v, hv, e⟩ := dense_co P h₁ hr₁ hO hOn hOf
      refine ⟨w, hw, G m w, eventually_atTop.2 ⟨m, fun k hk => hcst (fun k hk => ?_) k hk⟩⟩
      have h2 : (f c₁)^[k] w = (f c₁)^[k - m + i] v := by
        rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel hk]
      rw [h2]; exact hKn v hv _
    · obtain ⟨x, hx, hx'⟩ := not_subset.1 hOf
      exact ⟨x, hx, hSo x hx'⟩
  -- a limit
  have hinj2 : ∀ {c : ℂ} {n : ℕ} {t t' : ℝ} {y y' : ℂ}, SD c n y t t' y' → Rb c 0 (δ + 1)
      ≠ Rb c 0 (δ + 2) := fun A h => by
    have := ((A.X.inj _ _ _ _ (by linarith) (by linarith)).1 h).1; linarith
  have hle : ∀ k : ℕ, δ / 2 ^ k ≤ δ := fun k => div_le_self hδ.le (one_le_pow₀ one_le_two)
  obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric (fₙ :=
      fun k => (G k : ℂ → ℂ)) (fun k => (hG k).1) (hinj2 X₁.A) (hinj2 X₂.A)
    (fun k => (hG k).2.2.1 0 (δ + 1) (by linarith [hle k])) (fun k => (hG k).2.2.1 0 (δ + 2)
        (by linarith [hle k]))
  have hpt : ∀ x, Tendsto (fun k => G (φ k) x) atTop (𝓝 (g x)) := fun x => ((TnE.loc_iff
      hg.2.1.isHomeomorph.continuous).1 hlim x).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hgS : ∀ {x a}, (∀ᶠ k in atTop, G k x = a) → g x = a := fun {x a}
      h => tendsto_nhds_unique (hpt x) (tendsto_const_nhds.congr' (by
      filter_upwards [hφ.tendsto_atTop.eventually h] with k hk using hk.symm))
  let H : ℂ ≃ₜ ℂ := hg.2.1.isHomeomorph.homeomorph g
  have hHg : ∀ z, H z = g z := fun _ => rfl
  have hfc : ∀ c, Continuous (f c) := fun c => by unfold f; fun_prop
  have hconj : ∀ z, H (f c₁ z) = f c₂ (H z) := by
    have h1 : IsClosed {z | H (f c₁ z) = f c₂ (H z)} := isClosed_eq (H.continuous.comp (hfc c₁))
        ((hfc c₂).comp H.continuous)
    have h2 : S ⊆ {z | H (f c₁ z) = f c₂ (H z)} := fun x ⟨a, ha⟩ => by
      change g (f c₁ x) = f c₂ (g x)
      rw [hgS ha]
      refine hgS ?_
      filter_upwards [(tendsto_add_atTop_nat 1).eventually ha] with k hk
      rw [(hG k).2.2.2.1, hk]
    exact fun z => closure_minimal h2 h1 (hSd z)
  have hrays : ∀ θ u, 0 < u → H (Rb c₁ θ u) = Rb c₂ θ u := fun θ u hu => hgS (hout θ u hu)
  obtain ⟨p1, p2⟩ := ext_props X₁.hc X₂.hc hrays
  have hHq : IsQCGeometric H κ := hg
  refine ⟨H, ⟨κ, hHq⟩, hconj, p1, p2, ?_⟩
  -- the little set
  have hH0 : ∀ w ∈ Tun.Kn c₁ n, H w = H₀ w := fun w hw => hgS (eventually_atTop.2 ⟨0,
      fun k _ => by rw [hcst (m := 0) (fun k _ => hKn w hw k) k (Nat.zero_le k), G0]⟩)
  have hKc : ∀ {c y₀ y y' : ℂ} {K : Set ℂ} {Φ b : ℂ → ℂ} {ε : ℝ} {N : Set ℂ} {α : ℂ}
      {U' U : Set ℂ} {e : ℂ} {ψ₀ : ℂ → ℂ} {N₀ : Set ℂ} {H : ℝ}, Act n t t' c y₀ y y' K Φ b ε N α
      U' U e ψ₀ N₀ H → MeasurableSet (Tun.Kn c n) := fun A => by
    rw [A.kn]; exact (A.cpt.image (f_cont _ _)).isClosed.measurableSet
  have m₁ := hKc A₁; have m₂ := hKc A₂
  obtain ⟨bH, -, hbH⟩ := isQCAnalytic_of_isQCGeometric hHq.1 hHq
  obtain ⟨L, hL⟩ := Str.mqc_global hbH
  have hdet := TnE.ae_det hHq
  -- properties of `ψ₂` at the image points
  have q2 : ∀ᵐ w, w ∈ Tun.Kn c₂ n → DifferentiableAt ℂ ψ₂ w ∧ 0 < (fderiv ℝ ψ₂ w).det := by
    filter_upwards [(ae_restrict_iff' m₂).1 A₂.hol, (ae_restrict_iff'
        A₂.qc.isOpen.measurableSet).1 A₂.det] with w b1 b2 hw using ⟨b1 hw, b2 (A₂.sub₀ hw)⟩
  have q2' : ∀ᵐ z, z ∈ (univ : Set ℂ) → (H z ∈ Tun.Kn c₂ n → DifferentiableAt ℂ ψ₂ (H z)
      ∧ 0 < (fderiv ℝ ψ₂ (H z)).det) := Tn.pre_null hL (hdet.mono fun z h _ => h.2) q2
  have q1 : ∀ᵐ w, w ∈ Tun.Kn c₁ n → DifferentiableAt ℂ ψ₁ w := (ae_restrict_iff' m₁).1 A₁.hol
  have q3 : ∀ᵐ w, w ∈ Tun.Kn c₁ n → DifferentiableAt ℝ (fun w => ψ₂ (H w)) w := by
    filter_upwards [q2', hdet] with w b1 b2 hw
    have h1 := (b1 (mem_univ _) (by rw [hH0 w hw]; exact (a4 w hw).1)).1.restrictScalars ℝ
    exact h1.comp w b2.1
  have q4 := Str.ae_fderiv_eq m₁ q3 (q1.mono fun w h hw => (h hw).restrictScalars ℝ)
      fun w hw => by show ψ₂ (H w) = ψ₁ w; rw [hH0 w hw]; exact (a4 w hw).2
  rw [ae_restrict_iff' m₁]
  filter_upwards [q1, q2', hdet, q4] with w b1 b2 b3 b4 hw
  obtain ⟨b5, b6⟩ := b2 (mem_univ _) (by rw [hH0 w hw]; exact (a4 w hw).1)
  have e1 := b4 hw
  obtain ⟨f1, -, f3⟩ := RingD.fderiv_hol b5.hasDerivAt
  have hd0 : deriv ψ₂ (H w) ≠ 0 := fun h => by rw [f3, h] at b6; simp at b6
  have e2 : fderiv ℝ (fun w => ψ₂ (H w)) w = (fderiv ℝ ψ₂ (H w)).comp (fderiv ℝ H w) :=
      (HasFDerivAt.comp (g := ψ₂) (f := H) w f1.hasFDerivAt b3.1.hasFDerivAt).fderiv
  rw [e2] at e1
  have e3 : fderiv ℝ H w I = I * fderiv ℝ H w 1 := lin_of_comp hd0 (A := fderiv ℝ ψ₂ (H w)) (L :=
      fderiv ℝ H w) (b := deriv ψ₁ w) (fd_apply b5.hasDerivAt) fun v => by
    rw [← fd_apply (b1 hw).hasDerivAt v, ← e1]; rfl
  exact Str.hol_of_dz b3.1 (by rw [dzbar, e3]; ring_nf; simp)

end MLC.Pb
