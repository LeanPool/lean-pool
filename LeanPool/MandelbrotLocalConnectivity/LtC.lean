/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LtB
public import LeanPool.MandelbrotLocalConnectivity.LyItf
public import LeanPool.MandelbrotLocalConnectivity.McMB
public import LeanPool.MandelbrotLocalConnectivity.PrimCopyB

/-! # `Ly.TransverseB`: the returns are transverse to the hybrid classes at boundary parameters

Paper proof: `notes-review/Lyubich99-plan.md`, P11. Near `R_x` the class of `y₀ ∈ ∂M` is a limit
of the classes of centers `y_j`, all of them graphs of functions `Λ_j → Λ₀` (`Ly.Graphs`). The
functions `c ↦ Λ_j(R_c)` have near `x = τ'(y₀)` at most one zero,
`τ'(y_j)` (`near_pt`), and it is simple (`simple_zero`); so the isolated zero `x` of `c ↦ Λ₀(R_c)`
is simple (`simple_lim`). If the curve `c ↦ R_c` were tangent to the class, its derivative would
be `0`. -/

public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.Ly
open MLC.HC MLC.PrimCopy

/-- the argument, with the location of the parameters of class `y` as a hypothesis -/
lemma transverse_core (hG : Graphs) {p : ℕ} (hp : 1 ≤ p) {x : ℂ} {y₀ : M} (hy₀ : (y₀ : ℂ)
    ∈ frontier M) {E V : Set ℂ} (H : QL (f x)^[p] E V) (hy : Cls y₀ (f x)^[p] E) (hA : A p x ≠ 0)
    {τ : M → ℂ} (hτ : Continuous τ) (hx : τ y₀ = x)
    (loc : ∀ (U Q : Set ℂ) (g ψ φ : ℂ → ℂ) (R : ℝ), IsOpen U → Bornology.IsBounded U → closure U ⊆
        pre (A p x)⁻¹ E → closure Q ⊆ U → Collar g ψ φ R Q → EqOn (fn (hR p U x)) g U →
      ∀ᶠ c in 𝓝 x, ∀ y : M, Cls y (fn (hR p U c)) (cs (fn (hR p U c)) U Q) → c = τ y)
    {U Q Tc : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ} (Eq : Eqn y₀ U Q Tc W Ψ) (hW : hR p U x ∈
        W) (hU : closure U ⊆ pre (A p x)⁻¹ E) : deriv (fun c => Ψ (hR p U c)) x ≠ 0 := fun hd => by
  have M5 := McM.mcm511
  have hql : QL (Ret p x) (pre (A p x)⁻¹ E) (pre (A p x)⁻¹ V) := H.sc (inv_ne_zero hA)
  have hcl : Cls y₀ (Ret p x) (pre (A p x)⁻¹ E) := hy.sc (inv_ne_zero hA)
  have heq : ∀ z ∈ closure U, fn (hR p U x) z = Ret p x z := fun z hz => fn_hR hp Eq.bdd hA hz
  have heU : EqOn (fn (hR p U x)) (Ret p x) U := fun z hz => heq z (subset_closure hz)
  have hUE : U ⊆ pre (A p x)⁻¹ E := fun z hz => hU (subset_closure hz)
  have h0 : Ψ (hR p U x) = 0 := (Eq.zero_iff M5 hW hql hUE heU).2 hcl
  have hd1 := (hR_diff p U hA).hasDerivAt
  have hu : fderiv ℂ Ψ (hR p U x) (deriv (hR p U) x) = 0 := by
    rw [← hd]; exact ((Eq.an _ hW).differentiableAt.hasFDerivAt.comp_hasDerivAt x hd1).deriv.symm
  -- the small slice, and the tangent curve in it
  obtain ⟨N₀, n1, n2, n3⟩ := hG y₀ _ _ _ hy₀ hql (nrm_Ret hp hA) hcl
  obtain ⟨U₂, Q₂, h₂, ψ, φ, R, S₂, C₂, b1, -, b3⟩ := exists_slice hql (nrm_Ret hp hA)
    hcl (n1.inter (Eq.isOpen_cs hW)) (subset_inter n2 (by rw [← Eq.Kf_eq M5 hW hql hUE heU]; exact
    Kf_subset))
  have hU₂ : closure U₂ ⊆ cs (fn (hR p U x)) U Q := fun z hz => (b1 hz).1.2
  have hUU : U₂ ⊆ U := fun z hz => (cs_subset _ _ _ (hU₂ (subset_closure hz))).1
  have hU₂b : Bornology.IsBounded U₂ := Eq.bdd.subset hUU
  have hU₂o : IsOpen U₂ := by obtain ⟨V, hV⟩ := S₂.src; exact hV.isOpen
  have hk2 : h₂ = hR p U₂ x := by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (tan_dist_le le_rfl fun z hz => ?_))
    rw [b3 z hz, fn_hR hp hU₂b hA hz, sub_self, norm_zero]
  subst hk2
  obtain ⟨r, hr⟩ := exists_res hUU
  have hrR : ∀ {c}, A p c ≠ 0 → r (hR p U c) = hR p U₂ c := fun {c} hc => by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (tan_dist_le le_rfl fun z hz => ?_))
    rw [hr _ z hz, fn_hR hp Eq.bdd hc (closure_mono hUU hz), fn_hR hp hU₂b hc hz, sub_self,
        norm_zero]
  have he₂ : EqOn (fn (hR p U₂ x)) (Ret p x) U₂ := fun z hz => b3 z (subset_closure hz)
  have htan := tangent_res M5 Eq hW h0 hu S₂ C₂ he₂ hU₂ hr (hrR hA)
  have hAn := (continuous_A p).continuousAt.eventually_ne hA
  have hd2 := (hR_diff p U₂ hA).hasDerivAt
  have hru : r (deriv (hR p U) x) = deriv (hR p U₂) x :=
    ((r.hasFDerivAt.comp_hasDerivAt x hd1).congr_of_eventuallyEq (f₁ := hR p U₂) (hAn.mono fun c
        hc => (hrR hc).symm)).unique hd2
  rw [hru] at htan
  -- the graphs
  obtain ⟨e, ρ, l₀, y, n, Λ, Λ₀, hρ, hl₀, ty, hn, an, an0, tl, g1, g2⟩ := n3 U₂ Q₂ _ (fun z hz =>
      ⟨(b1 (subset_closure hz)).1.1, (b1 (subset_closure hz)).2⟩) he₂ S₂
  have z0 : ∀ h ∈ ball (hR p U₂ x) ρ, Λ₀ h = 0 ↔ Cls y₀ (fn h) (cs (fn h) U₂ Q₂) := fun h hh => by
    have := (g2 h hh).2 0 (by simpa using hl₀)
    rw [zero_smul, add_zero] at this; rw [this, eq_comm]
  have zn : ∀ j, ∀ h ∈ ball (hR p U₂ x) ρ, Λ j h = 0 → Cls (y j) (fn h) (cs (fn h) U₂ Q₂) :=
      fun j h hh h1 => by
    have := (g1 j h hh).2 0 (by simpa using hl₀)
    rw [zero_smul, add_zero] at this; exact this.2 h1.symm
  have hmem : hR p U₂ x ∈ ball (hR p U₂ x) ρ := mem_ball_self hρ
  have hder0 : HasDerivAt (fun c => Λ₀ (hR p U₂ c)) 0 x := by
    obtain ⟨η, t1, t2, t3, t4⟩ := htan
    have hη := t1.self_of_nhds.hasDerivAt
    rw [t3] at hη
    have hf := (an0 _ hmem).differentiableAt.hasFDerivAt
    have a1 : HasDerivAt (fun l => Λ₀ (η l)) (fderiv ℂ Λ₀ (hR p U₂ x) (deriv (hR p U₂) x)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℂ) (by rw [t2]; exact hf) hη
    have a2 : ∀ᶠ l in 𝓝 (0 : ℂ), Λ₀ (η l) = 0 := by
      have hc : Tendsto η (𝓝 0) (𝓝 (hR p U₂ x)) := by have := hη.continuousAt.tendsto; rwa [t2]
          at this
      filter_upwards [t4, hc.eventually_mem (ball_mem_nhds _ hρ)] with l k1 k2 using (z0 _ k2).2 k1
    have a3 := a1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq a2)
    have a4 := hf.comp_hasDerivAt x hd2
    rwa [a3] at a4
  -- a disk of parameters
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.mem_nhds_iff.1 (inter_mem (C₂.continued hU₂o S₂.subQ he₂
      one_lt_two) (ball_mem_nhds (hR p U₂ x) hρ))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hAn.and
      (hd2.continuousAt.eventually_mem (hOo.mem_nhds hxO))).and
    (loc U₂ Q₂ _ ψ φ R hU₂o hU₂b (fun z hz => (b1 hz).2) S₂.subQ C₂ he₂))
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hin : ∀ u ∈ ball (0 : ℂ) 1, x + δ * u ∈ ball x δ := fun u hu => by
    rw [mem_ball_zero_iff] at hu
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        hδ.le]; nlinarith
  have hlin : ∀ u : ℂ, HasDerivAt (fun u : ℂ => x + δ * u) (δ : ℂ) u := fun u => by
    simpa using ((hasDerivAt_id u).const_mul (δ : ℂ)).const_add x
  have hcomp : ∀ {L : Tan U₂ → ℂ}, AnalyticOnNhd ℂ L (ball (hR p U₂ x) ρ) → ∀ c ∈ ball x δ,
      DifferentiableAt ℂ (fun c => L (hR p U₂ c)) c := fun {L} hL c hc =>
    (hL _ (hO (hball c hc).1.2).2).differentiableAt.comp c (hR_diff p U₂ (hball c hc).1.1)
  have hchain : ∀ {L : Tan U₂ → ℂ}, AnalyticOnNhd ℂ L (ball (hR p U₂ x) ρ) → ∀ u ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun u : ℂ => L (hR p U₂ (x + δ * u))) (deriv (fun c => L (hR p U₂ c))
      (x + δ * u) * δ) u := fun {L} hL u hu =>
    HasDerivAt.comp (h₂ := fun c => L (hR p U₂ c)) u (hcomp hL _ (hin u hu)).hasDerivAt (hlin u)
  have hτy : ∀ᶠ j in atTop, τ (y j) ∈ ball x (δ / 2) := by
    have := (hτ.tendsto y₀).comp ty
    rw [hx] at this
    exact this.eventually_mem (ball_mem_nhds _ (half_pos hδ))
  have key := simple_lim (F := fun j u => Λ j (hR p U₂ (x + δ * u))) (F₀ := fun u => Λ₀ (hR p U₂
      (x + δ * u))) (C := l₀)
    (fun j u hu => (hchain (an j) u hu).differentiableAt.differentiableWithinAt) (fun u hu =>
        (hchain an0 u hu).differentiableAt.differentiableWithinAt)
    (fun j u hu => (g1 j _ (hO (hball _ (hin u hu)).1.2).2).1.le) (fun u hu => tl _ (hO (hball _
        (hin u hu)).1.2).2) ?_ ?_ ?_
  · refine key ?_
    have := (hchain an0 0 (mem_ball_self one_pos)).deriv
    rw [this, mul_zero, add_zero, hder0.deriv, zero_mul]
  · filter_upwards [hτy] with j hj
    have hloc : ∀ u ∈ ball (0 : ℂ) 1, Λ j (hR p U₂ (x + δ * u)) = 0 → x + δ * u = τ (y j) :=
        fun u hu h1 => by
      have hb := hball _ (hin u hu)
      exact hb.2 _ (zn j _ (hO hb.1.2).2 h1)
    refine ⟨⟨fun u hu u' hu' h1 h2 => ?_, fun u hu h1 => ?_⟩, fun u hu h1 => ?_⟩
    · exact mul_left_cancel₀ hδ' (add_left_cancel ((hloc u hu h1).trans (hloc u' hu' h2).symm))
    · have hb := hball _ (hin u hu)
      have hdc := hcomp (an j) _ (hin u hu)
      rw [(hchain (an j) u hu).deriv]
      refine mul_ne_zero ?_ hδ'
      have hcR := (hR_diff p U₂ hb.1.1).continuousAt
      have hev : ∀ᶠ c in 𝓝 (x + δ * u), hR p U₂ c + Λ j (hR p U₂ c) • e ∈ O := by
        have : ContinuousAt (fun c => hR p U₂ c + Λ j (hR p U₂ c) • e) (x + δ * u) :=
            hcR.add (hdc.continuousAt.smul continuousAt_const)
        exact this.eventually_mem (hOo.mem_nhds (by simp only [h1, zero_smul, add_zero]; exact
            hb.1.2))
      refine simple_zero (φ := fun c => Λ j (hR p U₂ c)) (e := e) hp (hn j).1 (hn j).2 hb.1.1 hU₂o
          hU₂b hdc h1 (hev.mono fun c hc => (hO hc).1.1) ?_
      filter_upwards [hcR.eventually_mem (hOo.mem_nhds hb.1.2)] with c hc
      have := g1 j _ (hO hc).2
      exact (this.2 _ this.1).2 rfl
    · have h2 := hloc u hu h1
      rw [← h2, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ.le] at hj
      nlinarith
  · intro u hu h1
    have hb := hball _ (hin u hu)
    have h2 := hb.2 y₀ ((z0 _ (hO hb.1.2).2).1 h1)
    rw [hx] at h2
    exact (mul_eq_zero.1 (left_eq_add.1 h2.symm)).resolve_left hδ'
  · simp only [mul_zero, add_zero]
    exact (z0 _ hmem).2 S₂.cls

/--
**`TransverseB` from the graphs of the classes**, for a tuning structure in which finitely many
prime copies have a given period.
`hG` is the interface `Graphs` (NEW, a target of `MLC/LyItf.lean`); `hR`, `hF`, `h3` are
properties of the tuning maps of Douady and Hubbard.
-/
theorem transverseB {T : TuningData} (hG : Ly.Graphs) (hR : HC.RenormCopy T)
    (hF : ∀ n, {i : T.P | T.period i = n}.Finite)
    (h3 : ∀ i, ¬T.satellite i → 3 ≤ T.period i) : Ly.TransverseB T :=
  by
  intro w i hi y₀ E V hy₀ H hy hA
  have hp : 3 ≤ per T w i := by
    have h1 := h3 i hi
    have h2 := T.one_le_wordPeriod w
    have h4 : per T w i = T.wordPeriod w * T.period i := by
      simp [per, TuningData.wordPeriod]
    rw [h4]; nlinarith
  refine ⟨univ, isOpen_univ, subset_univ _, fun U Q Tc W Ψ Eq hW hU => ?_⟩
  exact
    transverse_core hG (by omega) hy₀ H.ql hy hA (τ := pt T w i)
      (continuous_subtype_val.comp (T.continuous_comp _)) rfl
      (fun U Q g ψ φ R a1 a2 a3 a4 a5 a6 => near_pt hR hF hp H hA a1 a2 a3 a4 a5 a6) Eq hW
      fun z hz => (hU hz).2

end MLC.Ly
