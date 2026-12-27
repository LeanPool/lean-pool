/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MoriB
public import LeanPool.MandelbrotLocalConnectivity.MoriA
public import LeanPool.MandelbrotLocalConnectivity.RootMap

/-!
# `Centers.QcDisk`, boundary equicontinuity for quasiconformal maps in Jordan charts

`qcDisk : CoverFacts.PlaneUnif → Ident.RiemannMapping → Annul.RingQc → Centers.QcDisk`. It
replaces Mori's theorem (`ParamFacts.Mori`), of which only `Centers.QcDisk` is used.
Paper proof: `notes-review/Mori-proof.md`.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.Mori
open MLC.CoverFacts MLC.Annul MLC.Moving MLC.Pick MLC.MotionFacts MLC.Centers

/-- a homeomorphism of the plane between two closed Jordan domains, in the charts -/
lemma exists_map {h : ℂ ≃ₜ ℂ} {Ψ Ψ' : ℂ → ℂ} (hΨ : JordanChart Ψ) (hΨ' : JordanChart Ψ')
    (hcb : h '' (Ψ '' closedBall 0 1) = Ψ' '' closedBall 0 1) :
    ∃ g : ℂ → ℂ,
      MapsTo g (closedBall 0 1) (closedBall 0 1) ∧
        ContinuousOn g (closedBall 0 1) ∧ ∀ x ∈ closedBall (0 : ℂ) 1, Ψ' (g x) = h (Ψ x) :=
  by
  have h1 : ∀ x ∈ closedBall (0 : ℂ) 1, ∃ y ∈ closedBall (0 : ℂ) 1, Ψ' y = h (Ψ x) :=
    fun x hx =>
    by
    have : h (Ψ x) ∈ Ψ' '' closedBall 0 1 :=
      hcb ▸ mem_image_of_mem h (mem_image_of_mem Ψ hx)
    exact this
  choose! g g1 g2 using h1
  refine ⟨g, g1, fun x hx => ?_, g2⟩
  refine
    RootMap.lift_tendsto hΨ' (eventually_mem_nhdsWithin.mono fun y hy => g1 y hy) (g1 x hx)
      ?_
  rw [g2 x hx]
  refine ((h.continuous.tendsto _).comp (hΨ.cont x hx)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using (g2 y hy).symm

/-- **`Centers.QcDisk`** -/
theorem qcDisk (hU : PlaneUnif) (hRM : Ident.RiemannMapping) (hRQ : RingQc) : QcDisk := by
  intro ε hε
  have hC : (1 : ℝ) ≤ max 1 C₀ := le_max_left _ _
  set C := max 1 C₀ with hCd
  obtain ⟨ρ, hρ, hρ4, hρε⟩ := exists_depth hC (A := 3 * K C + 2 * Λ C)
      (by linarith [K_pos C, Λ_pos hC]) hε
  set r := min (1 / 2) (ε / 6) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hrε : 6 * r ≤ ε := by have : r ≤ ε / 6 := min_le_right _ _; linarith
  have hq0 := ρ₁_pos r
  have hq1 := ρ₁_lt hr0
  refine ⟨ρ * ρ₁ r / 2, by positivity, ?_⟩
  intro h hQ Ψ Ψ' hΨ hΨ' hcb p p' hp hp' hpp a ha b hb a' ha' b' hb' haa hbb hab
  obtain ⟨g, gm, gc, ge⟩ := exists_map hΨ hΨ' hcb
  obtain ⟨k, km, kc, ke⟩ := exists_map (h := h.symm) hΨ' hΨ (by rw [← hcb, ← image_comp]; simp)
  have kg : ∀ x ∈ closedBall (0 : ℂ) 1, k (g x) = x := fun x hx =>
    hΨ.inj (km (gm hx)) hx (by rw [ke _ (gm hx), ge x hx, h.symm_apply_apply])
  have gk : ∀ x ∈ closedBall (0 : ℂ) 1, g (k x) = x := fun x hx =>
    hΨ'.inj (gm (km hx)) hx (by rw [ge _ (km hx), ke x hx, h.apply_symm_apply])
  have uniq : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ x' ∈ closedBall (0 : ℂ) 1, h (Ψ x) = Ψ' x' → g x =
      x' := fun x hx x' hx' e =>
    hΨ'.inj (gm hx) hx' (by rw [ge x hx, e])
  have hs := ball_subset_closedBall (x := (0 : ℂ)) (ε := 1)
  have L : HL h Ψ Ψ' g k := ⟨hΨ.diff, hΨ'.diff, fun u hu => MLC.Koebe.deriv_ne_zero_of_injOn
      isOpen_ball hΨ.diff (hΨ.inj.mono hs) hu,
    fun u hu => MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball hΨ'.diff (hΨ'.inj.mono hs) hu,
        gc.mono hs, ball_maps gc kc gm kg gk, kc.mono hs, ball_maps kc gc km gk kg,
    fun u hu => kg u (hs hu), fun u hu => gk u (hs hu), fun u hu => ge u (hs hu)⟩
  have m1 : ∀ x : ℂ, ‖x‖ < 1 → ‖g x‖ < 1 := fun x hx => mem_ball_zero_iff.1 (L.hm
      (mem_ball_zero_iff.2 hx))
  have up : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → C₀ * (1 + dD x y) ≤ C * (1 + dD x y) := fun x y hx hy =>
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [dD_nonneg hx hy])
  have G : QI C g := by
    refine ⟨hC, m1, fun x y hx hy => (coarse hU hRM hRQ L hQ hx hy).trans (up x y hx hy),
        fun x y hx hy => ?_, p, hp, ?_⟩
    · have := coarse hU hRM hRQ L.symm hQ.symm (m1 x hx) (m1 y hy)
      rw [L.kh x (mem_ball_zero_iff.2 hx), L.kh y (mem_ball_zero_iff.2 hy)] at this
      exact this.trans (up _ _ (m1 x hx) (m1 y hy))
    · rw [uniq p (mem_closedBall_zero_iff.2 (by linarith)) p' (mem_closedBall_zero_iff.2 (by
        linarith)) hpp]; exact hp'
  -- interior points
  have int : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → ‖x - y‖ ≤ ρ * ρ₁ r / 2 → ‖g x - g y‖ ≤ ε :=
      fun x y hx hy hxy => by
    by_cases hd : ρ / 2 ≤ 1 - ‖x‖
    · refine (small hU hRM hRQ hr0 hr1 L hQ hx hy ?_).trans hrε
      have h1 := norm_pos_iff.2 (den_ne hx hy)
      have h2 : 1 - ‖x‖ ≤ ‖1 - conj x * y‖ := by
        have := norm_sub_norm_le (1 : ℂ) (conj x * y)
        rw [norm_one, norm_mul, RCLike.norm_conj] at this
        nlinarith [norm_nonneg x, norm_nonneg y]
      rw [φ, norm_div, div_le_iff₀ h1, norm_sub_rev]
      nlinarith
    · push Not at hd
      have h1 : ρ * ρ₁ r / 2 ≤ ρ / 2 := by nlinarith
      have h2 := norm_sub_norm_le x y
      exact (G.shallow hρ4 hx hy (by linarith) (by linarith) (by linarith)).trans hρε
  -- boundary points
  rw [← uniq a ha a' ha' haa, ← uniq b hb b' hb' hbb]
  have lim : ∀ x ∈ closedBall (0 : ℂ) 1, Tendsto (fun t : ℝ => g ((t : ℂ) * x)) (𝓝[<] 1) (𝓝 (g x))
      := fun x hx => by
    refine (gc x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ray_lim x, ?_⟩)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans (mem_closedBall_zero_iff.1 hx)
  refine le_of_tendsto ((lim a ha).sub (lim b hb)).norm ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
  have hn : ∀ x ∈ closedBall (0 : ℂ) 1, ‖(t : ℂ) * x‖ < 1 := fun x hx => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
    have := mem_closedBall_zero_iff.1 hx
    nlinarith [ht.1, ht.2]
  refine int _ _ (hn a ha) (hn b hb) ?_
  rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans hab

end MLC.Mori
