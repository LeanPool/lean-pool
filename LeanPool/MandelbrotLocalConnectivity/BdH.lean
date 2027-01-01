/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LyItf
public import LeanPool.MandelbrotLocalConnectivity.WalshProof

/-! # The equation of a hybrid class at a boundary parameter

Package P10 of `notes-review/Lyubich99-plan.md`.

`lyu417B_graphs`: `Ly.Lyu417B` from `Ly.Graphs` (P9). The equation is `Ψ = Λ₀`, the graph function
of the class `y₀` itself:
* `Λ₀ h = 0` exactly if `h` has class `y₀` (take `l = 0` in `Graphs`);
* `Λ₀ (h + s e) = Λ₀ h - s` for small `s`, as `h + Λ₀(h) e` is the only map of the class on its
  line (`graph_shift`); so the derivative in the direction `e` is `-1` (`graph_deriv`).
The other fields of `Eqn` are those of `HC.lyu417`: `exists_slice`, `Collar.continued`,
`HC.walsh`. The graphs `Λ j` of the centers are not used. -/

public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.Ly
open MLC.HC

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : E → Prop} {h₀ e : E}
  {ρ r : ℝ} {Λ : E → ℂ}

/-- a graph function is a translation along the lines of the direction `e` -/
lemma graph_shift (hc : ContinuousOn Λ (ball h₀ ρ))
    (hG : ∀ h ∈ ball h₀ ρ, ‖Λ h‖ < r ∧ ∀ l : ℂ, ‖l‖ < r → (P (h + l • e) ↔ l = Λ h)) {h : E}
    (hh : h ∈ ball h₀ ρ) : ∀ᶠ s : ℂ in 𝓝 0, Λ (h + s • e) = Λ h - s :=
  by
  have h1 : Tendsto (fun s : ℂ => h + s • e) (𝓝 0) (𝓝 h) :=
    by
    have : Continuous fun s : ℂ => h + s • e := by fun_prop
    simpa using this.tendsto 0
  have h2 : Tendsto (fun s : ℂ => s + Λ (h + s • e)) (𝓝 0) (𝓝 (Λ h)) := by
    simpa using tendsto_id.add ((hc.continuousAt (isOpen_ball.mem_nhds hh)).tendsto.comp h1)
  filter_upwards [h1.eventually_mem (isOpen_ball.mem_nhds hh),
    h2.norm.eventually_lt_const (hG h hh).1] with s h3 h4
  have h5 := ((hG _ h3).2 _ (hG _ h3).1).2 rfl
  rw [add_assoc, ← add_smul] at h5
  exact eq_sub_of_add_eq' (((hG h hh).2 _ h4).1 h5)

lemma graph_deriv (ha : AnalyticOnNhd ℂ Λ (ball h₀ ρ))
    (hG : ∀ h ∈ ball h₀ ρ, ‖Λ h‖ < r ∧ ∀ l : ℂ, ‖l‖ < r → (P (h + l • e) ↔ l = Λ h))
    {h : E} (hh : h ∈ ball h₀ ρ) : fderiv ℂ Λ h e = -1 :=
  by
  have h1 : HasDerivAt (fun s : ℂ => h + s • e) e 0 :=
    by
    have := ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add h
    rwa [one_smul] at this
  have h2 : HasFDerivAt Λ (fderiv ℂ Λ h) (h + (0 : ℂ) • e) := by
    rw [zero_smul, add_zero]; exact (ha h hh).differentiableAt.hasFDerivAt
  have h3 : HasDerivAt (fun s : ℂ => Λ h - s) (-1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_sub (Λ h)
  have h4 : HasDerivAt (fun s : ℂ => Λ (h + s • e)) (fderiv ℂ Λ h e) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℂ => h + s • e) (l := Λ) 0 h2 h1
  exact h4.unique (h3.congr_of_eventuallyEq (graph_shift ha.continuousOn hG hh))

end

/-- **P10**: the equation of the hybrid class of a boundary parameter in a slice, from the graphs -/
theorem lyu417B_graphs (hG : Graphs) : Lyu417B := by
  intro y g V' V hy hq hn hc N hN hKN
  obtain ⟨N₁, n1, n2, n3⟩ := hG y g V' V hy hq hn hc
  obtain ⟨U, Q, h₀, ψ, φ, R, hS, hcol, hU, hKQ, he⟩ := exists_slice hq hn hc (hN.inter n1)
      (subset_inter hKN n2)
  have heU : EqOn (fn h₀) g U := fun z hz => he z (subset_closure hz)
  obtain ⟨V₀, hUq⟩ := hS.src
  have hUs : U ⊆ closure U := subset_closure
  -- a compact set containing the continued sources
  obtain ⟨ρ, hρ1, hρR⟩ := exists_between hcol.hR
  have hTc : IsCompact (ψ '' closedBall 0 ρ) := (isCompact_closedBall _ _).image_of_continuousOn
      (hcol.ψd.continuousOn.mono (closedBall_subset_ball hρR))
  have hTQ : ψ '' closedBall 0 ρ ⊆ Q := (image_mono (closedBall_subset_ball hρR)).trans hcol.sub
  have hsρ := ball_subset_ball (x := (0 : ℂ)) hρR.le
  have hTi : ψ '' ball 0 ρ ⊆ interior (ψ '' closedBall 0 ρ) := interior_maximal (image_mono
      ball_subset_closedBall) (inv_R (hcol.ψd.mono hsρ) (hcol.ψi.mono hsρ)).1
  have hcont := hcol.continued hUq.isOpen hS.subQ heU hρ1
  have hQo : IsOpen Q := by
    have hs := ball_subset_ball (x := (0 : ℂ)) hcol.hR.le
    rw [← hcol.im]; exact (inv_R (hcol.φd.mono hs) (hcol.φi.mono hs)).1
  obtain ⟨e, ρ₁, r, -, -, -, Λ, hρ₁, hr, -, -, -, ha, -, -, hΛ⟩ := n3 U Q h₀ (fun z hz => ⟨(hU
      (hUs hz)).1.2, (hU (hUs hz)).2⟩) heU hS
  have hW := inter_mem (ball_mem_nhds h₀ hρ₁) hcont
  refine ⟨U, Q, ψ '' closedBall 0 ρ, interior (ball h₀ ρ₁ ∩ {h | QL (fn h) (cs (fn h) U Q)
      Q ∧ closure (cs (fn h) U Q) ⊆ ψ '' ball 0 ρ}), Λ, h₀, ?_, mem_interior_iff_mem_nhds.2 hW,
    fun z hz => ⟨(hU hz).1.1, (hU hz).2⟩, hKQ, he⟩
  exact
    { openU := hUq.isOpen
      bdd := hUq.2.1.isBounded.subset subset_closure
      conn := hUq.isPreconnected
      openQ := hQo
      subQ := hS.subQ
      compT := hTc
      subT := hTQ
      openW := isOpen_interior
      an := fun h hh => ha h (interior_subset hh).1
      subm := fun h hh h0 => by
        have h1 := graph_deriv (P := fun h => Cls y (fn h) (cs (fn h) U Q)) ha hΛ (interior_subset
            hh).1
        rw [h0] at h1; simp at h1
      ql := fun h hh => (interior_subset hh).2.1
      trap := fun h hh => (interior_subset hh).2.2.trans hTi
      zero := fun h hh => by
        have h1 := (hΛ h (interior_subset hh).1).2 0 (by rwa [norm_zero])
        rw [zero_smul, add_zero] at h1
        rw [h1, eq_comm]
      poly := HC.walsh U hS.diskU }

end MLC.Ly
