/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TwoCoords
public import LeanPool.MandelbrotLocalConnectivity.LemmaA2
public import LeanPool.MandelbrotLocalConnectivity.Sides

/-!
# The Riemann mapping theorem for simply connected domains, from the form for domains without holes

`Two.RiemannMapping` (simply connected domains, maps from the half-plane) follows from
`Ident.RiemannMapping` (domains that contain the filled hulls of their compact subsets): on a
simply connected domain
`z - p` has a continuous logarithm for every `p` outside, so by Eilenberg's criterion `p` is in no
bounded component of the complement of a compact subset. -/

public section

open Set Metric Complex

namespace MLC.TwoRiemann

lemma no_holes {V : Set ℂ} (hV : IsOpen V) (hs : IsSimplyConnected V) {K : Set ℂ}
    (hK : K ⊆ V) (hKc : IsCompact K) {x : ℂ} (hx : x ∉ K)
    (hb : Bornology.IsBounded (connectedComponentIn Kᶜ x)) : x ∈ V :=
  by
  by_contra hxV
  obtain ⟨L, h1, h2⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hs hV (g := fun z => z - x) (by fun_prop)
      (by rintro ⟨z, hz, h0⟩; exact hxV (by rwa [← sub_eq_zero.1 h0]))
  exact Sides.unbounded_of_log hKc hx (h1.mono hK) (fun z hz => h2 (hK hz)) hb

theorem riemann (hRM : Ident.RiemannMapping) : Two.RiemannMapping :=
  by
  intro V hV hs hne
  have hc : IsPathConnected V := hs.isPathConnected
  obtain ⟨a, ha⟩ := hc.nonempty
  obtain ⟨ψ, χ, h1, h2, -, h4, h5, h6, -⟩ :=
    hRM V hV hc.isConnected.isPreconnected hne
      (fun K hK hKc x hx hb => no_holes hV hs hK hKc hx hb) a ha
  refine
    ⟨ψ ∘ Two.chi, h1.comp (fun z hz => ?_) fun z hz => Two.chi_mem hz, fun z hz w hw h =>
      ?_, ?_⟩
  · unfold Two.chi;
    exact
      ((differentiableAt_id.sub_const I).div (differentiableAt_id.add_const I)
          (Two.add_I_ne hz)).differentiableWithinAt
  · rw [← Two.cay_chi hz, ← Two.cay_chi hw, ← h5 _ (Two.chi_mem hz), ←
      h5 _ (Two.chi_mem hw)];
    exact congrArg (fun u => Two.cay (χ u)) h
  · ext x; constructor
    · rintro ⟨z, hz, rfl⟩; exact h2 (Two.chi_mem hz)
    · exact fun hx =>
        ⟨Two.cay (χ x), Two.cay_mem (h4 hx), by
          rw [Function.comp_apply, Two.chi_cay (h4 hx), h6 x hx]⟩

end MLC.TwoRiemann
