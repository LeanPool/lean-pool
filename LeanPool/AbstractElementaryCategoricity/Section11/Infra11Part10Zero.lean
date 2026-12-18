/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10ZeroKtype
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10ZeroLift
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10ZeroShrink
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10ZeroCard

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:598-604
- step: At zero axes this is the base-change calculation of Proposition 10.7.
- excerpt: Proof. At zero axes this is the base-change calculation of Proposition 10.7. Types in
  the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type
  identification over that base already fixes the point. All objects at the level have full P-rank
  by Corollary 10.10.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Zero axes. The levels are the sufficiently closed levels of Proposition 10.7 (aec.tex 4074),
which contain strong limits cofinally; `D` is the minimal data of Proposition 10.2 (λ₀
sufficiently closed, `LS(K) ≤ λ₀`), as the base change of 10.7 requires. -/
theorem infra_11_10_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass {μ : Cardinal.{u} | μ.IsStrongLimit} T ∧
      ∀ μ ∈ T, GLCategoricalAt D n L μ →
        n = 0 → FreshUniqueness K D (n := n) (L := L) μ := by
  obtain ⟨T, hT, hTlam, hk⟩ := infra_11_10_zero_ktype K D hD hD0 hls0 hL
  -- aec.tex 4316 "All model sizes exceed the threshold of Corollary 10.10"
  obtain ⟨lam, hlam0, hsize⟩ := infra_11_10_zero_card K D hD hD0 hls0
  refine ⟨eligibleTail T (Order.succ lam), hT.tail _, fun μ hμ' hcat hn => ?_⟩
  obtain ⟨hμ, hlamμ'⟩ := hμ'
  have hlamμ : lam < μ := Order.succ_le_iff.mp hlamμ'
  intro X Y0 Y1 PX P0 P1 hX hY0 hY1 f0 f1 hf0 hf1 k labs hlabs b0 b1 hfr0 hfr1
  obtain ⟨N, h0, h1, hN, hh0, hh1, hcomm, hb⟩ :=
    hk μ hμ hn X Y0 Y1 PX P0 P1 hX hY0 hY1 f0 f1 hf0 hf1 k labs hlabs b0 b1 hfr0 hfr1
  -- every vertex carries a piece of size `μ > λ₀` (uniform level; zero axes: one vertex)
  have hcard : ∀ (Y : GeometricSystem K n L), Y.UniformAt μ →
      ∀ t, D.lam0 ≤ Model.card (Y.vertex t) := by
    intro Y hY t
    subst hn
    obtain rfl : t = ∅ := Subsingleton.elim _ _
    have hpc := Y.piece_card ∅ hL.empty_mem
    rw [hY.2 ∅ hL.empty_mem] at hpc
    exact (hTlam μ hμ).le.trans (hpc ▸ Cardinal.mk_set_le _)
  -- the K-amalgam is cut down to the level (aec.tex 4316, 4486)
  obtain ⟨N', h0', h1', hN', hh0', hh1', hcomm', hb', hcN'⟩ :=
    infra_11_10_zero_shrink K X Y0 Y1 f0 f1 labs b0 b1 (hls0.trans (hTlam μ hμ).le)
      (fun t => (hsize μ hlamμ Y0 P0 hY0 hn t).le) (fun t => (hsize μ hlamμ Y1 P1 hY1 hn t).le)
      N h0 h1 hN hh0 hh1 hcomm hb
  exact infra_11_10_zero_lift K D hD hls0 hL hn X Y0 Y1 PX P0 P1 f0 f1 hf0 hf1
    (hcard Y0 hY0) (hcard Y1 hY1) hY0 labs b0 b1 N' h0' h1' hN' hh0' hh1' hcomm' hb' hcN'
end
end AEC
