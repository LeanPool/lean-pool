/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Proof.Geometry.FirstHitEndpoint

/-! First-hit uniqueness across different routes on a common section patch.
Source: §2.3, lines 232–250; PROOF_ROUTE Section 2, items 3–4. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {U U' : Set Q} {V : Q → Plane → Plane} {Ω Ω' : Set (Q × Plane)}
  {S S' : SignedSection}

/-- Two unstable first hits of the same labeled branch agree on a common patch.
Source: the local branch identification in §2.3. Compare their asymptotic half-orbits
in the first route's global smooth domain, then use avoidance of the smaller patch.
The second route need not have the same corridor, ball, or time window. -/
theorem isUnstableHit_eq_of_commonSection
    (hΩ : IsOpen Ω) (hglobal : Ω = univ)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (B : BranchRoute U V Ω S) (B' : BranchRoute U' V Ω' S')
    (q : Q) (hq : q ∈ U) (hrate : 0 < B.rate q)
    (heq : B'.equilibrium q = B.equilibrium q) (hray : B'.ray q = B.ray q)
    (K : SignedSection) (hKS : K.image ⊆ S.image) (hKS' : K.image ⊆ S'.image)
    (hparam : K.parametrization = S.parametrization)
    (hparam' : K.parametrization = S'.parametrization)
    {s r : ℝ} (hsK : s ∈ Ioo (-K.radius) K.radius)
    (hrK : r ∈ Ioo (-K.radius) K.radius)
    (hs : IsUnstableHit B q s) (hr : IsUnstableHit B' q r) : s = r := by
  rcases hs with ⟨_, T, γ, _, hγ, hγzero, hγlimit, hγray, _, _, hγavoid⟩
  rcases hr with ⟨_, R, η, _, hη, hηzero, hηlimit, hηray, _, _, hηavoid⟩
  have hc := saddleHalfOrbitComparison hΩ hV B q hq 1 (Or.inl rfl)
    (by simpa using hrate) γ η
    (hγ.mono (by intro t ht; simpa using ht))
    (hη.mono (by intro t ht; simpa using ht))
    (by simp [hglobal]) (by simp [hglobal])
    (by simpa using hγlimit) (by simpa [heq] using hηlimit)
    (by simpa using hγray) (by simpa [heq, hray] using hηray)
  exact signedEndpoint_eq_of_halfOrbitComparison K 1 one_ne_zero γ η s r hsK hrK
    (by simpa [hparam] using hγzero) (by simpa [hparam'] using hηzero)
    (fun t ht hm ↦ hγavoid t (by simpa using ht) (hKS hm))
    (fun t ht hm ↦ hηavoid t (by simpa using ht) (hKS' hm)) hc

/-- The stable counterpart of cross-route first-hit uniqueness, source §2.3.
Reverse the half-time parameter in the saddle comparison and use the no-later-hit
condition on the common section patch. -/
theorem isStableHit_eq_of_commonSection
    (hΩ : IsOpen Ω) (hglobal : Ω = univ)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (B : BranchRoute U V Ω S) (B' : BranchRoute U' V Ω' S')
    (q : Q) (hq : q ∈ U) (hrate : B.rate q < 0)
    (heq : B'.equilibrium q = B.equilibrium q) (hray : B'.ray q = B.ray q)
    (K : SignedSection) (hKS : K.image ⊆ S.image) (hKS' : K.image ⊆ S'.image)
    (hparam : K.parametrization = S.parametrization)
    (hparam' : K.parametrization = S'.parametrization)
    {s r : ℝ} (hsK : s ∈ Ioo (-K.radius) K.radius)
    (hrK : r ∈ Ioo (-K.radius) K.radius)
    (hs : IsStableHit B q s) (hr : IsStableHit B' q r) : s = r := by
  rcases hs with ⟨_, T, γ, _, hγ, hγzero, hγlimit, hγray, _, _, hγavoid⟩
  rcases hr with ⟨_, R, η, _, hη, hηzero, hηlimit, hηray, _, _, hηavoid⟩
  have hc := saddleHalfOrbitComparison hΩ hV B q hq (-1) (Or.inr rfl)
    (by simpa using hrate) γ η
    (hγ.mono (by intro t ht; simpa using ht))
    (hη.mono (by intro t ht; simpa using ht))
    (by simp [hglobal]) (by simp [hglobal])
    (by simpa only [neg_one_mul, Function.comp_def] using
      hγlimit.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def, heq] using
      hηlimit.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using
      hγray.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def, heq, hray] using
      hηray.comp tendsto_neg_atBot_atTop)
  exact signedEndpoint_eq_of_halfOrbitComparison K (-1) (by norm_num) γ η s r hsK hrK
    (by simpa [hparam] using hγzero) (by simpa [hparam'] using hηzero)
    (fun t ht hm ↦ hγavoid t (by simpa using ht) (hKS hm))
    (fun t ht hm ↦ hηavoid t (by simpa using ht) (hKS' hm)) hc

end Hilbert16.SeparatrixGap
