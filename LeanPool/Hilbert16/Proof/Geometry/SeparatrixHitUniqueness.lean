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

/-!
# Uniqueness of certified separatrix hits

Source: §2.3 lines 232–250 and PROOF_ROUTE Section 2 items 3–4.
The no-other-hit clauses turn half-orbit comparison into equality of signed coordinates.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {U : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)} {S : SignedSection}

/-- Certified unstable hits on one labeled route have equal signed coordinates.
Source: §2.3 and PROOF_ROUTE Section 2 items 3–4. The ball and corridor certificates
keep every point in the smooth field domain; apply backward half-orbit comparison and
then the no-earlier-hit argument. No global section-return uniqueness is required.
-/
theorem isUnstableHit_unique
    (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (B : BranchRoute U V Ω S) (q : Q) (hq : q ∈ U) (hrate : 0 < B.rate q)
    {s r : ℝ} (hs : IsUnstableHit B q s) (hr : IsUnstableHit B q r) : s = r := by
  rcases hs with ⟨hs, T, γ, hT, hγ, hγzero, hγlimit, hγray, hγball, hγcorr, hγavoid⟩
  rcases hr with ⟨hr, R, η, hR, hη, hηzero, hηlimit, hηray, hηball, hηcorr, hηavoid⟩
  have hγdomain : ∀ t, t ≤ 0 → (q, γ t) ∈ Ω := by
    intro t ht
    by_cases h : t ≤ -T
    · exact B.ball_in_domain q hq _ (hγball t h).1
    · exact B.corridor_in_domain q hq _ (hγcorr t ⟨le_of_not_ge h, ht⟩)
  have hηdomain : ∀ t, t ≤ 0 → (q, η t) ∈ Ω := by
    intro t ht
    by_cases h : t ≤ -R
    · exact B.ball_in_domain q hq _ (hηball t h).1
    · exact B.corridor_in_domain q hq _ (hηcorr t ⟨le_of_not_ge h, ht⟩)
  have hc := saddleHalfOrbitComparison hΩ hV B q hq 1 (Or.inl rfl)
    (by simpa using hrate) γ η
    (hγ.mono (by intro t ht; simpa using ht))
    (hη.mono (by intro t ht; simpa using ht))
    (by simpa using hγdomain) (by simpa using hηdomain)
    (by simpa using hγlimit) (by simpa using hηlimit)
    (by simpa using hγray) (by simpa using hηray)
  exact signedEndpoint_eq_of_halfOrbitComparison S 1 one_ne_zero γ η s r hs hr
    hγzero hηzero (by simpa using hγavoid) (by simpa using hηavoid) hc

/-- Certified stable hits on one labeled route have equal signed coordinates.
Source: §2.3 and PROOF_ROUTE Section 2 items 3–4. Apply forward half-orbit comparison;
the no-later-hit clause forces its comparison time to be zero.
-/
theorem isStableHit_unique
    (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (B : BranchRoute U V Ω S) (q : Q) (hq : q ∈ U) (hrate : B.rate q < 0)
    {s r : ℝ} (hs : IsStableHit B q s) (hr : IsStableHit B q r) : s = r := by
  rcases hs with ⟨hs, T, γ, hT, hγ, hγzero, hγlimit, hγray, hγball, hγcorr, hγavoid⟩
  rcases hr with ⟨hr, R, η, hR, hη, hηzero, hηlimit, hηray, hηball, hηcorr, hηavoid⟩
  have hγdomain : ∀ t, 0 ≤ t → (q, γ t) ∈ Ω := by
    intro t ht
    by_cases h : T ≤ t
    · exact B.ball_in_domain q hq _ (hγball t h).1
    · exact B.corridor_in_domain q hq _ (hγcorr t ⟨ht, le_of_not_ge h⟩)
  have hηdomain : ∀ t, 0 ≤ t → (q, η t) ∈ Ω := by
    intro t ht
    by_cases h : R ≤ t
    · exact B.ball_in_domain q hq _ (hηball t h).1
    · exact B.corridor_in_domain q hq _ (hηcorr t ⟨ht, le_of_not_ge h⟩)
  have hc := saddleHalfOrbitComparison hΩ hV B q hq (-1) (Or.inr rfl)
    (by simpa using hrate) γ η
    (hγ.mono (by intro t ht; simpa using ht))
    (hη.mono (by intro t ht; simpa using ht))
    (by simpa using hγdomain) (by simpa using hηdomain)
    (by simpa only [neg_one_mul, Function.comp_def] using hγlimit.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using hηlimit.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using hγray.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using hηray.comp tendsto_neg_atBot_atTop)
  exact signedEndpoint_eq_of_halfOrbitComparison S (-1) (by norm_num) γ η s r hs hr
    hγzero hηzero (by simpa using hγavoid) (by simpa using hηavoid) hc

end Hilbert16.SeparatrixGap
