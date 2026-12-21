/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHLeastConcaveMajorant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStoppingDomainSupport
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic

/-! # CH support least majorant -/

@[expose] public section
noncomputable section

open Set

namespace PathLaws.DL

/-- A pointwise infimum of concave majorants supplies the existence part of
Corwin–Hammond's Definition 5.3 certificate. Lean derives the construction
from a common upper majorant and the floor as a pointwise lower bound. -/
theorem ch_exists_leastConcaveMajorant {l r : ℝ} (f : ℝ → ℝ)
    (c d : ℝ) (hupper : ∀ t ∈ Icc l r, f t ≤ c + d * t) :
    ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc l r) g ∧
      (∀ t ∈ Icc l r, f t ≤ g t) ∧
      (∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc l r) u →
        (∀ t ∈ Icc l r, f t ≤ u t) → ∀ t ∈ Icc l r, g t ≤ u t) := by
  classical
  -- Take the pointwise infimum over all concave majorants.
  let A : Set (ℝ → ℝ) := {u | ConcaveOn ℝ (Icc l r) u ∧ ∀ t ∈ Icc l r, f t ≤ u t}
  let V (t : ℝ) : Set ℝ := {z | ∃ u ∈ A, u t = z}
  -- The affine envelope makes every value set nonempty; the floor bounds it below.
  have ha : (fun t : ℝ => c + d * t) ∈ A := by
    refine ⟨⟨convex_Icc l r, ?_⟩, hupper⟩
    intro x hx y hy a b ha hb hab
    dsimp only [smul_eq_mul]
    nlinarith [congrArg (fun z : ℝ => z * c) hab]
  have hn (t : ℝ) : (V t).Nonempty := ⟨c + d * t, _, ha, rfl⟩
  have hb (t : ℝ) (ht : t ∈ Icc l r) : BddBelow (V t) := by
    refine ⟨f t, ?_⟩
    rintro z ⟨u, hu, rfl⟩
    exact hu.2 t ht
  let g : ℝ → ℝ := fun t => sInf (V t)
  have hfg (t : ℝ) (ht : t ∈ Icc l r) : f t ≤ g t := by
    apply le_csInf (hn t)
    rintro z ⟨u, hu, rfl⟩
    exact hu.2 t ht
  have hle (u : ℝ → ℝ) (hu : u ∈ A) (t : ℝ) (ht : t ∈ Icc l r) :
      g t ≤ u t := csInf_le (hb t ht) ⟨u, hu, rfl⟩
  -- Every admissible majorant bounds the weighted infima at the interpolated point.
  have hg : ConcaveOn ℝ (Icc l r) g := by
    refine ⟨convex_Icc l r, ?_⟩
    intro x hx y hy a b ha' hb' hab
    change a * g x + b * g y ≤ g (a * x + b * y)
    apply le_csInf (hn _)
    rintro z ⟨u, hu, rfl⟩
    have hc := hu.1.2 hx hy ha' hb' hab
    dsimp only [smul_eq_mul] at hc
    exact (add_le_add (mul_le_mul_of_nonneg_left (hle u hu x hx) ha')
      (mul_le_mul_of_nonneg_left (hle u hu y hy) hb')).trans hc
  exact ⟨g, hg, hfg, fun u hu hfu => hle u ⟨hu, hfu⟩⟩

/-- The support envelopes give the Lipschitz certificate of Definition 5.3
for the least concave majorant. -/
theorem ch_support_leastConcaveMajorant {l r : ℝ} (hlr : l < r)
    (f : ℝ → ℝ) (K : NNReal)
    (hl : ∀ t ∈ Icc l r, f t ≤ f l + (K : ℝ) * (t - l))
    (hr : ∀ t ∈ Icc l r, f t ≤ f r + (K : ℝ) * (r - t)) :
    ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc l r) g ∧
      (∀ t ∈ Icc l r, f t ≤ g t) ∧
      (∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc l r) u →
        (∀ t ∈ Icc l r, f t ≤ u t) → ∀ t ∈ Icc l r, g t ≤ u t) ∧
      LipschitzWith K (fun t : Icc l r => g t) := by
  obtain ⟨g, hg, hfg, hleast⟩ := ch_exists_leastConcaveMajorant f (f l - K * l) K (by
    intro t ht; have h := hl t ht; nlinarith)
  -- Leastness and the accepted endpoint theorem give contact and both envelopes.
  have hcontact := ch_leastConcaveMajorant_endpoints hlr f g hg hfg hleast
  have affine (c d : ℝ) : ConcaveOn ℝ (Icc l r) (fun t => c + d * t) := by
    refine ⟨convex_Icc l r, ?_⟩
    intro x hx y hy a b ha hb hab
    dsimp only [smul_eq_mul]
    nlinarith [congrArg (fun z : ℝ => z * c) hab]
  have hleft (t : ℝ) (ht : t ∈ Icc l r) : g t ≤ g l + K * (t - l) := by
    have h := hleast (fun t => (f l - K * l) + K * t) (affine _ _)
      (by intro s hs; have h := hl s hs; nlinarith) t ht
    rw [hcontact.1]; nlinarith
  have hright (t : ℝ) (ht : t ∈ Icc l r) : g t ≤ g r + K * (r - t) := by
    have h := hleast (fun t => (f r + K * r) + (-K : ℝ) * t) (affine _ _)
      (by intro s hs; have h := hr s hs; nlinarith) t ht
    rw [hcontact.2]; nlinarith
  -- Compare an interior secant to the two endpoint secants.
  have hdiff (x y : ℝ) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hxy : x < y) :
      g y - g x ≤ K * (y - x) ∧ g x - g y ≤ K * (y - x) := by
    constructor
    · by_cases hxl : x = l
      · subst x; have h := hleft y hy; linarith
      · have hlx : l < x := lt_of_le_of_ne hx.1 (Ne.symm hxl)
        have hs := hg.slope_anti_adjacent (show l ∈ Icc l r from ⟨le_rfl, hlr.le⟩) hy hlx hxy
        have hbound := hleft x hx
        have h1 : (g y - g x) / (y - x) ≤ (K : ℝ) := by
          apply hs.trans
          apply (div_le_iff₀ (sub_pos.mpr hlx)).2
          linarith
        exact (div_le_iff₀ (sub_pos.mpr hxy)).1 h1
    · by_cases hyr : y = r
      · subst y; have h := hright x hx; linarith
      · have hyr' : y < r := lt_of_le_of_ne hy.2 hyr
        have hs := hg.slope_anti_adjacent hx (show r ∈ Icc l r from ⟨hlr.le, le_rfl⟩) hxy hyr'
        have hbound := hright y hy
        have h1 : -(K : ℝ) ≤ (g y - g x) / (y - x) := by
          apply le_trans _ hs
          apply (le_div_iff₀ (sub_pos.mpr hyr')).2
          linarith
        have h2 := (le_div_iff₀ (sub_pos.mpr hxy)).1 h1
        linarith
  refine ⟨g, hg, hfg, hleast, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Subtype.dist_eq, Real.dist_eq]
  rcases lt_trichotomy (x : ℝ) y with h | h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h.le)]
    apply abs_le.mpr
    have hd := hdiff x y x.property y.property h
    constructor <;> nlinarith
  · have : x = y := Subtype.ext h
    subst y; simp
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    apply abs_le.mpr
    have hd := hdiff y x y.property x.property h
    constructor <;> nlinarith

/-- The selected tilted-maximizer contacts from `support_lines_and_order` give
the Definition 5.3 Lipschitz certificate in the supporting-line formulation.
Their identification with the derivative-threshold endpoints is separate. -/
theorem ch_support_contacts_leastConcaveMajorant {a b : ℝ} (hab : a ≤ b)
    (f : C(Icc a b, ℝ)) (K : NNReal) (hK : 0 < (K : ℝ))
    (hsep : (leftSupport hab f K : ℝ) < rightSupport hab f K) :
    ∃ g : ℝ → ℝ,
      ConcaveOn ℝ (Icc (leftSupport hab f K : ℝ) (rightSupport hab f K : ℝ)) g ∧
      (∀ t ∈ Icc (leftSupport hab f K : ℝ) (rightSupport hab f K : ℝ),
        f (Set.projIcc a b hab t) ≤ g t) ∧
      (∀ u : ℝ → ℝ,
        ConcaveOn ℝ (Icc (leftSupport hab f K : ℝ) (rightSupport hab f K : ℝ)) u →
        (∀ t ∈ Icc (leftSupport hab f K : ℝ) (rightSupport hab f K : ℝ),
          f (Set.projIcc a b hab t) ≤ u t) →
        ∀ t ∈ Icc (leftSupport hab f K : ℝ) (rightSupport hab f K : ℝ), g t ≤ u t) ∧
      LipschitzWith K (fun t : Icc (leftSupport hab f K : ℝ)
        (rightSupport hab f K : ℝ) => g t) := by
  -- Restrict the accepted support lines to the interval between the contacts.
  obtain ⟨hl, hr, _⟩ := support_lines_and_order hab f hK
  have hproj (t : ℝ) (ht : t ∈ Icc (leftSupport hab f K : ℝ)
      (rightSupport hab f K : ℝ)) : (Set.projIcc a b hab t : ℝ) = t := by
    have ht' : t ∈ Icc a b := ⟨le_trans (leftSupport hab f K).property.1 ht.1,
      le_trans ht.2 (rightSupport hab f K).property.2⟩
    simp only [Set.projIcc_of_mem hab ht']
  have hpl : Set.projIcc a b hab (leftSupport hab f K : ℝ) = leftSupport hab f K := by
    apply Subtype.ext
    exact hproj _ ⟨le_rfl, hsep.le⟩
  have hpr : Set.projIcc a b hab (rightSupport hab f K : ℝ) = rightSupport hab f K := by
    apply Subtype.ext
    exact hproj _ ⟨hsep.le, le_rfl⟩
  apply ch_support_leastConcaveMajorant hsep (fun t => f (Set.projIcc a b hab t)) K
  · intro t ht
    have h := hl (Set.projIcc a b hab t)
    rw [hproj t ht] at h
    simpa only [hpl] using h
  · intro t ht
    have h := hr (Set.projIcc a b hab t)
    rw [hproj t ht] at h
    rw [hpr]
    linarith

end PathLaws.DL
