/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHLeastConcaveMajorantTiltedMaxima
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHRightDerivativeThresholds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHSupportLeastMajorant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHGuardedSupportStoppingDomain
import Mathlib.Tactic

/-! # CH derivative stopping identification -/

@[expose] public section

open Set Filter
open scoped Topology

namespace PathLaws.DL

/-- Definition 5.4 motivates this analytic identification, obtained from
`ch_leastConcaveMajorant_tilted_extrema` and
`ch_derivativeThresholds_eq_tilted_extrema`. The extended-slope convention at
the left endpoint remains subject to source confirmation. -/
theorem ch_derivativeThresholds_eq_support_of_least {a b : ℝ} (hab : a < b)
    (f : C(Icc a b, ℝ)) (K : ℝ) (g : ℝ → ℝ)
    (hg : ConcaveOn ℝ (Icc a b) g)
    (hfg : ∀ x ∈ Icc a b, f (projIcc a b hab.le x) ≤ g x)
    (hleast : ∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc a b) u →
      (∀ x ∈ Icc a b, f (projIcc a b hab.le x) ≤ u x) →
      ∀ x ∈ Icc a b, g x ≤ u x) :
    (let D := fun (x : ℝ) (d : EReal) =>
      Tendsto (fun y : ℝ => (slope g x y : EReal)) (𝓝[Ioc x b] x) (𝓝 d)
     sInf (insert b {x : ℝ | x ∈ Ico a b ∧
       ∃ d : EReal, D x d ∧ d ≤ (K : EReal)}) = (leftSupport hab.le f K : ℝ) ∧
     sSup (insert a {x : ℝ | x ∈ Ico a b ∧
       ∃ d : EReal, D x d ∧ ((-K : ℝ) : EReal) ≤ d}) = (rightSupport hab.le f K : ℝ)) := by
  -- The two tilts use the same least majorant and select the two support points.
  have hl := (ch_leastConcaveMajorant_tilted_extrema hab.le f g (-K) hfg hleast).1
  have hr := (ch_leastConcaveMajorant_tilted_extrema hab.le f g K hfg hleast).2.1
  simp only [neg_neg, neg_mul, ← sub_eq_add_neg] at hl
  -- The accepted threshold theorem turns those extrema into the two cuts.
  exact ch_derivativeThresholds_eq_tilted_extrema hg hl hr

/-- Least majorants agree on the interval by their two leastness properties;
this is the witness independence used with `ch_derivativeThresholds_eq_support_of_least`. -/
theorem ch_leastConcaveMajorant_unique_on {a b : ℝ} (hab : a ≤ b)
    (f : C(Icc a b, ℝ)) (g h : ℝ → ℝ)
    (hg : ConcaveOn ℝ (Icc a b) g)
    (hfg : ∀ x ∈ Icc a b, f (projIcc a b hab x) ≤ g x)
    (hgleast : ∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc a b) u →
      (∀ x ∈ Icc a b, f (projIcc a b hab x) ≤ u x) → ∀ x ∈ Icc a b, g x ≤ u x)
    (hh : ConcaveOn ℝ (Icc a b) h)
    (hfh : ∀ x ∈ Icc a b, f (projIcc a b hab x) ≤ h x)
    (hhleast : ∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc a b) u →
      (∀ x ∈ Icc a b, f (projIcc a b hab x) ≤ u x) → ∀ x ∈ Icc a b, h x ≤ u x) :
    ∀ x ∈ Icc a b, g x = h x := by
  intro x hx
  exact le_antisymm (hgleast h hh hfh x hx) (hhleast g hg hfg x hx)

/-- The least-majorant construction and the accepted tilted-extrema and
threshold theorems give both analytic cuts from one witness. Definition 5.4
motivates these identities; the left-endpoint slope convention is pending
source confirmation. -/
theorem ch_derivativeThresholds_eq_support {a b : ℝ} (hab : a < b)
    (f : C(Icc a b, ℝ)) (K : {q : ℝ // 0 < q}) :
    ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc a b) g ∧
      (∀ x ∈ Icc a b, f (projIcc a b hab.le x) ≤ g x) ∧
      (∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc a b) u →
        (∀ x ∈ Icc a b, f (projIcc a b hab.le x) ≤ u x) →
        ∀ x ∈ Icc a b, g x ≤ u x) ∧
      (let D := fun (x : ℝ) (d : EReal) =>
        Tendsto (fun y : ℝ => (slope g x y : EReal)) (𝓝[Ioc x b] x) (𝓝 d)
       sInf (insert b {x : ℝ | x ∈ Ico a b ∧
         ∃ d : EReal, D x d ∧ d ≤ ((K : ℝ) : EReal)}) = (leftSupport hab.le f K : ℝ) ∧
       sSup (insert a {x : ℝ | x ∈ Ico a b ∧
         ∃ d : EReal, D x d ∧ ((-(K : ℝ)) : EReal) ≤ d}) = (rightSupport hab.le f K : ℝ)) := by
  -- A zero-tilt support height is a constant upper envelope.
  have hu : ∀ x ∈ Icc a b, f (projIcc a b hab.le x) ≤ f (leftSupport hab.le f 0) + 0 * x := by
    intro x hx
    have h := (support_spec hab.le f 0).1 (projIcc a b hab.le x)
    simpa only [zero_mul, sub_zero, add_zero] using h
  obtain ⟨g, hg, hfg, hleast⟩ := ch_exists_leastConcaveMajorant
    (fun x => f (projIcc a b hab.le x)) (f (leftSupport hab.le f 0)) 0 hu
  exact ⟨g, hg, hfg, hleast, ch_derivativeThresholds_eq_support_of_least hab f K g hg hfg hleast⟩

/-- On the hypotheses of event (29), `chGuardedSupport_event29` removes the
clamps, so the analytic extended-right-slope cuts for any least majorant of
the lower path equal the guarded support clocks. Definition 5.4 motivates
these cuts; its left-endpoint slope convention and the printed stopping-domain
witness order remain unresolved. -/
theorem ch_derivativeThresholds_eq_guardedSupport_event29
    {N k : ℕ} {T U V M : ℝ} (hT : 0 < T) (hM : 0 < M) (hk : k < N + 1)
    (hU : U ≤ -(T + 2)) (hV : T + 2 ≤ V)
    (X : Fin (N + 1) → C(Icc U V, ℝ)) (g : ℝ → ℝ)
    (hg : ConcaveOn ℝ (Icc (-(T + 2)) (T + 2)) g)
    (hfg : ∀ x ∈ Icc (-(T + 2)) (T + 2),
      chSupportLowerPath hk hU hV X (projIcc _ _ (by linarith) x) ≤ g x)
    (hleast : ∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc (-(T + 2)) (T + 2)) u →
      (∀ x ∈ Icc (-(T + 2)) (T + 2),
        chSupportLowerPath hk hU hV X (projIcc _ _ (by linarith) x) ≤ u x) →
      ∀ x ∈ Icc (-(T + 2)) (T + 2), g x ≤ u x)
    (horder : ∀ t : Icc (-(T + 2)) (T + 2),
      chSupportLowerPath hk hU hV X t ≤
        X ⟨0, by omega⟩ ⟨t.val, hU.trans t.property.1, t.property.2.trans hV⟩)
    (hupper : ∀ t : Icc (-(T + 2)) (T + 2),
      X ⟨0, by omega⟩ ⟨t.val, hU.trans t.property.1, t.property.2.trans hV⟩ ≤ M)
    (ha : -M ≤ chSupportLowerPath hk hU hV X ⟨-(T + 2), le_rfl, by linarith⟩)
    (hb : -M ≤ chSupportLowerPath hk hU hV X ⟨T + 2, by linarith, le_rfl⟩) :
    (let a := -(T + 2)
     let b := T + 2
     let D := fun (x : ℝ) (d : EReal) =>
       Tendsto (fun y : ℝ => (slope g x y : EReal)) (𝓝[Ioc x b] x) (𝓝 d)
     sInf (insert b {x : ℝ | x ∈ Ico a b ∧
       ∃ d : EReal, D x d ∧ d ≤ ((4 * M : ℝ) : EReal)}) =
         chGuardedSupportLeft hT hk hU hV M X ∧
     sSup (insert a {x : ℝ | x ∈ Ico a b ∧
       ∃ d : EReal, D x d ∧ ((-(4 * M) : ℝ) : EReal) ≤ d}) =
         chGuardedSupportRight hT hk hU hV M X) := by
  -- Identify the raw cuts using the same least majorant of the lower row.
  have hcuts := ch_derivativeThresholds_eq_support_of_least (show -(T + 2) < T + 2 by linarith)
    (chSupportLowerPath hk hU hV X) (4 * M) g hg hfg hleast
  -- Event (29) removes the two outward clamps.
  have hclamp := chGuardedSupport_event29 hT hM hk hU hV X horder hupper ha hb
  exact ⟨hcuts.1.trans hclamp.1.symm, hcuts.2.trans hclamp.2.1.symm⟩

end PathLaws.DL
